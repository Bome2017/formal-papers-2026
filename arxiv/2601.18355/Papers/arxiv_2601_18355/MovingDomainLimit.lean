/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18355.BochnerCompactness
public import Papers.arxiv_2601_18355.EnergySemicontinuity
public import Papers.arxiv_2601_18355.WaveEstimates

import PaperLib.Analysis.FractionalSobolev.DirichletEigenbasis
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Moving-Domain Extension, Coherent Lions--Magenes Velocity, and Energy Upgrade

Global/restricted `L²` bridges, `[0, 2 * T]` domain and forcing extensions, exterior vanishing of
`u(t)` from `v = 0` outside `𝒪`, coherent Lions--Magenes representative `v` across all time
slices `Ω(r)` (`r ∈ [0, T]`), pointwise-everywhere non-cylindrical energy inequality upgrade, and
solution assembly for `arXiv:2601.18355v3`, proved under standard Lean axioms.

## Main declarations

* `extendZeroGlobalL2CLM`, `extendZeroGlobalL2CLM_ae`, `norm_extendZeroGlobalL2CLM`,
  `lpToLpRestrictCLM_extendZeroGlobalL2CLM_of_subset`, `lpToLpRestrictCLM_toLp_eq_toL2DomainCLM`,
  `restrictL2CLM_restrictL2CLM`, `inner_lpToLpRestrictCLM_extendZeroGlobalL2CLM_eq`,
  `lp_eq_of_forall_rat_slice_eq`.
* `nonCylExtendSlice`, `nonCylExtendSlice_of_le`, `nonCylExtendSlice_of_gt`,
  `nonCylExtendSlice_mono`, `isOpen_nonCylExtendSlice`,
  `measurableSet_nonCylindricalDomain_extend`, `nonCylExtendForcing`,
  `nonCylExtendForcing_of_lt`, `nonCylExtendForcing_of_le`, `memLp_nonCylExtendForcing_top`.
* `mem_zeroOutsideSubmodule_of_ae_deriv_zero_outside`, `exists_coherent_nonCyl_velocity`.
* `cylEnergy_zeroOutsideInclusionCLM_extendZeroL2CLM`, `movingDomain_energy_ineq_everywhere`,
  `exists_nonCylWeakSolution_of_extended_limit`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{eq: convergence u^n to u}`, `\label{eq: convergence u^n to u in C0}`,
  `\label{compactness for u}`: `mem_zeroOutsideSubmodule_of_ae_deriv_zero_outside`,
  `exists_coherent_nonCyl_velocity`.
* `\label{eq: en ineq for u}`: `movingDomain_energy_ineq_everywhere`,
  `exists_nonCylWeakSolution_of_extended_limit`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Global and Restricted `L²` Bridges -/

section L2Bridges

/-- Isometric continuous linear extension by zero from `L²(Ω; ℝ^m)` to global `L²(ℝ^d; ℝ^m)`. -/
def extendZeroGlobalL2CLM {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ).toLinearIsometry.toContinuousLinearMap.comp
    (extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m hΩ (subset_univ Ω))

/-- Almost-everywhere indicator representation of `extendZeroGlobalL2CLM`. -/
theorem extendZeroGlobalL2CLM_ae {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    (extendZeroGlobalL2CLM hΩ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
      =ᵐ[volume] Ω.indicator g := by
  have h1 : ∀ x,
      (extendZeroGlobalL2CLM hΩ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) x =
        (extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m hΩ (subset_univ Ω) g :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) x :=
    fun x ↦ coeFn_castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ _ x
  filter_upwards [ae_mono Measure.restrict_univ.ge
    (extendZeroL2CLM_ae hΩ (subset_univ Ω) g)] with x hx
  exact (h1 x).trans hx

/-- `extendZeroGlobalL2CLM` preserves the `L²` norm identically. -/
@[simp, grind =] theorem norm_extendZeroGlobalL2CLM {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖extendZeroGlobalL2CLM hΩ g‖ = ‖g‖ := by
  change ‖castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ
    (extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m hΩ (subset_univ Ω) g)‖ = ‖g‖
  rw [LinearIsometryEquiv.norm_map, norm_extendZeroL2CLM]

/-- Restricting `extendZeroGlobalL2CLM hΩ g` to a subset `A ⊆ Ω` equals `restrictL2CLM`. -/
theorem lpToLpRestrictCLM_extendZeroGlobalL2CLM_of_subset {d m : ℕ}
    {A Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hsub : A ⊆ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    LpToLpRestrictCLM _ _ ℝ volume 2 A (extendZeroGlobalL2CLM hΩ g) =
      restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub g := by
  refine Lp.ext ?_
  have hmem : ∀ᵐ x ∂volume.restrict A, x ∈ Ω := by
    refine ae_iff.mpr ?_
    change (volume.restrict A) Ωᶜ = 0
    rw [Measure.restrict_apply hΩ.compl, (disjoint_compl_left.mono_right hsub).inter_eq,
      measure_empty]
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ A (extendZeroGlobalL2CLM hΩ g),
    ae_restrict_of_ae (extendZeroGlobalL2CLM_ae hΩ g), hmem, restrictL2CLM_ae hsub g] with
    x h1 h2 hxΩ h3
  rw [h1, h2, indicator_of_mem hxΩ, h3]

/-- Restricting `u.1.toLp` to `Ω` via `LpToLpRestrictCLM` agrees with `toL2DomainCLM`. -/
theorem lpToLpRestrictCLM_toLp_eq_toL2DomainCLM {d m : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    LpToLpRestrictCLM _ _ ℝ volume 2 Ω u.1.toLp =
      VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω u :=
  Lp.ext ((LpToLpRestrictCLM_coeFn ℝ Ω u.1.toLp).trans (VecFracSobolev.toL2DomainCLM_ae u).symm)

private lemma restrictL2CLM_self {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    restrictL2CLM (EuclideanSpace ℝ (Fin d)) m Subset.rfl g = g :=
  Lp.ext (restrictL2CLM_ae Subset.rfl g)

/-- Nested `restrictL2CLM` restrictions compose transitively. -/
theorem restrictL2CLM_restrictL2CLM {d m : ℕ} {Ω₁ Ω₂ Ω₃ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁₂ : Ω₁ ⊆ Ω₂) (h₂₃ : Ω₂ ⊆ Ω₃)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₃)) :
    restrictL2CLM (EuclideanSpace ℝ (Fin d)) m h₁₂
        (restrictL2CLM (EuclideanSpace ℝ (Fin d)) m h₂₃ g) =
      restrictL2CLM (EuclideanSpace ℝ (Fin d)) m (h₁₂.trans h₂₃) g := by
  refine Lp.ext ?_
  filter_upwards [restrictL2CLM_ae h₁₂ _,
    ae_mono (Measure.restrict_mono h₁₂ le_rfl) (restrictL2CLM_ae h₂₃ g),
    restrictL2CLM_ae (h₁₂.trans h₂₃) g] with x h1 h2 h3
  exact (h1.trans h2).trans h3.symm

/-- If `v ∈ L²(Ω₂)` vanishes a.e. outside `Ω₁ ⊆ Ω₂`, then the `L²(Ω₁)` inner product of `g` with
`extendZeroGlobalL2CLM hΩ₂ v` equals the `L²(Ω₂)` inner product of `g` with `v`. -/
theorem inner_lpToLpRestrictCLM_extendZeroGlobalL2CLM_eq {d m : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hsub : Ω₁ ⊆ Ω₂)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₂)}
    (hv : ∀ᵐ x ∂volume.restrict Ω₂, x ∉ Ω₁ → v x = 0) :
    ⟪LpToLpRestrictCLM _ _ ℝ volume 2 Ω₁ g,
        LpToLpRestrictCLM _ _ ℝ volume 2 Ω₁ (extendZeroGlobalL2CLM hΩ₂ v)⟫_ℝ =
      ⟪LpToLpRestrictCLM _ _ ℝ volume 2 Ω₂ g, v⟫_ℝ := by
  rw [lpToLpRestrictCLM_extendZeroGlobalL2CLM_of_subset hΩ₂ hsub v, L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪(LpToLpRestrictCLM _ _ ℝ volume 2 Ω₁ g : _ → _) x,
        (restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub v : _ → _) x⟫_ℝ ∂volume.restrict Ω₁ =
      ∫ x in Ω₁, ⟪g x, v x⟫_ℝ ∂volume.restrict Ω₂ := by
    rw [Measure.restrict_restrict_of_subset hsub]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ Ω₁ g, restrictL2CLM_ae hsub v] with x hg hvx
    rw [hg, hvx]
  have h2 : ∫ x in Ω₁, ⟪g x, v x⟫_ℝ ∂volume.restrict Ω₂ =
      ∫ x, ⟪g x, v x⟫_ℝ ∂volume.restrict Ω₂ := by
    rw [← integral_indicator hΩ₁]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    by_cases hx1 : x ∈ Ω₁
    · rw [indicator_of_mem hx1]
    · rw [indicator_of_notMem hx1, hx hx1, inner_zero_right]
  have h3 : ∫ x, ⟪g x, v x⟫_ℝ ∂volume.restrict Ω₂ =
      ∫ x, ⟪(LpToLpRestrictCLM _ _ ℝ volume 2 Ω₂ g : _ → _) x, v x⟫_ℝ ∂volume.restrict Ω₂ := by
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ Ω₂ g] with x hg; rw [hg]
  exact (h1.trans h2).trans h3

private lemma isOpen_slice_of_isOpen_nonCylindricalDomain {d : ℕ} {T : ℝ}
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IsOpen (Ω t) := by
  have heq : Ω t = (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (t, x)) ⁻¹'
      nonCylindricalDomain T Ω := by
    ext x; simp [ht]
  rw [heq]
  exact hCylOpen.preimage
    ((WithLp.prod_continuous_toLp 2 ℝ _).comp (continuous_const.prodMk continuous_id))

/-- If `nonCylindricalDomain T Ω` is open and `Ω` is non-decreasing, any two `L²(Ω t)` elements
(`t ∈ (0, T)`) that agree after restriction to `Ω q` for all rational `q ∈ (0, t)` are equal. -/
theorem lp_eq_of_forall_rat_slice_eq {d m : ℕ} {T : ℝ}
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    {t : ℝ} (ht : t ∈ Ioo 0 T)
    {g₁ g₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω t))}
    (hagree : ∀ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < t},
      restrictL2CLM (EuclideanSpace ℝ (Fin d)) m (hmono q.2.1.le q.2.2.le ht.2.le) g₁ =
        restrictL2CLM (EuclideanSpace ℝ (Fin d)) m (hmono q.2.1.le q.2.2.le ht.2.le) g₂) :
    g₁ = g₂ := by
  refine Lp.ext ?_
  rw [EventuallyEq, ae_iff]
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ¬ (g₁ : _ → _) x = (g₂ : _ → _) x}
  change (volume.restrict (Ω t)) S = 0
  have hOt_meas : MeasurableSet (Ω t) :=
    (isOpen_slice_of_isOpen_nonCylindricalDomain hCylOpen ht).measurableSet
  rw [Measure.restrict_apply' hOt_meas, slice_eq_iUnion_rat_Ioo hCylOpen hmono ht, inter_iUnion]
  refine measure_iUnion_null fun q ↦ ?_
  have hq_Ioo : (q : ℝ) ∈ Ioo 0 T := ⟨q.2.1, q.2.2.trans ht.2⟩
  have hq_meas : MeasurableSet (Ω (q : ℝ)) :=
    (isOpen_slice_of_isOpen_nonCylindricalDomain hCylOpen hq_Ioo).measurableSet
  rw [← Measure.restrict_apply' hq_meas]
  refine ae_iff.mp ?_
  filter_upwards [restrictL2CLM_ae (hmono q.2.1.le q.2.2.le ht.2.le) g₁,
    restrictL2CLM_ae (hmono q.2.1.le q.2.2.le ht.2.le) g₂] with x h1 h2
  rw [← h1, ← h2, hagree q]

end L2Bridges

/-! ### Section 2: `[0, 2 * T]` Domain and Forcing Extensions -/

section ExtendedDomain

/-- Constant extension of `Ω` from `[0, T]` to `[0, 2 * T]` via `Ω(t) = Ω(T)` for `t > T`. -/
def nonCylExtendSlice {d : ℕ} (T : ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  if t ≤ T then Ω t else Ω T

theorem nonCylExtendSlice_def {d : ℕ} (T : ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    nonCylExtendSlice T Ω t = if t ≤ T then Ω t else Ω T := by rfl

@[simp, grind =] theorem nonCylExtendSlice_of_le {d : ℕ} {T t : ℝ}
    (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) (ht : t ≤ T) :
    nonCylExtendSlice T Ω t = Ω t := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp, grind =] theorem nonCylExtendSlice_of_gt {d : ℕ} {T t : ℝ}
    (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) (ht : T < t) :
    nonCylExtendSlice T Ω t = Ω T := ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt

/-- Constant extension `nonCylExtendSlice T Ω` preserves monotonicity on `[0, 2 * T]`. -/
theorem nonCylExtendSlice_mono {d : ℕ} {T : ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) :
    ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * T →
      nonCylExtendSlice T Ω t₁ ⊆ nonCylExtendSlice T Ω t₂ := by
  intro t₁ t₂ ht₁ ht₁₂ _
  by_cases h1 : t₁ ≤ T <;> by_cases h2 : t₂ ≤ T
  · rw [nonCylExtendSlice_of_le _ h1, nonCylExtendSlice_of_le _ h2]; exact hmono ht₁ ht₁₂ h2
  · rw [nonCylExtendSlice_of_le _ h1, nonCylExtendSlice_of_gt _ (lt_of_not_ge h2)]
    exact hmono ht₁ h1 le_rfl
  · exact absurd (ht₁₂.trans h2) h1
  · rw [nonCylExtendSlice_of_gt _ (lt_of_not_ge h1), nonCylExtendSlice_of_gt _ (lt_of_not_ge h2)]

/-- Each slice `nonCylExtendSlice T Ω t` (`t ∈ [0, 2 * T]`) is open when all `Ω t` (`t ∈ [0, T]`)
are open and `0 ≤ T`. -/
theorem isOpen_nonCylExtendSlice {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t)) :
    ∀ t ∈ Icc 0 (2 * T), IsOpen (nonCylExtendSlice T Ω t) := by
  intro t ht
  by_cases hle : t ≤ T
  · rw [nonCylExtendSlice_of_le _ hle]; exact hΩ_open t ⟨ht.1, hle⟩
  · rw [nonCylExtendSlice_of_gt _ (lt_of_not_ge hle)]; exact hΩ_open T ⟨hT, le_rfl⟩

/-- The extended non-cylindrical domain on `(0, 2 * T)` is measurable whenever
`nonCylindricalDomain T Ω` and `Ω T` are open. -/
theorem measurableSet_nonCylindricalDomain_extend {d : ℕ} {T : ℝ}
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω)) (hΩT_open : IsOpen (Ω T)) :
    MeasurableSet (nonCylindricalDomain (2 * T) (nonCylExtendSlice T Ω)) := by
  have heq : nonCylindricalDomain (2 * T) (nonCylExtendSlice T Ω) =
      nonCylindricalDomain T Ω ∪
        (((WithLp.fst (p := 2) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ) ⁻¹'
            (Ioo 0 (2 * T) ∩ Ici T)) ∩
          ((WithLp.snd (p := 2) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → _) ⁻¹' Ω T)) := by
    ext p
    simp only [mem_nonCylindricalDomain_iff, mem_union, mem_inter_iff, mem_preimage, mem_Ioo,
      mem_Ici]
    constructor
    · rintro ⟨⟨hp0, hp2T⟩, hps⟩
      rcases lt_or_ge p.fst T with hlt | hge
      · exact Or.inl ⟨⟨hp0, hlt⟩, by rwa [nonCylExtendSlice_of_le _ hlt.le] at hps⟩
      · refine Or.inr ⟨⟨⟨hp0, hp2T⟩, hge⟩, ?_⟩
        by_cases heqt : p.fst = T
        · simpa [nonCylExtendSlice, heqt] using hps
        · rw [nonCylExtendSlice_of_gt _ (lt_of_le_of_ne hge (Ne.symm heqt))] at hps; exact hps
    · rintro (⟨⟨hp0, hpT⟩, hps⟩ | ⟨⟨⟨hp0, hp2T⟩, hge⟩, hps⟩)
      · exact ⟨⟨hp0, by linarith⟩, by rwa [nonCylExtendSlice_of_le _ hpT.le]⟩
      · refine ⟨⟨hp0, hp2T⟩, ?_⟩
        by_cases heqt : p.fst = T
        · simpa [nonCylExtendSlice, heqt] using hps
        · rw [nonCylExtendSlice_of_gt _ (lt_of_le_of_ne hge (Ne.symm heqt))]; exact hps
  rw [heq]
  exact hCylOpen.measurableSet.union
    (((measurableSet_Ioo.inter measurableSet_Ici).preimage
        (WithLp.continuous_fst 2 ℝ _).measurable).inter
      (hΩT_open.measurableSet.preimage (WithLp.continuous_snd 2 ℝ _).measurable))

/-- Zero extension of a forcing term `f : ℝ → L²(ℝ^d; ℝ^m)` from `(0, T)` to `(0, 2 * T)`. -/
def nonCylExtendForcing {d m : ℕ} (T : ℝ)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : ℝ) : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  if t < T then f t else 0

theorem nonCylExtendForcing_def {d m : ℕ} (T : ℝ)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : ℝ) : nonCylExtendForcing T f t = if t < T then f t else 0 := by rfl

@[simp, grind =] theorem nonCylExtendForcing_of_lt {d m : ℕ} {T t : ℝ}
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ht : t < T) : nonCylExtendForcing T f t = f t := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp, grind =] theorem nonCylExtendForcing_of_le {d m : ℕ} {T t : ℝ}
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ht : T ≤ t) : nonCylExtendForcing T f t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_ge

/-- Zero extension `nonCylExtendForcing T f` preserves `L^∞` membership on `(0, 2 * T)`. -/
theorem memLp_nonCylExtendForcing_top {d m : ℕ} {T : ℝ}
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    MemLp (nonCylExtendForcing T f) ⊤ (volume.restrict (Ioo 0 (2 * T))) := by
  by_cases hT : 0 < T
  · have hsub : Ioo 0 T ⊆ Ioo 0 (2 * T) := Ioo_subset_Ioo_right (by linarith)
    have hind : MemLp ((Ioo 0 T).indicator f) ⊤ (volume.restrict (Ioo 0 (2 * T))) := by
      rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict_of_subset hsub]
      exact hf.eLpNorm_lt_top
    refine hind.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hlt : t < T
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨ht.1, hlt⟩), nonCylExtendForcing_of_lt _ hlt]
    · rw [indicator_of_notMem (fun (h : t ∈ Ioo 0 T) ↦ hlt h.2),
        nonCylExtendForcing_of_le _ (le_of_not_gt hlt)]
  · rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, MemLp, eLpNorm_measure_zero]
    exact ENNReal.zero_lt_top

end ExtendedDomain

/-! ### Section 3: Exterior Vanishing of `u(t)` and Coherent Lions--Magenes Velocity -/

section CoherentVelocity

/-- If `u(0) ∈ H̃^s(Ω₀)` and the weak time derivative `v` vanishes a.e. on `Ω_T \ Ω_τ` for a.e.
`τ ∈ (0, T)`, then `u(t) ∈ H̃^s(Ω_t)` for every `t ∈ [0, T]`. -/
theorem mem_zeroOutsideSubmodule_of_ae_deriv_zero_outside {d m : ℕ} {s T : ℝ}
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hΩt : MeasurableSet (Ω t)) (hΩT : MeasurableSet (Ω T))
    {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hu_cont : ContinuousOn (fun τ ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u τ)) (Icc 0 T))
    (hderiv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun τ ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u τ)) v 1)
    (hv_mem : MemLp v ⊤ (volume.restrict (Ioo 0 T)))
    (hu₀ : u 0 = VecFracSobolev.zeroOutsideInclusionCLM (hmono le_rfl (ht.1.trans ht.2) le_rfl) u₀)
    (hv_zero : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω T),
      x ∉ Ω τ → v τ x = 0) :
    (u t).1 ∈ VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω t) := by
  have hT_nonneg : 0 ≤ T := ht.1.trans ht.2
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu₀, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]; exact u₀.2
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hv_int : IntegrableOn v (Ioo 0 T) := hv_mem.integrable le_top
  have hy_sub : VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s (Ω T) (u t) -
      VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s (Ω T) (u 0) =
      ∫ τ in Ioo 0 t, v τ := by
    have h1 := hderiv.integral_eq_sub hv_int hu_cont EventuallyEq.rfl ⟨le_rfl, hT_nonneg⟩ ht
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at h1
    exact h1.symm
  let R := LpToLpRestrictCLM (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) ℝ
    (volume.restrict (Ω T)) 2 (Ω t)ᶜ
  have hR0 : R (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u 0)) = 0 := by
    refine Lp.ext ?_
    have hu0_out : ∀ᵐ x ∂volume, x ∉ Ω t → (u 0).1.toLp x = 0 := by
      have hmem0 : (u 0).1 ∈ VecFracSobolev.zeroOutsideSubmodule _ m s (Ω 0) := by
        rw [hu₀, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]; exact u₀.2
      exact (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp hmem0).mono
        fun _ hx hxt ↦ hx fun hx0 ↦ hxt (hmono le_rfl ht.1 ht.2 hx0)
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ω t)ᶜ
        (VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s (Ω T) (u 0)),
      ae_restrict_of_ae (VecFracSobolev.toL2DomainCLM_ae (u 0)),
      ae_restrict_of_ae (ae_restrict_of_ae hu0_out), ae_restrict_mem hΩt.compl,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 ((volume.restrict (Ω T)).restrict (Ω t)ᶜ)] with
      x h1 h2 h3 hx h0
    rw [h1, h2, h3 hx, h0, Pi.zero_apply]
  have hRv : R (∫ τ in Ioo 0 t, v τ) = 0 := by
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    rw [← R.integral_comp_comm (hv_int.mono_set hsub)]
    have hzero_ae : (fun τ ↦ R (v τ)) =ᵐ[volume.restrict (Ioo 0 t)] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv_zero,
        ae_restrict_mem measurableSet_Ioo] with τ hτ_zero hτ
      refine Lp.ext ?_
      filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ω t)ᶜ (v τ),
        ae_restrict_of_ae hτ_zero, ae_restrict_mem hΩt.compl,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 ((volume.restrict (Ω T)).restrict (Ω t)ᶜ)] with
        x h1 h2 hx h0
      rw [h1, h2 fun hxτ ↦ hx (hmono hτ.1.le hτ.2.le ht.2 hxτ), h0, Pi.zero_apply]
    rw [integral_congr_ae hzero_ae, integral_zero]
  have hRt : R (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t)) = 0 := by
    have hsub := congrArg R hy_sub
    rw [map_sub, hR0, sub_zero] at hsub
    exact hsub.trans hRv
  have hae_compl : ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω t → (u t).1.toLp x = 0 := by
    have h1 : (R (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t)) : _ → _) =ᵐ[
        (volume.restrict (Ω T)).restrict (Ω t)ᶜ] 0 :=
      hRt ▸ Lp.coeFn_zero _ 2 _
    have h2 : (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t) : _ → _) =ᵐ[
        (volume.restrict (Ω T)).restrict (Ω t)ᶜ] 0 :=
      (LpToLpRestrictCLM_coeFn ℝ (Ω t)ᶜ _).symm.trans h1
    rw [EventuallyEq, ae_restrict_iff' hΩt.compl] at h2
    filter_upwards [h2, VecFracSobolev.toL2DomainCLM_ae (u t)] with x hx hto hnt
    exact hto.symm.trans (hx hnt)
  rw [VecFracSobolev.mem_zeroOutsideSubmodule_iff]
  rw [ae_restrict_iff' hΩT] at hae_compl
  filter_upwards [hae_compl, VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp (u t).2] with
    x hxT hxout hnt
  by_cases hmemT : x ∈ Ω T
  · exact hxT hmemT hnt
  · exact hxout hmemT

private lemma restrictL2CLM_eqOn_Icc_of_isScalarlyContinuousOn_ae_eq {d m : ℕ} {a b : ℝ}
    (hab : a < b) {Ω₁ Ω₂ ΩT : Set (EuclideanSpace ℝ (Fin d))}
    (h₁₂ : Ω₁ ⊆ Ω₂) (h₂T : Ω₂ ⊆ ΩT)
    {v_raw : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict ΩT)}
    {w₁ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁)}
    {w₂ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₂)}
    (hw₁_sc : IsScalarlyContinuousOn w₁ (Icc a b))
    (hw₂_sc : IsScalarlyContinuousOn w₂ (Icc a b))
    (hw₁_ae : w₁ =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ restrictL2CLM _ m (h₁₂.trans h₂T) (v_raw t))
    (hw₂_ae : w₂ =ᵐ[volume.restrict (Ioo a b)] fun t ↦ restrictL2CLM _ m h₂T (v_raw t)) :
    ∀ t ∈ Icc a b, restrictL2CLM (EuclideanSpace ℝ (Fin d)) m h₁₂ (w₂ t) = w₁ t := by
  have hcomp_sc : IsScalarlyContinuousOn (fun t ↦ restrictL2CLM _ m h₁₂ (w₂ t)) (Icc a b) :=
    hw₂_sc.comp_continuousLinearMap (restrictL2CLM _ m h₁₂)
  have hae : (fun t ↦ restrictL2CLM _ m h₁₂ (w₂ t)) =ᵐ[volume.restrict (Icc a b)] w₁ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hw₂_ae, hw₁_ae] with t h2 h1
    rw [h2, restrictL2CLM_restrictL2CLM, ← h1]
  exact eqOn_Icc_of_isScalarlyContinuousOn_ae_eq hab hcomp_sc hw₁_sc hae

private lemma inner_extendZeroL2CLM_sub_eq_zero {d m : ℕ}
    {Ω₁ Ω₂ Ω₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (h₁₂ : Ω₁ ⊆ Ω₂) (h₂₃ : Ω₂ ⊆ Ω₃)
    (f₁ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁))
    (f₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₂))
    (hres : restrictL2CLM (EuclideanSpace ℝ (Fin d)) m h₁₂ f₂ = f₁) :
    let e₁ := extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m hΩ₁ (h₁₂.trans h₂₃) f₁
    let e₂ := extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m hΩ₂ h₂₃ f₂
    ‖e₁‖ ^ 2 + ‖e₂ - e₁‖ ^ 2 = ‖e₂‖ ^ 2 := by
  intro e₁ e₂
  have hf_ae : ∀ᵐ x ∂volume.restrict Ω₃, x ∈ Ω₁ → f₂ x = f₁ x := by
    have hae : (f₂ : _ → _) =ᵐ[volume.restrict Ω₁] (f₁ : _ → _) :=
      hres ▸ (restrictL2CLM_ae h₁₂ f₂).symm
    rw [EventuallyEq, ae_restrict_iff' hΩ₁] at hae
    exact ae_restrict_of_ae hae
  have hinner : ⟪e₂ - e₁, e₁⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae0 : (fun x ↦ ⟪(e₂ - e₁ : _ → _) x, (e₁ : _ → _) x⟫_ℝ) =ᵐ[volume.restrict Ω₃]
        fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_sub e₂ e₁, extendZeroL2CLM_ae hΩ₁ (h₁₂.trans h₂₃) f₁,
        extendZeroL2CLM_ae hΩ₂ h₂₃ f₂, hf_ae] with x hsub h1 h2 h12
      by_cases hx1 : x ∈ Ω₁
      · rw [hsub, Pi.sub_apply, h2, h1, indicator_of_mem (h₁₂ hx1), indicator_of_mem hx1,
          h12 hx1, sub_self, inner_zero_left]
      · rw [h1, indicator_of_notMem hx1, inner_zero_right]
    rw [integral_congr_ae hae0, integral_zero]
  have hsq : ‖e₂‖ ^ 2 = ‖e₂ - e₁ + e₁‖ ^ 2 := by rw [sub_add_cancel]
  rw [hsq, norm_add_sq_real, hinner, mul_zero, add_zero, add_comm]

private lemma exists_strictMono_rat_Ioo_tendsto {t : ℝ} (ht : 0 < t) :
    ∃ q : ℕ → {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < t},
      StrictMono (fun n ↦ (q n : ℝ)) ∧ Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) := by
  have hstep : ∀ (x : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < t}) (n : ℕ),
      ∃ y : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < t},
        (x : ℝ) < (y : ℝ) ∧ t - 1 / ((n : ℝ) + 2) < (y : ℝ) := fun x n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt x.2.2 (by linarith : t - 1 / ((n : ℝ) + 2) < t))
    exact ⟨⟨r, x.2.1.trans ((le_max_left _ _).trans_lt hr1), hr2⟩,
      (le_max_left _ _).trans_lt hr1, (le_max_right _ _).trans_lt hr1⟩
  obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (max_lt ht (by linarith : t - 1 < t))
  let q : ℕ → {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < t} :=
    Nat.rec ⟨q₀, (le_max_left 0 (t - 1)).trans_lt hq₀_lo, hq₀_hi⟩
      fun n x ↦ (hstep x n).choose
  refine ⟨q, strictMono_nat_of_lt_succ fun n ↦ (hstep (q n) n).choose_spec.1, ?_⟩
  have hlim_lo : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ (q n).2.2.le)
  cases n with
  | zero =>
    simp only [q, Nat.cast_zero, zero_add, div_one]
    exact (le_max_right 0 (t - 1)).trans hq₀_lo.le
  | succ k =>
    have hlb := (hstep (q k) k).choose_spec.2.le
    simpa [q, Nat.cast_succ, add_assoc, one_add_one_eq_two] using hlb

private lemma tendsto_of_monotone_orthogonal {H : Type*} [NormedAddCommGroup H]
    [CompleteSpace H] {e : ℕ → H} {C : ℝ}
    (hC : ∀ n, ‖e n‖ ≤ C)
    (h_orth : ∀ m n, m ≤ n → ‖e m‖ ^ 2 + ‖e n - e m‖ ^ 2 = ‖e n‖ ^ 2) :
    ∃ L : H, Tendsto e atTop (𝓝 L) := by
  have hmono : Monotone fun n ↦ ‖e n‖ ^ 2 := fun m n hmn ↦ by
    linarith [h_orth m n hmn, sq_nonneg ‖e n - e m‖]
  have hbdd : BddAbove (range fun n ↦ ‖e n‖ ^ 2) :=
    ⟨max C 0 ^ 2, fun _ ⟨n, hn⟩ ↦ hn ▸ pow_le_pow_left₀ (norm_nonneg _)
      ((hC n).trans (le_max_left C 0)) 2⟩
  have hcauchy_sq : CauchySeq fun n ↦ ‖e n‖ ^ 2 := (tendsto_atTop_ciSup hmono hbdd).cauchySeq
  have hcauchy_e : CauchySeq e := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_sq (ε ^ 2) (sq_pos_of_pos hε)
    have hlt_sq {a b : ℕ} (ha : N ≤ a) (hb : N ≤ b) (hab : a ≤ b) : ‖e a - e b‖ ^ 2 < ε ^ 2 := by
      have h1 := hN a ha b hb
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmono hab)), neg_sub] at h1
      rw [norm_sub_rev]; linarith [h_orth a b hab]
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · exact lt_of_pow_lt_pow_left₀ 2 hε.le (hlt_sq hm hn hmn)
    · rw [norm_sub_rev]; exact lt_of_pow_lt_pow_left₀ 2 hε.le (hlt_sq hn hm hnm)
  exact cauchySeq_tendsto_of_complete hcauchy_e

/-- **Coherent Lions--Magenes Velocity Lifting across All Moving Slices.** Given `v_raw` in
`L^∞(0, 2T; L²(Ω_T))` vanishing a.e. outside `Ω(t)` for a.e. `t ∈ (0, T)` and admitting
continuous `H^{-s}(Ω_r)` representatives on `[r, 2T]` for every `r ∈ [0, T]` (matching `v₀` at
`r = 0, t = 0`), constructs a coherent representative `v : [0, 2T] → L²(Ω_T)` satisfying:
1. `v = v_raw` a.e. on `(0, 2T)` (and `v ∈ L^∞(0, 2T; L²(Ω_T))`);
2. `‖v t‖ ≤ C_v` for every `t ∈ [0, 2T]`;
3. `v t = 0` a.e. on `Ω_T \ Ω_t` for every `t ∈ [0, T]`;
4. `t ↦ l2ToDualCLM (Ω₀) (v t |_{Ω₀})` is continuous on `[0, 2T]`;
5. `v(0)|_{Ω₀} = v₀`;
6. `t ↦ v(t)|_{Ω_r}` is scalarly continuous on `[r, 2T]` for every `r ∈ [0, T]`. -/
theorem exists_coherent_nonCyl_velocity {d m : ℕ} {s T C_v : ℝ} (hT : 0 < T)
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω))
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0)))
    {v_raw : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hv_mem : MemLp v_raw ⊤ (volume.restrict (Ioo 0 (2 * T))))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)), ‖v_raw t‖ ≤ C_v)
    (hv_zero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω T),
      x ∉ Ω t → v_raw t x = 0)
    {y₀ : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s
      (Ω 0))}
    (hy₀_cont : ContinuousOn y₀ (Icc 0 (2 * T)))
    (hy₀_ae : (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
      (restrictL2CLM _ m (hmono le_rfl hT.le le_rfl) (v_raw t))) =ᵐ[volume.restrict (Ioo 0 (2 * T))]
        y₀)
    (hy₀_zero : y₀ 0 = VecFracSobolev.l2ToDualCLM _ m s (Ω 0) v₀)
    (hy_cont : ∀ r (hr : r ∈ Ioc 0 T), ∃ y_r : ℝ → StrongDual ℝ
      (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω r)),
      ContinuousOn y_r (Icc r (2 * T)) ∧
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω r)
          (restrictL2CLM _ m (hmono hr.1.le hr.2 le_rfl) (v_raw t)))
        =ᵐ[volume.restrict (Ioo r (2 * T))] y_r) :
    ∃ v : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)),
      MemLp v ⊤ (volume.restrict (Ioo 0 (2 * T))) ∧
      v =ᵐ[volume.restrict (Ioo 0 (2 * T))] v_raw ∧
      (∀ t ∈ Icc 0 (2 * T), ‖v t‖ ≤ C_v) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω t → v t x = 0) ∧
      ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
        (restrictL2CLM _ m (hmono le_rfl hT.le le_rfl) (v t))) (Icc 0 (2 * T)) ∧
      restrictL2CLM _ m (hmono le_rfl hT.le le_rfl) (v 0) = v₀ ∧
      ∀ r (hr : r ∈ Icc 0 T), IsScalarlyContinuousOn
        (fun t ↦ restrictL2CLM _ m (hmono hr.1 hr.2 le_rfl) (v t)) (Icc r (2 * T)) := by
  classical
  have hLM_0 := exists_isScalarlyContinuousOn_Icc_of_ae_norm_le_of_innerProductSpace
    (VecFracSobolev.injective_l2ToDualCLM (hΩ_open 0 ⟨le_rfl, hT.le⟩))
    (by linarith : (0 : ℝ) < 2 * T)
    (u_raw := fun t ↦ restrictL2CLM _ m (hmono le_rfl hT.le le_rfl) (v_raw t))
    (by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact hv_bdd.mono fun _ h ↦ (norm_restrictL2CLM_le _ _).trans h)
    hy₀_cont.isScalarlyContinuousOn
    (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hy₀_ae)
  let w₀ := hLM_0.choose
  have hw₀_sc : IsScalarlyContinuousOn w₀ (Icc 0 (2 * T)) := hLM_0.choose_spec.1
  have hw₀_ι : ∀ t ∈ Icc 0 (2 * T), VecFracSobolev.l2ToDualCLM _ m s (Ω 0) (w₀ t) = y₀ t :=
    hLM_0.choose_spec.2.1
  have hw₀_le : ∀ t ∈ Icc 0 (2 * T), ‖w₀ t‖ ≤ C_v := hLM_0.choose_spec.2.2.1
  have hw₀_ae : w₀ =ᵐ[volume.restrict (Ioo 0 (2 * T))]
      fun t ↦ restrictL2CLM _ m (hmono le_rfl hT.le le_rfl) (v_raw t) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hLM_0.choose_spec.2.2.2.1
  have hw₀_zero : w₀ 0 = v₀ :=
    VecFracSobolev.injective_l2ToDualCLM (hΩ_open 0 ⟨le_rfl, hT.le⟩)
      ((hw₀_ι 0 ⟨le_rfl, by linarith⟩).trans hy₀_zero)
  have hLM_pos (r : ℝ) (hr : r ∈ Ioc 0 T) :=
    exists_isScalarlyContinuousOn_Icc_of_ae_norm_le_of_innerProductSpace
      (VecFracSobolev.injective_l2ToDualCLM (hΩ_open r ⟨hr.1.le, hr.2⟩))
      (hr.2.trans_lt (by linarith : T < 2 * T))
      (u_raw := fun t ↦ restrictL2CLM _ m (hmono hr.1.le hr.2 le_rfl) (v_raw t))
      (by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hr.1.le) hv_bdd).mono
          fun _ h ↦ (norm_restrictL2CLM_le _ _).trans h)
      (hy_cont r hr).choose_spec.1.isScalarlyContinuousOn
      (by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact (hy_cont r hr).choose_spec.2)
  let w_pos (r : ℝ) (hr : r ∈ Ioc 0 T) := (hLM_pos r hr).choose
  have hw_pos_sc (r : ℝ) (hr : r ∈ Ioc 0 T) : IsScalarlyContinuousOn (w_pos r hr) (Icc r (2 * T)) :=
    (hLM_pos r hr).choose_spec.1
  have hw_pos_le (r : ℝ) (hr : r ∈ Ioc 0 T) : ∀ t ∈ Icc r (2 * T), ‖w_pos r hr t‖ ≤ C_v :=
    (hLM_pos r hr).choose_spec.2.2.1
  have hw_pos_ae (r : ℝ) (hr : r ∈ Ioc 0 T) : w_pos r hr =ᵐ[volume.restrict (Ioo r (2 * T))]
      fun t ↦ restrictL2CLM _ m (hmono hr.1.le hr.2 le_rfl) (v_raw t) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact (hLM_pos r hr).choose_spec.2.2.2.1
  have hcoh_pos {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioc 0 T) (hr₂ : r₂ ∈ Ioc 0 T) (h₁₂ : r₁ ≤ r₂) :
      ∀ t ∈ Icc r₂ (2 * T),
        restrictL2CLM _ m (hmono hr₁.1.le h₁₂ hr₂.2) (w_pos r₂ hr₂ t) = w_pos r₁ hr₁ t :=
    restrictL2CLM_eqOn_Icc_of_isScalarlyContinuousOn_ae_eq
      (hr₂.2.trans_lt (by linarith : T < 2 * T)) (hmono hr₁.1.le h₁₂ hr₂.2)
      (hmono hr₂.1.le hr₂.2 le_rfl)
      ((hw_pos_sc r₁ hr₁).mono (Icc_subset_Icc_left h₁₂)) (hw_pos_sc r₂ hr₂)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left h₁₂) (hw_pos_ae r₁ hr₁))
      (hw_pos_ae r₂ hr₂)
  have hcoh_zero {r₂ : ℝ} (hr₂ : r₂ ∈ Ioc 0 T) :
      ∀ t ∈ Icc r₂ (2 * T),
        restrictL2CLM _ m (hmono le_rfl hr₂.1.le hr₂.2) (w_pos r₂ hr₂ t) = w₀ t :=
    restrictL2CLM_eqOn_Icc_of_isScalarlyContinuousOn_ae_eq
      (hr₂.2.trans_lt (by linarith : T < 2 * T)) (hmono le_rfl hr₂.1.le hr₂.2)
      (hmono hr₂.1.le hr₂.2 le_rfl)
      (hw₀_sc.mono (Icc_subset_Icc_left hr₂.1.le)) (hw_pos_sc r₂ hr₂)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hr₂.1.le) hw₀_ae)
      (hw_pos_ae r₂ hr₂)
  have hlim_Ioo (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ q : ℕ → {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < t},
        StrictMono (fun n ↦ (q n : ℝ)) ∧ Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) ∧
        ∃ L : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)),
          Tendsto (fun n ↦ extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
              (hΩ_open (q n : ℝ) ⟨(q n).2.1.le, (q n).2.2.le.trans ht.2.le⟩).measurableSet
              (hmono (q n).2.1.le ((q n).2.2.le.trans ht.2.le) le_rfl)
              (w_pos (q n : ℝ) ⟨(q n).2.1, (q n).2.2.le.trans ht.2.le⟩ t))
            atTop (𝓝 L) := by
    obtain ⟨q, hq_mono, hq_lim⟩ := exists_strictMono_rat_Ioo_tendsto ht.1
    let e : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) := fun n ↦
      extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
        (hΩ_open (q n : ℝ) ⟨(q n).2.1.le, (q n).2.2.le.trans ht.2.le⟩).measurableSet
        (hmono (q n).2.1.le ((q n).2.2.le.trans ht.2.le) le_rfl)
        (w_pos (q n : ℝ) ⟨(q n).2.1, (q n).2.2.le.trans ht.2.le⟩ t)
    have hL := tendsto_of_monotone_orthogonal (e := e) (C := C_v)
      (fun n ↦ by
        dsimp only [e]; rw [norm_extendZeroL2CLM]
        exact hw_pos_le _ ⟨(q n).2.1, (q n).2.2.le.trans ht.2.le⟩ t
          ⟨(q n).2.2.le, ht.2.le.trans (by linarith)⟩)
      (fun m n hmn ↦ inner_extendZeroL2CLM_sub_eq_zero
        (hΩ_open (q m : ℝ) ⟨(q m).2.1.le, (q m).2.2.le.trans ht.2.le⟩).measurableSet
        (hΩ_open (q n : ℝ) ⟨(q n).2.1.le, (q n).2.2.le.trans ht.2.le⟩).measurableSet
        (hmono (q m).2.1.le (hq_mono.monotone hmn) ((q n).2.2.le.trans ht.2.le))
        (hmono (q n).2.1.le ((q n).2.2.le.trans ht.2.le) le_rfl)
        _ _ (hcoh_pos ⟨(q m).2.1, (q m).2.2.le.trans ht.2.le⟩
          ⟨(q n).2.1, (q n).2.2.le.trans ht.2.le⟩ (hq_mono.monotone hmn) t
          ⟨(q n).2.2.le, ht.2.le.trans (by linarith)⟩))
    exact ⟨q, hq_mono, hq_lim, hL⟩
  let hT_mem : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  let v : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) := fun t ↦
    if ht : t ∈ Ioo 0 T then (hlim_Ioo t ht).choose_spec.2.2.choose
    else if T ≤ t then w_pos T hT_mem t
    else extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
      (hΩ_open 0 ⟨le_rfl, hT.le⟩).measurableSet (hmono le_rfl hT.le le_rfl) v₀
  have hv_Ioo_lim (t : ℝ) (ht : t ∈ Ioo 0 T) :
      let q := (hlim_Ioo t ht).choose
      StrictMono (fun n ↦ (q n : ℝ)) ∧ Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) ∧
        Tendsto (fun n ↦ extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
            (hΩ_open (q n : ℝ) ⟨(q n).2.1.le, (q n).2.2.le.trans ht.2.le⟩).measurableSet
            (hmono (q n).2.1.le ((q n).2.2.le.trans ht.2.le) le_rfl)
            (w_pos (q n : ℝ) ⟨(q n).2.1, (q n).2.2.le.trans ht.2.le⟩ t))
          atTop (𝓝 (v t)) := by
    simp only [v, ht, ↓reduceDIte]
    exact ⟨(hlim_Ioo t ht).choose_spec.1, (hlim_Ioo t ht).choose_spec.2.1,
      (hlim_Ioo t ht).choose_spec.2.2.choose_spec⟩
  have hv_ge_T {t : ℝ} (ht : T ≤ t) : v t = w_pos T hT_mem t := by
    have hnot : t ∉ Ioo 0 T := fun h ↦ h.2.not_ge ht
    simp only [v, hnot, ↓reduceDIte, ht, ↓reduceIte]
  have hv_zero_eq : v 0 = extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
      (hΩ_open 0 ⟨le_rfl, hT.le⟩).measurableSet (hmono le_rfl hT.le le_rfl) v₀ := by
    have hnot1 : (0 : ℝ) ∉ Ioo 0 T := fun h ↦ h.1.ne' rfl
    have hnot2 : ¬ T ≤ (0 : ℝ) := not_le.mpr hT
    simp only [v, hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
  have hv_norm : ∀ t ∈ Icc 0 (2 * T), ‖v t‖ ≤ C_v := fun t ht ↦ by
    rcases lt_trichotomy t T with hlt | heq | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hv_zero_eq, norm_extendZeroL2CLM, ← hw₀_zero]
        exact hw₀_le 0 ⟨le_rfl, by linarith⟩
      · let q := (hlim_Ioo t ⟨ht_pos, hlt⟩).choose
        obtain ⟨_, _, hlim⟩ := hv_Ioo_lim t ⟨ht_pos, hlt⟩
        exact le_of_tendsto ((continuous_norm.tendsto _).comp hlim)
          (Eventually.of_forall fun n ↦ by
            dsimp only [Function.comp_apply]; rw [norm_extendZeroL2CLM]
            exact hw_pos_le (q n : ℝ) ⟨(q n).2.1, (q n).2.2.le.trans hlt.le⟩ t
              ⟨(q n).2.2.le, ht.2⟩)
    · rw [heq, hv_ge_T le_rfl]; exact hw_pos_le T hT_mem T ⟨le_rfl, by linarith⟩
    · rw [hv_ge_T hgt.le]; exact hw_pos_le T hT_mem t ⟨hgt.le, ht.2⟩
  have hv_out : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω t → v t x = 0 := fun t ht ↦ by
    rcases lt_trichotomy t T with hlt | heq | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hv_zero_eq]
        filter_upwards [extendZeroL2CLM_ae (hΩ_open 0 ⟨le_rfl, hT.le⟩).measurableSet
          (hmono le_rfl hT.le le_rfl) v₀] with x hx hx0
        rw [hx, indicator_of_notMem hx0]
      · let R := LpToLpRestrictCLM (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) ℝ
          (volume.restrict (Ω T)) 2 (Ω t)ᶜ
        let q := (hlim_Ioo t ⟨ht_pos, hlt⟩).choose
        obtain ⟨_, _, hlim⟩ := hv_Ioo_lim t ⟨ht_pos, hlt⟩
        let e : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) := fun n ↦
          extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
            (hΩ_open (q n : ℝ) ⟨(q n).2.1.le, (q n).2.2.le.trans hlt.le⟩).measurableSet
            (hmono (q n).2.1.le ((q n).2.2.le.trans hlt.le) le_rfl)
            (w_pos (q n : ℝ) ⟨(q n).2.1, (q n).2.2.le.trans hlt.le⟩ t)
        have hR_lim : Tendsto (fun n ↦ R (e n)) atTop (𝓝 (R (v t))) :=
          (R.continuous.tendsto _).comp hlim
        have hR_zero : ∀ n, R (e n) = 0 := fun n ↦ by
          refine Lp.ext ?_
          have hqn_sub : Ω (q n : ℝ) ⊆ Ω t := hmono (q n).2.1.le (q n).2.2.le hlt.le
          filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ω t)ᶜ (e n),
            ae_restrict_of_ae (extendZeroL2CLM_ae
              (hΩ_open (q n : ℝ) ⟨(q n).2.1.le, (q n).2.2.le.trans hlt.le⟩).measurableSet
              (hmono (q n).2.1.le ((q n).2.2.le.trans hlt.le) le_rfl) _),
            ae_restrict_mem (hΩ_open t ht).measurableSet.compl,
            Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 ((volume.restrict (Ω T)).restrict (Ω t)ᶜ)]
            with x h1 h2 hx h0
          rw [h1, h2, indicator_of_notMem fun hmem ↦ hx (hqn_sub hmem), h0, Pi.zero_apply]
        have hR_vt : R (v t) = 0 := tendsto_nhds_unique hR_lim (tendsto_const_nhds.congr
          fun n ↦ (hR_zero n).symm)
        have hae := (LpToLpRestrictCLM_coeFn ℝ (Ω t)ᶜ (v t)).symm.trans
          (hR_vt ▸ Lp.coeFn_zero _ 2 _)
        rwa [EventuallyEq, ae_restrict_iff' (hΩ_open t ht).measurableSet.compl] at hae
    · rw [heq]
      filter_upwards [ae_restrict_mem (hΩ_open T ⟨hT.le, le_rfl⟩).measurableSet] with x hx hnx
      exact False.elim (hnx hx)
    · exact False.elim (ht.2.not_gt hgt)
  have hres_lt_pos {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t < T) :
      restrictL2CLM (EuclideanSpace ℝ (Fin d)) m
          (hmono hr.le (hrt.le.trans ht.le) le_rfl) (v t) =
        w_pos r ⟨hr, hrt.le.trans ht.le⟩ t := by
    have ht_Ioo : t ∈ Ioo 0 T := ⟨hr.trans hrt, ht⟩
    let q := (hlim_Ioo t ht_Ioo).choose
    obtain ⟨_, hq_lim, hlim⟩ := hv_Ioo_lim t ht_Ioo
    let e : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) := fun n ↦
      extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
        (hΩ_open (q n : ℝ) ⟨(q n).2.1.le, (q n).2.2.le.trans ht.le⟩).measurableSet
        (hmono (q n).2.1.le ((q n).2.2.le.trans ht.le) le_rfl)
        (w_pos (q n : ℝ) ⟨(q n).2.1, (q n).2.2.le.trans ht.le⟩ t)
    let R_r := restrictL2CLM (EuclideanSpace ℝ (Fin d)) m
      (hmono hr.le (hrt.le.trans ht.le) le_rfl)
    have hR_lim : Tendsto (fun n ↦ R_r (e n)) atTop (𝓝 (R_r (v t))) :=
      (R_r.continuous.tendsto _).comp hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hq_lim.eventually (Ioi_mem_nhds hrt))
    have hconst : ∀ n ≥ N, R_r (e n) = w_pos r ⟨hr, hrt.le.trans ht.le⟩ t := fun n hn ↦ by
      have hrqn : r ≤ (q n : ℝ) := (hN n hn).le
      have hsub_rq : Ω r ⊆ Ω (q n : ℝ) := hmono hr.le hrqn ((q n).2.2.le.trans ht.le)
      have hsub_qT : Ω (q n : ℝ) ⊆ Ω T :=
        hmono (q n).2.1.le ((q n).2.2.le.trans ht.le) le_rfl
      have h1 : R_r (e n) = restrictL2CLM _ m hsub_rq (restrictL2CLM _ m hsub_qT (e n)) := by
        dsimp only [R_r]; exact (restrictL2CLM_restrictL2CLM hsub_rq hsub_qT _).symm
      rw [h1]
      change restrictL2CLM _ m hsub_rq
          (restrictL2CLM _ m hsub_qT (extendZeroL2CLM _ m _ hsub_qT _)) = _
      rw [restrictL2CLM_extendZeroL2CLM]
      exact hcoh_pos ⟨hr, hrt.le.trans ht.le⟩ ⟨(q n).2.1, (q n).2.2.le.trans ht.le⟩ hrqn t
        ⟨(q n).2.2.le, ht.le.trans (by linarith)⟩
    exact tendsto_nhds_unique hR_lim
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hconst n hn).symm⟩))
  have hres_pos : ∀ r (hr : r ∈ Ioc 0 T), ∀ t ∈ Icc r (2 * T),
      restrictL2CLM (EuclideanSpace ℝ (Fin d)) m (hmono hr.1.le hr.2 le_rfl) (v t) =
        w_pos r hr t := by
    intro r hr t ht
    rcases lt_trichotomy t T with hlt | heq | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | hrt
      · refine lp_eq_of_forall_rat_slice_eq hCylOpen hmono ⟨hr.1, hlt⟩ fun q ↦ ?_
        rw [restrictL2CLM_restrictL2CLM]
        exact (hres_lt_pos q.2.1 q.2.2 hlt).trans
          (hcoh_pos ⟨q.2.1, q.2.2.le.trans hr.2⟩ hr q.2.2.le r
            ⟨le_rfl, hlt.le.trans (by linarith)⟩).symm
      · exact hres_lt_pos hr.1 hrt hlt
    · rw [heq, hv_ge_T le_rfl]
      exact hcoh_pos hr hT_mem hr.2 T ⟨le_rfl, by linarith⟩
    · rw [hv_ge_T hgt.le]
      exact hcoh_pos hr hT_mem hr.2 t ⟨hgt.le, ht.2⟩
  have hres_zero : ∀ t ∈ Icc 0 (2 * T),
      restrictL2CLM (EuclideanSpace ℝ (Fin d)) m (hmono le_rfl hT.le le_rfl) (v t) = w₀ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hv_zero_eq, restrictL2CLM_extendZeroL2CLM, hw₀_zero]
    · rcases le_or_gt t T with ht_T | hgt
      · have ht_mem : t ∈ Ioc 0 T := ⟨ht_pos, ht_T⟩
        rw [← restrictL2CLM_restrictL2CLM (hmono le_rfl ht_pos.le ht_T)
          (hmono ht_pos.le ht_T le_rfl), hres_pos t ht_mem t ⟨le_rfl, ht.2⟩]
        exact hcoh_zero ht_mem t ⟨le_rfl, ht.2⟩
      · rw [hv_ge_T hgt.le]; exact hcoh_zero hT_mem t ⟨hgt.le, ht.2⟩
  have hv_ae_Ioo : v =ᵐ[volume.restrict (Ioo 0 T)] v_raw := by
    let Q := {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < T}
    let B : Q → Set ℝ := fun q ↦
      {t ∈ Ioo (q : ℝ) T | w_pos (q : ℝ) ⟨q.2.1, q.2.2.le⟩ t ≠
        restrictL2CLM _ m (hmono q.2.1.le q.2.2.le le_rfl) (v_raw t)}
    have hB_null (q : Q) : volume (B q) = 0 := by
      have h1 : B q ⊆ {t | w_pos (q : ℝ) ⟨q.2.1, q.2.2.le⟩ t ≠
          restrictL2CLM _ m (hmono q.2.1.le q.2.2.le le_rfl) (v_raw t)} ∩ Ioo (q : ℝ) (2 * T) :=
        fun t ht ↦ ⟨ht.2, ht.1.1, ht.1.2.trans (by linarith)⟩
      refine measure_mono_null h1 ?_
      rw [← Measure.restrict_apply' measurableSet_Ioo]
      exact ae_iff.mp (hw_pos_ae (q : ℝ) ⟨q.2.1, q.2.2.le⟩)
    have hZ_null : volume ({t | ¬ ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω t → v_raw t x = 0} ∩
        Ioo 0 T) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hv_zero
    have hN_null : volume (({t | ¬ ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω t → v_raw t x = 0} ∩
        Ioo 0 T) ∪ ⋃ q : Q, B q) = 0 :=
      measure_union_null hZ_null (measure_iUnion_null hB_null)
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    refine measure_mono_null (fun t ht ↦ ?_) hN_null
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion, not_or, not_and,
      not_exists] at hnot
    have ht_zero_raw : ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω t → v_raw t x = 0 := by
      by_contra hbad; exact hnot.1 hbad ht.2
    have hres_t : restrictL2CLM (EuclideanSpace ℝ (Fin d)) m
        (hmono ht.2.1.le ht.2.2.le le_rfl) (v t) =
        restrictL2CLM (EuclideanSpace ℝ (Fin d)) m
          (hmono ht.2.1.le ht.2.2.le le_rfl) (v_raw t) := by
      refine lp_eq_of_forall_rat_slice_eq hCylOpen hmono ht.2 fun q ↦ ?_
      rw [restrictL2CLM_restrictL2CLM, restrictL2CLM_restrictL2CLM]
      let q' : Q := ⟨q.1, q.2.1, q.2.2.trans ht.2.2⟩
      have h1 := hres_lt_pos q.2.1 q.2.2 ht.2.2
      have h2 : ¬ (t ∈ Ioo (q' : ℝ) T ∧ w_pos (q' : ℝ) ⟨q'.2.1, q'.2.2.le⟩ t ≠
          restrictL2CLM _ m (hmono q'.2.1.le q'.2.2.le le_rfl) (v_raw t)) := hnot.2 q'
      have heq_q : w_pos (q' : ℝ) ⟨q'.2.1, q'.2.2.le⟩ t =
          restrictL2CLM _ m (hmono q'.2.1.le q'.2.2.le le_rfl) (v_raw t) := by
        by_contra hne; exact h2 ⟨⟨q.2.2, ht.2.2⟩, hne⟩
      exact h1.trans heq_q
    have hv_eq_raw : v t = v_raw t := by
      refine Lp.ext ?_
      have h_on : ∀ᵐ x ∂volume.restrict (Ω T), x ∈ Ω t → v t x = v_raw t x := by
        have hae : (v t : _ → _) =ᵐ[volume.restrict (Ω t)] (v_raw t : _ → _) :=
          (restrictL2CLM_ae (hmono ht.2.1.le ht.2.2.le le_rfl) (v t)).symm.trans
            ((congrArg (fun g : Lp _ 2 _ ↦ (g : _ → _)) hres_t) ▸
              restrictL2CLM_ae (hmono ht.2.1.le ht.2.2.le le_rfl) (v_raw t))
        rw [EventuallyEq, ae_restrict_iff' (hΩ_open t (Ioo_subset_Icc_self ht.2)).measurableSet]
          at hae
        exact ae_restrict_of_ae hae
      filter_upwards [h_on, hv_out t (Ioo_subset_Icc_self ht.2), ht_zero_raw] with
        x hon hvt hrawt
      by_cases hx : x ∈ Ω t
      · exact hon hx
      · exact (hvt hx).trans (hrawt hx).symm
    exact ht.1 hv_eq_raw
  have hv_ae_top : v =ᵐ[volume.restrict (Ioo 0 (2 * T))] v_raw := by
    have hv_ae_T2T : v =ᵐ[volume.restrict (Ioo T (2 * T))] v_raw := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_pos_ae T hT_mem] with t ht hw
      rw [hv_ge_T ht.1.le, hw, restrictL2CLM_self]
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    let S := {t : ℝ | ¬ v t = v_raw t}
    have hsub : S ∩ Ioo 0 (2 * T) ⊆ (S ∩ Ioo 0 T) ∪ ({T} ∪ (S ∩ Ioo T (2 * T))) := by
      rintro t ⟨htS, ht0, ht2T⟩
      rcases lt_trichotomy t T with hlt | rfl | hgt
      · exact Or.inl ⟨htS, ht0, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨htS, hgt, ht2T⟩)
    refine measure_mono_null hsub
      (measure_union_null ?_ (measure_union_null Real.volume_singleton ?_))
    · rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hv_ae_Ioo
    · rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hv_ae_T2T
  refine ⟨v, hv_mem.ae_eq hv_ae_top.symm, hv_ae_top, hv_norm, hv_out, ?_, ?_, ?_⟩
  · exact hy₀_cont.congr fun t ht ↦ by rw [hres_zero t ht, hw₀_ι t ht]
  · exact (hres_zero 0 ⟨le_rfl, by linarith⟩).trans hw₀_zero
  · intro r hr
    by_cases hr0 : r = 0
    · subst hr0; exact hw₀_sc.congr fun t ht ↦ hres_zero t ht
    · exact (hw_pos_sc r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩).congr fun t ht ↦
        hres_pos r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩ t ht

end CoherentVelocity

/-! ### Section 4: Moving-Domain Energy Inequality Upgrade and Solution Assembly -/

section EnergyUpgradeAndAssembly

/-- When `W 0 = 0`, extending initial data `(u₀, v₀)` by zero from `Ω₀` to `Ω_T` preserves the
initial energy: `cylEnergy Ω_T W (incl u₀) (ext₀ v₀) = nonCylInitialEnergy Ω₀ W u₀ v₀`. -/
theorem cylEnergy_zeroOutsideInclusionCLM_extendZeroL2CLM {d m : ℕ} {s : ℝ}
    {Ω₀ ΩT : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀)
    (hsub : Ω₀ ⊆ ΩT) {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW0 : W 0 = 0)
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω₀)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₀)) :
    cylEnergy ΩT W (VecFracSobolev.zeroOutsideInclusionCLM hsub u₀)
        (FractionalSobolev.extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m hΩ₀ hsub v₀) =
      nonCylInitialEnergy Ω₀ W u₀ v₀ := by
  rw [cylEnergy_def, nonCylInitialEnergy_def, norm_extendZeroL2CLM,
    VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]
  congr 1
  have hu₀_ae : ∀ᵐ x ∂volume.restrict ΩT, x ∉ Ω₀ → u₀.1.toLp x = 0 :=
    ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp u₀.2)
  have hind_eq : (fun x ↦ |W (u₀.1.toLp x)|) =ᵐ[volume.restrict ΩT]
      Ω₀.indicator fun x ↦ |W (u₀.1.toLp x)| := by
    filter_upwards [hu₀_ae] with x hx
    by_cases hx0 : x ∈ Ω₀
    · rw [indicator_of_mem hx0]
    · rw [indicator_of_notMem hx0, hx hx0, hW0, abs_zero]
  rw [integral_congr_ae hind_eq, integral_indicator hΩ₀,
    Measure.restrict_restrict_of_subset hsub]

private lemma two_mul_fracDirichletForm_sub_le' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {s : ℝ} (w u : VecFracSobolev E m s) :
    2 * w.fracDirichletForm u - u.fracSeminormSq ≤ w.fracSeminormSq := by
  have hnn : 0 ≤ (w - u).fracSeminormSq := VecFracSobolev.fracSeminormSq_nonneg (w - u)
  simp only [VecFracSobolev.fracSeminormSq_eq_fracDirichletForm, sub_eq_add_neg,
    show -u = (-1 : ℝ) • u from (neg_one_smul ℝ u).symm,
    VecFracSobolev.fracDirichletForm_add_left, VecFracSobolev.fracDirichletForm_add_right,
    VecFracSobolev.fracDirichletForm_smul_left, VecFracSobolev.fracDirichletForm_smul_right,
    VecFracSobolev.fracDirichletForm_symm u w] at hnn
  rw [VecFracSobolev.fracSeminormSq_eq_fracDirichletForm w,
    VecFracSobolev.fracSeminormSq_eq_fracDirichletForm u]; linarith

private lemma continuous_potential_l1 {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded Ω) {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) :
    Continuous (fun h : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) ↦
      ∫ x in Ω, |W (h x)|) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hW_sub⟩ := exists_abs_potential_sub_le hW hLip
  let C₂' := C₂ * Real.sqrt (volume Ω).toReal
  have hdiff (h₁ h₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
      |(∫ x in Ω, |W (h₁ x)|) - (∫ x in Ω, |W (h₂ x)|)| ≤
        (C₁ * (‖h₁‖ + ‖h₂‖) + C₂') * ‖h₁ - h₂‖ := by
    have hi₁ := integrable_comp_potential_restrict hW hLip hΩ_bdd h₁
    have hi₂ := integrable_comp_potential_restrict hW hLip hΩ_bdd h₂
    rw [← integral_sub hi₁.2 hi₂.2]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hi₁.2.sub hi₂.2).abs
      (hi₁.1.sub hi₂.1).abs fun _ ↦ abs_abs_sub_abs_le_abs_sub _ _).trans
      (integral_abs_potential_sub_le hC₁.le hC₂.le hW_sub hΩ_bdd h₁ h₂))
  refine continuous_iff_continuousAt.mpr fun h₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set B : ℝ := C₁ * (2 * ‖h₀‖ + 1) + C₂' + 1; have hB : 0 < B := by positivity
  refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun h hh ↦ ?_⟩
  have hh1 : ‖h - h₀‖ < 1 := dist_eq_norm h h₀ ▸ hh.trans_le (min_le_left _ _)
  have hh2 : ‖h - h₀‖ < ε / B := dist_eq_norm h h₀ ▸ hh.trans_le (min_le_right _ _)
  have hcoef : C₁ * (‖h‖ + ‖h₀‖) + C₂' ≤ B := by
    dsimp [B]; nlinarith [norm_sub_norm_le h h₀]
  rw [Real.dist_eq]
  exact ((hdiff h h₀).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hh2 hB).trans_eq (mul_div_cancel₀ ε hB.ne'))

private lemma le_of_forall_pos_eventually_le' {L R : ℝ} {B : ℕ → ℝ}
    (hR : Tendsto B atTop (𝓝 R)) (hL : ∀ ε > 0, ∀ᶠ k in atTop, L - ε ≤ B k) : L ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk1, hk2⟩ := ((hR.eventually (Iio_mem_nhds (by linarith : R < R + ε / 2))).and
    (hL (ε / 2) (half_pos hε))).exists
  linarith

/-- **Everywhere Non-Cylindrical Energy Inequality Upgrade.** Upgrades an a.e. `[0, 2 * T]`
cylindrical energy inequality to **every** `t ∈ [0, T]` for `nonCylEnergy` on `Ω(t)` via weak
lower semicontinuity along sequences `seq k ∈ (t, 2 * T)` tending to `t`. -/
theorem movingDomain_energy_ineq_everywhere {d m : ℕ} {s T : ℝ} (hT : 0 < T)
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t)) (hΩT_bdd : IsBounded (Ω T))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0)}
    {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hu_sc : IsScalarlyContinuousOn u (Icc 0 (2 * T)))
    (hu_L2_cont : ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t))
      (Icc 0 (2 * T)))
    (hv_mem : MemLp v ⊤ (volume.restrict (Ioo 0 (2 * T))))
    (hv_zero : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω t → v t x = 0)
    (hv_sc : ∀ r (hr : r ∈ Icc 0 T), IsScalarlyContinuousOn
      (fun t ↦ restrictL2CLM _ m (hmono hr.1 hr.2 le_rfl) (v t)) (Icc r (2 * T)))
    (henergy_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
      cylEnergy (Ω T) W (u t) (v t) ≤
        nonCylInitialEnergy (Ω 0) W u₀ v₀ +
        ∫ τ in Ioo 0 t,
          ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (nonCylExtendForcing T f τ), v τ⟫_ℝ) :
    ∀ t ∈ Icc 0 T,
      nonCylEnergy Ω W (fun τ ↦ (u τ).1)
          (fun τ ↦ extendZeroGlobalL2CLM (hΩ_open T ⟨hT.le, le_rfl⟩).measurableSet (v τ)) t ≤
        nonCylInitialEnergy (Ω 0) W u₀ v₀ +
        ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
          LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ)
            (extendZeroGlobalL2CLM (hΩ_open T ⟨hT.le, le_rfl⟩).measurableSet (v τ))⟫_ℝ := by
  have hΩT_meas : MeasurableSet (Ω T) := (hΩ_open T ⟨hT.le, le_rfl⟩).measurableSet
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (2 * T))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf_ext_2 : MemLp (fun τ ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T)
      (nonCylExtendForcing T f τ)) 2 (volume.restrict (Ioo 0 (2 * T))) :=
    ContinuousLinearMap.comp_memLp' _
      ((memLp_nonCylExtendForcing_top hf).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤))
  have hv_2 : MemLp v 2 (volume.restrict (Ioo 0 (2 * T))) :=
    hv_mem.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hfv_int : IntegrableOn (fun τ ↦ ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T)
      (nonCylExtendForcing T f τ), v τ⟫_ℝ) (Ioo 0 (2 * T)) :=
    (hf_ext_2.norm.integrable_mul hv_2.norm).mono'
      (hf_ext_2.aestronglyMeasurable.inner hv_2.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hRHS_cont : ContinuousOn (fun t ↦ nonCylInitialEnergy (Ω 0) W u₀ v₀ +
      ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T)
        (nonCylExtendForcing T f τ), v τ⟫_ℝ) (Icc 0 (2 * T)) := by
    refine continuousOn_const.add ?_
    have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * T)]
          exact hfv_int.congr_set_ae Ioo_ae_eq_Icc.symm)
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * T)] at hpr
    exact hpr.congr fun t ht ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hg_pot_cont := continuous_potential_l1 hΩT_bdd hW hLip
  have hpot_cont : ContinuousOn (fun τ ↦ ∫ x in Ω T, |W ((u τ).1.toLp x)|) (Icc 0 (2 * T)) :=
    (hg_pot_cont.comp_continuousOn hu_L2_cont).congr fun τ _ ↦
      integral_congr_ae ((VecFracSobolev.toL2DomainCLM_ae (u τ)).mono fun _ hx ↦ by
        dsimp only [Function.comp_apply]; rw [hx])
  intro t₀ ht₀
  have ht₀_lt : t₀ < 2 * T := ht₀.2.trans_lt (by linarith)
  have ht₀_2T : t₀ ∈ Icc t₀ (2 * T) := ⟨le_rfl, ht₀_lt.le⟩
  have ht₀_02T : t₀ ∈ Icc 0 (2 * T) := ⟨ht₀.1, ht₀_lt.le⟩
  obtain ⟨seq, hseq, hlim⟩ := exists_seq_tendsto_of_ae_Ioo ht₀_lt
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht₀.1) henergy_ae) ht₀_2T
  have htS_t2T : Tendsto seq atTop (𝓝[Icc t₀ (2 * T)] t₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun j ↦ Ioo_subset_Icc_self (hseq j).1⟩
  have htS_02T : Tendsto seq atTop (𝓝[Icc 0 (2 * T)] t₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun j ↦
      Icc_subset_Icc_left ht₀.1 (Ioo_subset_Icc_self (hseq j).1)⟩
  let v_t := fun τ ↦ restrictL2CLM (EuclideanSpace ℝ (Fin d)) m
    (hmono ht₀.1 ht₀.2 le_rfl) (v τ)
  have hv_pair : Tendsto (fun j ↦ ⟪v_t (seq j), v_t t₀⟫_ℝ) atTop (𝓝 (‖v_t t₀‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq, ← innerSLFlip_apply_apply ℝ (v_t t₀) (v_t t₀)]
    exact (((isScalarlyContinuousOn_iff_forall_dual.mp (hv_sc t₀ ht₀)
      (innerSLFlip ℝ (v_t t₀)) t₀ ht₀_2T).tendsto).comp htS_t2T).congr fun j ↦ by
        dsimp only [Function.comp_apply]; exact innerSLFlip_apply_apply ℝ (v_t t₀) (v_t (seq j))
  have hu_pair : Tendsto (fun j ↦ (u (seq j)).1.fracDirichletForm (u t₀).1) atTop
      (𝓝 (u t₀).1.fracSeminormSq) := by
    rw [VecFracSobolev.fracSeminormSq_eq_fracDirichletForm,
      ← VecFracSobolev.zeroOutsideDirichletFormCLM_apply (u t₀) (u t₀)]
    exact (((isScalarlyContinuousOn_iff_forall_dual.mp hu_sc
      (VecFracSobolev.zeroOutsideDirichletFormCLM _ m s (Ω T) (u t₀)) t₀ ht₀_02T).tendsto).comp
        htS_02T).congr fun j ↦ by
      dsimp only [Function.comp_apply]
      rw [VecFracSobolev.zeroOutsideDirichletFormCLM_apply, VecFracSobolev.fracDirichletForm_symm]
  have hRHS_eq :
      (∫ τ in Ioo 0 t₀, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (nonCylExtendForcing T f τ),
          v τ⟫_ℝ) =
        ∫ τ in Ioo 0 t₀, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
          LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (extendZeroGlobalL2CLM hΩT_meas (v τ))⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩
    rw [nonCylExtendForcing_of_lt _ (hτ.2.trans_le ht₀.2)]
    exact (inner_lpToLpRestrictCLM_extendZeroGlobalL2CLM_eq
      (hΩ_open τ hτ_mem).measurableSet hΩT_meas (hmono hτ.1.le (hτ.2.le.trans ht₀.2) le_rfl)
      (f τ) (hv_zero τ hτ_mem)).symm
  rw [← hRHS_eq]
  have hRHS_lim : Tendsto (fun j ↦ nonCylInitialEnergy (Ω 0) W u₀ v₀ +
      ∫ τ in Ioo 0 (seq j), ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T)
        (nonCylExtendForcing T f τ), v τ⟫_ℝ) atTop
      (𝓝 (nonCylInitialEnergy (Ω 0) W u₀ v₀ +
        ∫ τ in Ioo 0 t₀, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T)
          (nonCylExtendForcing T f τ), v τ⟫_ℝ)) :=
    ((hRHS_cont t₀ ht₀_02T).tendsto).comp htS_02T
  refine le_of_forall_pos_eventually_le' hRHS_lim fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  have hev₁ : ∀ᶠ j in atTop,
      (1 / 2 : ℝ) * ‖v_t t₀‖ ^ 2 - ε / 3 ≤ (1 / 2 : ℝ) * ‖v (seq j)‖ ^ 2 := by
    filter_upwards [hv_pair.eventually (Ioi_mem_nhds (sub_lt_self (‖v_t t₀‖ ^ 2) hε3))] with j hj
    have hsq : 0 ≤ ‖v_t (seq j) - v_t t₀‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    have hle : ‖v_t (seq j)‖ ^ 2 ≤ ‖v (seq j)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_restrictL2CLM_le _ _) 2
    linarith
  have hev₂ : ∀ᶠ j in atTop,
      (1 / 2 : ℝ) * (u t₀).1.fracSeminormSq - ε / 3 ≤
        (1 / 2 : ℝ) * (u (seq j)).1.fracSeminormSq := by
    filter_upwards [hu_pair.eventually (Ioi_mem_nhds (sub_lt_self (u t₀).1.fracSeminormSq hε3))]
      with j hj
    linarith [two_mul_fracDirichletForm_sub_le' (u (seq j)).1 (u t₀).1]
  have hev₃ : ∀ᶠ j in atTop,
      (∫ x in Ω t₀, |W ((u t₀).1.toLp x)|) - ε / 3 ≤
        ∫ x in Ω T, |W ((u (seq j)).1.toLp x)| := by
    have hmono_pot : ∫ x in Ω t₀, |W ((u t₀).1.toLp x)| ≤ ∫ x in Ω T, |W ((u t₀).1.toLp x)| := by
      have hint_T : Integrable (fun x ↦ |W ((u t₀).1.toLp x)|) (volume.restrict (Ω T)) :=
        (integrable_comp_potential_restrict hW hLip hΩT_bdd
          (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t₀))).2.congr
          ((VecFracSobolev.toL2DomainCLM_ae (u t₀)).mono fun _ hx ↦ by dsimp only; rw [hx])
      exact setIntegral_mono_set hint_T (.of_forall fun _ ↦ abs_nonneg _)
        (.of_forall (hmono ht₀.1 ht₀.2 le_rfl))
    filter_upwards [(((hpot_cont t₀ ht₀_02T).tendsto.comp htS_02T).eventually
      (Ioi_mem_nhds (sub_lt_self _ hε3)))] with j hj
    dsimp only [Function.comp_apply] at hj
    linarith
  have hvt_eq :
      LpToLpRestrictCLM (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) ℝ volume 2 (Ω t₀)
          (extendZeroGlobalL2CLM (hΩ_open T ⟨hT.le, le_rfl⟩).measurableSet (v t₀)) =
        v_t t₀ :=
    lpToLpRestrictCLM_extendZeroGlobalL2CLM_of_subset hΩT_meas (hmono ht₀.1 ht₀.2 le_rfl) (v t₀)
  filter_upwards [hev₁, hev₂, hev₃] with j h1 h2 h3
  have hj_en := (hseq j).2
  rw [cylEnergy_def] at hj_en
  rw [nonCylEnergy_def, hvt_eq]
  linarith

/-- **Non-Cylindrical Weak Solution Assembly.** Combines exterior vanishing of `u(t)`, coherent
Lions--Magenes velocity lifting `v`, weak PDE passage, and the everywhere energy upgrade to produce
a weak solution `(u_sol, u'_sol)` satisfying `IsNonCylWeakSolution` and (when `W 0 = 0`) the
pointwise energy inequality on `[0, T]`. -/
theorem exists_nonCylWeakSolution_of_extended_limit {d m : ℕ} {s T C_v : ℝ} (hT : 0 < T)
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t)) (hΩT_bdd : IsBounded (Ω T))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0)}
    {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v_raw : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hu_mem : MemLp u ⊤ (volume.restrict (Ioo 0 (2 * T))))
    (hu_sc : IsScalarlyContinuousOn u (Icc 0 (2 * T)))
    (hu_cont : ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t))
      (Icc 0 (2 * T)))
    (hu_zero_init : u 0 = VecFracSobolev.zeroOutsideInclusionCLM (hmono le_rfl hT.le le_rfl) u₀)
    (hv_mem : MemLp v_raw ⊤ (volume.restrict (Ioo 0 (2 * T))))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)), ‖v_raw t‖ ≤ C_v)
    (hv_zero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω T),
      x ∉ Ω t → v_raw t x = 0)
    (hderiv : HasWeakLineDerivOn volume ⟨Ioo 0 (2 * T), isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t)) v_raw 1)
    {y₀ : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s
      (Ω 0))}
    (hy₀_cont : ContinuousOn y₀ (Icc 0 (2 * T)))
    (hy₀_ae : (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
      (restrictL2CLM _ m (hmono le_rfl hT.le le_rfl) (v_raw t))) =ᵐ[volume.restrict (Ioo 0 (2 * T))]
        y₀)
    (hy₀_zero : y₀ 0 = VecFracSobolev.l2ToDualCLM _ m s (Ω 0) v₀)
    (hy_cont : ∀ r (hr : r ∈ Ioc 0 T), ∃ y_r : ℝ → StrongDual ℝ
      (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω r)),
      ContinuousOn y_r (Icc r (2 * T)) ∧
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω r)
          (restrictL2CLM _ m (hmono hr.1.le hr.2 le_rfl) (v_raw t)))
        =ᵐ[volume.restrict (Ioo r (2 * T))] y_r)
    (hpde : ∀ φ φ', IsNonCylTestFunction d m s T Ω φ φ' →
      -(∫ t in Ioo 0 T, ⟪v_raw t, φ' t⟫_ℝ) +
        (∫ t in Ioo 0 T, (u t).1.fracDirichletForm (φ t).1) +
        (∫ t in Ioo 0 T, ∫ x in Ω T, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
      ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f t),
        VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ)
    (henergy_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
      cylEnergy (Ω T) W (u t) (v_raw t) ≤
        cylEnergy (Ω T) W (VecFracSobolev.zeroOutsideInclusionCLM
            (hmono le_rfl hT.le le_rfl) u₀)
          (FractionalSobolev.extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
            (hΩ_open 0 ⟨le_rfl, hT.le⟩).measurableSet (hmono le_rfl hT.le le_rfl) v₀) +
        ∫ τ in Ioo 0 t,
          ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (nonCylExtendForcing T f τ), v_raw τ⟫_ℝ) :
    ∃ (u_sol : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
      (u'_sol : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsNonCylWeakSolution T s Ω W f u₀ v₀ u_sol u'_sol ∧
      (W 0 = 0 → ∀ t ∈ Icc 0 T,
        nonCylEnergy Ω W u_sol u'_sol t ≤
          nonCylInitialEnergy (Ω 0) W u₀ v₀ +
          ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (u'_sol τ)⟫_ℝ) := by
  have hΩT_meas : MeasurableSet (Ω T) := (hΩ_open T ⟨hT.le, le_rfl⟩).measurableSet
  have hΩ0_meas : MeasurableSet (Ω 0) := (hΩ_open 0 ⟨le_rfl, hT.le⟩).measurableSet
  obtain ⟨v, hv_top, hv_ae, _, hv_out, hv_dual_cont, hv_init, hv_sc⟩ :=
    exists_coherent_nonCyl_velocity hT hΩ_open hmono hCylOpen v₀ hv_mem hv_bdd hv_zero
      hy₀_cont hy₀_ae hy₀_zero hy_cont
  have hsub_0T : Ioo 0 T ⊆ Ioo 0 (2 * T) := Ioo_subset_Ioo_right (by linarith)
  have hv_ae_0T : v =ᵐ[volume.restrict (Ioo 0 T)] v_raw :=
    ae_restrict_of_ae_restrict_of_subset hsub_0T hv_ae
  have hderiv_0T : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t)) v 1 :=
    (hderiv.mono (show (⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 (2 * T), isOpen_Ioo⟩ from
      hsub_0T)).congr_ae_deriv hv_ae_0T.symm
  let u_sol : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s := fun t ↦ (u t).1
  let u'_sol : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun t ↦ extendZeroGlobalL2CLM hΩT_meas (v t)
  have hu_rest : (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u_sol t).toLp) =
      fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t) :=
    funext fun t ↦ lpToLpRestrictCLM_toLp_eq_toL2DomainCLM (u t)
  have hu'_rest : (fun t ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u'_sol t)) = v :=
    funext fun t ↦ (lpToLpRestrictCLM_extendZeroGlobalL2CLM_of_subset hΩT_meas Subset.rfl
      (v t)).trans (restrictL2CLM_self (v t))
  refine ⟨u_sol, u'_sol, ?_, fun hW0 ↦ ?_⟩
  · rw [isNonCylWeakSolution_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((VecFracSobolev.zeroOutsideSubmodule _ m s (Ω T)).subtypeL.comp_memLp'
        hu_mem).mono_measure (Measure.restrict_mono hsub_0T le_rfl)
    · refine fun t ht ↦ mem_zeroOutsideSubmodule_of_ae_deriv_zero_outside hmono ht
        (hΩ_open t ht).measurableSet hΩT_meas (hu_cont.mono (Icc_subset_Icc_right (by linarith)))
        hderiv_0T (hv_top.mono_measure (Measure.restrict_mono hsub_0T le_rfl)) hu_zero_init ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact hv_out τ (Ioo_subset_Icc_self hτ)
    · exact ((extendZeroGlobalL2CLM hΩT_meas).comp_memLp' hv_top).mono_measure
        (Measure.restrict_mono hsub_0T le_rfl)
    · intro t ht
      have hv_out_t := hv_out t ht
      rw [ae_restrict_iff' hΩT_meas] at hv_out_t
      filter_upwards [extendZeroGlobalL2CLM_ae hΩT_meas (v t), hv_out_t] with x hx_ind hx_in hx_not
      rw [hx_ind]
      by_cases hxT : x ∈ Ω T
      · rw [indicator_of_mem hxT]; exact hx_in hxT hx_not
      · rw [indicator_of_notMem hxT]
    · rw [hu_rest, hu'_rest]; exact hderiv_0T
    · rw [hu_rest]; exact hu_cont.mono (Icc_subset_Icc_right (by linarith))
    · have hu'0 : (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
          (LpToLpRestrictCLM _ _ ℝ volume 2 (Ω 0) (u'_sol t))) =
          fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
            (restrictL2CLM _ m (hmono le_rfl hT.le le_rfl) (v t)) :=
        funext fun t ↦ congrArg _ (lpToLpRestrictCLM_extendZeroGlobalL2CLM_of_subset hΩT_meas
          (hmono le_rfl hT.le le_rfl) (v t))
      rw [hu'0]; exact hv_dual_cont.mono (Icc_subset_Icc_right (by linarith))
    · dsimp only [u_sol]; rw [hu_zero_init, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]
    · dsimp only [u'_sol]
      rw [lpToLpRestrictCLM_extendZeroGlobalL2CLM_of_subset hΩT_meas (hmono le_rfl hT.le le_rfl)
        (v 0), hv_init]
    · intro φ φ' hφ
      have hint_u' : ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (u'_sol t), φ' t⟫_ℝ =
          ∫ t in Ioo 0 T, ⟪v_raw t, φ' t⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hv_ae_0T] with t ht
        rw [congrFun hu'_rest t, ht]
      rw [hint_u']
      exact hpde φ φ' hφ
  · have hE0 := cylEnergy_zeroOutsideInclusionCLM_extendZeroL2CLM hΩ0_meas
      (hmono le_rfl hT.le le_rfl) hW0 u₀ v₀
    have henergy_v : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
        cylEnergy (Ω T) W (u t) (v t) ≤
          nonCylInitialEnergy (Ω 0) W u₀ v₀ +
          ∫ τ in Ioo 0 t,
            ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (nonCylExtendForcing T f τ), v τ⟫_ℝ := by
      filter_upwards [henergy_ae, hv_ae, ae_restrict_mem measurableSet_Ioo] with t hle hvt ht
      rw [hvt]
      refine hle.trans_eq ?_
      rw [hE0]; congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hv_ae]
        with τ hτ
      rw [hτ]
    exact movingDomain_energy_ineq_everywhere hT hΩ_open hΩT_bdd hmono hW hLip hf hu_sc hu_cont
      hv_top hv_out hv_sc henergy_v

end EnergyUpgradeAndAssembly

end Papers.arxiv_2601_18355
