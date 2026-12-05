module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_24619.Framework

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Indicator Projections and Half-Open Interval Sectors on $L^2([0, 1))$

This module develops the measurable support subspace algebra on $L^2([0, 1))$ underlying the
infinite-dimensional record-layer constructions for Marko Lela, *"The Born Rule as the Unique
Refinement-Stable Induced Weight on Robust Record Sectors"* (`arXiv:2603.24619v1`), verified in
Lean with standard Lean axioms.

## Main declarations

- `unitIntervalMeasure` and `L2Unit`: Lebesgue measure restricted to `[0, 1)` and the complex
  Hilbert space `Lp ℂ 2 unitIntervalMeasure`.
- `indicatorProj`, `sectorOfSet`, `projectedComponent_sectorOfSet`,
  `norm_sq_projectedComponent_sectorOfSet`, and `norm_sq_projectedComponent_const_one`: Orthogonal
  indicator projections and closed support subspaces of `L2Unit`.
- `sectorOfSet_mono`, `sectorOfSet_empty`, `sectorOfSet_Ico_zero_one`,
  `sectorOfSet_isOrtho_of_disjoint`, `sectorOfSet_union_of_disjoint`, and
  `sectorOfSet_biUnion_of_pairwiseDisjoint`: Lattice and orthogonality operations on support
  subspaces.
- `IsFiniteHalfOpenUnion`, `sectorOfSet_le_iff_subset`, and `canonicalSupport`: Algebra of finite
  unions of half-open subintervals `[a, b) ⊆ [0, 1)` and canonical support recovery from closed
  subspaces.

## Source correspondence

- `\label{def:robust-record-sector}` & `\label{def:admissible-refinement}`: Concrete $L^2([0, 1))$
  support-sector realization (`L2Unit`, `sectorOfSet`, `IsFiniteHalfOpenUnion`, `canonicalSupport`,
  `sectorOfSet_le_iff_subset`) used to instantiate `\label{thm:quadratic-uniqueness}`,
  `\label{cor:normalized-quadratic-weight}`, `\label{rem:equal-split-counterexample}`, and
  `\label{prop:local-dense-saturation-criterion}`.
-/

public section

namespace Papers.arxiv_2603_24619

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

section IntervalSectorAlgebra

/-- Lebesgue measure restricted to the half-open unit interval `[0, 1)`. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Unfolding lemma for `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rfl

/-- Complex Hilbert space `L^2([0, 1))` equipped with `unitIntervalMeasure`. -/
abbrev L2Unit : Type := Lp ℂ 2 unitIntervalMeasure

/-- `unitIntervalMeasure` is a finite measure of total mass `1`. -/
instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure where
  measure_univ_lt_top := by
    rw [unitIntervalMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top

/-- Real measure of `[a, b) ⊆ [0, 1)` under `unitIntervalMeasure` equals `b - a`. -/
theorem unitIntervalMeasure_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalMeasure.real (Set.Ico a b) = b - a := by
  have hSub : Set.Ico a b ⊆ Set.Ico 0 1 := fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans_le hb⟩
  rw [measureReal_def, unitIntervalMeasure, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_self_of_subset_left hSub, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The `L^2` norm of a constant function `c` on `unitIntervalMeasure` equals `‖c‖`. -/
theorem norm_Lp_const_unit (c : ℂ) : ‖Lp.const 2 unitIntervalMeasure c‖ = ‖c‖ := by
  have hUniv : unitIntervalMeasure.real Set.univ = 1 := by
    simp [measureReal_def, unitIntervalMeasure, Real.volume_Ico]
  rw [Lp.norm_const' 2 unitIntervalMeasure c (by norm_num) (by norm_num), hUniv,
    Real.one_rpow, mul_one]

/-- Orthogonal indicator projection `f ↦ s.indicator f` on `L2Unit` for a measurable set
`s : Set ℝ`. -/
noncomputable def indicatorProj (s : Set ℝ) (hs : MeasurableSet s) : L2Unit →L[ℂ] L2Unit :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        MemLp.toLp (s.indicator f) (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f))
      map_add' := fun f g ↦ by
        let hf := MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)
        let hg := MemLp.indicator hs.nullMeasurableSet (Lp.memLp g)
        let hfg := MemLp.indicator hs.nullMeasurableSet (Lp.memLp (f + g))
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp hfg,
          Lp.coeFn_add (MemLp.toLp (s.indicator f) hf) (MemLp.toLp (s.indicator g) hg),
          MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, Set.indicator_of_mem hxs,
            h5, Pi.add_apply]
        · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs,
            Set.indicator_of_notMem hxs, add_zero]
      map_smul' := fun c f ↦ by
        let hf := MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)
        let hcf := MemLp.indicator hs.nullMeasurableSet (Lp.memLp (c • f))
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp hcf,
          Lp.coeFn_smul c (MemLp.toLp (s.indicator f) hf),
          MemLp.coeFn_toLp hf, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, h4, Pi.smul_apply]
        · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs, smul_zero] }
    1
    (fun f ↦ by
      change ‖MemLp.toLp (s.indicator f) (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f))‖ ≤
        1 * ‖f‖
      rw [one_mul, Lp.norm_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f hs.nullMeasurableSet))

private lemma indicatorProj_coeFn {s : Set ℝ} (hs : MeasurableSet s) (f : L2Unit) :
    (indicatorProj s hs f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] s.indicator f :=
  MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f))

private lemma indicatorProj_eq_iff {s : Set ℝ} (hs : MeasurableSet s) (f g : L2Unit) :
    indicatorProj s hs f = g ↔ s.indicator (f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] g := by
  refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
  · filter_upwards [indicatorProj_coeFn hs f] with x hx; rw [← h, hx]
  · filter_upwards [indicatorProj_coeFn hs f, h] with x hx hfg; rw [hx, hfg]

/-- Closed subspace of `L2Unit` consisting of functions supported on `s : Set ℝ`. -/
noncomputable def sectorOfSet (s : Set ℝ) : ClosedSubmodule ℂ L2Unit :=
  let P := indicatorProj (toMeasurable unitIntervalMeasure s)
    (measurableSet_toMeasurable unitIntervalMeasure s)
  ⟨LinearMap.ker (ContinuousLinearMap.id ℂ L2Unit - P).toLinearMap,
    (ContinuousLinearMap.id ℂ L2Unit - P).isClosed_ker⟩

private lemma mem_sectorOfSet_iff {s : Set ℝ} (hs : MeasurableSet s) (f : L2Unit) :
    f ∈ sectorOfSet s ↔ indicatorProj s hs f = f := by
  have hP : indicatorProj (toMeasurable unitIntervalMeasure s)
      (measurableSet_toMeasurable unitIntervalMeasure s) = indicatorProj s hs := by
    ext1 g; rw [indicatorProj_eq_iff]
    filter_upwards [NullMeasurableSet.toMeasurable_ae_eq hs.nullMeasurableSet,
      indicatorProj_coeFn hs g] with x hx hgx
    rw [hgx]; by_cases hxs : x ∈ s
    · simp [hxs, hx.mpr hxs]
    · simp [hxs, mt hx.mp hxs]
  change (ContinuousLinearMap.id ℂ L2Unit - indicatorProj (toMeasurable unitIntervalMeasure s)
    (measurableSet_toMeasurable unitIntervalMeasure s)) f = 0 ↔ indicatorProj s hs f = f
  rw [hP, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm]

/-- Orthogonal projection onto `sectorOfSet s` agrees with `indicatorProj s hs` for every
measurable set `s : Set ℝ`. -/
theorem projectedComponent_sectorOfSet {s : Set ℝ} (hs : MeasurableSet s) (f : L2Unit) :
    projectedComponent (sectorOfSet s) f = indicatorProj s hs f := by
  have hMem : indicatorProj s hs f ∈ sectorOfSet s := by
    rw [mem_sectorOfSet_iff hs, indicatorProj_eq_iff]
    filter_upwards [indicatorProj_coeFn hs f] with x hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, hx, Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs, hx, Set.indicator_of_notMem hxs]
  refine eq_projectedComponent_of_mem_of_inner_eq_zero hMem fun w hw ↦ ?_
  rw [mem_sectorOfSet_iff hs] at hw; rw [← hw, L2.inner_def]
  have hAe : (fun x ↦ ⟪(f - indicatorProj s hs f) x, (indicatorProj s hs w) x⟫_ℂ) =ᵐ[
      unitIntervalMeasure] fun _ ↦ (0 : ℂ) := by
    filter_upwards [Lp.coeFn_sub f (indicatorProj s hs f),
      indicatorProj_coeFn hs f, indicatorProj_coeFn hs w] with x hSub hPf hPw
    rw [hSub, Pi.sub_apply, hPf, hPw]; by_cases hxs : x ∈ s <;> simp [hxs]
  rw [integral_congr_ae hAe, integral_zero]

/-- Squared `L^2` norm of the orthogonal projection onto `sectorOfSet s` equals the set integral
of `‖f x‖ ^ 2` over `s`. -/
theorem norm_sq_projectedComponent_sectorOfSet {s : Set ℝ} (hs : MeasurableSet s) (f : L2Unit) :
    ‖projectedComponent (sectorOfSet s) f‖ ^ 2 =
      ∫ x in s, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂unitIntervalMeasure := by
  rw [projectedComponent_sectorOfSet hs f,
    ← @inner_self_eq_norm_sq ℂ L2Unit _ _ _ (indicatorProj s hs f), L2.inner_def,
    ← integral_re (L2.integrable_inner (indicatorProj s hs f) (indicatorProj s hs f))]
  have hAe : (fun x ↦ RCLike.re ⟪(indicatorProj s hs f) x, (indicatorProj s hs f) x⟫_ℂ) =ᵐ[
      unitIntervalMeasure] s.indicator (fun y ↦ ‖(f : ℝ → ℂ) y‖ ^ 2) := by
    filter_upwards [indicatorProj_coeFn hs f] with x hx
    rw [hx]; by_cases hxs : x ∈ s
    · simpa [hxs] using (@inner_self_eq_norm_sq ℂ ℂ _ _ _ ((f : ℝ → ℂ) x))
    · simp [hxs]
  rw [integral_congr_ae hAe, integral_indicator hs]

/-- Squared projected norm of the unit constant function on `sectorOfSet s` equals
`unitIntervalMeasure.real s`. -/
theorem norm_sq_projectedComponent_const_one {s : Set ℝ} (hs : MeasurableSet s) :
    ‖projectedComponent (sectorOfSet s) (Lp.const 2 unitIntervalMeasure (1 : ℂ))‖ ^ 2 =
      unitIntervalMeasure.real s := by
  rw [norm_sq_projectedComponent_sectorOfSet hs]
  have hAe : ∀ᵐ x ∂unitIntervalMeasure.restrict s,
      ‖(Lp.const 2 unitIntervalMeasure (1 : ℂ) : ℝ → ℂ) x‖ ^ 2 = (1 : ℝ) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_const 2 unitIntervalMeasure (1 : ℂ))] with x hx
    rw [hx]; simp
  rw [integral_congr_ae hAe, setIntegral_const, smul_eq_mul, mul_one]

/-- Monotonicity of `sectorOfSet` under set inclusion on measurable sets. -/
theorem sectorOfSet_mono {s₁ s₂ : Set ℝ} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (hSub : s₁ ⊆ s₂) : sectorOfSet s₁ ≤ sectorOfSet s₂ := by
  intro f hf; rw [mem_sectorOfSet_iff hs₁] at hf
  rw [mem_sectorOfSet_iff hs₂, ← hf, indicatorProj_eq_iff]
  filter_upwards [indicatorProj_coeFn hs₁ f] with x hx
  by_cases hx₁ : x ∈ s₁
  · rw [Set.indicator_of_mem (hSub hx₁)]
  · by_cases hx₂ : x ∈ s₂
    · rw [Set.indicator_of_mem hx₂]
    · rw [Set.indicator_of_notMem hx₂, hx, Set.indicator_of_notMem hx₁]

/-- `sectorOfSet ∅` is the bottom subspace `⊥`. -/
theorem sectorOfSet_empty : sectorOfSet (∅ : Set ℝ) = ⊥ := by
  rw [eq_bot_iff]; intro f hf
  rw [mem_sectorOfSet_iff MeasurableSet.empty] at hf; rw [ClosedSubmodule.mem_bot, ← hf]
  refine Lp.ext ?_
  filter_upwards [indicatorProj_coeFn MeasurableSet.empty f,
    Lp.coeFn_zero ℂ 2 unitIntervalMeasure] with x h1 h2
  rw [h2]; simp [h1]

/-- `sectorOfSet [0, 1)` is the whole space `⊤`. -/
theorem sectorOfSet_Ico_zero_one : sectorOfSet (Set.Ico (0 : ℝ) 1) = ⊤ := by
  rw [eq_top_iff]; intro f _; rw [mem_sectorOfSet_iff measurableSet_Ico, indicatorProj_eq_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hxIco
  rw [Set.indicator_of_mem hxIco]

/-- Disjoint measurable sets yield orthogonal support subspaces in `L2Unit`. -/
theorem sectorOfSet_isOrtho_of_disjoint {s₁ s₂ : Set ℝ}
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) (hDisj : Disjoint s₁ s₂) :
    (sectorOfSet s₁ : Submodule ℂ L2Unit) ⟂ (sectorOfSet s₂ : Submodule ℂ L2Unit) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro f hf g hg
  have hf' : indicatorProj s₁ hs₁ f = f := (mem_sectorOfSet_iff hs₁ f).mp hf
  have hg' : indicatorProj s₂ hs₂ g = g := (mem_sectorOfSet_iff hs₂ g).mp hg
  rw [← hf', ← hg', L2.inner_def]
  have hAe : (fun x ↦ ⟪(indicatorProj s₁ hs₁ f) x, (indicatorProj s₂ hs₂ g) x⟫_ℂ) =ᵐ[
      unitIntervalMeasure] fun _ ↦ (0 : ℂ) := by
    filter_upwards [indicatorProj_coeFn hs₁ f, indicatorProj_coeFn hs₂ g] with x hfx hgx
    rw [hfx, hgx]; by_cases hx₁ : x ∈ s₁
    · simp [hx₁, Set.disjoint_left.mp hDisj hx₁]
    · simp [hx₁]
  rw [integral_congr_ae hAe, integral_zero]

/-- Closed-subspace join of disjoint measurable support sets equals `sectorOfSet` of their union. -/
theorem sectorOfSet_union_of_disjoint {s₁ s₂ : Set ℝ}
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) (hDisj : Disjoint s₁ s₂) :
    sectorOfSet s₁ ⊔ sectorOfSet s₂ = sectorOfSet (s₁ ∪ s₂) := by
  refine le_antisymm (sup_le (sectorOfSet_mono hs₁ (hs₁.union hs₂) Set.subset_union_left)
    (sectorOfSet_mono hs₂ (hs₁.union hs₂) Set.subset_union_right)) ?_
  intro f hf; rw [mem_sectorOfSet_iff (hs₁.union hs₂)] at hf
  have hEq : f = indicatorProj s₁ hs₁ f + indicatorProj s₂ hs₂ f := by
    conv_lhs => rw [← hf]
    refine Lp.ext ?_
    filter_upwards [indicatorProj_coeFn (hs₁.union hs₂) f,
      Lp.coeFn_add (indicatorProj s₁ hs₁ f) (indicatorProj s₂ hs₂ f),
      indicatorProj_coeFn hs₁ f, indicatorProj_coeFn hs₂ f] with x h12 hAdd h1 h2
    rw [h12, hAdd, Pi.add_apply, h1, h2, Set.indicator_union_of_disjoint hDisj]
  rw [hEq, ClosedSubmodule.mem_sup]
  exact subset_closure (Submodule.add_mem_sup
    ((mem_sectorOfSet_iff hs₁ _).mpr (by
      rw [indicatorProj_eq_iff]; filter_upwards [indicatorProj_coeFn hs₁ f] with x hx
      by_cases hxs : x ∈ s₁
      · rw [Set.indicator_of_mem hxs]
      · rw [Set.indicator_of_notMem hxs, hx, Set.indicator_of_notMem hxs]))
    ((mem_sectorOfSet_iff hs₂ _).mpr (by
      rw [indicatorProj_eq_iff]; filter_upwards [indicatorProj_coeFn hs₂ f] with x hx
      by_cases hxs : x ∈ s₂
      · rw [Set.indicator_of_mem hxs]
      · rw [Set.indicator_of_notMem hxs, hx, Set.indicator_of_notMem hxs])))

/-- Finite supremum of pairwise disjoint measurable support subspaces equals `sectorOfSet` of the
finite union. -/
theorem sectorOfSet_biUnion_of_pairwiseDisjoint {ι : Type*} (A : Finset ι)
    (f : ι → Set ℝ) (hfMeas : ∀ i ∈ A, MeasurableSet (f i))
    (hfDisj : Set.Pairwise (A : Set ι) (fun i j ↦ Disjoint (f i) (f j))) :
    (⨆ i ∈ A, sectorOfSet (f i)) = sectorOfSet (⋃ i ∈ A, f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [sectorOfSet_empty]
  | insert a s ha ih =>
    have haMeas := hfMeas a (Finset.mem_insert_self a s)
    have hsMeas : ∀ i ∈ s, MeasurableSet (f i) := fun i hi ↦ hfMeas i (Finset.mem_insert_of_mem hi)
    have hsDisj := hfDisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hDisj_as : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]; intro i hi
      exact hfDisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    rw [Finset.iSup_insert, ih hsMeas hsDisj, Finset.set_biUnion_insert,
      sectorOfSet_union_of_disjoint haMeas (Finset.measurableSet_biUnion s hsMeas) hDisj_as]

/-- Predicate characterizing finite unions of half-open intervals `Set.Ico a b ⊆ [0, 1)`. -/
def IsFiniteHalfOpenUnion (s : Set ℝ) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i, 0 ≤ a i ∧ b i ≤ 1) ∧ s = ⋃ i : Fin n, Set.Ico (a i) (b i)

/-- The empty set is a finite union of half-open intervals in `[0, 1)`. -/
theorem isFiniteHalfOpenUnion_empty : IsFiniteHalfOpenUnion ∅ :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- Every half-open interval `[a, b) ⊆ [0, 1)` satisfies `IsFiniteHalfOpenUnion`. -/
theorem isFiniteHalfOpenUnion_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsFiniteHalfOpenUnion (Set.Ico a b) :=
  ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ⟨ha, hb⟩, by ext x; simp⟩

/-- Every set satisfying `IsFiniteHalfOpenUnion` is measurable. -/
theorem IsFiniteHalfOpenUnion.measurableSet {s : Set ℝ} (hs : IsFiniteHalfOpenUnion s) :
    MeasurableSet s := by
  rcases hs with ⟨n, a, b, _, rfl⟩; exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

/-- Every set satisfying `IsFiniteHalfOpenUnion` is contained in `[0, 1)`. -/
theorem IsFiniteHalfOpenUnion.subset_Ico {s : Set ℝ} (hs : IsFiniteHalfOpenUnion s) :
    s ⊆ Set.Ico 0 1 := by
  rcases hs with ⟨n, a, b, hab, rfl⟩
  exact Set.iUnion_subset fun i _ hx ↦ ⟨(hab i).1.trans hx.1, hx.2.trans_le (hab i).2⟩

/-- `IsFiniteHalfOpenUnion` is closed under binary union. -/
theorem IsFiniteHalfOpenUnion.union {s₁ s₂ : Set ℝ}
    (h₁ : IsFiniteHalfOpenUnion s₁) (h₂ : IsFiniteHalfOpenUnion s₂) :
    IsFiniteHalfOpenUnion (s₁ ∪ s₂) := by
  rcases h₁ with ⟨n₁, a₁, b₁, hab₁, rfl⟩; rcases h₂ with ⟨n₂, a₂, b₂, hab₂, rfl⟩
  refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_, ?_⟩
  · intro i; induction i using Fin.addCases with
    | left i => simpa using hab₁ i
    | right j => simpa using hab₂ j
  · ext x; simp only [Set.mem_union, Set.mem_iUnion]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨Fin.castAdd n₂ i, by simpa using hi⟩)
      (fun ⟨j, hj⟩ ↦ ⟨Fin.natAdd n₁ j, by simpa using hj⟩), fun ⟨i, hi⟩ ↦ ?_⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hi⟩
    | right j => exact Or.inr ⟨j, by simpa using hi⟩

/-- `IsFiniteHalfOpenUnion` is closed under finite indexed unions. -/
theorem IsFiniteHalfOpenUnion.biUnion {ι : Type*} (A : Finset ι) (f : ι → Set ℝ)
    (hf : ∀ i ∈ A, IsFiniteHalfOpenUnion (f i)) :
    IsFiniteHalfOpenUnion (⋃ i ∈ A, f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [isFiniteHalfOpenUnion_empty]
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `IsFiniteHalfOpenUnion` is closed under binary intersection. -/
theorem IsFiniteHalfOpenUnion.inter {s₁ s₂ : Set ℝ}
    (h₁ : IsFiniteHalfOpenUnion s₁) (h₂ : IsFiniteHalfOpenUnion s₂) :
    IsFiniteHalfOpenUnion (s₁ ∩ s₂) := by
  rcases h₁ with ⟨n₁, a₁, b₁, hab₁, rfl⟩; rcases h₂ with ⟨n₂, a₂, b₂, hab₂, rfl⟩
  let e := finProdFinEquiv (m := n₁) (n := n₂)
  refine ⟨n₁ * n₂,
    fun k ↦ max (a₁ (e.symm k).1) (a₂ (e.symm k).2),
    fun k ↦ min (b₁ (e.symm k).1) (b₂ (e.symm k).2),
    fun k ↦ ⟨le_max_of_le_left (hab₁ _).1, min_le_of_left_le (hab₁ _).2⟩, ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ico, max_le_iff]
  refine ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨e (i, j), by simpa [e] using ⟨⟨hi.1, hj.1⟩, hi.2, hj.2⟩⟩,
    fun ⟨k, ⟨h1, h2⟩, h3⟩ ↦
      ⟨⟨(e.symm k).1, h1, (lt_min_iff.mp h3).1⟩, ⟨(e.symm k).2, h2, (lt_min_iff.mp h3).2⟩⟩⟩

private lemma IsFiniteHalfOpenUnion.sdiff {s₁ s₂ : Set ℝ}
    (h₁ : IsFiniteHalfOpenUnion s₁) (h₂ : IsFiniteHalfOpenUnion s₂) :
    IsFiniteHalfOpenUnion (s₁ \ s₂) := by
  have hIco : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 →
      IsFiniteHalfOpenUnion (Set.Ico 0 1 \ Set.Ico a b) := by
    intro a b ha hb; by_cases hab : a < b
    · have hEq : Set.Ico (0 : ℝ) 1 \ Set.Ico a b = Set.Ico 0 a ∪ Set.Ico b 1 := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_union]
        refine ⟨fun ⟨⟨hx0, hx1⟩, hnot⟩ ↦ ?_, ?_⟩
        · by_cases hxa : x < a
          · exact Or.inl ⟨hx0, hxa⟩
          · exact Or.inr ⟨not_lt.mp (fun h ↦ hnot ⟨not_lt.mp hxa, h⟩), hx1⟩
        · rintro (⟨hx0, hxa⟩ | ⟨hbx, hx1⟩)
          · exact ⟨⟨hx0, hxa.trans (hab.trans_le hb)⟩, fun hm ↦ (not_le_of_gt hxa) hm.1⟩
          · exact ⟨⟨ha.trans (hab.le.trans hbx), hx1⟩, fun hm ↦ (not_le_of_gt hm.2) hbx⟩
      rw [hEq]
      exact (isFiniteHalfOpenUnion_Ico le_rfl (hab.le.trans hb)).union
        (isFiniteHalfOpenUnion_Ico (ha.trans hab.le) le_rfl)
    · rw [Set.Ico_eq_empty_of_le (not_lt.mp hab), Set.sdiff_empty]
      exact isFiniteHalfOpenUnion_Ico le_rfl le_rfl
  have hComp : IsFiniteHalfOpenUnion (Set.Ico 0 1 \ s₂) := by
    rcases h₂ with ⟨n, a, b, hab, rfl⟩
    induction n with
    | zero => simpa using isFiniteHalfOpenUnion_Ico le_rfl le_rfl
    | succ n ih =>
      have hEq : Set.Ico (0 : ℝ) 1 \ (⋃ i : Fin (n + 1), Set.Ico (a i) (b i)) =
          (Set.Ico 0 1 \ Set.Ico (a 0) (b 0)) ∩
            (Set.Ico 0 1 \ ⋃ j : Fin n, Set.Ico (a j.succ) (b j.succ)) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion]
        refine ⟨fun ⟨hx, hn⟩ ↦ ⟨⟨hx, fun h ↦ hn ⟨0, h⟩⟩, ⟨hx, fun ⟨j, hj⟩ ↦ hn ⟨j.succ, hj⟩⟩⟩,
          fun ⟨⟨hx, hn0⟩, ⟨_, hnj⟩⟩ ↦ ⟨hx, fun ⟨i, hi⟩ ↦
            Fin.cases (fun h ↦ hn0 h) (fun j h ↦ hnj ⟨j, h⟩) i hi⟩⟩
      rw [hEq]
      exact (hIco (hab 0).1 (hab 0).2).inter
        (ih (fun j ↦ a j.succ) (fun j ↦ b j.succ) (fun j ↦ hab j.succ))
  have hEq : s₁ \ s₂ = s₁ ∩ (Set.Ico 0 1 \ s₂) := by
    ext x; exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, h₁.subset_Ico hx₁, hx₂⟩, fun ⟨hx₁, _, hx₂⟩ ↦ ⟨hx₁, hx₂⟩⟩
  rw [hEq]; exact h₁.inter hComp

/-- Any set `s` satisfying `IsFiniteHalfOpenUnion` whose support subspace `sectorOfSet s` contains
only `0` is empty. -/
theorem eq_empty_of_isFiniteHalfOpenUnion_of_trivial {s : Set ℝ}
    (hs : IsFiniteHalfOpenUnion s) (hBot : ∀ f ∈ sectorOfSet s, f = 0) : s = ∅ := by
  by_contra hNe; obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hNe
  rcases hs with ⟨n, a, b, hab, rfl⟩; rw [Set.mem_iUnion] at hx₀; obtain ⟨i, hx₀I⟩ := hx₀
  have hab_lt : a i < b i := lt_of_le_of_lt hx₀I.1 hx₀I.2
  let φ : L2Unit :=
    indicatorConstLp (μ := unitIntervalMeasure) 2 (measurableSet_Ico (a := a i) (b := b i))
      (by finiteness) (1 : ℂ)
  have hCoe : (φ : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      (Set.Ico (a i) (b i)).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hφMem : φ ∈ sectorOfSet (⋃ j : Fin n, Set.Ico (a j) (b j)) := by
    rw [mem_sectorOfSet_iff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ico), indicatorProj_eq_iff]
    filter_upwards [hCoe] with x hx
    by_cases hxI : x ∈ Set.Ico (a i) (b i)
    · rw [Set.indicator_of_mem (Set.subset_iUnion (fun j ↦ Set.Ico (a j) (b j)) i hxI)]
    · by_cases hxU : x ∈ ⋃ j : Fin n, Set.Ico (a j) (b j)
      · rw [Set.indicator_of_mem hxU]
      · rw [Set.indicator_of_notMem hxU, hx, Set.indicator_of_notMem hxI]
  have hZero : ‖φ‖ ^ 2 = 0 := by rw [hBot φ hφMem, norm_zero, sq, mul_zero]
  have hPos : 0 < ‖φ‖ ^ 2 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      show (2 : ℝ≥0∞).toReal = 2 by simp, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt measureReal_nonneg,
      unitIntervalMeasure_real_Ico (hab i).1 hab_lt.le (hab i).2]
    exact sub_pos.mpr hab_lt
  linarith

/-- Pointwise inclusion characterization: on finite unions of half-open subintervals of `[0, 1)`,
inclusion of closed subspaces `sectorOfSet s₁ ≤ sectorOfSet s₂` holds if and only if
`s₁ ⊆ s₂` pointwise. -/
theorem sectorOfSet_le_iff_subset {s₁ s₂ : Set ℝ}
    (h₁ : IsFiniteHalfOpenUnion s₁) (h₂ : IsFiniteHalfOpenUnion s₂) :
    sectorOfSet s₁ ≤ sectorOfSet s₂ ↔ s₁ ⊆ s₂ := by
  refine ⟨fun hLe ↦ ?_, fun hSub ↦ sectorOfSet_mono h₁.measurableSet h₂.measurableSet hSub⟩
  rw [← Set.sdiff_eq_empty]
  refine eq_empty_of_isFiniteHalfOpenUnion_of_trivial (h₁.sdiff h₂) fun f hf ↦ ?_
  have hf₁ : f ∈ sectorOfSet s₁ :=
    sectorOfSet_mono (h₁.sdiff h₂).measurableSet h₁.measurableSet Set.sdiff_subset hf
  have hOrtho := sectorOfSet_isOrtho_of_disjoint (h₁.sdiff h₂).measurableSet h₂.measurableSet
    disjoint_sdiff_self_left
  exact inner_self_eq_zero.mp (hOrtho.inner_eq hf (hLe hf₁))

/-- Canonical finite half-open interval union support associated to a closed subspace
`R : ClosedSubmodule ℂ L2Unit`. -/
noncomputable def canonicalSupport (R : ClosedSubmodule ℂ L2Unit) : Set ℝ := by
  classical
  exact if h : ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R = sectorOfSet s then h.choose else ∅

/-- `canonicalSupport R` always satisfies `IsFiniteHalfOpenUnion`. -/
theorem isFiniteHalfOpenUnion_canonicalSupport (R : ClosedSubmodule ℂ L2Unit) :
    IsFiniteHalfOpenUnion (canonicalSupport R) := by
  classical
  rw [canonicalSupport]; split_ifs with h
  · exact h.choose_spec.1
  · exact isFiniteHalfOpenUnion_empty

/-- `canonicalSupport R` is measurable for every `R : ClosedSubmodule ℂ L2Unit`. -/
theorem measurableSet_canonicalSupport (R : ClosedSubmodule ℂ L2Unit) :
    MeasurableSet (canonicalSupport R) :=
  (isFiniteHalfOpenUnion_canonicalSupport R).measurableSet

/-- `canonicalSupport (sectorOfSet s) = s` for every finite union of half-open intervals `s`. -/
theorem canonicalSupport_sectorOfSet {s : Set ℝ} (hs : IsFiniteHalfOpenUnion s) :
    canonicalSupport (sectorOfSet s) = s := by
  classical
  have h : ∃ s' : Set ℝ, IsFiniteHalfOpenUnion s' ∧ sectorOfSet s = sectorOfSet s' := ⟨s, hs, rfl⟩
  rw [canonicalSupport]; simp only [h, ↓reduceDIte]
  exact Set.Subset.antisymm
    ((sectorOfSet_le_iff_subset h.choose_spec.1 hs).mp (le_of_eq h.choose_spec.2.symm))
    ((sectorOfSet_le_iff_subset hs h.choose_spec.1).mp (le_of_eq h.choose_spec.2))

/-- `sectorOfSet (canonicalSupport R) = R` whenever `R` arises from a finite union of half-open
intervals. -/
theorem sectorOfSet_canonicalSupport {R : ClosedSubmodule ℂ L2Unit}
    (hR : ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R = sectorOfSet s) :
    sectorOfSet (canonicalSupport R) = R := by
  classical
  rw [canonicalSupport]; simp only [hR, ↓reduceDIte]; exact hR.choose_spec.2.symm

end IntervalSectorAlgebra

end Papers.arxiv_2603_24619
