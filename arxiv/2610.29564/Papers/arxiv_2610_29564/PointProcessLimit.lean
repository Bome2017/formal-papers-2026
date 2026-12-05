module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.FactorialPoissonConvergence
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Limiting Poisson Point Process and Giant-Component Functionals

This module develops the locally compact point-measure state spaces $(0, \infty]$ and $(0, 1]$, the
limiting power-law Poisson point process $\Pi$ on $(0, \infty]$, and the giant-component functionals
$\psi_w$ and $F$ together with their finite and infinite product representations under standard
Lean axioms.

## Main declarations

- **Locally compact state spaces**:
  `Papers.arxiv_2610_29564.PosENNReal`, `Papers.arxiv_2610_29564.posENNRealOfReal`,
  `Papers.arxiv_2610_29564.posENNRealOfRealOrTop`, `Papers.arxiv_2610_29564.UnitIoc`,
  `Papers.arxiv_2610_29564.frontier_Ici_posENNRealOfReal_subset`.
- **Power-law Poisson point process $\Pi$**:
  `Papers.arxiv_2610_29564.pppIntensity`, `Papers.arxiv_2610_29564.PPPSpace`,
  `Papers.arxiv_2610_29564.pppLaw`, `Papers.arxiv_2610_29564.pppIntensity_Ioi`,
  `Papers.arxiv_2610_29564.pppIntensity_Ici`, `Papers.arxiv_2610_29564.pppIntensity_univ`,
  `Papers.arxiv_2610_29564.integral_campbell_pppLaw`,
  `Papers.arxiv_2610_29564.ae_isIntegerValued_pppLaw`,
  `Papers.arxiv_2610_29564.ae_simple_pppLaw`.
- **Giant-component functionals $\psi_w$, $F$, and $\Xi$**:
  `Papers.arxiv_2610_29564.logIntegrand`, `Papers.arxiv_2610_29564.psiFunctional`,
  `Papers.arxiv_2610_29564.psiFunctional_of_pos_of_integrable`,
  `Papers.arxiv_2610_29564.psiFunctional_antitone`,
  `Papers.arxiv_2610_29564.psiFunctional_antitone_measure`,
  `Papers.arxiv_2610_29564.giantCompFunctional`,
  `Papers.arxiv_2610_29564.giantCompFunctional_antitone_measure`,
  `Papers.arxiv_2610_29564.xiRV`,
  `Papers.arxiv_2610_29564.psiFunctional_finsetSum_dirac`,
  `Papers.arxiv_2610_29564.ae_psiFunctional_eq_tprod_pppLaw`,
  `Papers.arxiv_2610_29564.harmMeasure`,
  `Papers.arxiv_2610_29564.toMeasure_harmMeasure`,
  `Papers.arxiv_2610_29564.harmMeasure_Ici_one_eq_zero`,
  `Papers.arxiv_2610_29564.not_integrable_logIntegrand_harmMeasure`,
  `Papers.arxiv_2610_29564.psiFunctional_harm_eq_zero`,
  `Papers.arxiv_2610_29564.giantCompFunctional_harm_eq_zero`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Definition 1.5 (`\label{Psi_n}`, lines 768–776): `UnitIoc`.
- Definitions 3.2–3.3 (`\label{def:PPP_limit}`, eq. `\eqref{F}`, lines 912–948):
  `PosENNReal`, `pppIntensity`, `pppLaw`, `psiFunctional`, `giantCompFunctional`, `xiRV`,
  `psiFunctional_finsetSum_dirac`, `ae_psiFunctional_eq_tprod_pppLaw`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2610_29564

open scoped Papers.arxiv_2610_29564

/-! ### 1. LCSC point-measure state spaces `(0, ∞]` and `(0, 1]` -/

/-- The half-open extended positive half-line `(0, ∞]`, realized as `Set.Ioi (0 : ℝ≥0∞)`. -/
abbrev PosENNReal : Type := Set.Ioi (0 : ℝ≥0∞)

scoped instance instLocallyCompactSpacePosENNReal : LocallyCompactSpace PosENNReal :=
  isOpen_Ioi.locallyCompactSpace

scoped instance instPolishSpacePosENNReal : PolishSpace PosENNReal :=
  isOpen_Ioi.polishSpace

/-- Canonical embedding of a strictly positive real `x > 0` into `PosENNReal = (0, ∞]`. -/
def posENNRealOfReal (x : ℝ) (hx : 0 < x) : PosENNReal :=
  ⟨ENNReal.ofReal x, ENNReal.ofReal_pos.mpr hx⟩

theorem posENNRealOfReal_def (x : ℝ) (hx : 0 < x) :
    posENNRealOfReal x hx = ⟨ENNReal.ofReal x, ENNReal.ofReal_pos.mpr hx⟩ := rfl

@[simp, grind =] theorem coe_posENNRealOfReal (x : ℝ) (hx : 0 < x) :
    (posENNRealOfReal x hx : ℝ≥0∞) = ENNReal.ofReal x := rfl

@[grind =] theorem toReal_posENNRealOfReal (x : ℝ) (hx : 0 < x) :
    (posENNRealOfReal x hx).1.toReal = x := ENNReal.toReal_ofReal hx.le

@[simp] theorem posENNRealOfReal_ne_top (x : ℝ) (hx : 0 < x) :
    posENNRealOfReal x hx ≠ ⟨⊤, ENNReal.zero_lt_top⟩ :=
  fun h ↦ ENNReal.ofReal_ne_top (congrArg Subtype.val h)

@[simp, grind =] theorem posENNRealOfReal_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    posENNRealOfReal x hx ≤ posENNRealOfReal y hy ↔ x ≤ y := ENNReal.ofReal_le_ofReal_iff hy.le

@[simp, grind =] theorem posENNRealOfReal_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    posENNRealOfReal x hx < posENNRealOfReal y hy ↔ x < y := ENNReal.ofReal_lt_ofReal_iff hy

@[simp] theorem posENNRealOfReal_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    posENNRealOfReal x hx = posENNRealOfReal y hy ↔ x = y := by
  rw [le_antisymm_iff, le_antisymm_iff, posENNRealOfReal_le_iff, posENNRealOfReal_le_iff]

/-- Totalized measurable extension of `posENNRealOfReal` sending `x ≤ 0` to `∞`. -/
def posENNRealOfRealOrTop (x : ℝ) : PosENNReal :=
  if hx : 0 < x then posENNRealOfReal x hx else ⟨⊤, ENNReal.zero_lt_top⟩

theorem posENNRealOfRealOrTop_def (x : ℝ) :
    posENNRealOfRealOrTop x =
      if hx : 0 < x then posENNRealOfReal x hx else ⟨⊤, ENNReal.zero_lt_top⟩ := rfl

@[simp, grind =] theorem posENNRealOfRealOrTop_of_pos {x : ℝ} (hx : 0 < x) :
    posENNRealOfRealOrTop x = posENNRealOfReal x hx := dite_eq_left hx

@[simp, grind =] theorem posENNRealOfRealOrTop_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    posENNRealOfRealOrTop x = ⟨⊤, ENNReal.zero_lt_top⟩ := dite_eq_right (not_lt.mpr hx)

@[fun_prop] theorem measurable_posENNRealOfRealOrTop : Measurable posENNRealOfRealOrTop := by
  have hm : Measurable (fun x : ℝ ↦ (posENNRealOfRealOrTop x : ℝ≥0∞)) := by
    rw [show (fun x : ℝ ↦ (posENNRealOfRealOrTop x : ℝ≥0∞)) =
      fun x : ℝ ↦ if 0 < x then ENNReal.ofReal x else ⊤ from
      funext fun x ↦ by by_cases hx : 0 < x <;> simp [posENNRealOfRealOrTop, hx]]
    exact Measurable.ite measurableSet_Ioi ENNReal.measurable_ofReal measurable_const
  exact hm.subtype_mk

theorem continuous_posENNRealOfIoi :
    Continuous (fun x : Set.Ioi (0 : ℝ) ↦ posENNRealOfReal x.1 x.2) :=
  (ENNReal.continuous_ofReal.comp continuous_subtype_val).subtype_mk _

theorem isEmbedding_posENNRealOfIoi :
    IsEmbedding (fun x : Set.Ioi (0 : ℝ) ↦ posENNRealOfReal x.1 x.2) := by
  let f : Set.Ioi (0 : ℝ) → PosENNReal := fun x ↦ posENNRealOfReal x.1 x.2
  refine ⟨isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    continuous_posENNRealOfIoi.continuousAt.tendsto.le_comap ?_,
    fun x y hxy ↦ Subtype.ext ((posENNRealOfReal_inj x.2 y.2).mp hxy)⟩
  let g : PosENNReal → ℝ := fun z ↦ z.1.toReal
  have hg_cont : ContinuousAt g (f x) :=
    ContinuousAt.comp (g := ENNReal.toReal) (f := Subtype.val)
      (ENNReal.continuousAt_toReal (show (f x).1 ≠ ⊤ from ENNReal.ofReal_ne_top))
      continuous_subtype_val.continuousAt
  intro s hs
  rw [nhds_subtype_eq_comap, mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  have hgfx : g (f x) = x.1 := toReal_posENNRealOfReal x.1 x.2
  refine ⟨g ⁻¹' t, hg_cont.preimage_mem_nhds (hgfx.symm ▸ ht), fun y hy ↦ hts ?_⟩
  simpa only [mem_preimage, f, g, toReal_posENNRealOfReal y.1 y.2] using hy

/-- Closed upper intervals `[a, ∞]` (`a > 0`) in `PosENNReal` are compact. -/
theorem isCompact_Ici_posENNRealOfReal {a : ℝ} (ha : 0 < a) :
    IsCompact (Set.Ici (posENNRealOfReal a ha)) := by
  let z₀ := posENNRealOfReal a ha
  let emb : Set.Ici z₀.1 → PosENNReal := fun y ↦
    ⟨y.1, mem_Ioi.mpr (lt_of_lt_of_le (mem_Ioi.mp z₀.2) y.2)⟩
  have : CompactSpace (Set.Ici z₀.1) := isCompact_iff_compactSpace.mp isClosed_Ici.isCompact
  have hrange : Set.range emb = Set.Ici z₀ :=
    Set.ext fun z ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩⟩
  exact hrange ▸ isCompact_range (continuous_subtype_val.subtype_mk _)

/-- Every compact subset of `PosENNReal = (0, ∞]` is contained in `[a, ∞]` for some `a > 0`. -/
theorem exists_subset_Ici_of_isCompact_posENNReal {K : Set PosENNReal} (hK : IsCompact K) :
    ∃ (a : ℝ) (ha : 0 < a), K ⊆ Set.Ici (posENNRealOfReal a ha) := by
  by_cases hne : K.Nonempty
  · obtain ⟨_, ⟨z₀, _, rfl⟩, hm_min⟩ :=
      (hK.image continuous_subtype_val).exists_isMinOn (hne.image _) continuousOn_id
    have hpos : (0 : ℝ≥0∞) < min z₀.1 1 := lt_min z₀.2 zero_lt_one
    have hlt_top : min z₀.1 1 < ⊤ := (min_le_right z₀.1 1).trans_lt ENNReal.one_lt_top
    refine ⟨(min z₀.1 1).toReal, ENNReal.toReal_pos hpos.ne' hlt_top.ne, fun z hz ↦ ?_⟩
    change ENNReal.ofReal (min z₀.1 1).toReal ≤ z.1
    rw [ENNReal.ofReal_toReal hlt_top.ne]
    exact (min_le_left z₀.1 1).trans (hm_min ⟨z, hz, rfl⟩)
  · exact ⟨1, one_pos, (Set.not_nonempty_iff_eq_empty.mp hne) ▸ empty_subset _⟩

theorem isCompact_iff_isClosed_and_exists_subset_Ici {K : Set PosENNReal} :
    IsCompact K ↔ IsClosed K ∧ ∃ (a : ℝ) (ha : 0 < a), K ⊆ Set.Ici (posENNRealOfReal a ha) :=
  ⟨fun hK ↦ ⟨hK.isClosed, exists_subset_Ici_of_isCompact_posENNReal hK⟩,
    fun ⟨hcl, _, ha, hsub⟩ ↦ (isCompact_Ici_posENNRealOfReal ha).of_isClosed_subset hcl hsub⟩

/-- The half-open unit interval `(0, 1]`, realized as `Set.Ioc (0 : ℝ) 1`. -/
abbrev UnitIoc : Type := Set.Ioc (0 : ℝ) 1

scoped instance instLocallyCompactSpaceUnitIoc : LocallyCompactSpace UnitIoc := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  let S : Set (Set.Ioi (0 : ℝ)) := {x | x.1 ≤ 1}
  have : LocallyCompactSpace S :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let e : S ≃ₜ UnitIoc :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.symm.isClosedEmbedding.locallyCompactSpace

scoped instance instPolishSpaceUnitIoc : PolishSpace UnitIoc := by
  have : PolishSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.polishSpace
  let S : Set (Set.Ioi (0 : ℝ)) := {x | x.1 ≤ 1}
  have : PolishSpace S := (isClosed_le continuous_subtype_val continuous_const).polishSpace
  let e : S ≃ₜ UnitIoc :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.symm.isClosedEmbedding.polishSpace

theorem isCompact_Ici_unitIoc (a : UnitIoc) : IsCompact (Set.Ici a) := by
  let emb : Set.Icc a.1 (1 : ℝ) → UnitIoc := fun y ↦ ⟨y.1, a.2.1.trans_le y.2.1, y.2.2⟩
  have : CompactSpace (Set.Icc a.1 (1 : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hrange : Set.range emb = Set.Ici a :=
    Set.ext fun u ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2.1, fun hu ↦ ⟨⟨u.1, hu, u.2.2⟩, rfl⟩⟩
  exact hrange ▸ isCompact_range (continuous_subtype_val.subtype_mk _)

theorem exists_subset_Ici_of_isCompact_unitIoc {K : Set UnitIoc} (hK : IsCompact K) :
    ∃ a : UnitIoc, K ⊆ Set.Ici a := by
  by_cases hne : K.Nonempty
  · obtain ⟨_, ⟨u₀, _, rfl⟩, hm_min⟩ :=
      (hK.image continuous_subtype_val).exists_isMinOn (hne.image _) continuousOn_id
    exact ⟨u₀, fun u hu ↦ hm_min ⟨u, hu, rfl⟩⟩
  · exact ⟨⟨1, one_pos, le_rfl⟩, (Set.not_nonempty_iff_eq_empty.mp hne) ▸ empty_subset _⟩

/-! ### 2. Limiting Poisson point process `Π` on `(0, ∞]` -/

/-- Power-law intensity measure `ν(dt) = λ α t^{-(α+1)} dt` pushed forward to `PosENNReal = (0, ∞]`
when `0 < α` and `0 < lam`, and `0` otherwise. -/
def pppIntensity (α lam : ℝ) : Measure PosENNReal :=
  if 0 < α ∧ 0 < lam then
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun t ↦ ENNReal.ofReal (lam * α * t ^ (-(α + 1))))).map posENNRealOfRealOrTop
  else 0

theorem pppIntensity_def (α lam : ℝ) :
    pppIntensity α lam =
      if 0 < α ∧ 0 < lam then
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun t ↦ ENNReal.ofReal (lam * α * t ^ (-(α + 1))))).map posENNRealOfRealOrTop
      else 0 := rfl

@[simp] theorem pppIntensity_of_not_pos {α lam : ℝ} (h : ¬ (0 < α ∧ 0 < lam)) :
    pppIntensity α lam = 0 := ite_eq_right h

theorem pppIntensity_of_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    pppIntensity α lam =
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (lam * α * t ^ (-(α + 1))))).map posENNRealOfRealOrTop :=
  ite_eq_left ⟨hα, hlam⟩

private lemma pppIntensity_apply_of_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {s : Set PosENNReal} (hs : MeasurableSet s) :
    pppIntensity α lam s =
      ∫⁻ t in (posENNRealOfRealOrTop ⁻¹' s) ∩ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam * α * t ^ (-(α + 1))) := by
  rw [pppIntensity_of_pos hα hlam, Measure.map_apply measurable_posENNRealOfRealOrTop hs,
    withDensity_apply _ (measurable_posENNRealOfRealOrTop hs),
    Measure.restrict_restrict (measurable_posENNRealOfRealOrTop hs)]

theorem pppIntensity_singleton_top (α lam : ℝ) :
    pppIntensity α lam {⟨⊤, ENNReal.zero_lt_top⟩} = 0 := by
  by_cases h : 0 < α ∧ 0 < lam
  · rw [pppIntensity_apply_of_pos h.1 h.2 (measurableSet_singleton _)]
    have hempty : (posENNRealOfRealOrTop ⁻¹' {⟨⊤, ENNReal.zero_lt_top⟩}) ∩ Set.Ioi (0 : ℝ) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioi,
        mem_empty_iff_false, iff_false, not_and]
      exact fun htop ht ↦ posENNRealOfReal_ne_top t ht (posENNRealOfRealOrTop_of_pos ht ▸ htop)
    simp [hempty]
  · simp [h]

instance instNullSingletonClassPppIntensity (α lam : ℝ) :
    NullSingletonClass (pppIntensity α lam) where
  measure_singleton z := by
    by_cases h : 0 < α ∧ 0 < lam
    · by_cases hz : z = ⟨⊤, ENNReal.zero_lt_top⟩
      · exact hz ▸ pppIntensity_singleton_top α lam
      · rw [pppIntensity_apply_of_pos h.1 h.2 (measurableSet_singleton z)]
        have hsub : (posENNRealOfRealOrTop ⁻¹' {z}) ∩ Set.Ioi (0 : ℝ) ⊆ {z.1.toReal} := by
          rintro t ⟨htz, ht : 0 < t⟩
          simp only [mem_preimage, mem_singleton_iff, posENNRealOfRealOrTop_of_pos ht] at htz
          simp [← congrArg Subtype.val htz, ENNReal.toReal_ofReal ht.le]
        simp [Measure.restrict_eq_zero.mpr (measure_mono_null hsub (measure_singleton _))]
    · simp [h]

@[simp, grind =] theorem pppIntensity_Ioi {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    pppIntensity α lam (Set.Ioi (posENNRealOfReal x hx)) = ENNReal.ofReal (lam * x ^ (-α)) := by
  rw [pppIntensity_apply_of_pos hα hlam measurableSet_Ioi]
  have hpre : (posENNRealOfRealOrTop ⁻¹' Set.Ioi (posENNRealOfReal x hx)) ∩ Set.Ioi (0 : ℝ) =
      Set.Ioi x := Set.ext fun t ↦ ⟨fun ⟨hlt, ht⟩ ↦ by
    rwa [mem_preimage, mem_Ioi, posENNRealOfRealOrTop_of_pos ht,
      posENNRealOfReal_lt_iff hx ht] at hlt,
    fun hxt ↦ ⟨by
      have ht := hx.trans hxt
      rwa [mem_preimage, mem_Ioi, posENNRealOfRealOrTop_of_pos ht, posENNRealOfReal_lt_iff hx ht],
      hx.trans hxt⟩⟩
  have hint : IntegrableOn (fun t : ℝ ↦ lam * α * t ^ (-(α + 1))) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul (lam * α)
  rw [hpre, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by have := hx.trans ht; positivity),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx]
  congr 1; rw [show -(α + 1) + 1 = -α by ring]; field_simp [hα.ne']

@[simp, grind =] theorem pppIntensity_Ici {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    pppIntensity α lam (Set.Ici (posENNRealOfReal x hx)) = ENNReal.ofReal (lam * x ^ (-α)) := by
  rw [show Set.Ici (posENNRealOfReal x hx) =
      {posENNRealOfReal x hx} ∪ Set.Ioi (posENNRealOfReal x hx) from
      Set.ext fun z ↦ by simp [le_iff_eq_or_lt, eq_comm],
    measure_union (disjoint_singleton_left.mpr (lt_irrefl _)) measurableSet_Ioi,
    measure_singleton, zero_add, pppIntensity_Ioi hα hlam hx]

theorem pppIntensity_univ {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    pppIntensity α lam Set.univ = ∞ := by
  rw [eq_top_iff]
  refine le_of_tendsto (x := atTop)
    (f := fun n : ℕ ↦ ENNReal.ofReal (lam * ((n + 1 : ℝ)⁻¹) ^ (-α))) ?_
    (Eventually.of_forall fun n ↦ by
      rw [← pppIntensity_Ici hα hlam (by positivity : 0 < ((n + 1 : ℝ))⁻¹)]
      exact measure_mono (subset_univ _))
  have hbase : Tendsto (fun n : ℕ ↦ lam * ((n : ℝ) + 1) ^ α) atTop atTop :=
    Tendsto.const_mul_atTop hlam ((tendsto_rpow_atTop hα).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ENNReal.tendsto_ofReal_atTop.comp (hbase.congr fun n ↦ by
    rw [inv_rpow (by positivity), rpow_neg (by positivity), inv_inv])

instance instIsLocallyFiniteMeasurePppIntensity (α lam : ℝ) :
    IsLocallyFiniteMeasure (pppIntensity α lam) where
  finiteAtNhds z := by
    by_cases h : 0 < α ∧ 0 < lam
    · have hpos : (0 : ℝ≥0∞) < min z.1 1 := lt_min z.2 zero_lt_one
      have hlt_top : min z.1 1 < ⊤ := (min_le_right z.1 1).trans_lt ENNReal.one_lt_top
      let a : ℝ := (min z.1 1).toReal / 2
      have ha : 0 < a := half_pos (ENNReal.toReal_pos hpos.ne' hlt_top.ne)
      have hza : posENNRealOfReal a ha < z := by
        change ENNReal.ofReal a < z.1
        have hlt := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hlt_top.ne)).mpr
          (half_lt_self (ENNReal.toReal_pos hpos.ne' hlt_top.ne))
        exact (ENNReal.ofReal_toReal hlt_top.ne ▸ hlt).trans_le (min_le_left z.1 1)
      refine ⟨Set.Ici (posENNRealOfReal a ha),
        mem_of_superset (isOpen_Ioi.mem_nhds hza) Ioi_subset_Ici_self, ?_⟩
      rw [pppIntensity_Ici h.1 h.2 ha]; exact ENNReal.ofReal_lt_top
    · exact ⟨Set.univ, univ_mem, by simp [h]⟩

theorem lintegral_pppIntensity {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {f : PosENNReal → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂pppIntensity α lam =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        f (posENNRealOfRealOrTop t) * ENNReal.ofReal (lam * α * t ^ (-(α + 1))) := by
  rw [pppIntensity_of_pos hα hlam, lintegral_map hf measurable_posENNRealOfRealOrTop,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun t ↦ f (posENNRealOfRealOrTop t)) (hf.comp measurable_posENNRealOfRealOrTop)]
  exact lintegral_congr fun _ ↦ mul_comm _ _

theorem integrable_pppIntensity_iff {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {g : PosENNReal → ℝ} (hg : Measurable g) :
    Integrable g (pppIntensity α lam) ↔
      IntegrableOn (fun t : ℝ ↦ g (posENNRealOfRealOrTop t) * (lam * α * t ^ (-(α + 1))))
        (Set.Ioi (0 : ℝ)) := by
  rw [pppIntensity_of_pos hα hlam,
    integrable_map_measure hg.aestronglyMeasurable measurable_posENNRealOfRealOrTop.aemeasurable,
    TauCeti.Probability.integrable_withDensity_ofReal_iff (by fun_prop : Measurable _).aemeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ (ht : 0 < _) ↦ by positivity)]
  exact integrable_congr (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])

theorem integral_pppIntensity {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {g : PosENNReal → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂pppIntensity α lam =
      ∫ t in Set.Ioi (0 : ℝ), g (posENNRealOfRealOrTop t) * (lam * α * t ^ (-(α + 1))) := by
  rw [pppIntensity_of_pos hα hlam,
    integral_map measurable_posENNRealOfRealOrTop.aemeasurable hg.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal (by fun_prop : Measurable _).aemeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ (ht : 0 < _) ↦ by positivity)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])

/-- Canonical point-measure sample space `LocallyFiniteMeasure PosENNReal` for `Π`. -/
abbrev PPPSpace : Type := LocallyFiniteMeasure PosENNReal

/-- Canonical probability law of the limiting Poisson point process `Π` on `(0, ∞]`. -/
def pppLaw (α lam : ℝ) : ProbabilityMeasure (LocallyFiniteMeasure PosENNReal) :=
  (pppIntensity α lam).poissonLocallyFiniteLaw

theorem pppLaw_def (α lam : ℝ) : pppLaw α lam = (pppIntensity α lam).poissonLocallyFiniteLaw := rfl

theorem isPoissonRandomMeasure_pppLaw (α lam : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (pppLaw α lam : Measure PPPSpace) LocallyFiniteMeasure.toMeasure (pppIntensity α lam) :=
  Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw (pppIntensity α lam)

theorem integral_campbell_pppLaw {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {g : PosENNReal → ℝ} (hg : Measurable g) (hint : Integrable g (pppIntensity α lam)) :
    ∫ μ : PPPSpace, (∫ z, g z ∂(μ : Measure PosENNReal)) ∂(pppLaw α lam : Measure PPPSpace) =
      ∫ t in Set.Ioi (0 : ℝ), g (posENNRealOfRealOrTop t) * (lam * α * t ^ (-(α + 1))) := by
  rw [(isPoissonRandomMeasure_pppLaw α lam).integral_integral_eq hg hint,
    integral_pppIntensity hα hlam hg]

theorem ae_singleton_eq_zero_pppLaw (α lam : ℝ) (z : PosENNReal) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace), (μ : Measure PosENNReal) {z} = 0 := by
  have hm : Measurable (fun μ : PPPSpace ↦ (μ : Measure PosENNReal) {z}) :=
    (Measure.measurable_coe (measurableSet_singleton z)).comp
      LocallyFiniteMeasure.measurable_toMeasure
  have h := (isPoissonRandomMeasure_pppLaw α lam).lintegral_lintegral_eq
    (measurable_one.indicator (measurableSet_singleton z))
  simp_rw [lintegral_indicator_one (measurableSet_singleton z), measure_singleton] at h
  exact (lintegral_eq_zero_iff hm).mp h

theorem ae_singleton_top_eq_zero_pppLaw (α lam : ℝ) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      (μ : Measure PosENNReal) {⟨⊤, ENNReal.zero_lt_top⟩} = 0 :=
  ae_singleton_eq_zero_pppLaw α lam ⟨⊤, ENNReal.zero_lt_top⟩

theorem ae_isIntegerValued_pppLaw (α lam : ℝ) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      (μ : Measure PosENNReal).IsIntegerValued :=
  (isPoissonRandomMeasure_pppLaw α lam).ae_isIntegerValued

theorem ae_exists_eq_natCast_pppLaw (α lam : ℝ) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      ∀ s : Set PosENNReal, MeasurableSet s → (μ : Measure PosENNReal) s < ∞ →
        ∃ k : ℕ, (μ : Measure PosENNReal) s = k :=
  (ae_isIntegerValued_pppLaw α lam).mono fun _ hμ _ hs hfin ↦ hμ.exists_eq_natCast hs hfin

theorem ae_univ_eq_top_pppLaw {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      (μ : Measure PosENNReal) Set.univ = ∞ :=
  (isPoissonRandomMeasure_pppLaw α lam).ae_eq_top MeasurableSet.univ (pppIntensity_univ hα hlam)

theorem iUnion_Ici_inv_nat :
    (⋃ n : ℕ, Set.Ici (posENNRealOfReal ((n + 1 : ℝ)⁻¹) (by positivity))) = Set.univ := by
  ext z; simp only [mem_iUnion, mem_univ, iff_true]
  by_cases htop : z = ⟨⊤, ENNReal.zero_lt_top⟩
  · exact ⟨0, htop ▸ (show _ ≤ (⊤ : ℝ≥0∞) from le_top)⟩
  · have hzt : z.1 ≠ ⊤ := fun ht ↦ htop (Subtype.ext ht)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos z.2.ne' hzt)
    refine ⟨n, ?_⟩
    change ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ z.1
    rw [← ENNReal.ofReal_toReal hzt]
    exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hn.le)

/-- Parametric Giry measurability of `(a, μ) ↦ ∫⁻ z, g (a, z) ∂μ` on `LocallyFiniteMeasure`. -/
theorem measurable_lintegral_locallyFiniteMeasure {α₀ : Type*} [MeasurableSpace α₀]
    {g : α₀ × PosENNReal → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : α₀ × LocallyFiniteMeasure PosENNReal ↦
      ∫⁻ z, g (p.1, z) ∂(p.2 : Measure PosENNReal)) := by
  let B : ℕ → Set PosENNReal := fun n ↦
    Set.Ici (posENNRealOfReal ((n + 1 : ℝ)⁻¹) (by positivity))
  let g3 : α₀ × PosENNReal × Measure PosENNReal → ℝ≥0∞ := fun q ↦ g (q.1, q.2.1)
  have hg3 : Measurable g3 := hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have heq : (fun p : α₀ × LocallyFiniteMeasure PosENNReal ↦
      ∫⁻ z, g (p.1, z) ∂(p.2 : Measure PosENNReal)) =
      fun p ↦ ∑' n : ℕ, {q : α₀ × Measure PosENNReal | q.2 (disjointed B n) < ∞}.indicator
        (fun q ↦ ∫⁻ z in disjointed B n, g3 (q.1, z, q.2) ∂q.2)
        (p.1, (p.2 : Measure PosENNReal)) := by
    ext ⟨a, μ⟩
    have hterm (n : ℕ) :
        {q : α₀ × Measure PosENNReal | q.2 (disjointed B n) < ∞}.indicator
          (fun q ↦ ∫⁻ z in disjointed B n, g3 (q.1, z, q.2) ∂q.2) (a, (μ : Measure PosENNReal)) =
          ∫⁻ z in disjointed B n, g (a, z) ∂(μ : Measure PosENNReal) := by
      have hfin : (μ : Measure PosENNReal) (disjointed B n) < ∞ :=
        (measure_mono (disjointed_subset B n)).trans_lt
          (isCompact_Ici_posENNRealOfReal (by positivity)).measure_lt_top
      simp [hfin, g3]
    simp_rw [hterm]
    rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed B)
      (MeasurableSet.disjointed fun _ ↦ measurableSet_Ici),
      iUnion_disjointed, iUnion_Ici_inv_nat, Measure.restrict_univ]
  rw [heq]
  exact Measurable.tsum fun n ↦ (Measure.measurable_indicator_lt_top_setLIntegral_param
    (MeasurableSet.disjointed (fun _ ↦ measurableSet_Ici) n) hg3).comp
      (measurable_fst.prodMk (LocallyFiniteMeasure.measurable_toMeasure.comp measurable_snd))

/-- Almost surely under `pppLaw α lam`, `Π` is a **simple** point process. -/
theorem ae_simple_pppLaw (α lam : ℝ) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      ∀ z : PosENNReal, (μ : Measure PosENNReal) {z} ≤ 1 := by
  let B : ℕ → Set PosENNReal := fun n ↦
    Set.Ici (posENNRealOfReal ((n + 1 : ℝ)⁻¹) (by positivity))
  have hB_comp (n : ℕ) : IsCompact (B n) := isCompact_Ici_posENNRealOfReal (by positivity)
  have hB_meas (n : ℕ) : MeasurableSet (B n) := measurableSet_Ici
  have hpiece (n : ℕ) : ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      ∀ z ∈ B n, (μ : Measure PosENNReal) {z} ≤ 1 := by
    let diag : PosENNReal × PosENNReal × Measure PosENNReal → ℝ≥0∞ :=
      fun q ↦ {p : PosENNReal × PosENNReal | p.1 = p.2}.indicator 1 (q.1, q.2.1)
    have hdiag_meas : Measurable diag :=
      (measurable_one.indicator (measurableSet_eq_fun measurable_fst measurable_snd)).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    let mB : PosENNReal × Measure PosENNReal → ℝ≥0∞ := fun p ↦
      {p : PosENNReal × Measure PosENNReal | p.2 (B n) < ∞}.indicator
        (fun p ↦ ∫⁻ y in B n, diag (p.1, y, p.2) ∂p.2) p
    have hmB_meas : Measurable mB :=
      Measure.measurable_indicator_lt_top_setLIntegral_param (hB_meas n) hdiag_meas
    have hmB_eq {z : PosENNReal} (hz : z ∈ B n) {ν : Measure PosENNReal} (hfin : ν (B n) < ∞) :
        mB (z, ν) = ν {z} := by
      simp only [mB, mem_ofPred_eq, hfin, indicator_of_mem]
      have hsec : (fun y : PosENNReal ↦ diag (z, y, ν)) = ({z} : Set PosENNReal).indicator 1 := by
        ext y; by_cases hy : y = z
        · subst hy; simp [diag]
        · simp [diag, hy, Ne.symm hy]
      rw [hsec, lintegral_indicator_one (measurableSet_singleton z),
        Measure.restrict_apply (measurableSet_singleton z),
        inter_eq_left.mpr (singleton_subset_iff.mpr hz)]
    let g : PosENNReal × Measure PosENNReal → ℝ≥0∞ :=
      fun p ↦ (B n).indicator (fun _ ↦ mB p - 1) p.1
    have hg_meas : Measurable g :=
      (hmB_meas.sub measurable_const).indicator ((hB_meas n).preimage measurable_fst)
    have hmecke := (isPoissonRandomMeasure_pppLaw α lam).lintegral_mecke hg_meas
    have hrhs : ∫⁻ z, ∫⁻ μ : PPPSpace, g (z, (μ : Measure PosENNReal) + Measure.dirac z)
        ∂(pppLaw α lam : Measure PPPSpace) ∂pppIntensity α lam = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B n
      · refine lintegral_eq_zero_of_ae_eq_zero ((ae_singleton_eq_zero_pppLaw α lam z).mono
          fun μ hμz ↦ ?_)
        have hfin_add : ((μ : Measure PosENNReal) + Measure.dirac z) (B n) < ∞ := by
          rw [add_apply]
          exact ENNReal.add_lt_top.mpr ⟨(hB_comp n).measure_lt_top, by
            rw [Measure.dirac_apply' _ (hB_meas n)]; simp [hz]⟩
        simp [g, hz, hmB_eq hz hfin_add, hμz, Measure.dirac_apply' _ (measurableSet_singleton z)]
      · simp [g, hz]
    rw [hrhs] at hmecke
    have hlhs_meas : Measurable (fun μ : PPPSpace ↦ ∫⁻ z, g (z, μ) ∂(μ : Measure PosENNReal)) := by
      have heq : (fun μ : PPPSpace ↦ ∫⁻ z, g (z, μ) ∂(μ : Measure PosENNReal)) =
          fun μ : PPPSpace ↦ {ν : Measure PosENNReal | ν (B n) < ∞}.indicator
            (fun ν ↦ ∫⁻ z in B n, g (z, ν) ∂ν) (μ : Measure PosENNReal) := by
        ext μ; simp only [mem_ofPred_eq, (hB_comp n).measure_lt_top, indicator_of_mem,
          ← lintegral_indicator (hB_meas n)]
        exact lintegral_congr fun z ↦ by by_cases hz : z ∈ B n <;> simp [g, hz]
      rw [heq]
      exact (Measure.measurable_indicator_lt_top_setLIntegral (hB_meas n) hg_meas).comp
        LocallyFiniteMeasure.measurable_toMeasure
    filter_upwards [(lintegral_eq_zero_iff hlhs_meas).mp hmecke,
      ae_isIntegerValued_pppLaw α lam] with μ hμ0 hμint z hz
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨k, hk⟩ := hμint.exists_eq_natCast (measurableSet_singleton z) measure_singleton_lt_top
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := Nat.exists_eq_add_of_le' (by
      have : (1 : ℝ≥0∞) < k := hk ▸ hgt; exact_mod_cast this)
    have hgz : 1 ≤ g (z, μ) := by
      simp only [g, hz, indicator_of_mem, hmB_eq hz (hB_comp n).measure_lt_top, hk, Nat.cast_add,
        Nat.cast_ofNat]
      rw [show (m : ℝ≥0∞) + 2 = ((m : ℝ≥0∞) + 1) + 1 by ring,
        ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
      exact le_add_self
    have hpos : 0 < ∫⁻ x, g (x, μ) ∂(μ : Measure PosENNReal) :=
      calc (0 : ℝ≥0∞) < (μ : Measure PosENNReal) {z} := zero_lt_one.trans hgt
        _ = ∫⁻ _ in {z}, (1 : ℝ≥0∞) ∂(μ : Measure PosENNReal) := by simp
        _ ≤ ∫⁻ x in {z}, g (x, μ) ∂(μ : Measure PosENNReal) :=
            setLIntegral_mono' (measurableSet_singleton z) fun x hx ↦
              mem_singleton_iff.mp hx ▸ hgz
        _ ≤ ∫⁻ x, g (x, μ) ∂(μ : Measure PosENNReal) := setLIntegral_le_lintegral _ _
    exact hpos.ne' hμ0
  filter_upwards [ae_all_iff.mpr hpiece] with μ hμ z
  have hmem : z ∈ ⋃ n, B n := iUnion_Ici_inv_nat ▸ mem_univ z
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  exact hμ n z hn

/-! ### 3. Giant-component functionals `ψ_w`, `F`, `F_η`, continuity, and zero set -/

/-- Nonnegative log integrand `f_w(z) = -ln(1 - w z) 𝟙_{z < w⁻¹}` on `PosENNReal`. -/
def logIntegrand (w : ℝ) (z : PosENNReal) : ℝ :=
  if hw : 0 < w then
    (Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))).indicator
      (fun u ↦ -Real.log (1 - u.1.toReal * w)) z
  else 0

theorem logIntegrand_def (w : ℝ) (z : PosENNReal) :
    logIntegrand w z =
      if hw : 0 < w then
        (Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))).indicator
          (fun u ↦ -Real.log (1 - u.1.toReal * w)) z
      else 0 := rfl

theorem logIntegrand_of_pos {w : ℝ} (hw : 0 < w) :
    logIntegrand w = (Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))).indicator
      (fun u ↦ -Real.log (1 - u.1.toReal * w)) :=
  funext fun _ ↦ dite_eq_left hw

theorem logIntegrand_nonneg (w : ℝ) (z : PosENNReal) : 0 ≤ logIntegrand w z := by
  dsimp only [logIntegrand]
  split_ifs with hw
  · refine Set.indicator_nonneg (fun u hu ↦ ?_) z
    have hu_lt : u.1 < ENNReal.ofReal w⁻¹ := hu
    have hu_fin : u.1 ≠ ⊤ := (hu_lt.trans_le le_top).ne_top
    have h1 : u.1.toReal < w⁻¹ :=
      ((ENNReal.toReal_lt_toReal hu_fin ENNReal.ofReal_ne_top).mpr hu_lt).trans_eq
        (ENNReal.toReal_ofReal (inv_nonneg.mpr hw.le))
    have huw : u.1.toReal * w < 1 := by
      have := mul_lt_mul_of_pos_right h1 hw; rwa [inv_mul_cancel₀ hw.ne'] at this
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith)
      (by nlinarith [ENNReal.toReal_nonneg (a := u.1), hw.le]))
  · exact le_rfl

@[fun_prop]
theorem measurable_logIntegrand_uncurried :
    Measurable (fun p : ℝ × PosENNReal ↦ logIntegrand p.1 p.2) := by
  have heq : (fun p : ℝ × PosENNReal ↦ logIntegrand p.1 p.2) =
      fun p : ℝ × PosENNReal ↦
        if 0 < p.1 ∧ p.2.1 < ENNReal.ofReal p.1⁻¹ then -Real.log (1 - p.2.1.toReal * p.1)
        else 0 := by
    ext ⟨w, z⟩
    by_cases hw : 0 < w
    · simp only [logIntegrand, dite_eq_left hw]
      by_cases hz : z ∈ Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))
      · have hz' : z.1 < ENNReal.ofReal w⁻¹ := hz
        rw [indicator_of_mem hz, ite_eq_left ⟨hw, hz'⟩]
      · have hz' : ¬ z.1 < ENNReal.ofReal w⁻¹ := hz
        rw [indicator_of_notMem hz, ite_eq_right (fun h ↦ hz' h.2)]
    · simp [logIntegrand, hw]
  rw [heq]
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
      (ENNReal.measurable_ofReal.comp measurable_fst.inv))) ?_ measurable_const
  exact (Real.measurable_log.comp (measurable_const.sub
    ((ENNReal.measurable_toReal.comp (measurable_subtype_coe.comp measurable_snd)).mul
      measurable_fst))).neg

/-- Functional `ψ_w(μ)` on `LocallyFiniteMeasure PosENNReal` (Definition 3.3 `\label{psieF}`),
using the extended Lebesgue integral and `ENNReal.expNeg` so non-integrable small-atom series
evaluate to `0` (`exp(-∞) = 0`). -/
def psiFunctional (w : ℝ) (μ : LocallyFiniteMeasure PosENNReal) : ℝ :=
  if hw : 0 < w then
    if (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0 then
      (ENNReal.expNeg
        (∫⁻ z in Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)),
          ENNReal.ofReal (-Real.log (1 - z.1.toReal * w)) ∂(μ : Measure PosENNReal)) : ℝ)
    else 0
  else 1

theorem psiFunctional_def (w : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    psiFunctional w μ =
      if hw : 0 < w then
        if (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0 then
          (ENNReal.expNeg
            (∫⁻ z in Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)),
              ENNReal.ofReal (-Real.log (1 - z.1.toReal * w)) ∂(μ : Measure PosENNReal)) : ℝ)
        else 0
      else 1 := rfl

theorem psiFunctional_of_pos {w : ℝ} (hw : 0 < w) (μ : LocallyFiniteMeasure PosENNReal) :
    psiFunctional w μ =
      if (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0 then
        (ENNReal.expNeg
          (∫⁻ z in Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)),
            ENNReal.ofReal (-Real.log (1 - z.1.toReal * w)) ∂(μ : Measure PosENNReal)) : ℝ)
      else 0 :=
  dite_eq_left hw

@[simp]
theorem psiFunctional_of_nonpos {w : ℝ} (hw : w ≤ 0) (μ : LocallyFiniteMeasure PosENNReal) :
    psiFunctional w μ = 1 := dite_eq_right (not_lt.mpr hw)

@[simp]
theorem psiFunctional_zero_measure (w : ℝ) :
    psiFunctional w (0 : LocallyFiniteMeasure PosENNReal) = 1 := by
  by_cases hw : 0 < w <;> simp [psiFunctional, hw]

theorem psiFunctional_bounds (w : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    0 ≤ psiFunctional w μ ∧ psiFunctional w μ ≤ 1 := by
  by_cases hw : 0 < w
  · simp only [psiFunctional, dite_eq_left hw]
    split_ifs
    · exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · simp [psiFunctional, hw]

private lemma lintegral_ofReal_logIntegrand_eq {w : ℝ} (hw : 0 < w)
    (μ : Measure PosENNReal) :
    ∫⁻ z, ENNReal.ofReal (logIntegrand w z) ∂μ =
      ∫⁻ z in Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)),
        ENNReal.ofReal (-Real.log (1 - z.1.toReal * w)) ∂μ := by
  rw [← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)) <;>
    simp [logIntegrand, hw, hz]

theorem measurable_tailMass_uncurried :
    Measurable (fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦
      if hw : 0 < p.1 then
        (p.2 : Measure PosENNReal) (Set.Ici (posENNRealOfReal p.1⁻¹ (inv_pos.mpr hw)))
      else 0) := by
  let ind : ℝ × PosENNReal → ℝ≥0∞ :=
    fun q ↦ if 0 < q.1 ∧ ENNReal.ofReal q.1⁻¹ ≤ q.2.1 then 1 else 0
  have hind : Measurable ind := Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst.inv)
        (measurable_subtype_coe.comp measurable_snd))) measurable_const measurable_const
  have heq : (fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦
      if hw : 0 < p.1 then
        (p.2 : Measure PosENNReal) (Set.Ici (posENNRealOfReal p.1⁻¹ (inv_pos.mpr hw)))
      else 0) = fun p ↦ ∫⁻ z, ind (p.1, z) ∂(p.2 : Measure PosENNReal) := by
    ext ⟨w, μ⟩
    by_cases hw : 0 < w
    · simp only [dite_eq_left hw]
      have hsec : (fun z : PosENNReal ↦ ind (w, z)) =
          (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))).indicator 1 := by
        ext z
        dsimp only [ind]
        by_cases hz : posENNRealOfReal w⁻¹ (inv_pos.mpr hw) ≤ z
        · have hz' : ENNReal.ofReal w⁻¹ ≤ z.1 := hz
          rw [ite_eq_left ⟨hw, hz'⟩, indicator_of_mem hz]; rfl
        · have hz' : ¬ ENNReal.ofReal w⁻¹ ≤ z.1 := hz
          rw [ite_eq_right (fun h : 0 < w ∧ ENNReal.ofReal w⁻¹ ≤ z.1 ↦ hz' h.2),
            indicator_of_notMem hz]
      rw [hsec, lintegral_indicator_one measurableSet_Ici]
    · simp [ind, hw]
  rw [heq]
  exact measurable_lintegral_locallyFiniteMeasure hind

@[fun_prop]
theorem measurable_psiFunctional_uncurried :
    Measurable (fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦ psiFunctional p.1 p.2) := by
  let lintFn : ℝ × LocallyFiniteMeasure PosENNReal → ℝ≥0∞ :=
    fun p ↦ ∫⁻ z, ENNReal.ofReal (logIntegrand p.1 z) ∂(p.2 : Measure PosENNReal)
  have hlintFn : Measurable lintFn := measurable_lintegral_locallyFiniteMeasure
    (ENNReal.measurable_ofReal.comp measurable_logIntegrand_uncurried)
  let tailMass := fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦
    if hw : 0 < p.1 then
      (p.2 : Measure PosENNReal) (Set.Ici (posENNRealOfReal p.1⁻¹ (inv_pos.mpr hw)))
    else 0
  have heq : (fun p : ℝ × LocallyFiniteMeasure PosENNReal ↦ psiFunctional p.1 p.2) =
      fun p ↦ if 0 < p.1 then
        if tailMass p = 0 then (ENNReal.expNeg (lintFn p) : ℝ) else 0
      else 1 := by
    ext ⟨w, μ⟩
    by_cases hw : 0 < w
    · simp only [psiFunctional, tailMass, dite_eq_left hw, ite_eq_left hw, lintFn,
        lintegral_ofReal_logIntegrand_eq hw]
    · simp [psiFunctional, hw]
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  refine Measurable.ite (measurableSet_eq_fun measurable_tailMass_uncurried measurable_const)
    ?_ measurable_const
  exact NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hlintFn)

@[fun_prop]
theorem measurable_psiFunctional (w : ℝ) : Measurable (psiFunctional w) :=
  measurable_psiFunctional_uncurried.comp (measurable_const.prodMk measurable_id)

/-- Under integrability of `logIntegrand w` with respect to `μ`, `psiFunctional w μ` agrees with
the real exponential of `- ∫ z in (0, w⁻¹), -Real.log (1 - z * w) ∂μ`. -/
theorem psiFunctional_of_pos_of_integrable {w : ℝ} (hw : 0 < w)
    {μ : LocallyFiniteMeasure PosENNReal}
    (hint : Integrable (logIntegrand w) (μ : Measure PosENNReal)) :
    psiFunctional w μ =
      if (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0 then
        Real.exp (- ∫ z in Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)),
          -Real.log (1 - z.1.toReal * w) ∂(μ : Measure PosENNReal))
      else 0 := by
  rw [psiFunctional_of_pos hw]
  split_ifs
  · rw [← lintegral_ofReal_logIntegrand_eq hw (μ : Measure PosENNReal),
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (logIntegrand_nonneg w))]
    have hnn : 0 ≤ ∫ z, logIntegrand w z ∂(μ : Measure PosENNReal) :=
      integral_nonneg (logIntegrand_nonneg w)
    rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp only [NNReal.coe_mk]
    rw [← integral_indicator measurableSet_Iio, ← logIntegrand_of_pos hw]
  · rfl

/-- For every `μ : LocallyFiniteMeasure PosENNReal`, `w ↦ psiFunctional w μ` is antitone on `ℝ`. -/
theorem psiFunctional_antitone (μ : LocallyFiniteMeasure PosENNReal) :
    Antitone (fun w ↦ psiFunctional w μ) := by
  intro w₁ w₂ hw
  dsimp only
  by_cases hw₁ : 0 < w₁
  · have hw₂ : 0 < w₂ := hw₁.trans_le hw
    rw [psiFunctional_of_pos hw₁, psiFunctional_of_pos hw₂]
    split_ifs with h2 h1
    · refine NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg ?_)
      rw [← lintegral_ofReal_logIntegrand_eq hw₁, ← lintegral_ofReal_logIntegrand_eq hw₂]
      refine lintegral_mono_ae ?_
      have hae_lt : ∀ᵐ z ∂(μ : Measure PosENNReal),
          z ∈ Set.Iio (posENNRealOfReal w₂⁻¹ (inv_pos.mpr hw₂)) := by
        rw [ae_iff]
        convert h2 using 2
        ext z
        simp [not_lt]
      filter_upwards [hae_lt] with z hz2
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hz1 : z ∈ Set.Iio (posENNRealOfReal w₁⁻¹ (inv_pos.mpr hw₁))
      · simp only [logIntegrand, dite_eq_left hw₁, dite_eq_left hw₂,
          indicator_of_mem hz1, indicator_of_mem hz2]
        have hz2_lt : z.1 < ENNReal.ofReal w₂⁻¹ := hz2
        have hz2_fin : z.1 ≠ ⊤ := (hz2_lt.trans_le le_top).ne_top
        have htr2 : z.1.toReal < w₂⁻¹ :=
          ((ENNReal.toReal_lt_toReal hz2_fin ENNReal.ofReal_ne_top).mpr hz2_lt).trans_eq
            (ENNReal.toReal_ofReal (inv_nonneg.mpr hw₂.le))
        have hzw2 : z.1.toReal * w₂ < 1 := by
          have := mul_lt_mul_of_pos_right htr2 hw₂; rwa [inv_mul_cancel₀ hw₂.ne'] at this
        have hle_mul : z.1.toReal * w₁ ≤ z.1.toReal * w₂ :=
          mul_le_mul_of_nonneg_left hw ENNReal.toReal_nonneg
        exact neg_le_neg (Real.log_le_log (sub_pos.mpr hzw2) (sub_le_sub_left hle_mul 1))
      · simp only [logIntegrand, dite_eq_left hw₁, indicator_of_notMem hz1]
        exact logIntegrand_nonneg w₂ z
    · exfalso
      have hsub : Set.Ici (posENNRealOfReal w₁⁻¹ (inv_pos.mpr hw₁)) ⊆
          Set.Ici (posENNRealOfReal w₂⁻¹ (inv_pos.mpr hw₂)) := by
        intro z hz
        rw [mem_Ici] at hz ⊢
        refine le_trans ?_ hz
        rw [posENNRealOfReal_le_iff (inv_pos.mpr hw₂) (inv_pos.mpr hw₁)]
        exact inv_anti₀ hw₁ hw
      exact h1 (le_antisymm ((measure_mono hsub).trans_eq h2) zero_le)
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  · rw [psiFunctional_of_nonpos (not_lt.mp hw₁)]
    exact (psiFunctional_bounds w₂ μ).2

/-- `psiFunctional w` is antitone in the underlying measure `μ ≤ ν`. -/
theorem psiFunctional_antitone_measure (w : ℝ) {μ ν : LocallyFiniteMeasure PosENNReal}
    (hμν : (μ : Measure PosENNReal) ≤ (ν : Measure PosENNReal)) :
    psiFunctional w ν ≤ psiFunctional w μ := by
  by_cases hw : 0 < w
  · simp only [psiFunctional_of_pos hw]
    split_ifs with hν0 hμ0
    · exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg
        (lintegral_mono' (Measure.restrict_mono Subset.rfl hμν) le_rfl))
    · exact absurd (le_antisymm ((hμν _).trans_eq hν0) zero_le) hμ0
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  · simp [psiFunctional_of_nonpos (not_lt.mp hw)]

/-- Giant-component functional `F(μ) = E[ψ_W(μ)]` for `W ∼ Pareto(1, α)` (eq. `\eqref{F}`). -/
def giantCompFunctional (α : ℝ) (μ : LocallyFiniteMeasure PosENNReal) : ℝ :=
  ∫ w, psiFunctional w μ ∂(if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1)

theorem giantCompFunctional_def (α : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    giantCompFunctional α μ =
      ∫ w, psiFunctional w μ
        ∂(if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1) := rfl

/-- Random variable `Ξ = F(Π)` on `PPPSpace`. -/
def xiRV (α : ℝ) (μ : PPPSpace) : ℝ := giantCompFunctional α μ

theorem xiRV_def (α : ℝ) (μ : PPPSpace) : xiRV α μ = giantCompFunctional α μ := rfl

theorem giantCompFunctional_of_pos {α : ℝ} (hα : 0 < α) (μ : LocallyFiniteMeasure PosENNReal) :
    giantCompFunctional α μ = ∫ w, psiFunctional w μ ∂ProbabilityTheory.paretoMeasure 1 α := by
  simp [giantCompFunctional, hα]

scoped instance isProbabilityMeasure_paretoOrDirac (α : ℝ) :
    IsProbabilityMeasure
      (if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1) := by
  split_ifs with hα
  · exact ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα
  · infer_instance

private lemma integrable_psiFunctional_paretoOrDirac (α : ℝ)
    (μ : LocallyFiniteMeasure PosENNReal) :
    Integrable (fun w ↦ psiFunctional w μ)
      (if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1) :=
  Integrable.of_bound (measurable_psiFunctional_uncurried.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (psiFunctional_bounds w μ).1]
      exact (psiFunctional_bounds w μ).2)

theorem giantCompFunctional_bounds (α : ℝ) (μ : LocallyFiniteMeasure PosENNReal) :
    0 ≤ giantCompFunctional α μ ∧ giantCompFunctional α μ ≤ 1 := by
  refine ⟨integral_nonneg fun w ↦ (psiFunctional_bounds w μ).1, ?_⟩
  exact (integral_mono (integrable_psiFunctional_paretoOrDirac α μ) (integrable_const 1)
    fun w ↦ (psiFunctional_bounds w μ).2).trans_eq (by simp)

/-- `giantCompFunctional α` is antitone in the underlying measure `μ ≤ ν`. -/
theorem giantCompFunctional_antitone_measure (α : ℝ) {μ ν : LocallyFiniteMeasure PosENNReal}
    (hμν : (μ : Measure PosENNReal) ≤ (ν : Measure PosENNReal)) :
    giantCompFunctional α ν ≤ giantCompFunctional α μ :=
  integral_mono (integrable_psiFunctional_paretoOrDirac α ν)
    (integrable_psiFunctional_paretoOrDirac α μ) fun w ↦ psiFunctional_antitone_measure w hμν

@[fun_prop]
theorem measurable_giantCompFunctional (α : ℝ) : Measurable (giantCompFunctional α) :=
  (measurable_psiFunctional_uncurried.stronglyMeasurable.integral_prod_left
    (μ := if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1)).measurable

/-- Finite product representation (eq. `(3.1)`):
`ψ_w(∑_{i ∈ S} δ_{x_i}) = ∏ (1 - min(w x_i, 1))`. -/
theorem psiFunctional_finsetSum_dirac {ι : Type*} (S : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ S, 0 < x i) {w : ℝ} (hw : 0 < w) :
    psiFunctional w (∑ i ∈ S, LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (x i))) =
      ∏ i ∈ S, (1 - min (w * x i) 1) := by
  classical
  let z : ι → PosENNReal := fun i ↦ posENNRealOfRealOrTop (x i)
  let μ : LocallyFiniteMeasure PosENNReal := ∑ i ∈ S, LocallyFiniteMeasure.dirac (z i)
  have hμ_coe : (μ : Measure PosENNReal) =
      Measure.sum (fun i : S ↦ Measure.dirac (z i.1)) := by
    have h1 : (μ : Measure PosENNReal) = ∑ i ∈ S, Measure.dirac (z i) := by simp [μ]
    rw [h1, ← Measure.sum_coe_finset]
  simp only [psiFunctional, dite_eq_left hw]
  by_cases hex : ∃ i ∈ S, w⁻¹ ≤ x i
  · obtain ⟨i₀, hi₀S, hxi₀⟩ := hex
    have hpos_mass : (μ : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) ≠ 0 := by
      rw [hμ_coe, Measure.sum_apply _ measurableSet_Ici]
      intro hsum
      have hterm0 : (Measure.dirac (z i₀) : Measure PosENNReal)
          (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0 :=
        tsum_eq_zero_iff.mp hsum ⟨i₀, hi₀S⟩
      rw [Measure.dirac_apply' _ measurableSet_Ici] at hterm0
      have hmem : z i₀ ∈ Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)) := by
        simp only [z, posENNRealOfRealOrTop_of_pos (hx i₀ hi₀S), mem_Ici,
          posENNRealOfReal_le_iff (inv_pos.mpr hw) (hx i₀ hi₀S)]
        exact hxi₀
      simp [hmem] at hterm0
    rw [ite_eq_right hpos_mass]
    refine (Finset.prod_eq_zero hi₀S ?_).symm
    have hwx : 1 ≤ w * x i₀ := by
      have := mul_le_mul_of_nonneg_left hxi₀ hw.le; rwa [mul_inv_cancel₀ hw.ne'] at this
    simp [min_eq_right hwx]
  · push Not at hex
    have hzero_mass : (μ : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0 := by
      rw [hμ_coe, Measure.sum_apply _ measurableSet_Ici]
      refine tsum_eq_zero_iff.mpr fun ⟨i, hi⟩ ↦ ?_
      rw [Measure.dirac_apply' _ measurableSet_Ici]
      have hnmem : z i ∉ Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)) := by
        simp only [z, posENNRealOfRealOrTop_of_pos (hx i hi), mem_Ici,
          posENNRealOfReal_le_iff (inv_pos.mpr hw) (hx i hi), not_le]
        exact hex i hi
      simp [hnmem]
    rw [ite_eq_left hzero_mass]
    let U := Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))
    have hf_meas : Measurable (logIntegrand w) :=
      measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id)
    have hterm_nn (j : {i // i ∈ S}) : 0 ≤ -Real.log (1 - x j.1 * w) := by
      have hlt1 : x j.1 * w < 1 := by
        have := mul_lt_mul_of_pos_right (hex j.1 j.2) hw; rwa [inv_mul_cancel₀ hw.ne'] at this
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith)
        (by nlinarith [hx j.1 j.2, hw.le]))
    have hlint_sum :
        ∫⁻ u in U, ENNReal.ofReal (-Real.log (1 - u.1.toReal * w)) ∂(μ : Measure PosENNReal) =
          ENNReal.ofReal (∑ i ∈ S, -Real.log (1 - x i * w)) := by
      rw [← lintegral_ofReal_logIntegrand_eq hw (μ : Measure PosENNReal),
        hμ_coe, lintegral_sum_measure, tsum_fintype, Finset.univ_eq_attach]
      have hsum_eq :
          (∑ j ∈ S.attach, ∫⁻ u, ENNReal.ofReal (logIntegrand w u) ∂Measure.dirac (z j.1)) =
            ∑ j ∈ S.attach, ENNReal.ofReal (-Real.log (1 - x j.1 * w)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [lintegral_dirac' (z j.1) (show Measurable (fun u ↦ ENNReal.ofReal (logIntegrand w u))
          from ENNReal.measurable_ofReal.comp hf_meas)]
        have hmem : z j.1 ∈ U := by
          simp only [U, z, posENNRealOfRealOrTop_of_pos (hx j.1 j.2), mem_Iio,
            posENNRealOfReal_lt_iff (hx j.1 j.2) (inv_pos.mpr hw)]
          exact hex j.1 j.2
        have hz_eq : z j.1 = posENNRealOfReal (x j.1) (hx j.1 j.2) :=
          posENNRealOfRealOrTop_of_pos (hx j.1 j.2)
        rw [logIntegrand_of_pos hw]
        change ENNReal.ofReal (U.indicator (fun u ↦ -Real.log (1 - u.1.toReal * w)) (z j.1)) = _
        rw [indicator_of_mem hmem, hz_eq, toReal_posENNRealOfReal]
      rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm_nn j,
        Finset.sum_attach S (fun i ↦ -Real.log (1 - x i * w))]
    have hsum_nn : 0 ≤ ∑ i ∈ S, -Real.log (1 - x i * w) :=
      Finset.sum_nonneg fun i hi ↦ hterm_nn ⟨i, hi⟩
    rw [hlint_sum, ENNReal.ofReal_eq_coe_nnreal hsum_nn, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp only [NNReal.coe_mk, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hlt1 : w * x i < 1 := by
      have := mul_lt_mul_of_pos_left (hex i hi) hw; rwa [mul_inv_cancel₀ hw.ne'] at this
    rw [neg_neg, min_eq_left hlt1.le, mul_comm (x i) w, Real.exp_log (sub_pos.mpr hlt1)]

/-- Almost-sure infinite product representation (eq. `(3.1)`) under `pppLaw α lam` (`0 < α < 1`,
`0 < lam`). -/
theorem ae_psiFunctional_eq_tprod_pppLaw {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace),
      (∀ z ∈ (μ : Measure PosENNReal).positiveSingletons,
        (μ : Measure PosENNReal) {z} = 1 ∧ z.1 ≠ ⊤) ∧
      ∀ w > 0, psiFunctional w μ =
        ∏' z : (μ : Measure PosENNReal).positiveSingletons, (1 - min (w * z.1.1.toReal) 1) := by
  let smallSum : PosENNReal → ℝ := fun z ↦ if z.1 < ENNReal.ofReal 1 then z.1.toReal else 0
  have hsmall_meas : Measurable smallSum :=
    Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      (ENNReal.measurable_toReal.comp measurable_subtype_coe) measurable_const
  have hsmall_int : Integrable smallSum (pppIntensity α lam) := by
    rw [integrable_pppIntensity_iff hα0 hlam hsmall_meas]
    have hcongr : EqOn
        (fun t : ℝ ↦ smallSum (posENNRealOfRealOrTop t) * (lam * α * t ^ (-(α + 1))))
        ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ lam * α * t ^ (-α))) (Set.Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only
      by_cases ht1 : t < 1
      · have hlt : (posENNRealOfReal t ht).1 < ENNReal.ofReal 1 :=
          (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ht1
        simp only [posENNRealOfRealOrTop_of_pos ht, smallSum, hlt, ite_true,
          toReal_posENNRealOfReal, mem_Ioo, ht, ht1, and_self, indicator_of_mem]
        calc t * (lam * α * t ^ (-(α + 1))) = lam * α * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by
              rw [rpow_one]; ring
          _ = lam * α * t ^ (-α) := by rw [← rpow_add ht]; congr 2; ring
      · have hge : ¬ (posENNRealOfReal t ht).1 < ENNReal.ofReal 1 := by
          change ¬ ENNReal.ofReal t < ENNReal.ofReal 1
          rw [ENNReal.ofReal_lt_ofReal_iff one_pos]; exact ht1
        have hsm0 : smallSum (posENNRealOfRealOrTop t) = 0 := by
          rw [posENNRealOfRealOrTop_of_pos ht]; dsimp only [smallSum]; exact ite_eq_right hge
        have hnmem : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.2
        rw [hsm0, zero_mul, indicator_of_notMem hnmem]
    rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioo).mpr ?_)
    exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1.mono_set
      Ioo_subset_Ioc_self).const_mul (lam * α)
  filter_upwards [ae_isIntegerValued_pppLaw α lam, ae_simple_pppLaw α lam,
    ae_singleton_top_eq_zero_pppLaw α lam,
    (isPoissonRandomMeasure_pppLaw α lam).ae_integrable hsmall_meas hsmall_int] with
    μ hμ_int hμ_simp hμ_top hμ_small
  have hatoms : ∀ z ∈ (μ : Measure PosENNReal).positiveSingletons,
      (μ : Measure PosENNReal) {z} = 1 ∧ z.1 ≠ ⊤ := fun z hz ↦ by
    have hzne := (Measure.mem_positiveSingletons_iff (μ : Measure PosENNReal) z).mp hz
    refine ⟨le_antisymm (hμ_simp z) (hμ_int.one_le_apply hzne), fun htop ↦ hzne ?_⟩
    have hzeq : z = ⟨⊤, ENNReal.zero_lt_top⟩ := Subtype.ext htop
    rwa [hzeq]
  refine ⟨hatoms, fun w hw ↦ ?_⟩
  let A := (μ : Measure PosENNReal).positiveSingletons
  have : SigmaFinite (μ : Measure PosENNReal) := inferInstance
  have hμ_sum : (μ : Measure PosENNReal) =
      Measure.sum (fun x : A ↦ Measure.dirac (x : PosENNReal)) := by
    rw [hμ_int.eq_sum_smul_dirac]; congr 1; ext x; rw [(hatoms x.1 x.2).1, one_smul]
  by_cases htail0 : (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) = 0
  · simp only [psiFunctional, dite_eq_left hw, ite_eq_left htail0]
    have hall_lt_inv (x : A) : x.1.1.toReal < w⁻¹ := by
      have hx_nmem : (x : PosENNReal) ∉ Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)) :=
        fun hmem ↦ not_le_of_gt zero_lt_one <| by
          have hle := measure_mono (μ := (μ : Measure PosENNReal)) (singleton_subset_iff.mpr hmem)
          rwa [(hatoms x.1 x.2).1, htail0] at hle
      exact ((ENNReal.toReal_lt_toReal (hatoms x.1 x.2).2 ENNReal.ofReal_ne_top).mpr
        (not_le.mp hx_nmem)).trans_eq (ENNReal.toReal_ofReal (inv_nonneg.mpr hw.le))
    have hall_lt (x : A) : x.1.1.toReal * w < 1 := by
      have := mul_lt_mul_of_pos_right (hall_lt_inv x) hw; rwa [inv_mul_cancel₀ hw.ne'] at this
    have hsum_z : Summable (fun x : A ↦ x.1.1.toReal) := by
      have hfin_ge1 : {x : A | ENNReal.ofReal 1 ≤ x.1.1}.Finite := by
        have hmass_lt : (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal 1 one_pos)) < ∞ :=
          (isCompact_Ici_posENNRealOfReal one_pos).measure_lt_top
        rw [hμ_sum, Measure.sum_apply _ measurableSet_Ici] at hmass_lt
        refine (ENNReal.finite_const_le_of_tsum_ne_top hmass_lt.ne one_ne_zero).subset
          fun x hx ↦ ?_
        change 1 ≤ (Measure.dirac x.1 : Measure PosENNReal) (Set.Ici (posENNRealOfReal 1 one_pos))
        rw [Measure.dirac_apply' _ measurableSet_Ici]
        have hmem : (x : PosENNReal) ∈ Set.Ici (posENNRealOfReal 1 one_pos) := hx
        simp [hmem]
      have hsum_small : Summable (fun x : A ↦ smallSum x.1) := by
        have hlint_lt : ∑' x : A, ENNReal.ofReal (smallSum x.1) < ∞ := by
          have hl : ∫⁻ z, ENNReal.ofReal (smallSum z) ∂(μ : Measure PosENNReal) < ∞ :=
            (lintegral_mono fun z ↦ by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by
                dsimp [smallSum]; split_ifs <;> positivity)]).trans_lt hμ_small.2
          rwa [hμ_sum, lintegral_sum_measure, show (fun x : A ↦
            ∫⁻ z, ENNReal.ofReal (smallSum z) ∂Measure.dirac x.1) =
              fun x : A ↦ ENNReal.ofReal (smallSum x.1) from funext fun _ ↦
                lintegral_dirac' _ (ENNReal.measurable_ofReal.comp hsmall_meas)] at hl
        have hnn (x : A) : 0 ≤ smallSum x.1 := by dsimp [smallSum]; split_ifs <;> positivity
        refine summable_of_sum_le hnn (c := (∑' x : A, ENNReal.ofReal (smallSum x.1)).toReal)
          fun u ↦ ?_
        have h1 : ENNReal.ofReal (∑ x ∈ u, smallSum x.1) ≤
            ∑' x : A, ENNReal.ofReal (smallSum x.1) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
          exact Summable.sum_le_tsum u (fun _ _ ↦ by positivity) CompleteLattice.summable
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (h1.trans_eq (ENNReal.ofReal_toReal hlint_lt.ne).symm)
      refine hsum_small.congr_cofinite ?_
      filter_upwards [hfin_ge1.compl_mem_cofinite] with x hx
      have hlt1 : x.1.1 < ENNReal.ofReal 1 := not_le.mp (show ¬ ENNReal.ofReal 1 ≤ x.1.1 from hx)
      dsimp only [smallSum]; rw [ite_eq_left hlt1]
    have hsum_log : Summable (fun x : A ↦ Real.log (1 - w * x.1.1.toReal)) := by
      simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable ((hsum_z.mul_left w).neg)
    have hpos_fac (x : A) : 0 < 1 - w * x.1.1.toReal := by
      linarith [hall_lt x, mul_comm x.1.1.toReal w]
    have htprod : Real.exp (∑' x : A, Real.log (1 - w * x.1.1.toReal)) =
        ∏' x : A, (1 - min (w * x.1.1.toReal) 1) := by
      rw [Real.rexp_tsum_eq_tprod hpos_fac hsum_log]
      exact tprod_congr fun x ↦ by
        rw [min_eq_left (by linarith [hall_lt x, mul_comm x.1.1.toReal w])]
    let U := Set.Iio (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))
    have hlint_eq : ∫⁻ z, ENNReal.ofReal (logIntegrand w z) ∂(μ : Measure PosENNReal) =
        ∑' x : A, ENNReal.ofReal (-Real.log (1 - w * x.1.1.toReal)) := by
      rw [hμ_sum, lintegral_sum_measure]
      refine tsum_congr fun x ↦ ?_
      have hm_dir : Measurable (fun z : PosENNReal ↦ ENNReal.ofReal (logIntegrand w z)) :=
        ENNReal.measurable_ofReal.comp
          (measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_dirac' (a := x.1) hm_dir]
      have hmem : x.1 ∈ U := by
        change x.1.1 < ENNReal.ofReal w⁻¹
        rw [← ENNReal.ofReal_toReal (hatoms x.1 x.2).2]
        exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hw)).mpr (hall_lt_inv x)
      simp [logIntegrand, hw, U, hmem, mul_comm]
    have hnn_neg_log (x : A) : 0 ≤ -Real.log (1 - w * x.1.1.toReal) :=
      neg_nonneg.mpr (Real.log_nonpos (hpos_fac x).le
        (by nlinarith [ENNReal.toReal_nonneg (a := x.1.1), hw.le]))
    rw [← htprod, ← lintegral_ofReal_logIntegrand_eq hw (μ : Measure PosENNReal), hlint_eq,
      ← ENNReal.ofReal_tsum_of_nonneg hnn_neg_log hsum_log.neg,
      ENNReal.ofReal_eq_coe_nnreal (tsum_nonneg hnn_neg_log), ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp only [NNReal.coe_mk, tsum_neg, neg_neg]
  · simp only [psiFunctional, dite_eq_left hw, ite_eq_right htail0]
    have hpos := pos_iff_ne_zero.mpr htail0
    rw [hμ_sum, Measure.sum_apply _ measurableSet_Ici] at hpos
    have hne : ∃ x : A, (Measure.dirac x.1 : Measure PosENNReal)
        (Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw))) ≠ 0 := by
      by_contra hall0; push Not at hall0; simp [hall0] at hpos
    obtain ⟨x, hx⟩ := hne
    rw [Measure.dirac_apply' _ measurableSet_Ici] at hx
    have hmem : x.1 ∈ Set.Ici (posENNRealOfReal w⁻¹ (inv_pos.mpr hw)) := by
      by_contra hnmem; simp [hnmem] at hx
    have hge : w⁻¹ ≤ x.1.1.toReal :=
      (ENNReal.toReal_ofReal (inv_nonneg.mpr hw.le)) ▸
        ENNReal.toReal_mono (hatoms x.1 x.2).2 hmem
    have hwx : 1 ≤ w * x.1.1.toReal := by
      have := mul_le_mul_of_nonneg_left hge hw.le; rwa [mul_inv_cancel₀ hw.ne'] at this
    have hz0 : (1 : ℝ) - min (w * x.1.1.toReal) 1 = 0 := by simp [min_eq_right hwx]
    have h0_prod : HasProd (fun y : A ↦ 1 - min (w * y.1.1.toReal) 1) 0 := by
      rw [HasProd]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ({x} : Finset A)] with s hs
      exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self x)) hz0).symm
    exact h0_prod.tprod_eq.symm

/-! ### 4. Non-integrable harmonic point-measure witness -/

/-- Explicit locally finite harmonic-atom point measure `∑_{k ≥ 0} δ_{1 / (k + 2)}` on `(0, ∞]`,
supported strictly below `1` with divergent `logIntegrand 1` integral. -/
def harmMeasure : LocallyFiniteMeasure PosENNReal :=
  ⟨Measure.sum (fun k : ℕ ↦
      Measure.dirac (posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity))), by
    have hIci_lt : ∀ {a : ℝ} (ha : 0 < a),
        Measure.sum (fun k : ℕ ↦
          Measure.dirac (posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity)))
          (Set.Ici (posENNRealOfReal a ha)) < ∞ := by
      intro a ha
      rw [Measure.sum_apply _ measurableSet_Ici]
      let N : ℕ := Nat.floor a⁻¹ + 1
      have hvanish : ∀ k ∉ Finset.range N,
          (Measure.dirac (posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity)) :
            Measure PosENNReal) (Set.Ici (posENNRealOfReal a ha)) = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        have ha_inv_lt : a⁻¹ < (k : ℝ) + 2 := by
          have h1 : a⁻¹ < (Nat.floor a⁻¹ : ℝ) + 1 := Nat.lt_floor_add_one a⁻¹
          have h2 : (Nat.floor a⁻¹ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hlt_a : 1 / ((k : ℝ) + 2) < a := by
          rw [one_div]
          exact inv_lt_of_inv_lt₀ ha ha_inv_lt
        rw [Measure.dirac_apply' _ measurableSet_Ici]
        have hnmem : posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity) ∉
            Set.Ici (posENNRealOfReal a ha) := by
          rw [mem_Ici, posENNRealOfReal_le_iff ha (by positivity), not_le]
          exact hlt_a
        rw [Set.indicator_of_notMem hnmem]
      rw [tsum_eq_sum hvanish]
      exact ENNReal.sum_lt_top.mpr fun k _ ↦
        (measure_mono (subset_univ _)).trans_lt (by simp)
    have : IsFiniteMeasureOnCompacts (Measure.sum (fun k : ℕ ↦
        Measure.dirac (posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity)))) :=
      ⟨fun K hK ↦ by
        obtain ⟨a, ha, hsub⟩ := exists_subset_Ici_of_isCompact_posENNReal hK
        exact (measure_mono hsub).trans_lt (hIci_lt ha)⟩
    exact isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts⟩

@[simp, norm_cast, grind =]
theorem toMeasure_harmMeasure :
    (harmMeasure : Measure PosENNReal) =
      Measure.sum (fun k : ℕ ↦
        Measure.dirac (posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity))) := rfl

/-- `harmMeasure` places zero mass on `[1, ∞]`. -/
theorem harmMeasure_Ici_one_eq_zero :
    (harmMeasure : Measure PosENNReal) (Set.Ici (posENNRealOfReal 1 one_pos)) = 0 := by
  rw [toMeasure_harmMeasure, Measure.sum_apply _ measurableSet_Ici, tsum_eq_zero_iff]
  intro k
  rw [Measure.dirac_apply' _ measurableSet_Ici]
  have hnmem : posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity) ∉
      Set.Ici (posENNRealOfReal 1 one_pos) := by
    rw [mem_Ici, posENNRealOfReal_le_iff one_pos (by positivity), not_le]
    rw [div_lt_one (by positivity)]
    linarith
  rw [Set.indicator_of_notMem hnmem]

private lemma lintegral_ofReal_logIntegrand_harmMeasure_eq_top :
    ∫⁻ z, ENNReal.ofReal (logIntegrand 1 z) ∂(harmMeasure : Measure PosENNReal) = ⊤ := by
  rw [toMeasure_harmMeasure, lintegral_sum_measure, eq_top_iff]
  have hm : Measurable (fun z : PosENNReal ↦ ENNReal.ofReal (logIntegrand 1 z)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_logIntegrand_uncurried.comp (measurable_const.prodMk measurable_id))
  have hterm (k : ℕ) :
      ∫⁻ z, ENNReal.ofReal (logIntegrand 1 z) ∂Measure.dirac
          (posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity)) =
        ENNReal.ofReal (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
    rw [lintegral_dirac' _ hm]
    have hmem : posENNRealOfReal (1 / ((k : ℝ) + 2)) (by positivity) ∈
        Set.Iio (posENNRealOfReal (1 : ℝ)⁻¹ (inv_pos.mpr one_pos)) := by
      rw [mem_Iio, posENNRealOfReal_lt_iff (by positivity) (inv_pos.mpr one_pos), inv_one,
        div_lt_one (by positivity)]
      linarith
    simp only [logIntegrand, dite_eq_left one_pos, indicator_of_mem hmem,
      toReal_posENNRealOfReal, mul_one]
    congr 1
    have hsub : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      field_simp; ring
    rw [hsub, Real.log_div (by positivity) (by positivity)]
    ring
  simp_rw [hterm]
  refine le_of_tendsto
    (ENNReal.tendsto_ofReal_atTop.comp
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
    (Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  have htele : Real.log ((N : ℝ) + 1) =
      ∑ k ∈ Finset.range N, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
    have h := Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.log_one, sub_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring_nf
  have hnn (k : ℕ) : 0 ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  rw [htele, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k]
  exact sum_le_tsum (Finset.range N)

/-- `logIntegrand 1` is not Bochner integrable with respect to `harmMeasure`. -/
theorem not_integrable_logIntegrand_harmMeasure :
    ¬ Integrable (logIntegrand 1) (harmMeasure : Measure PosENNReal) := by
  intro hint
  have hlt :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (logIntegrand_nonneg 1))).symm ▸
      (ENNReal.ofReal_lt_top : ENNReal.ofReal (∫ z, logIntegrand 1 z
        ∂(harmMeasure : Measure PosENNReal)) < ⊤)
  rw [lintegral_ofReal_logIntegrand_harmMeasure_eq_top] at hlt
  exact lt_irrefl ⊤ hlt

/-- Despite having zero tail mass on `[1, ∞]`, `psiFunctional 1 harmMeasure = 0` because the
harmonic log series diverges. -/
theorem psiFunctional_harm_eq_zero : psiFunctional 1 harmMeasure = 0 := by
  rw [psiFunctional_of_pos one_pos]
  have htail : (harmMeasure : Measure PosENNReal)
      (Set.Ici (posENNRealOfReal (1 : ℝ)⁻¹ (inv_pos.mpr one_pos))) = 0 := by
    simpa [inv_one] using harmMeasure_Ici_one_eq_zero
  rw [ite_eq_left htail,
    ← lintegral_ofReal_logIntegrand_eq one_pos (harmMeasure : Measure PosENNReal),
    lintegral_ofReal_logIntegrand_harmMeasure_eq_top, ENNReal.expNeg_top, NNReal.coe_zero]

/-- For every `α > 0`, `giantCompFunctional α harmMeasure = 0`. -/
theorem giantCompFunctional_harm_eq_zero {α : ℝ} (hα : 0 < α) :
    giantCompFunctional α harmMeasure = 0 := by
  rw [giantCompFunctional_of_pos hα]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
  exact le_antisymm
    ((psiFunctional_antitone harmMeasure hw).trans_eq psiFunctional_harm_eq_zero)
    (psiFunctional_bounds w harmMeasure).1

end Papers.arxiv_2610_29564
