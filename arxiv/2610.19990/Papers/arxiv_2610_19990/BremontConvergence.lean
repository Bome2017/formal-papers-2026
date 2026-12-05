module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oliver Jenkinson and Mark Pollicott, "An elementary proof of Brémont's theorem on the convergence
of equilibrium measures at temperature zero", arXiv:2610.19990v1 (source cold12.tex, submitted
2026-10-14, updated 2026-10-15), https://arxiv.org/abs/2610.19990v1. Original paper copyright (c)
2026 Oliver Jenkinson and Mark Pollicott, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_19990/README.md. -/
public import Papers.arxiv_2610_19990.HigherBlockSFT
public import Papers.arxiv_2610_19990.ZetaFormula

/-!
# Zero-Temperature Convergence of Equilibrium Measures and Cylinder Algebraicity

Unique equilibrium measures and zero-temperature accumulation-point properties on topologically
mixing one-sided subshifts of finite type, higher-block reduction of general locally constant
potentials to the dynamical zeta determinant formula, field-theoretic exponential-sum elimination
and convergence of equilibrium integrals, Brémont's weak-$*$ zero-temperature convergence theorem,
algebraicity and minimal-polynomial degree bounds for limiting cylinder measures, and a concrete
non-degenerate intended-domain witness on the golden-mean shift.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2610_19990`:

- Compactness convergence criterion & mixing equilibrium measures:
  `tendsto_of_compact_unique_clusterPt`, `mixingEquilibriumMeasure`,
  `mixingEquilibriumMeasure_def`, `isEquilibriumMeasure_mixingEquilibriumMeasure`,
  `eq_mixingEquilibriumMeasure_of_isEquilibriumMeasure`.
- Zero-temperature pressure asymptotics & unique extremal limit:
  `antitone_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing`,
  `tendsto_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing`,
  `isExtremalMeasure_of_mapClusterPt_of_isTopologicallyMixing`,
  `tendsto_of_unique_isExtremalMeasure`,
  `antitone_pressure_sub_mul_ergodicMaxAverage_of_isPrimitive`,
  `tendsto_pressure_sub_mul_ergodicMaxAverage_of_isPrimitive`,
  `isExtremalMeasure_of_mapClusterPt_of_isPrimitive`,
  `tendsto_of_unique_isExtremalMeasure_of_isPrimitive`.
- Higher-block zeta bridge, analyticity, and exponential-sum elimination:
  `integral_equilibriumMeasure_eq_higherBlock`,
  `analyticOnNhd_integral_equilibriumMeasure`, `analyticOnNhd_exp_neg_pressure`,
  `tendsto_integral_equilibriumMeasure_of_isLocallyConstant`,
  `isAlgebraic_tendsto_integral_equilibriumMeasure_of_rat`.
- Density extension & Brémont's zero-temperature convergence theorem:
  `tendsto_integral_equilibriumMeasure_of_continuous`,
  `tendsto_equilibriumMeasure_atTop`, `tendsto_mixingEquilibriumMeasure_atTop`,
  `isExtremalMeasure_limit_equilibriumMeasure`,
  `tendsto_equilibriumMeasure_atTop_of_isPrimitive`,
  `isExtremalMeasure_limit_equilibriumMeasure_of_isPrimitive`.
- Algebraicity and degree bounds for cylinder measures & golden-mean witness:
  `tendsto_measureReal_cylinder`, `isAlgebraic_limit_cylinder`,
  `isAlgebraic_and_natDegree_minpoly_le_of_cylinder`,
  `isAlgebraic_limit_cylinder_of_isPrimitive`,
  `isAlgebraic_and_natDegree_minpoly_le_of_cylinder_of_isPrimitive`,
  `instNontrivialOneSidedMarkovSpaceGoldenMeanRel`,
  `goldenMeanRel_bremont_witness`.

## Source correspondence
Corresponds to `cold12.tex` (arXiv:2610.19990v1):
- `\label{lem:extremal}` and unique-extremal convergence (lines 197–212):
  `mixingEquilibriumMeasure`, `tendsto_of_unique_isExtremalMeasure`,
  `antitone_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing`,
  `tendsto_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing`,
  `isExtremalMeasure_of_mapClusterPt_of_isTopologicallyMixing`.
- `\label{lem:formula}` for general locally constant potentials via higher-block presentation
  (lines 241–273): `integral_equilibriumMeasure_eq_higherBlock`,
  `analyticOnNhd_integral_equilibriumMeasure`, `analyticOnNhd_exp_neg_pressure`.
- `\label{sec:proof}` and `\begin{mainthm}` (lines 229–234, 375–462):
  `tendsto_integral_equilibriumMeasure_of_isLocallyConstant`,
  `tendsto_integral_equilibriumMeasure_of_continuous`,
  `tendsto_equilibriumMeasure_atTop`, `tendsto_mixingEquilibriumMeasure_atTop`,
  `isExtremalMeasure_limit_equilibriumMeasure`.
- `\begin{maincor}` (lines 468–497): `isAlgebraic_limit_cylinder`,
  `isAlgebraic_tendsto_integral_equilibriumMeasure_of_rat`,
  `isAlgebraic_and_natDegree_minpoly_le_of_cylinder`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open Dynamics

namespace Papers.arxiv_2610_19990

/-! ### 1. Compactness Convergence Criterion and Unique Mixing Equilibrium Measures -/

section CompactUniqueClusterPt

/-- In a compact topological space, if every cluster point of `u` along `l` equals `x`, then `u`
converges to `x` along `l`. -/
theorem tendsto_of_compact_unique_clusterPt {α X : Type*} [TopologicalSpace X] [CompactSpace X]
    {l : Filter α} {u : α → X} {x : X} (huniq : ∀ y : X, MapClusterPt y l u → y = x) :
    Tendsto u l (𝓝 x) := by
  rw [(nhds_basis_opens x).tendsto_right_iff]
  rintro U ⟨hxU, hU⟩
  by_contra hnot
  have hfreq : ∃ᶠ a in l, u a ∈ Uᶜ := by simpa [Filter.not_eventually] using hnot
  obtain ⟨y, hyU, hyc⟩ := hU.isClosed_compl.isCompact.exists_mapClusterPt_of_frequently hfreq
  exact hyU (huniq y hyc ▸ hxU)

end CompactUniqueClusterPt

section MixingEquilibriumAndExtremal

section Mixing
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Canonical unique equilibrium Borel probability measure for a locally constant potential `φ` on a
nonempty topologically mixing one-sided shift of finite type. -/
noncomputable def mixingEquilibriumMeasure {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    ProbabilityMeasure (OneSidedMarkovSpace T) :=
  (existsUnique_probEquilibriumMeasure_of_isTopologicallyMixing hmix hφ).exists.choose

/-- Unfolding identity for `mixingEquilibriumMeasure`. -/
theorem mixingEquilibriumMeasure_def {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    mixingEquilibriumMeasure hmix hφ =
      (existsUnique_probEquilibriumMeasure_of_isTopologicallyMixing hmix hφ).exists.choose := rfl

/-- `mixingEquilibriumMeasure` is an equilibrium probability measure for `φ`. -/
theorem isEquilibriumMeasure_mixingEquilibriumMeasure {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    IsEquilibriumMeasure T φ (mixingEquilibriumMeasure hmix hφ) := by
  rw [isEquilibriumMeasure_iff]
  exact (existsUnique_probEquilibriumMeasure_of_isTopologicallyMixing hmix hφ).exists.choose_spec

/-- Every equilibrium probability measure for a locally constant potential `φ` on a nonempty
topologically mixing one-sided shift of finite type coincides with
`mixingEquilibriumMeasure`. -/
theorem eq_mixingEquilibriumMeasure_of_isEquilibriumMeasure {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)} (hm : IsEquilibriumMeasure T φ m) :
    m = mixingEquilibriumMeasure hmix hφ :=
  (existsUnique_probEquilibriumMeasure_of_isTopologicallyMixing hmix hφ).unique
    (isEquilibriumMeasure_iff.mp hm)
    (existsUnique_probEquilibriumMeasure_of_isTopologicallyMixing hmix hφ).exists.choose_spec

private lemma var_bound_of_isTopologicallyMixing {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure (OneSidedMarkovSpace T)) ≤
        sftTopologicalPressure T (t • f) := fun t _ hm ↦
  measureFreeEnergy_le_sftTopologicalPressure_of_isTopologicallyMixing hmix (hf.smul t)
    (mem_invariantProbMeasures_iff.mp hm)

/-- On a nonempty topologically mixing one-sided shift of finite type, `t ↦ P(t • f) - t * β(f)` is
antitone on `ℝ` for every locally constant potential `f`. -/
theorem antitone_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    Antitone (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f) :=
  antitone_pressure_sub_mul_ergodicMaxAverage hf.continuous
    (fun t ↦ isEquilibriumMeasure_mixingEquilibriumMeasure hmix (hf.smul t))
    (var_bound_of_isTopologicallyMixing hmix hf)

/-- On a nonempty topologically mixing one-sided shift of finite type, `P(t • f) - t * β(f)`
converges to `maxMaximizingEntropy T f` as `t → ∞` for every locally constant potential `f`. -/
theorem tendsto_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f)
      atTop (𝓝 (maxMaximizingEntropy T f)) :=
  tendsto_pressure_sub_mul_ergodicMaxAverage hf.continuous
    (fun t ↦ isEquilibriumMeasure_mixingEquilibriumMeasure hmix (hf.smul t))
    (var_bound_of_isTopologicallyMixing hmix hf)

/-- On a nonempty topologically mixing one-sided shift of finite type, every weak-$*$ accumulation
point of a family of equilibrium measures `m_eq t` for `t • f` as `t → ∞` is an `f`-extremal
measure. -/
theorem isExtremalMeasure_of_mapClusterPt_of_isTopologicallyMixing {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mStar : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hmStar : MapClusterPt mStar atTop m_eq) :
    IsExtremalMeasure T f mStar :=
  isExtremalMeasure_of_mapClusterPt hf.continuous hm_eq
    (var_bound_of_isTopologicallyMixing hmix hf) hmStar

/-- If a locally constant potential `f` on a nonempty topologically mixing one-sided shift of finite
type has at most one `f`-extremal measure `m₀`, then every family of equilibrium measures `m_eq t`
for `t • f` converges weakly-$*$ to `m₀` as `t → ∞`. -/
theorem tendsto_of_unique_isExtremalMeasure {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {m₀ : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (huniq : ∀ m : ProbabilityMeasure (OneSidedMarkovSpace T), IsExtremalMeasure T f m → m = m₀) :
    Tendsto m_eq atTop (𝓝 m₀) := by
  have _ : CompactSpace (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
    isCompact_univ_iff.mp isCompact_probabilityMeasure_univ
  exact tendsto_of_compact_unique_clusterPt fun m hm ↦
    huniq m (isExtremalMeasure_of_mapClusterPt_of_isTopologicallyMixing hmix hf hm_eq hm)

end Mixing

section Primitive
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Primitive-matrix specialization: `t ↦ P(t • f) - t * β(f)` is antitone on `ℝ` for locally
constant `f`. -/
theorem antitone_pressure_sub_mul_ergodicMaxAverage_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    Antitone (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f) := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact antitone_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hf

/-- Primitive-matrix specialization: `P(t • f) - t * β(f)` converges to `maxMaximizingEntropy T f`
as `t → ∞` for locally constant `f`. -/
theorem tendsto_pressure_sub_mul_ergodicMaxAverage_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f)
      atTop (𝓝 (maxMaximizingEntropy T f)) := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact tendsto_pressure_sub_mul_ergodicMaxAverage_of_isTopologicallyMixing
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hf

/-- Primitive-matrix specialization: every weak-$*$ accumulation point of `m_eq t` as `t → ∞` is
an `f`-extremal measure. -/
theorem isExtremalMeasure_of_mapClusterPt_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mStar : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hmStar : MapClusterPt mStar atTop m_eq) :
    IsExtremalMeasure T f mStar := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact isExtremalMeasure_of_mapClusterPt_of_isTopologicallyMixing
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hf hm_eq hmStar

/-- Primitive-matrix specialization: uniqueness of the `f`-extremal measure implies weak-$*$
convergence of equilibrium measures `m_eq t` as `t → ∞`. -/
theorem tendsto_of_unique_isExtremalMeasure_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {m₀ : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (huniq : ∀ m : ProbabilityMeasure (OneSidedMarkovSpace T), IsExtremalMeasure T f m → m = m₀) :
    Tendsto m_eq atTop (𝓝 m₀) := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact tendsto_of_unique_isExtremalMeasure
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hf hm_eq huniq

end Primitive

end MixingEquilibriumAndExtremal

/-! ### 2. Higher-Block Zeta Bridge, Real Analyticity, and Exponential-Sum Elimination -/

section HigherBlockZetaBridgeAndElimination

section Bridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Passing to the `(r - 1)`-block presentation (`r ≥ 2`) identifies the equilibrium integral
`∫ g dm_{tf}` of level-`r` locally constant potentials `f, g` on a topologically mixing shift of
finite type with the real-analytic two-coordinate zeta quotient `equilibriumIntegralAnalytic`. -/
theorem integral_equilibriumMeasure_eq_higherBlock {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T)) {r : ℕ} (hr : 2 ≤ r)
    {f g : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantAtLevel T r f)
    (hg : IsLocallyConstantAtLevel T r g)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t)) (t : ℝ) :
    ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T)) =
      (equilibriumIntegralAnalytic
        (isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix (Nat.sub_pos_of_lt hr))
        (twoCoordOfLocallyConstant T hr f)
        (twoCoordOfLocallyConstant T hr g) : ℝ → ℝ) t := by
  let hm : 0 < r - 1 := Nat.sub_pos_of_lt hr
  let e := higherBlockEquiv T hm
  let f₂ := twoCoordOfLocallyConstant T hr f
  let g₂ := twoCoordOfLocallyConstant T hr g
  let hprim_hb := isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix hm
  let ν : ProbabilityMeasure (OneSidedMarkovSpace (higherBlockRel T (r - 1))) :=
    higherBlockProbEquiv T hm (m_eq t)
  have hf_eq : (t • f) ∘ e.symm = t • twoCoordPotential f₂ := funext fun y ↦ by
    change t * f (e.symm y) = t * twoCoordPotential f₂ y
    rw [twoCoordOfLocallyConstant_apply T hr hf y, twoCoordPotential_apply]
  have hg_eq : g ∘ e.symm = twoCoordPotential g₂ := funext fun y ↦ by
    change g (e.symm y) = twoCoordPotential g₂ y
    rw [twoCoordOfLocallyConstant_apply T hr hg y, twoCoordPotential_apply]
  have hν_coe : (ν : Measure (OneSidedMarkovSpace (higherBlockRel T (r - 1)))) =
      (m_eq t : Measure (OneSidedMarkovSpace T)).map e := by
    simp [ν, e]
  have h_eq_t := isEquilibriumMeasure_iff.mp (hm_eq t)
  have h_hb := (isEquilibrium_higherBlock_iff hm (t • f)).mpr
    ⟨mem_invariantProbMeasures_iff.mp h_eq_t.1, h_eq_t.2⟩
  have hν_eq : IsEquilibriumMeasure (higherBlockRel T (r - 1)) (t • twoCoordPotential f₂) ν := by
    rw [isEquilibriumMeasure_iff, mem_invariantProbMeasures_iff, hν_coe, ← hf_eq]
    exact h_hb
  rw [equilibriumIntegralAnalytic_eq_of_isEquilibriumMeasure hprim_hb f₂ g₂ t hν_eq, ← hg_eq,
    hν_coe]
  have he_meas : (⇑e) = ⇑(higherBlockMeasurableEquiv T hm) := rfl
  rw [he_meas, MeasureTheory.integral_map_equiv (higherBlockMeasurableEquiv T hm) (g ∘ e.symm)]
  simp [e]

end Bridge

section PressureAnalyticity
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

/-- On a nonempty topologically mixing one-sided shift of finite type, the reciprocal pressure
exponential `t ↦ exp(-P(t • f))` is globally real-analytic on `ℝ` for any locally constant potential
`f`. -/
theorem analyticOnNhd_exp_neg_pressure {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ Real.exp (-sftTopologicalPressure T (t • f))) Set.univ := by
  classical
  obtain ⟨r₀, hr₀⟩ := isLocallyConstantPotential_iff.mp hf
  let r : ℕ := max 2 r₀
  have hr : 2 ≤ r := le_max_left 2 r₀
  have hm : 0 < r - 1 := Nat.sub_pos_of_lt hr
  have hf' : IsLocallyConstantAtLevel T r f := hr₀.mono (le_max_right 2 r₀)
  let hprim_hb := isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix hm
  let f₂ := twoCoordOfLocallyConstant T hr f
  have hfun : (fun t : ℝ ↦ Real.exp (-sftTopologicalPressure T (t • f))) =
      (zetaRootAtZero hprim_hb f₂ : ℝ → ℝ) := funext fun t ↦ by
    have hf_eq : (t • f) ∘ (higherBlockEquiv T hm).symm = t • twoCoordPotential f₂ :=
      funext fun y ↦ by
        change t * f ((higherBlockEquiv T hm).symm y) = t * twoCoordPotential f₂ y
        rw [twoCoordOfLocallyConstant_apply T hr hf' y, twoCoordPotential_apply]
    rw [zetaRootAtZero_apply hprim_hb f₂ 0 t, zetaRoot_zero_right,
      ← sftTopologicalPressure_higherBlock hm (t • f), hf_eq]
  rw [hfun]
  exact analyticOnNhd_analyticFun (zetaRootAtZero hprim_hb f₂)

end PressureAnalyticity

section Elimination
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- On a nonempty topologically mixing one-sided shift of finite type, the equilibrium integral
`t ↦ ∫ g dm_{tf}` is globally real-analytic on `ℝ` for any locally constant potentials `f, g`. -/
theorem analyticOnNhd_integral_equilibriumMeasure {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f g : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    (hg : IsLocallyConstantPotential T g)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t)) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T)))
      Set.univ := by
  classical
  obtain ⟨r₁, hr₁⟩ := isLocallyConstantPotential_iff.mp hf
  obtain ⟨r₂, hr₂⟩ := isLocallyConstantPotential_iff.mp hg
  let r : ℕ := max 2 (max r₁ r₂)
  have hr : 2 ≤ r := le_max_left 2 _
  have hf' : IsLocallyConstantAtLevel T r f :=
    hr₁.mono ((le_max_left r₁ r₂).trans (le_max_right 2 _))
  have hg' : IsLocallyConstantAtLevel T r g :=
    hr₂.mono ((le_max_right r₁ r₂).trans (le_max_right 2 _))
  rw [show (fun t : ℝ ↦ ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T))) =
      (equilibriumIntegralAnalytic
        (isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix (Nat.sub_pos_of_lt hr))
        (twoCoordOfLocallyConstant T hr f)
        (twoCoordOfLocallyConstant T hr g) : ℝ → ℝ) from
      funext (integral_equilibriumMeasure_eq_higherBlock hmix hr hf' hg' hm_eq)]
  exact analyticOnNhd_analyticFun _

/-- For any locally constant potentials `f, g` on a nonempty topologically mixing one-sided shift of
finite type, the equilibrium integral `∫ g dm_{tf}` converges as `t → ∞`. -/
theorem tendsto_integral_equilibriumMeasure_of_isLocallyConstant {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f g : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    (hg : IsLocallyConstantPotential T g)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t)) :
    ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T)))
      atTop (𝓝 L) := by
  classical
  obtain ⟨r₁, hr₁⟩ := isLocallyConstantPotential_iff.mp hf
  obtain ⟨r₂, hr₂⟩ := isLocallyConstantPotential_iff.mp hg
  let r : ℕ := max 2 (max r₁ r₂)
  have hr : 2 ≤ r := le_max_left 2 _
  have hm : 0 < r - 1 := Nat.sub_pos_of_lt hr
  have hf' : IsLocallyConstantAtLevel T r f :=
    hr₁.mono ((le_max_left r₁ r₂).trans (le_max_right 2 _))
  have hg' : IsLocallyConstantAtLevel T r g :=
    hr₂.mono ((le_max_right r₁ r₂).trans (le_max_right 2 _))
  let B := higherBlockRel T (r - 1)
  let hprim_hb := isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix hm
  let f₂ := twoCoordOfLocallyConstant T hr f
  let g₂ := twoCoordOfLocallyConstant T hr g
  let N := Fintype.card (AdmissibleWord T (r - 1))
  let z := zetaRootAtZero hprim_hb f₂
  let y := equilibriumIntegralAnalytic hprim_hb f₂ g₂
  obtain ⟨q, ⟨j₀, hj₀⟩, hrel⟩ :=
    exists_relation_of_poly_eval_zero expSumReal.toSubring N z y
      (zetaPhiPoly B f₂) (zetaPsiOnePoly B f₂) (zetaPsiTwoPoly B f₂ g₂)
      (natDegree_zetaPhiPoly_le B f₂) (coeff_zetaPhiPoly_zero B f₂)
      (eval_zetaPhiPoly_zetaRootAtZero_apply hprim_hb f₂)
      (eval_zetaPsiOnePoly_zetaRootAtZero_ne_zero hprim_hb f₂)
      (equilibriumIntegralAnalytic_mul_eval_zetaPsiOnePoly hprim_hb f₂ g₂)
  have hy_bdd : ∃ M : ℝ, ∀ t : ℝ, |(y : ℝ → ℝ) t| ≤ M :=
    ⟨∑ p, |g₂ p|, abs_equilibriumIntegralAnalytic_apply_le hprim_hb f₂ g₂ fun p ↦
      Finset.single_le_sum (fun u _ ↦ abs_nonneg (g₂ u)) (Finset.mem_univ p)⟩
  obtain ⟨L, hL⟩ := tendsto_of_bdd_expSum_relation (continuous_analyticFun y) hy_bdd
    (q := fun j ↦ (q j : analyticFunSubalgebra)) (fun j ↦ (q j).2)
    ⟨j₀, fun h0 ↦ hj₀ (Subtype.ext h0)⟩ hrel
  refine ⟨L, ?_⟩
  rwa [show (fun t : ℝ ↦ ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T))) = (y : ℝ → ℝ) from
    funext (integral_equilibriumMeasure_eq_higherBlock hmix hr hf' hg' hm_eq)]

/-- When `2 ≤ r`, `f` and `g` are locally constant at level `r`, and `g` takes rational values, the
limit `L` of `∫ g dm_{tf}` as `t → ∞` is algebraic over `ℚ` of degree at most the number of
cylinders of length `r - 1`. -/
theorem isAlgebraic_tendsto_integral_equilibriumMeasure_of_rat {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T)) {r : ℕ} (hr : 2 ≤ r)
    {f g : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantAtLevel T r f)
    (hg : IsLocallyConstantAtLevel T r g) (hg_rat : ∀ x, g x ∈ Set.range ((↑) : ℚ → ℝ))
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t)) {L : ℝ}
    (hL : Tendsto (fun t : ℝ ↦ ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T)))
      atTop (𝓝 L)) :
    IsAlgebraic ℚ L ∧
      (minpoly ℚ L).natDegree ≤
        {C : Set (OneSidedMarkovSpace T) | IsCylinderOfLength T (r - 1) C}.ncard := by
  classical
  have hm : 0 < r - 1 := Nat.sub_pos_of_lt hr
  have hm1 : 1 ≤ r - 1 := by omega
  let B := higherBlockRel T (r - 1)
  let hprim_hb := isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix hm
  let f₂ := twoCoordOfLocallyConstant T hr f
  let g₂ := twoCoordOfLocallyConstant T hr g
  have hg₂_rat : ∀ p, g₂ p ∈ Set.range ((↑) : ℚ → ℝ) :=
    twoCoordOfLocallyConstant_mem_rat T hr hg_rat
  let N := Fintype.card (AdmissibleWord T (r - 1))
  let z := zetaRootAtZero hprim_hb f₂
  let y := equilibriumIntegralAnalytic hprim_hb f₂ g₂
  obtain ⟨q, ⟨j₀, hj₀⟩, hrel⟩ :=
    exists_relation_of_poly_eval_zero expSumRat.toSubring N z y
      (zetaPhiPolyRat B f₂) (zetaPsiOnePolyRat B f₂) (zetaPsiTwoPolyRat B f₂ hg₂_rat)
      (natDegree_zetaPhiPolyRat_le B f₂) (coeff_zetaPhiPolyRat_zero B f₂)
      (eval_zetaPhiPolyRat_zetaRootAtZero_apply hprim_hb f₂)
      (eval_zetaPsiOnePolyRat_zetaRootAtZero_ne_zero hprim_hb f₂)
      (equilibriumIntegralAnalytic_mul_eval_zetaPsiOnePolyRat hprim_hb f₂ hg₂_rat)
  have hy_tend : Tendsto (y : ℝ → ℝ) atTop (𝓝 L) := by
    rwa [← show (fun t : ℝ ↦ ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T))) =
      (y : ℝ → ℝ) from funext (integral_equilibriumMeasure_eq_higherBlock hmix hr hf hg hm_eq)]
  obtain ⟨halg, hdeg⟩ := isAlgebraic_of_bdd_expRat_relation
    (q := fun j ↦ (q j : analyticFunSubalgebra)) (fun j ↦ (q j).2)
    ⟨j₀, fun h0 ↦ hj₀ (Subtype.ext h0)⟩ hrel hy_tend
  exact ⟨halg, hdeg.trans_eq (card_admissibleWord_eq_ncard_cylinders T hm1)⟩

end Elimination

end HigherBlockZetaBridgeAndElimination

/-! ### 3. Density Extension and Brémont's Zero-Temperature Convergence Theorem -/

section MainTheorem

section Mixing
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- By uniform density of locally constant potentials in `C(OneSidedMarkovSpace T, ℝ)`, the
equilibrium integral `∫ φ dm_{tf}` converges as `t → ∞` for every continuous observable `φ`. -/
theorem tendsto_integral_equilibriumMeasure_of_continuous {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    (φ : C(OneSidedMarkovSpace T, ℝ)) :
    ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ∫ x, φ x ∂(m_eq t : Measure (OneSidedMarkovSpace T)))
      atTop (𝓝 L) := by
  let u : ℝ → ℝ := fun t ↦ ∫ x, φ x ∂(m_eq t : Measure (OneSidedMarkovSpace T))
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨ψ, hψ_lc, hψ_dist⟩ :=
    exists_isLocallyConstantPotential_dist_lt T φ (by positivity : 0 < ε / 3)
  have h_approx (t : ℝ) :
      |u t - ∫ x, ψ x ∂(m_eq t : Measure (OneSidedMarkovSpace T))| ≤ ε / 3 := by
    let μ := (m_eq t : Measure (OneSidedMarkovSpace T))
    have hφ_int : Integrable φ μ :=
      φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace φ)
    have hψ_int : Integrable ψ μ :=
      ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace ψ)
    have hsub_abs : Integrable (fun x ↦ |φ x - ψ x|) μ := (hφ_int.sub hψ_int).abs
    dsimp only [u]
    rw [← integral_sub hφ_int hψ_int]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hsub_abs (integrable_const (ε / 3)) fun x ↦ (hψ_dist x).le).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
  obtain ⟨Lψ, hLψ⟩ :=
    tendsto_integral_equilibriumMeasure_of_isLocallyConstant hmix hf hψ_lc hm_eq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLψ.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hmid := hN t₁ ht₁ t₂ ht₂
  rw [Real.dist_eq] at hmid ⊢
  have h1 := abs_sub_le (u t₁) (∫ x, ψ x ∂(m_eq t₁ : Measure _)) (u t₂)
  have h2 := abs_sub_le (∫ x, ψ x ∂(m_eq t₁ : Measure _))
    (∫ x, ψ x ∂(m_eq t₂ : Measure _)) (u t₂)
  rw [abs_sub_comm (∫ x, ψ x ∂(m_eq t₂ : Measure _)) (u t₂)] at h2
  linarith [h_approx t₁, h_approx t₂]

/-- **Brémont's zero-temperature convergence theorem**: on a nonempty topologically mixing one-sided
subshift of finite type, for any locally constant potential `f`, any family `m_eq t` of equilibrium
measures for `t • f` converges in the weak-$*$ topology as `t → ∞`. -/
theorem tendsto_equilibriumMeasure_atTop {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t)) :
    ∃ mLim : ProbabilityMeasure (OneSidedMarkovSpace T), Tendsto m_eq atTop (𝓝 mLim) := by
  have _ : CompactSpace (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
    isCompact_univ_iff.mp isCompact_probabilityMeasure_univ
  obtain ⟨mLim, _, hmLim⟩ := isCompact_univ.exists_mapClusterPt
    (f := (atTop : Filter ℝ)) (u := m_eq) (by simp)
  refine ⟨mLim, tendsto_of_compact_unique_clusterPt fun m' hm' ↦ ?_⟩
  refine ProbabilityMeasure.toMeasure_injective (ext_of_forall_integral_eq_of_IsFiniteMeasure ?_)
  intro g
  obtain ⟨L, hL⟩ :=
    tendsto_integral_equilibriumMeasure_of_continuous hmix hf hm_eq g.toContinuousMap
  have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have h1 : ∫ x, g x ∂(m' : Measure (OneSidedMarkovSpace T)) = L :=
    eq_of_nhds_neBot ((hm'.continuousAt_comp hcont.continuousAt).clusterPt.mono hL)
  have h2 : ∫ x, g x ∂(mLim : Measure (OneSidedMarkovSpace T)) = L :=
    eq_of_nhds_neBot ((hmLim.continuousAt_comp hcont.continuousAt).clusterPt.mono hL)
  exact h1.trans h2.symm

/-- Canonical `mixingEquilibriumMeasure` form of Brémont's theorem: `t ↦ m_{tf}` converges
weakly-$*$ as `t → ∞` for every locally constant potential `f` on a nonempty topologically mixing
one-sided subshift of finite type. -/
theorem tendsto_mixingEquilibriumMeasure_atTop {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    ∃ mLim : ProbabilityMeasure (OneSidedMarkovSpace T),
      Tendsto (fun t : ℝ ↦ mixingEquilibriumMeasure hmix (hf.smul t)) atTop (𝓝 mLim) :=
  tendsto_equilibriumMeasure_atTop hmix hf
    (fun t ↦ isEquilibriumMeasure_mixingEquilibriumMeasure hmix (hf.smul t))

/-- The zero-temperature weak-$*$ limit `mLim` of equilibrium measures `m_eq t` for `t • f` is an
`f`-extremal invariant Borel probability measure. -/
theorem isExtremalMeasure_limit_equilibriumMeasure {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mLim : ProbabilityMeasure (OneSidedMarkovSpace T)} (hmLim : Tendsto m_eq atTop (𝓝 mLim)) :
    IsExtremalMeasure T f mLim :=
  isExtremalMeasure_of_mapClusterPt_of_isTopologicallyMixing hmix hf hm_eq hmLim.mapClusterPt

end Mixing

section Primitive
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Primitive-matrix specialization of Brémont's zero-temperature convergence theorem. -/
theorem tendsto_equilibriumMeasure_atTop_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t)) :
    ∃ mLim : ProbabilityMeasure (OneSidedMarkovSpace T), Tendsto m_eq atTop (𝓝 mLim) := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact tendsto_equilibriumMeasure_atTop
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hf hm_eq

/-- Primitive-matrix specialization: the zero-temperature limit `mLim` of `m_eq t` is an
`f`-extremal measure. -/
theorem isExtremalMeasure_limit_equilibriumMeasure_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mLim : ProbabilityMeasure (OneSidedMarkovSpace T)} (hmLim : Tendsto m_eq atTop (𝓝 mLim)) :
    IsExtremalMeasure T f mLim := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact isExtremalMeasure_limit_equilibriumMeasure
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hf hm_eq hmLim

end Primitive

end MainTheorem

/-! ### 4. Algebraicity and Degree Bounds for Limiting Cylinder Measures -/

section MainCorollary

private lemma integral_indicator_oneSidedCylinder_eq {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι)
    (μ : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    ∫ x, (oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure _) =
      (μ : Measure (OneSidedMarkovSpace T)).real (oneSidedCylinder T w) := by
  rw [integral_indicator_const _ (measurableSet_oneSidedCylinder T w), smul_eq_mul, mul_one]

section CylinderTendsto
variable {ι : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Weak-$*$ convergence of probability measures on `OneSidedMarkovSpace T` implies convergence of
real measures `(u a).real C → mLim.real C` on every cylinder `C`. -/
theorem tendsto_measureReal_cylinder {α : Type*} {l : Filter α} {T : ι → ι → Prop}
    {u : α → ProbabilityMeasure (OneSidedMarkovSpace T)}
    {mLim : ProbabilityMeasure (OneSidedMarkovSpace T)} (hu : Tendsto u l (𝓝 mLim))
    {C : Set (OneSidedMarkovSpace T)} (hC : IsCylinder T C) :
    Tendsto (fun a ↦ (u a : Measure (OneSidedMarkovSpace T)).real C) l
      (𝓝 ((mLim : Measure (OneSidedMarkovSpace T)).real C)) := by
  obtain ⟨n, _, w, _, rfl⟩ := isCylinder_iff.mp hC
  have hcont := continuous_integral_oneSidedMarkov T (continuous_indicator_oneSidedCylinder T w)
  have ht := (hcont.tendsto mLim).comp hu
  simpa only [Function.comp_def, integral_indicator_oneSidedCylinder_eq] using ht

end CylinderTendsto

section Mixing
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Degree bound for limiting cylinder measures**: if `2 ≤ r`, `f` is locally constant at level
`r` on a nonempty topologically mixing one-sided shift of finite type, and `C` is a cylinder of
length `n ≤ r`, then the limiting cylinder probability `mLim(C)` is algebraic over `ℚ` of minimal
polynomial degree at most the number of cylinders of length `r - 1`. -/
theorem isAlgebraic_and_natDegree_minpoly_le_of_cylinder {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {r n : ℕ} (hr : 2 ≤ r) {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantAtLevel T r f)
    {C : Set (OneSidedMarkovSpace T)} (hC : IsCylinderOfLength T n C) (hnr : n ≤ r)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mLim : ProbabilityMeasure (OneSidedMarkovSpace T)} (hmLim : Tendsto m_eq atTop (𝓝 mLim)) :
    IsAlgebraic ℚ ((mLim : Measure (OneSidedMarkovSpace T)).real C) ∧
      (minpoly ℚ ((mLim : Measure (OneSidedMarkovSpace T)).real C)).natDegree ≤
        {D : Set (OneSidedMarkovSpace T) | IsCylinderOfLength T (r - 1) D}.ncard := by
  have hC_cyl : IsCylinder T C := ⟨n, hC⟩
  obtain ⟨_, w, _, rfl⟩ := isCylinderOfLength_iff.mp hC
  let g : OneSidedMarkovSpace T → ℝ := (oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ))
  have hg_lvl : IsLocallyConstantAtLevel T r g :=
    isLocallyConstantAtLevel_indicator_oneSidedCylinder_of_le T hnr w
  have hg_rat : ∀ x, g x ∈ Set.range ((↑) : ℚ → ℝ) := indicator_oneSidedCylinder_mem_range_rat T w
  have htend : Tendsto (fun t : ℝ ↦ ∫ x, g x ∂(m_eq t : Measure (OneSidedMarkovSpace T)))
      atTop (𝓝 ((mLim : Measure (OneSidedMarkovSpace T)).real (oneSidedCylinder T w))) := by
    have ht := tendsto_measureReal_cylinder hmLim hC_cyl
    simpa only [g, integral_indicator_oneSidedCylinder_eq] using ht
  exact isAlgebraic_tendsto_integral_equilibriumMeasure_of_rat hmix hr hf hg_lvl hg_rat hm_eq htend

/-- **Algebraicity of limiting cylinder measures**: for any locally constant potential `f` on a
nonempty topologically mixing one-sided shift of finite type, the zero-temperature limit measure
`mLim` assigns an algebraic number over `ℚ` to every cylinder `C`. -/
theorem isAlgebraic_limit_cylinder {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {C : Set (OneSidedMarkovSpace T)} (hC : IsCylinder T C)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mLim : ProbabilityMeasure (OneSidedMarkovSpace T)} (hmLim : Tendsto m_eq atTop (𝓝 mLim)) :
    IsAlgebraic ℚ ((mLim : Measure (OneSidedMarkovSpace T)).real C) := by
  obtain ⟨r₀, hr₀⟩ := isLocallyConstantPotential_iff.mp hf
  obtain ⟨n, hn⟩ := isCylinder_iff.mp hC
  exact (isAlgebraic_and_natDegree_minpoly_le_of_cylinder hmix (le_max_left 2 (max r₀ n))
    (hr₀.mono ((le_max_left r₀ n).trans (le_max_right 2 _))) hn
    ((le_max_right r₀ n).trans (le_max_right 2 _)) hm_eq hmLim).1

end Mixing

section Primitive
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Primitive-matrix specialization: `mLim(C)` is algebraic over `ℚ` for every cylinder `C`. -/
theorem isAlgebraic_limit_cylinder_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {C : Set (OneSidedMarkovSpace T)} (hC : IsCylinder T C)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mLim : ProbabilityMeasure (OneSidedMarkovSpace T)} (hmLim : Tendsto m_eq atTop (𝓝 mLim)) :
    IsAlgebraic ℚ ((mLim : Measure (OneSidedMarkovSpace T)).real C) := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact isAlgebraic_limit_cylinder
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hf hC hm_eq hmLim

/-- Primitive-matrix specialization of the cylinder minimal-polynomial degree bound. -/
theorem isAlgebraic_and_natDegree_minpoly_le_of_cylinder_of_isPrimitive {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) {r n : ℕ} (hr : 2 ≤ r)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantAtLevel T r f)
    {C : Set (OneSidedMarkovSpace T)} (hC : IsCylinderOfLength T n C) (hnr : n ≤ r)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mLim : ProbabilityMeasure (OneSidedMarkovSpace T)} (hmLim : Tendsto m_eq atTop (𝓝 mLim)) :
    IsAlgebraic ℚ ((mLim : Measure (OneSidedMarkovSpace T)).real C) ∧
      (minpoly ℚ ((mLim : Measure (OneSidedMarkovSpace T)).real C)).natDegree ≤
        {D : Set (OneSidedMarkovSpace T) | IsCylinderOfLength T (r - 1) D}.ncard := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact isAlgebraic_and_natDegree_minpoly_le_of_cylinder
    (isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive hprim) hr hf hC hnr hm_eq hmLim

end Primitive

end MainCorollary

/-! ### 5. Non-Degenerate Intended-Domain Witness on the Golden-Mean Shift -/

section GoldenMeanWitness

private def goldenMeanZeroSeq : OneSidedMarkovSpace GoldenMeanRel :=
  ⟨fun _ ↦ 0, fun _ ⟨h, _⟩ ↦ Fin.zero_ne_one h⟩

private def goldenMeanOneZeroSeq : OneSidedMarkovSpace GoldenMeanRel :=
  ⟨fun k ↦ if k = 0 then 1 else 0, fun k ↦ by
    rw [goldenMeanRel_iff]; rintro ⟨_, hk1⟩; dsimp only at hk1
    rw [ite_eq_right (Nat.succ_ne_zero k)] at hk1; exact Fin.zero_ne_one hk1⟩

/-- Nontriviality of the one-sided golden-mean shift `OneSidedMarkovSpace GoldenMeanRel`, witnessed
by the constant-`0` sequence and `1000...`. -/
instance instNontrivialOneSidedMarkovSpaceGoldenMeanRel :
    Nontrivial (OneSidedMarkovSpace GoldenMeanRel) :=
  ⟨goldenMeanZeroSeq, goldenMeanOneZeroSeq,
    fun heq ↦ Fin.zero_ne_one (congrFun (congrArg Subtype.val heq) 0)⟩

/-- Concrete non-degenerate intended-domain witness on `GoldenMeanRel : Fin 2 → Fin 2 → Prop`: the
subshift forbids `(1, 1)`, is nonempty and topologically mixing, and for the non-constant locally
constant potential `f₀(x) = 1_{[0]}(x)` and cylinder `C₀ = [0]`, the unique equilibrium measures
`m_{t f₀}` converge weakly-$*$ to an `f₀`-extremal limit `mLim` whose value on `C₀` is algebraic
over `ℚ` of minimal-polynomial degree at most `2`. -/
theorem goldenMeanRel_bremont_witness :
    let f₀ : OneSidedMarkovSpace GoldenMeanRel → ℝ := fun x ↦ if x.1 0 = 0 then (1 : ℝ) else 0
    let C₀ : Set (OneSidedMarkovSpace GoldenMeanRel) :=
      oneSidedCylinder GoldenMeanRel (fun _ : Fin 1 ↦ (0 : Fin 2))
    ¬ GoldenMeanRel 1 1 ∧
      IsTopologicallyMixing (oneSidedMarkovShift GoldenMeanRel) ∧
      Nonempty (OneSidedMarkovSpace GoldenMeanRel) ∧
      (∃ x y : OneSidedMarkovSpace GoldenMeanRel, f₀ x ≠ f₀ y) ∧
      IsLocallyConstantAtLevel GoldenMeanRel 2 f₀ ∧
      IsCylinderOfLength GoldenMeanRel 1 C₀ ∧
      ∃ (m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace GoldenMeanRel))
        (mLim : ProbabilityMeasure (OneSidedMarkovSpace GoldenMeanRel)),
        (∀ t : ℝ, IsEquilibriumMeasure GoldenMeanRel (t • f₀) (m_eq t)) ∧
        Tendsto m_eq atTop (𝓝 mLim) ∧
        IsExtremalMeasure GoldenMeanRel f₀ mLim ∧
        IsAlgebraic ℚ ((mLim : Measure _).real C₀) ∧
        (minpoly ℚ ((mLim : Measure _).real C₀)).natDegree ≤ 2 := by
  intro f₀ C₀
  have hmix : IsTopologicallyMixing (oneSidedMarkovShift GoldenMeanRel) :=
    isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive
      isPrimitive_transitionMatrix_goldenMeanRel
  have hnonconst : ∃ x y : OneSidedMarkovSpace GoldenMeanRel, f₀ x ≠ f₀ y :=
    ⟨goldenMeanZeroSeq, goldenMeanOneZeroSeq,
      by simp [f₀, goldenMeanZeroSeq, goldenMeanOneZeroSeq]⟩
  have hf₀_lvl : IsLocallyConstantAtLevel GoldenMeanRel 2 f₀ :=
    fun x y hxy ↦ by dsimp only [f₀]; rw [hxy 0 (by omega)]
  have hf₀_lc : IsLocallyConstantPotential GoldenMeanRel f₀ := ⟨2, hf₀_lvl⟩
  have hC₀_len : IsCylinderOfLength GoldenMeanRel 1 C₀ :=
    ⟨le_rfl, fun _ : Fin 1 ↦ 0, ⟨goldenMeanZeroSeq, fun _ ↦ rfl⟩, rfl⟩
  let m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace GoldenMeanRel) :=
    fun t ↦ mixingEquilibriumMeasure hmix (hf₀_lc.smul t)
  have hm_eq : ∀ t : ℝ, IsEquilibriumMeasure GoldenMeanRel (t • f₀) (m_eq t) :=
    fun t ↦ isEquilibriumMeasure_mixingEquilibriumMeasure hmix (hf₀_lc.smul t)
  obtain ⟨mLim, hmLim⟩ := tendsto_equilibriumMeasure_atTop hmix hf₀_lc hm_eq
  have hext : IsExtremalMeasure GoldenMeanRel f₀ mLim :=
    isExtremalMeasure_limit_equilibriumMeasure hmix hf₀_lc hm_eq hmLim
  obtain ⟨halg, hdeg⟩ := isAlgebraic_and_natDegree_minpoly_le_of_cylinder hmix
    (by omega : 2 ≤ 2) hf₀_lvl hC₀_len (by omega : 1 ≤ 2) hm_eq hmLim
  have hncard_le :
      {D : Set (OneSidedMarkovSpace GoldenMeanRel) |
        IsCylinderOfLength GoldenMeanRel (2 - 1) D}.ncard ≤ 2 := by
    rw [show 2 - 1 = 1 from rfl, ← card_admissibleWord_eq_ncard_cylinders GoldenMeanRel le_rfl]
    refine (Fintype.card_le_of_injective (fun u : AdmissibleWord GoldenMeanRel 1 ↦ u.1 0) ?_).trans
      (by simp)
    exact fun u v huv ↦ AdmissibleWord.ext (funext fun j ↦ by rw [Subsingleton.elim j 0]; exact huv)
  exact ⟨by simp, hmix, inferInstance, hnonconst, hf₀_lvl, hC₀_len, m_eq, mLim, hm_eq, hmLim,
    hext, halg, hdeg.trans hncard_le⟩

end GoldenMeanWitness

end Papers.arxiv_2610_19990
