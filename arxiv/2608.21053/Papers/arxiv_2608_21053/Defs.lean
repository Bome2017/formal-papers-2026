module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.Complex.ProjectiveSpace
public import PaperLib.Topology.GeometricManifolds.HopfManifold
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.EReal.Basic
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Geometry.Manifold.SMulGroupoid

/-!
# Canonical Carriers and Operators for `arXiv:2608.21053`

Shared manifold carriers, elliptic fibration, fiber derivatives, `dd^c`, and upper volume for
Mingchen Xia and Kewei Zhang, *"A counterexample to the bounded mass property"*
(`arXiv:2608.21053`).

## Main declarations

- `HopfThreefold`, `hopfProjMap`, `hopfProjPlane`: the compact Hopf threefold
  `X = (ℂ³ \ {0}) / ⟨z ↦ e⁻¹ z⟩` and its elliptic fibration `π : X → ℙ²`.
- `contMDiffAt_punctured_iff`, `contMDiff_puncturedVal`: smoothness criteria on `PuncturedNormed`.
- `ellipticLattice`, `EllipticFiber`, `ellipticProj`, `dAE`: the elliptic fiber
  `E = ℂ / (ℤ + 2π i ℤ)` and its normalized Haar area form `dA_E`.
- `realHalfDCForm`, `ddCForm`, `muCoord`, `QOp`: the `dd^c = i ∂ ∂̄` operator, the radial weight
  `μ(x) = e^x / (1 + e^x)`, and the positivity operator `Q[V]`.
- `upperVolume`, `HasBoundedMassProperty`: the upper Monge–Ampère volume and bounded mass
  property on compact complex manifolds.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §§1–2:
  `\eqref{eq:upper-volume}`, `\eqref{eq:def-dA}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Projectivization Set TauCeti TauCeti.SmoothForm
open scoped ComplexConjugate ContDiff LinearAlgebra.Projectivization Manifold Topology
open scoped TauCeti.ComplexManifold

namespace Papers.arxiv_2608_21053

private lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 :=
  Real.one_lt_exp_iff.mpr one_pos

/-! ### 1. Complex-Manifold Structure on the Hopf Threefold -/

/-- The compact Hopf threefold `X = (ℂ³ \ {0}) / ⟨z ↦ e⁻¹ z⟩`. -/
abbrev HopfThreefold : Type :=
  HopfManifold (Fin 3 → ℂ) (Real.exp 1) (Real.one_lt_exp_iff.mpr one_pos)

/-- Canonical quotient covering projection `ℂ³ \ {0} → HopfThreefold`. -/
abbrev hopfProjMap : PuncturedNormed (Fin 3 → ℂ) → HopfThreefold :=
  hopfProj (Fin 3 → ℂ) (Real.one_lt_exp_iff.mpr one_pos)

/-- Smooth complex-manifold structure on `PuncturedNormed V` as an open subset of `V`. -/
scoped instance instIsManifoldComplexPunctured {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] : IsManifold 𝓘(ℂ, V) ∞ (PuncturedNormed V) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, V) ∞ (PuncturedNormed V) ?_
  intro e e' he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := he'
  refine (contDiffOn_id (𝕜 := ℂ) (E := V)).congr fun y hy ↦ ?_
  have hy1 : y ≠ 0 := by simpa using hy.1.1
  obtain ⟨u, rfl⟩ : ∃ u : PuncturedNormed V, u.1 = y := ⟨⟨y, hy1⟩, rfl⟩
  change (chartAt V q ((chartAt V p).symm u.1)) = u.1
  rw [PuncturedNormed.chartAt_symm_apply, PuncturedNormed.chartAt_apply]

/-- A self-map of `PuncturedNormed V` is `C^∞` at `z` iff it is continuous at `z` and its
underlying `V`-valued map is `C^∞` at `z`. -/
theorem contMDiffAt_punctured_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {f : PuncturedNormed V → PuncturedNormed V} {z : PuncturedNormed V} :
    ContMDiffAt 𝓘(𝕜, V) 𝓘(𝕜, V) ∞ f z ↔
      ContinuousAt f z ∧ ContMDiffAt 𝓘(𝕜, V) 𝓘(𝕜, V) ∞ (fun y ↦ (f y).1) z := by
  rw [contMDiffAt_iff_target]
  have heq : ⇑(extChartAt 𝓘(𝕜, V) (f z)) = (Subtype.val : PuncturedNormed V → V) :=
    funext fun y ↦ by simp [extChartAt, PuncturedNormed.chartAt_apply]
  rw [heq]; rfl

/-- The inclusion `Subtype.val : PuncturedNormed V → V` is `C^∞` at every point `z`. -/
theorem contMDiff_puncturedVal (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (z : PuncturedNormed V) :
    ContMDiffAt 𝓘(𝕜, V) 𝓘(𝕜, V) ∞ (Subtype.val : PuncturedNormed V → V) z := by
  rw [contMDiffAt_iff_source]
  refine (((contDiffOn_id (𝕜 := 𝕜) (E := V)).contMDiffOn.contMDiffAt
    (isOpen_compl_singleton.mem_nhds z.2)).contMDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds z.2)] with y hy
    obtain ⟨u, rfl⟩ : ∃ u : PuncturedNormed V, u.1 = y := ⟨⟨y, hy⟩, rfl⟩
    exact congrArg Subtype.val (PuncturedNormed.chartAt_symm_apply z u)
  · exact congrArg Subtype.val (PuncturedNormed.chartAt_symm_apply z z)

/-- Smooth complex-manifold structure on `HopfThreefold` inherited from `posHomothetySubgroup`. -/
scoped instance instIsManifoldComplexHopf :
    IsManifold 𝓘(ℂ, Fin 3 → ℂ) ∞ HopfThreefold := by
  let _ : ContMDiffConstSMul 𝓘(ℂ, Fin 3 → ℂ) ∞ (posHomothetySubgroup (Fin 3 → ℂ))
      (Fin 3 → ℂ) := ⟨fun g ↦ by
    have hsm : (fun v : Fin 3 → ℂ ↦ g • v) =
        fun v ↦ (g.1.scale : ℂ) • v + g.1.transVec := by
      ext v j
      have hlin := mem_posHomothetySubgroup_iff.mp g.2
      change (g.1.scale • g.1.linearIsom v + g.1.transVec) j = _
      rw [hlin]
      simp [Complex.real_smul]
    rw [hsm]
    exact (((contDiff_const (𝕜 := ℂ) (c := (g.1.scale : ℂ))).smul contDiff_id).add
      (contDiff_const (𝕜 := ℂ) (c := g.1.transVec))).contMDiff⟩
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin 3 → ℂ) ∞ HopfThreefold fun e e' he he' ↦ ?_
  have hmem := (inferInstance : HasGroupoid HopfThreefold
    (smulGroupoid (posHomothetySubgroup (Fin 3 → ℂ)) (Fin 3 → ℂ))).compatible he he'
  simpa [contMDiffOn_iff_contDiffOn] using
    (contMDiffOn_of_mem_smulGroupoid (I := 𝓘(ℂ, Fin 3 → ℂ)) (n := ∞) hmem)

private theorem hopf_deck_holomorphic (z w : PuncturedNormed (Fin 3 → ℂ))
    (h : hopfProjMap z = hopfProjMap w) :
    ∃ φ : PuncturedNormed (Fin 3 → ℂ) → PuncturedNormed (Fin 3 → ℂ),
      ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ φ z ∧ φ z = w ∧
        hopfProjMap ∘ φ =ᶠ[𝓝 z] hopfProjMap := by
  obtain ⟨n, hn⟩ := (hopfProj_eq_iff one_lt_exp_one).mp h.symm
  refine ⟨hopfDilationHomeomorph (Fin 3 → ℂ) one_lt_exp_one n, ?_, ?_, ?_⟩
  · refine contMDiffAt_punctured_iff.mpr ⟨(hopfDilationHomeomorph _ _ n).continuous.continuousAt,
      ?_⟩
    have hcd : ContDiff ℂ ∞ (fun x : Fin 3 → ℂ ↦ ((Real.exp 1 ^ n : ℝ) : ℂ) • x) :=
      (contDiff_const (𝕜 := ℂ) (c := ((Real.exp 1 ^ n : ℝ) : ℂ))).smul contDiff_id
    refine (hcd.contDiffAt.contMDiffAt.comp z (contMDiff_puncturedVal ℂ z)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ ?_)
    ext j
    simp only [hopfDilationHomeomorph_coe_apply, Function.comp_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
  · exact Subtype.ext hn.symm
  · exact Eventually.of_forall fun v ↦ hopfProj_dilation one_lt_exp_one n v

/-- The Hopf orbit projection `ℂ³ \ {0} → HopfThreefold` is a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_hopfProjMap :
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ hopfProjMap :=
  (isLocalHomeomorph_hopfProj (V := Fin 3 → ℂ) one_lt_exp_one)
    |>.isLocalDiffeomorph_chartedSpaceOfRightInverse
      (hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one).hasRightInverse.choose_spec
      hopf_deck_holomorphic

/-- Real smoothness of `hopfProjMap`. -/
theorem contMDiff_hopfProjMap_real :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ hopfProjMap :=
  (isLocalDiffeomorph_hopfProjMap.restrictScalars ℝ).contMDiff

/-- Canonical complex orientation on `HopfThreefold` indexed by `Fin 6`. -/
def hopfOrientation : Manifold.Orientation 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold (Fin 6) :=
  (complexManifoldOrientation (Fin 3 → ℂ) HopfThreefold).reindex
    (finCongr (by simp))

/-- Definitional formula for `hopfOrientation`. -/
theorem hopfOrientation_def :
    hopfOrientation = (complexManifoldOrientation (Fin 3 → ℂ) HopfThreefold).reindex
      (finCongr (by simp)) := by
  rw [hopfOrientation]

/-- Canonical orientation on `ℙ ℂ (Fin 3 → ℂ)` indexed by `Fin 4`. -/
def projectiveOrientation :
    Manifold.Orientation 𝓘(ℝ, Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ)) (Fin 4) :=
  fubiniStudyOrientation 2

/-- Definitional formula for `projectiveOrientation`. -/
theorem projectiveOrientation_def :
    projectiveOrientation = fubiniStudyOrientation 2 := by
  rw [projectiveOrientation]

/-! ### 2. The Elliptic Fibration `π : X → ℙ²` and Fiber `E` -/

private def hopfProjPlaneCone (v : PuncturedNormed (Fin 3 → ℂ)) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ v.1 v.2

/-- The elliptic fibration `π : HopfThreefold → ℙ ℂ (Fin 3 → ℂ)`. -/
def hopfProjPlane : HopfThreefold → ℙ ℂ (Fin 3 → ℂ) :=
  Quotient.lift hopfProjPlaneCone fun v₁ v₂ ⟨⟨_, ⟨m, rfl⟩⟩, hv⟩ ↦ by
    have hsm : ((Real.exp 1 ^ m.toAdd : ℝ) : ℂ) • v₂.1 = v₁.1 := by
      ext j
      have hj := congrFun (congrArg Subtype.val hv) j
      change (Real.exp 1 ^ m.toAdd : ℝ) • v₂.1 j = v₁.1 j at hj
      simpa only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] using hj
    rw [hopfProjPlaneCone, hopfProjPlaneCone, Projectivization.mk_eq_mk_iff']
    exact ⟨((Real.exp 1 ^ m.toAdd : ℝ) : ℂ), hsm⟩

/-- Action of `hopfProjPlane` on a punctured vector `v`. -/
@[simp, grind =]
theorem hopfProjPlane_hopfProjMap (v : PuncturedNormed (Fin 3 → ℂ)) :
    hopfProjPlane (hopfProjMap v) = Projectivization.mk ℂ v.1 v.2 := by
  rw [hopfProjPlane]; rfl

/-- Holomorphic smoothness of `hopfProjPlane : HopfThreefold → ℙ²`. -/
theorem contMDiff_hopfProjPlane :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ hopfProjPlane := by
  rw [← isLocalDiffeomorph_hopfProjMap.contMDiff_comp_iff
    (hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one) le_rfl]
  intro v
  have hmk : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞
      (fun w : Fin 3 → ℂ ↦ if hw : w ≠ 0 then Projectivization.mk ℂ w hw
        else fubiniStudyBasepoint 2) v.1 := by
    have hopen : IsOpen {w : Fin 3 → ℂ | w ≠ 0} := isOpen_ne
    have hcd : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞
        (fun w : Fin 3 → ℂ ↦ if hw : w ≠ 0 then Projectivization.mk ℂ w hw
          else fubiniStudyBasepoint 2) {w : Fin 3 → ℂ | w ≠ 0} := by
      intro w hw
      obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen (Projectivization.mk ℂ w hw)
      have hwi : w i ≠ 0 := (Projectivization.mk_mem_affineOpen_iff i w hw).mp hi
      have hchart : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞
          (fun u : Fin 3 → ℂ ↦ (affineChart (K := ℂ) i).symm (fun j ↦ u (i.succAbove j) / u i))
          w := by
        refine (contMDiff_affineChart_symm (𝕜 := ℂ) i ∞ _).comp w ?_
        refine contMDiffAt_pi_module_iff.mpr fun j ↦ ?_
        exact ((contDiffAt_apply ℂ (fun _ : Fin 3 ↦ ℂ) (i.succAbove j) w).div
          (contDiffAt_apply ℂ (fun _ : Fin 3 ↦ ℂ) i w) hwi).contMDiffAt
      refine hchart.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((continuous_apply i).continuousAt.preimage_mem_nhds
          (isOpen_ne.mem_nhds hwi))] with u hu
        have hu0 : u ≠ 0 := fun h0 ↦ hu (by simp [h0])
        split_ifs
        rw [affineChart_symm_apply, Projectivization.mk_eq_mk_iff']
        refine ⟨u i, ?_⟩
        ext k
        induction k using i.succAboveCases with
        | x => simp
        | p j => simp [mul_div_cancel₀ _ hu]
      · split_ifs with h
        · rw [affineChart_symm_apply, Projectivization.mk_eq_mk_iff']
          refine ⟨w i, ?_⟩
          ext k
          induction k using i.succAboveCases with
          | x => simp
          | p j => simp [mul_div_cancel₀ _ hwi]
        · exact absurd hw h
    exact hcd.contMDiffAt (hopen.mem_nhds v.2)
  refine (hmk.comp v (contMDiff_puncturedVal ℂ v)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply, hopfProjPlane_hopfProjMap]
  split_ifs with h
  · rfl
  · exact absurd u.2 h

/-- Real smoothness of `hopfProjPlane : HopfThreefold → ℙ²`. -/
theorem contMDiff_hopfProjPlane_real :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ hopfProjPlane := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    contMDiff_hopfProjPlane.restrictScalars ℝ

/-- The elliptic period lattice `Λ = ℤ + 2π i ℤ ⊆ ℂ`. -/
def ellipticLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ {(1 : ℂ), (2 * Real.pi) * Complex.I}

/-- Definitional formula for `ellipticLattice`. -/
theorem ellipticLattice_def :
    ellipticLattice = Submodule.span ℤ {(1 : ℂ), (2 * Real.pi) * Complex.I} := by
  rw [ellipticLattice]

/-- Membership criterion for `ellipticLattice = ℤ + 2π i ℤ`. -/
@[simp, grind =]
theorem mem_ellipticLattice_iff (z : ℂ) :
    z ∈ ellipticLattice ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [ellipticLattice_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp [zsmul_eq_mul]⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp [zsmul_eq_mul]⟩

private def ellipticPeriodBasis : Module.Basis (Fin 2) ℝ ℂ :=
  Module.Basis.ofEquivFun
    { toFun := fun z i ↦ if i = 0 then z.re else z.im / (2 * Real.pi)
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun r z ↦ by ext i; fin_cases i <;> simp [mul_div_assoc]
      invFun := fun f ↦ ⟨f 0, 2 * Real.pi * f 1⟩
      left_inv := fun z ↦ Complex.ext rfl (by simp [mul_div_cancel₀ _ Real.two_pi_pos.ne'])
      right_inv := fun f ↦ by
        ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] }

private lemma ellipticPeriodBasis_zero : ellipticPeriodBasis 0 = 1 := by
  apply Complex.ext <;> simp [ellipticPeriodBasis]

private lemma ellipticPeriodBasis_one : ellipticPeriodBasis 1 = (2 * Real.pi) * Complex.I := by
  apply Complex.ext <;> simp [ellipticPeriodBasis]

private lemma ellipticLattice_eq_span_basis :
    ellipticLattice = Submodule.span ℤ (Set.range ellipticPeriodBasis) := by
  rw [ellipticLattice_def]; congr 1; ext z
  simp [Fin.exists_fin_two, ellipticPeriodBasis_zero, ellipticPeriodBasis_one, eq_comm]

/-- `ellipticLattice` is a discrete subgroup of `ℂ`. -/
scoped instance instDiscreteTopologyEllipticLattice : DiscreteTopology ellipticLattice := by
  rw [ellipticLattice_eq_span_basis]; infer_instance

/-- `ellipticLattice` is a full-rank `ℤ`-lattice in `ℂ`. -/
scoped instance instIsZLatticeEllipticLattice : IsZLattice ℝ ellipticLattice :=
  ⟨by rw [ellipticLattice_eq_span_basis]; exact IsZLattice.span_top⟩

/-- The elliptic curve fiber `E = ℂ / (ℤ + 2π i ℤ)`. -/
abbrev EllipticFiber : Type :=
  AddAction.orbitRel.Quotient ellipticLattice ℂ

/-- Canonical quotient map `ℂ → EllipticFiber`. -/
abbrev ellipticProj : ℂ → EllipticFiber :=
  Quotient.mk (AddAction.orbitRel ellipticLattice ℂ)

/-- Compactness of `EllipticFiber`. -/
scoped instance instCompactSpaceEllipticFiber : CompactSpace EllipticFiber :=
  Submodule.instCompactSpaceOrbitRelQuotient ellipticLattice

/-- Hausdorffness of `EllipticFiber`. -/
scoped instance instT2SpaceEllipticFiber : T2Space EllipticFiber :=
  inferInstance

/-- Connectedness of `EllipticFiber`. -/
scoped instance instConnectedSpaceEllipticFiber : ConnectedSpace EllipticFiber :=
  inferInstance

/-- Nontriviality of `EllipticFiber`. -/
scoped instance instNontrivialEllipticFiber : Nontrivial EllipticFiber := by
  refine ⟨⟨ellipticProj 0, ellipticProj (1 / 2), fun h ↦ ?_⟩⟩
  obtain ⟨l, hl⟩ := Quotient.exact h
  have hl' : (l : ℂ) + 1 / 2 = 0 := hl
  obtain ⟨m, n, hmn⟩ := (mem_ellipticLattice_iff l.1).mp l.2
  have hre : (m : ℝ) + 1 / 2 = 0 := by
    have h1 := congrArg Complex.re hl'
    rw [hmn] at h1
    simpa using h1
  have h2m : (2 : ℤ) * m + 1 = 0 := by
    have hmul : ((2 * m + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective hmul
  omega

/-- Canonical complex orientation on `EllipticFiber` indexed by `Fin 2`. -/
def ellipticOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) EllipticFiber (Fin 2) :=
  (complexManifoldOrientation ℂ EllipticFiber).reindex
    (finCongr (by simp))

/-- Definitional formula for `ellipticOrientation`. -/
theorem ellipticOrientation_def :
    ellipticOrientation = (complexManifoldOrientation ℂ EllipticFiber).reindex
      (finCongr (by simp)) := by
  rw [ellipticOrientation]

/-- Holomorphic local diffeomorphism property of `ellipticProj : ℂ → EllipticFiber`. -/
theorem isLocalDiffeomorph_ellipticProj :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ ellipticProj :=
  TauCeti.isLocalDiffeomorph_addQuotientMk

private def ellipticToUnitTorusFun : EllipticFiber → UnitAddCircle × UnitAddCircle :=
  Quotient.lift
    (fun z : ℂ ↦ ((z.re : UnitAddCircle), ((z.im / (2 * Real.pi)) : UnitAddCircle)))
    fun z₁ z₂ ⟨l, hl⟩ ↦ by
      have hl' : (l : ℂ) + z₂ = z₁ := hl
      obtain ⟨m, n, hmn⟩ := (mem_ellipticLattice_iff l.1).mp l.2
      have hre : z₁.re = z₂.re + m := by
        have h := congrArg Complex.re hl'
        rw [hmn] at h
        have h' : (m : ℝ) + z₂.re = z₁.re := by simpa using h
        linarith
      have him : z₁.im / (2 * Real.pi) = z₂.im / (2 * Real.pi) + n := by
        have h := congrArg Complex.im hl'
        rw [hmn] at h
        have h' : (n : ℝ) * (2 * Real.pi) + z₂.im = z₁.im := by simpa using h
        have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        field_simp; linarith
      have hm : ((m : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
      have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩
      ext1 <;> simp only [hre, him, AddCircle.coe_add, hm, hn, add_zero]

private lemma ellipticToUnitTorusFun_bijective : Function.Bijective ellipticToUnitTorusFun := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
  · induction x₁ using Quotient.inductionOn with | h z₁ =>
    induction x₂ using Quotient.inductionOn with | h z₂ =>
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [ellipticToUnitTorusFun, Quotient.lift_mk] at h1 h2
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h1)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h2)
    have hmem : z₁ - z₂ ∈ ellipticLattice := by
      rw [mem_ellipticLattice_iff]
      refine ⟨-m, -n, Complex.ext ?_ ?_⟩
      · have : -z₁.re + z₂.re = (m : ℝ) := by simpa [eq_comm] using hm
        simp; linarith
      · have : -(z₁.im / (2 * Real.pi)) + z₂.im / (2 * Real.pi) = (n : ℝ) := by
          simpa [eq_comm] using hn
        have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        simp
        field_simp at this ⊢; linarith
    exact Quotient.sound ⟨⟨z₁ - z₂, hmem⟩, by change (z₁ - z₂) + z₂ = z₁; ring⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨ellipticProj (x + (2 * Real.pi * y) * Complex.I), ?_⟩
    rw [show ellipticToUnitTorusFun (ellipticProj ((x : ℂ) + (2 * Real.pi * y) * Complex.I)) =
      (((((x : ℂ) + (2 * Real.pi * y) * Complex.I).re : ℝ) : UnitAddCircle),
        (((((x : ℂ) + (2 * Real.pi * y) * Complex.I).im / (2 * Real.pi) : ℝ) : UnitAddCircle)))
      from rfl]
    simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

private lemma ellipticToUnitTorusFun_ellipticProj (z : ℂ) :
    ellipticToUnitTorusFun (ellipticProj z) =
      ((z.re : UnitAddCircle), ((z.im / (2 * Real.pi)) : UnitAddCircle)) :=
  rfl

/-- Real diffeomorphism `EllipticFiber ≃ₘ^∞ UnitAddCircle × UnitAddCircle`
(sending `[a + 2π i s]` to `([a], [s])`). -/
def ellipticFiberDiffeomorphUnitTorus :
    EllipticFiber ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ UnitAddCircle × UnitAddCircle :=
  let e := Equiv.ofBijective ellipticToUnitTorusFun ellipticToUnitTorusFun_bijective
  { toEquiv := e
    contMDiff_toFun := by
      rw [← (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff_comp_iff
        Quotient.mk_surjective le_rfl]
      change ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun z : ℂ ↦ ((z.re : UnitAddCircle), ((z.im / (2 * Real.pi)) : UnitAddCircle)))
      exact ((AddCircle.contMDiff_coe 1 ∞).comp Complex.reCLM.contDiff.contMDiff).prodMk
        ((AddCircle.contMDiff_coe 1 ∞).comp ((Complex.imCLM.contDiff.div_const _).contMDiff))
    contMDiff_invFun := by
      rw [← (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff_comp_iff
        (AddCircle.prodMap_coe_surjective 1 1) le_rfl]
      have hcomp : e.symm ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) =
          fun p : ℝ × ℝ ↦
            ellipticProj ((p.1 : ℂ) + ((2 * Real.pi * p.2 : ℝ) : ℂ) * Complex.I) := by
        funext ⟨x, y⟩
        apply e.injective
        rw [Function.comp_apply, Prod.map_apply, Equiv.apply_symm_apply]
        change ((x : UnitAddCircle), (y : UnitAddCircle)) =
          ellipticToUnitTorusFun
            (ellipticProj ((x : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I))
        rw [ellipticToUnitTorusFun_ellipticProj]
        simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      rw [hcomp]
      have hcd : ContDiff ℝ ∞
          (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + ((2 * Real.pi * p.2 : ℝ) : ℂ) * Complex.I) :=
        (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)
      exact (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff.comp hcd.contMDiff }

/-- Evaluating `ellipticFiberDiffeomorphUnitTorus` at `ellipticProj z`. -/
@[simp, grind =]
theorem ellipticFiberDiffeomorphUnitTorus_ellipticProj (z : ℂ) :
    ellipticFiberDiffeomorphUnitTorus (ellipticProj z) =
      ((z.re : UnitAddCircle), ((z.im / (2 * Real.pi)) : UnitAddCircle)) := by
  rw [ellipticFiberDiffeomorphUnitTorus]; rfl

private lemma exists_dAE :
    ∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ) EllipticFiber,
      mpullback ellipticProj
          (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff σ =
        (2 * Real.pi)⁻¹ • complexPlaneKahlerForm := by
  have hqR := (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ)
  refine (hqR.exists_smoothForm_mpullback_eq_iff Quotient.mk_surjective
    (σ := fun (a : ellipticLattice) (z : ℂ) ↦ a +ᵥ z)
    (fun a ↦ (contDiff_const.add contDiff_id).contMDiff)
    (fun a ↦ funext fun z ↦ Quotient.sound ⟨a, rfl⟩)
    (fun x y hxy ↦ Or.inr (by obtain ⟨a, rfl⟩ := Quotient.exact hxy; exact ⟨-a, by simp⟩))).mpr
    fun a ↦ SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  have ha (w : TangentSpace 𝓘(ℝ, ℂ) z) :
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z w : ℂ) = w :=
    DFunLike.congr_fun (((hasFDerivAt_id z).const_add (a : ℂ)).hasMFDerivAt :
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z (ContinuousLinearMap.id ℝ ℂ)).mfderiv w
  rw [eval₂_mpullback, eval₂_smul, eval₂_smul, smul_eq_mul, smul_eq_mul,
    complexPlaneKahlerForm_eval₂, complexPlaneKahlerForm_eval₂]
  change (2 * Real.pi)⁻¹ * ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z u).re *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z v).im -
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z u).im *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a +ᵥ · : ℂ → ℂ) z v).re) =
    (2 * Real.pi)⁻¹ * (u.re * v.im - u.im * v.re)
  rw [ha u, ha v]

/-- Normalized Haar area form `dA_E = (i / 4π) dw ∧ dw̄` on `EllipticFiber`. -/
def dAE : SmoothTwoForm 𝓘(ℝ, ℂ) EllipticFiber :=
  Classical.choose exists_dAE

/-- Pullback of `dAE` to `ℂ` equals `(2π)⁻¹ • complexPlaneKahlerForm`. -/
@[simp, grind =]
theorem mpullback_ellipticProj_dAE :
    mpullback ellipticProj
        (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff dAE =
      (2 * Real.pi)⁻¹ • complexPlaneKahlerForm :=
  Classical.choose_spec exists_dAE

/-- Evaluation of `dAE` on tangent vectors in `ℂ` (identifying `T_{[z]} E ≃ ℂ`). -/
theorem dAE_eval₂ (z : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    dAE.eval₂ (ellipticProj z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj z u)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj z v) =
      (2 * Real.pi)⁻¹ * (u.re * v.im - u.im * v.re) := by
  have h := congrArg (fun σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ ↦ σ.eval₂ z u v) mpullback_ellipticProj_dAE
  rw [eval₂_mpullback, eval₂_smul, smul_eq_mul, complexPlaneKahlerForm_eval₂] at h
  exact h

/-! ### 3. Higher-Degree `dd^c`, Positivity Operator, and Upper Volume -/

/-- Real half-`d^c` operator `(1/2) Re (d^c (ι_ℂ η))` on smooth real `k`-forms. -/
def realHalfDCForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℝ k) : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1) :=
  (2⁻¹ : ℝ) • mapCoeff Complex.reCLM
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).dC
      (mapCoeff Complex.ofRealCLM η))

/-- Real `dd^c = i ∂ ∂̄` operator on smooth real `k`-forms. -/
def ddCForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℝ k) : SmoothForm 𝓘(ℝ, E) M ℝ (k + 2) :=
  mextDerivₗ 𝓘(ℝ, E) (k + 1) (realHalfDCForm k η)

/-- Definitional formula for `realHalfDCForm`. -/
theorem realHalfDCForm_def {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realHalfDCForm k η = (2⁻¹ : ℝ) • mapCoeff Complex.reCLM
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dC
        (mapCoeff Complex.ofRealCLM η)) := by
  rw [realHalfDCForm]

/-- Definitional formula for `ddCForm`. -/
theorem ddCForm_def {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    ddCForm k η = mextDerivₗ 𝓘(ℝ, E) (k + 1) (realHalfDCForm k η) := by
  rw [ddCForm]

/-- On degree-`0` forms (`ofFunction φ`), `ddCForm 0 (ofFunction φ) = realIDelDelBar E φ`. -/
@[simp, grind =]
theorem ddCForm_ofFunction {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ddCForm 0 (ofFunction φ) = realIDelDelBar E φ := by
  rw [ddCForm_def, realHalfDCForm_def, realIDelDelBar_def, realHalfDC_def]

/-- Radial weight `μ(x) = e^x / (1 + e^x)` in `§2.3`. -/
def muCoord (x : ℝ) : ℝ :=
  Real.exp x / (1 + Real.exp x)

/-- Definitional formula for `muCoord`. -/
theorem muCoord_def (x : ℝ) : muCoord x = Real.exp x / (1 + Real.exp x) := by
  rw [muCoord]

/-- Strict bounds `0 < muCoord x < 1` for all `x : ℝ`. -/
theorem muCoord_pos (x : ℝ) : 0 < muCoord x :=
  div_pos (Real.exp_pos x) (by positivity)

/-- Upper bound `muCoord x < 1` for all `x : ℝ`. -/
theorem muCoord_lt_one (x : ℝ) : muCoord x < 1 := by
  rw [muCoord_def, div_lt_one (by positivity)]; linarith

/-- Derivative formula `deriv muCoord x = muCoord x * (1 - muCoord x)`. -/
theorem deriv_muCoord (x : ℝ) :
    deriv muCoord x = muCoord x * (1 - muCoord x) := by
  have hfn : muCoord = fun y ↦ Real.exp y / (1 + Real.exp y) := funext muCoord_def
  have hd : HasDerivAt muCoord (Real.exp x / (1 + Real.exp x) ^ 2) x := by
    rw [hfn]
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y ↦ 1 + Real.exp y) (Real.exp x) x := by
      simpa using h1.const_add (1 : ℝ)
    convert h1.div h2 (by positivity : 1 + Real.exp x ≠ 0) using 1
    ring
  rw [hd.deriv, muCoord_def]
  field_simp
  ring

/-- Real coordinate derivative `∂_a f` of a function `f : EllipticFiber → ℝ`. -/
def fiberDerivRe (f : EllipticFiber → ℝ) (w : EllipticFiber) : ℝ :=
  fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) 1

/-- Definitional formula for `fiberDerivRe`. -/
theorem fiberDerivRe_def (f : EllipticFiber → ℝ) (w : EllipticFiber) :
    fiberDerivRe f w = fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) 1 := by
  rw [fiberDerivRe]

/-- Imaginary coordinate derivative `∂_b f` of a function `f : EllipticFiber → ℝ`. -/
def fiberDerivIm (f : EllipticFiber → ℝ) (w : EllipticFiber) : ℝ :=
  fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) Complex.I

/-- Definitional formula for `fiberDerivIm`. -/
theorem fiberDerivIm_def (f : EllipticFiber → ℝ) (w : EllipticFiber) :
    fiberDerivIm f w = fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) Complex.I := by
  rw [fiberDerivIm]

/-- Complex fiber derivative `f_w = (1/2)(∂_a f - i ∂_b f)` on `EllipticFiber`. -/
def fiberDel (f : EllipticFiber → ℝ) (w : EllipticFiber) : ℂ :=
  (2⁻¹ : ℂ) * ((fiberDerivRe f w : ℂ) - Complex.I * (fiberDerivIm f w : ℂ))

/-- Definitional formula for `fiberDel`. -/
theorem fiberDel_def (f : EllipticFiber → ℝ) (w : EllipticFiber) :
    fiberDel f w = (2⁻¹ : ℂ) * ((fiberDerivRe f w : ℂ) - Complex.I * (fiberDerivIm f w : ℂ)) := by
  rw [fiberDel]

/-- Conjugate complex fiber derivative `f_{\bar w} = (1/2)(∂_a f + i ∂_b f)` on `EllipticFiber`. -/
def fiberDelBar (f : EllipticFiber → ℝ) (w : EllipticFiber) : ℂ :=
  (2⁻¹ : ℂ) * ((fiberDerivRe f w : ℂ) + Complex.I * (fiberDerivIm f w : ℂ))

/-- Definitional formula for `fiberDelBar`. -/
theorem fiberDelBar_def (f : EllipticFiber → ℝ) (w : EllipticFiber) :
    fiberDelBar f w =
      (2⁻¹ : ℂ) * ((fiberDerivRe f w : ℂ) + Complex.I * (fiberDerivIm f w : ℂ)) := by
  rw [fiberDelBar]

/-- Fiber complex Laplacian `f_{w\bar w} = (1/4)(∂_{aa} f + ∂_{bb} f)` on `EllipticFiber`. -/
def fiberLaplacian (f : EllipticFiber → ℝ) (w : EllipticFiber) : ℝ :=
  (4⁻¹ : ℝ) *
    (fderiv ℝ (fun z : ℂ ↦ fiberDerivRe f (ellipticProj z)) (Quotient.out w) 1 +
     fderiv ℝ (fun z : ℂ ↦ fiberDerivIm f (ellipticProj z)) (Quotient.out w) Complex.I)

/-- Definitional formula for `fiberLaplacian`. -/
theorem fiberLaplacian_def (f : EllipticFiber → ℝ) (w : EllipticFiber) :
    fiberLaplacian f w = (4⁻¹ : ℝ) *
      (fderiv ℝ (fun z : ℂ ↦ fiberDerivRe f (ellipticProj z)) (Quotient.out w) 1 +
       fderiv ℝ (fun z : ℂ ↦ fiberDerivIm f (ellipticProj z)) (Quotient.out w) Complex.I) := by
  rw [fiberLaplacian]

private lemma fderiv_comp_ellipticProj_out (g : EllipticFiber → ℝ) (z : ℂ) :
    fderiv ℝ (fun u : ℂ ↦ g (ellipticProj u)) (Quotient.out (ellipticProj z)) =
      fderiv ℝ (fun u : ℂ ↦ g (ellipticProj u)) z := by
  obtain ⟨a, ha⟩ := Quotient.exact (Quotient.out_eq (ellipticProj z))
  have hshift : z + (a : ℂ) = Quotient.out (ellipticProj z) := by
    have : (a : ℂ) +ᵥ z = Quotient.out (ellipticProj z) := ha
    change (a : ℂ) + z = Quotient.out (ellipticProj z) at this
    linear_combination this
  have hcomp : (fun u : ℂ ↦ g (ellipticProj (u + (a : ℂ)))) =
      fun u : ℂ ↦ g (ellipticProj u) := by
    ext u
    congr 1
    exact Quotient.sound ⟨a, add_comm (a : ℂ) u⟩
  have hf :=
    fderiv_comp_add_right (𝕜 := ℝ) (f := fun u : ℂ ↦ g (ellipticProj u)) (a : ℂ) (x := z)
  rw [hshift, hcomp] at hf
  exact hf.symm

/-- `fiberDerivRe f` evaluated at `ellipticProj z` uses `fderiv` at `z`. -/
@[simp, grind =]
theorem fiberDerivRe_ellipticProj (f : EllipticFiber → ℝ) (z : ℂ) :
    fiberDerivRe f (ellipticProj z) = fderiv ℝ (fun u : ℂ ↦ f (ellipticProj u)) z 1 := by
  rw [fiberDerivRe_def, fderiv_comp_ellipticProj_out]

/-- `fiberDerivIm f` evaluated at `ellipticProj z` uses `fderiv` at `z`. -/
@[simp, grind =]
theorem fiberDerivIm_ellipticProj (f : EllipticFiber → ℝ) (z : ℂ) :
    fiberDerivIm f (ellipticProj z) =
      fderiv ℝ (fun u : ℂ ↦ f (ellipticProj u)) z Complex.I := by
  rw [fiberDerivIm_def, fderiv_comp_ellipticProj_out]

/-- `fiberLaplacian f` evaluated at `ellipticProj z` uses `fderiv` directly at `z`. -/
@[simp, grind =]
theorem fiberLaplacian_ellipticProj (f : EllipticFiber → ℝ) (z : ℂ) :
    fiberLaplacian f (ellipticProj z) = (4⁻¹ : ℝ) *
      (fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u 1) z 1 +
       fderiv ℝ
         (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u Complex.I) z Complex.I) := by
  rw [fiberLaplacian_def]
  have h1 : (fun u : ℂ ↦ fiberDerivRe f (ellipticProj u)) =
      fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u 1 :=
    funext (fiberDerivRe_ellipticProj f)
  have h2 : (fun u : ℂ ↦ fiberDerivIm f (ellipticProj u)) =
      fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u Complex.I :=
    funext (fiberDerivIm_ellipticProj f)
  rw [fderiv_comp_ellipticProj_out, fderiv_comp_ellipticProj_out, h1, h2]

/-- The radial-fiber positivity expression
`Q[V](x, w) = V_{xx} + μ(x) - |μ(x) + V_{x \bar w}|² / (1 + V_{w \bar w})`
from `\eqref{eq:three-minors}`. -/
def QOp (V : ℝ → EllipticFiber → ℝ) (x : ℝ) (w : EllipticFiber) : ℝ :=
  deriv (fun s ↦ deriv (fun r ↦ V r w) s) x + muCoord x -
    ‖(muCoord x : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2 /
      (1 + fiberLaplacian (V x) w)

/-- Definitional formula for `QOp`. -/
theorem QOp_def (V : ℝ → EllipticFiber → ℝ) (x : ℝ) (w : EllipticFiber) :
    QOp V x w = deriv (fun s ↦ deriv (fun r ↦ V r w) s) x + muCoord x -
      ‖(muCoord x : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2 /
        (1 + fiberLaplacian (V x) w) := by
  rw [QOp]

/-- The upper Monge–Ampère volume `\overline{\mathrm{vol}}(\sigma)` in `\eqref{eq:upper-volume}`
on a compact complex manifold `M`, valued in `EReal` so unbounded mass sets yield `⊤`. -/
@[nolint unusedArguments]
def upperVolume {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] {n : ℕ} (hn : Module.finrank ℂ E = n)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) : EReal :=
  ⨆ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (_ : (σ.perturbedForm φ).IsHermitian E),
    (integralTopForm ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hn))) ((σ.perturbedForm φ).wedgePow n).1 : EReal)

/-- Definitional formula for `upperVolume`. -/
theorem upperVolume_def {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] {n : ℕ} (hn : Module.finrank ℂ E = n)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    upperVolume hn σ =
      ⨆ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (_ : (σ.perturbedForm φ).IsHermitian E),
        (integralTopForm ((complexManifoldOrientation E M).reindex
          (finCongr (congrArg (2 * ·) hn))) ((σ.perturbedForm φ).wedgePow n).1 : EReal) := by
  rw [upperVolume]

/-- A compact complex manifold `M` has the **bounded mass property** if `upperVolume hn σ < ⊤`
for every smooth Hermitian form `σ` on `M`. -/
def HasBoundedMassProperty (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] {n : ℕ} (hn : Module.finrank ℂ E = n) : Prop :=
  ∀ σ : SmoothTwoForm 𝓘(ℝ, E) M, σ.IsHermitian E → upperVolume hn σ < ⊤

/-- Definitional characterization of `HasBoundedMassProperty`. -/
theorem hasBoundedMassProperty_def (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] {n : ℕ} (hn : Module.finrank ℂ E = n) :
    HasBoundedMassProperty E M hn ↔
      ∀ σ : SmoothTwoForm 𝓘(ℝ, E) M, σ.IsHermitian E → upperVolume hn σ < ⊤ := by
  rw [HasBoundedMassProperty]

end Papers.arxiv_2608_21053

end
