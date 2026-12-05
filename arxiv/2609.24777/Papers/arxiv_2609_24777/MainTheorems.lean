module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Tâm Quang Trinh, "Free Immersions in
   Critical Dimension from Lie Groups", arXiv:2609.24777, https://arxiv.org/abs/2609.24777.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24777.LieRepresentations
public import Papers.arxiv_2609_24777.OsculatingDeterminant
public import Papers.arxiv_2609_24777.OsculatingFreeness
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Analysis.Quaternion.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Instances.Sphere
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Papers.arxiv_2609_24777.LieRepresentations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Main Theorems: Free Immersions of $P^3 \times S^1$ and $S^3 \times S^1$ into $\mathbb{R}^{14}$

Formalization of Theorem 1 (`\ref{thm:main}`) and Corollary 2 (`\ref{cor:main}`) of
Minh-Tâm Quang Trinh, *Free Immersions in Critical Dimension from Lie Groups*
(`arXiv:2609.24777v2`):
1. Diffeomorphisms $S^3 \simeq \mathrm{SU}(2)$ (`s3DiffeoSU2`), $P^3 \simeq \mathrm{SO}(3)$
   (`p3DiffeoSO3`), $S^1 = \mathbb{R}/2\pi\mathbb{Z} \simeq \mathrm{U}(1)$ (`s1DiffeoCircle`),
   and the smooth double cover $\varpi : \mathrm{SU}(2) \to \mathrm{SO}(3)$
   (`isLocalDiffeomorph_toSO3`).
2. The $14$-dimensional real representation $R = \rho_2 \oplus \rho_3 \oplus \mathbf{1}_2$ (`repR`)
   and smooth curve $v : S^1 \to \mathbb{R}^{14}$ (`curveV`).
3. Theorem 1 (`thm_main_*`) and Corollary 2 (`cor_main_*`): for all nonzero
   $a, b, \alpha, \beta, \gamma \in \mathbb{R}$, $F(g, z) = R(g) \cdot v(z)$ defines $C^\infty$
   free immersions on $\mathrm{SO}(3) \times S^1$, $P^3 \times S^1$, $\mathrm{SU}(2) \times S^1$,
   and $S^3 \times S^1$ with constant osculating determinant
   $-\frac{50625}{2} a b \alpha^4 \beta^6 \gamma^2 \neq 0$.

All declarations live in `namespace Papers.«arxiv-2609.24777»` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_24777

open Set Function Topology Filter Manifold Metric MvPolynomial
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

/-! ### 1. Canonical Manifold Carriers and Diffeomorphism Identifications -/

/-- The unit $3$-sphere $S^3 \subset \mathbb{R}^4$. -/
abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
/-- Real projective $3$-space $P^3 = S^3 / \{\pm 1\}$. -/
abbrev P3 := TauCeti.RealProjectiveSpace 3
/-- The circle $S^1 = \mathbb{R} / 2\pi\mathbb{Z}$. -/
abbrev S1 := AddCircle (2 * Real.pi)
/-- The $3$-dimensional special orthogonal group $\mathrm{SO}(3)$. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

local instance instFactFinrank4 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 3
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by positivity

/-- Homeomorphism identifying $S^1 = \mathbb{R} / 2\pi\mathbb{Z}$ with `Circle`. -/
def s1HomeoCircle : S1 ≃ₜ Circle := AddCircle.homeomorphCircle two_pi_ne_zero

/-- Smoothness of `AddCircle.toCircle : S1 → Circle`. -/
theorem contMDiff_s1ToCircle :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (AddCircle.toCircle (T := 2 * Real.pi)) := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : (AddCircle.toCircle (T := 2 * Real.pi)) ∘ ((↑) : ℝ → S1) = Circle.exp := by
    ext t; simp [AddCircle.toCircle_apply_mk]
  rw [hcomp]; exact contMDiff_circleExp

/-- Smooth diffeomorphism identifying $S^1 = \mathbb{R} / 2\pi\mathbb{Z}$ with `Circle`. -/
def s1DiffeoCircle : S1 ≃ₘ^∞⟮𝓘(ℝ), 𝓡 1⟯ Circle := by
  have hfn : (AddCircle.toCircle (T := 2 * Real.pi)) ∘ ((↑) : ℝ → S1) = Circle.exp := by
    ext s; simp [AddCircle.toCircle_apply_mk]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (AddCircle.toCircle (T := 2 * Real.pi)) := by
    intro x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hexp : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡 1) ∞ Circle.exp t :=
      TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv contMDiff_circleExp.contMDiffOn
        isOpen_univ (mem_univ t) BoundarylessManifold.isInteriorPoint (by decide)
        (TauCeti.injective_mfderiv_circleExp t) (by simp)
    exact (hfn ▸ hexp).of_comp_right (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞ t)
  have hbij : Function.Bijective (AddCircle.toCircle (T := 2 * Real.pi)) := by
    convert s1HomeoCircle.bijective
    exact funext fun x => (AddCircle.homeomorphCircle_apply two_pi_ne_zero x).symm
  exact hloc.diffeomorphOfBijective hbij

private lemma mem_unitary_quaternion_iff (q : ℍ[ℝ]) : q ∈ unitary ℍ[ℝ] ↔ ‖q‖ = 1 := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_eq_norm_mul_self]
  exact ⟨fun h => by have := norm_nonneg q; nlinarith, fun h => by simp [h]⟩

/-- Explicit bijection $S^3 \simeq \mathrm{SU}(2)$ via $\mathbb{R}^4 \simeq \mathbb{H}$. -/
@[expose] def s3EquivSU2 : S3 ≃ TauCeti.SU2 where
  toFun x := Quaternion.unitaryEquivSpecialUnitaryGroup
    ⟨Quaternion.linearIsometryEquivTuple.symm x.1, by
      rw [mem_unitary_quaternion_iff, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp x.2⟩
  invFun g :=
    ⟨Quaternion.linearIsometryEquivTuple
      ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm g : unitary ℍ[ℝ]) : ℍ[ℝ]), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact (mem_unitary_quaternion_iff _).mp
        (Quaternion.unitaryEquivSpecialUnitaryGroup.symm g).2⟩
  left_inv x := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [Quaternion.linearIsometryEquivTuple]
  right_inv g := by apply Subtype.ext; simp

@[simp] theorem coe_s3EquivSU2_apply (x : S3) :
    (s3EquivSU2 x : Matrix (Fin 2) (Fin 2) ℂ) =
      Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm x.1) := by
  simp [s3EquivSU2]

@[simp] theorem s3EquivSU2_symm_apply (g : TauCeti.SU2) :
    (s3EquivSU2.symm g : EuclideanSpace ℝ (Fin 4)) =
      Quaternion.linearIsometryEquivTuple
        ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm g : unitary ℍ[ℝ]) : ℍ[ℝ]) := rfl

theorem coe_s3EquivSU2_neg (x : S3) :
    (s3EquivSU2 (-x) : Matrix (Fin 2) (Fin 2) ℂ) = -(s3EquivSU2 x : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hneg : ((-x : S3) : EuclideanSpace ℝ (Fin 4)) = -(x : EuclideanSpace ℝ (Fin 4)) := rfl
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_s3EquivSU2_apply, hneg, Quaternion.toComplexMatrix_apply,
      Quaternion.linearIsometryEquivTuple] <;> ring

/-- Homeomorphism $S^3 \simeq_t \mathrm{SU}(2)$. -/
@[expose] def s3HomeoSU2 : S3 ≃ₜ TauCeti.SU2 := by
  let qmap : S3 → ℍ[ℝ] := fun x =>
    Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4))
  have hq : Continuous qmap :=
    Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val
  have hc {f : ℍ[ℝ] → ℝ} (hf : Continuous f) : Continuous fun x : S3 => (f (qmap x) : ℂ) :=
    Complex.continuous_ofReal.comp (hf.comp hq)
  have hcont : Continuous s3EquivSU2 := by
    refine continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [Function.comp_apply, coe_s3EquivSU2_apply, Quaternion.toComplexMatrix_apply]
    · exact (hc Quaternion.continuous_re).add ((hc Quaternion.continuous_imI).mul continuous_const)
    · exact (hc Quaternion.continuous_imJ).add ((hc Quaternion.continuous_imK).mul continuous_const)
    · exact (hc Quaternion.continuous_imJ).neg.add
        ((hc Quaternion.continuous_imK).mul continuous_const)
    · exact (hc Quaternion.continuous_re).sub ((hc Quaternion.continuous_imI).mul continuous_const)
  exact hcont.homeoOfEquivCompactToT2

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 3)` and `Fin 3 → ℝ`. -/
def lpEquivFin3 : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv

/-- Transport a `ChartedSpace E M` along homeomorphisms `e : N ≃ₜ M` and `φ : E ≃ₜ F`. -/
@[expose, instance_reducible]
def chartedSpaceOfHomeomorph {E F M N : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
    (e : N ≃ₜ M) (φ : E ≃ₜ F) : ChartedSpace F N where
  atlas := { c | ∃ c₀ ∈ atlas E M, c = e.transOpenPartialHomeomorph (c₀.transHomeomorph φ) }
  chartAt x := e.transOpenPartialHomeomorph ((chartAt E (e x)).transHomeomorph φ)
  mem_chart_source x := mem_chart_source E (e x)
  chart_mem_atlas x := ⟨chartAt E (e x), chart_mem_atlas E (e x), rfl⟩

/-- Transport an `IsManifold I ∞ M` structure along `e : N ≃ₜ M` and `φ : E ≃ₜ F`. -/
theorem isManifoldOfHomeomorph {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ModelWithCorners ℝ E E) (hI : (⇑I : E → E) = id)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
    [TopologicalSpace N] (e : N ≃ₜ M) (φ : E ≃ₜ F)
    (hφ : ContDiff ℝ ∞ φ) (hφ_inv : ContDiff ℝ ∞ φ.symm) :
    let _ := chartedSpaceOfHomeomorph e φ; IsManifold 𝓘(ℝ, F) ∞ N := by
  let _ : ChartedSpace F N := chartedSpaceOfHomeomorph e φ
  have hIs : (⇑I.symm : E → E) = id := funext fun x => by simpa [hI] using I.left_inv x
  refine isManifold_of_contDiffOn 𝓘(ℝ, F) ∞ N ?_
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  have hf : ContMDiffOn I I ∞ c₁.symm (c₁.symm.trans c₂).source :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁)).mono fun _ h => h.1
  have h1 := ((contMDiffOn_iff.mp ((contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas hc₂)).comp hf fun _ hx => hx.2)).2 (0 : E) (0 : E))
  have hcompat : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    convert h1 using 1 <;> (ext x; simp [extChartAt, chartAt_self_eq, hI, hIs])
  have hfn : ((e.transOpenPartialHomeomorph (c₁.transHomeomorph φ)).symm.trans
      (e.transOpenPartialHomeomorph (c₂.transHomeomorph φ))) =
      fun v : F => φ ((c₁.symm.trans c₂) (φ.symm v)) := by ext v; simp
  rw [hfn]
  refine (hφ.comp_contDiffOn (hcompat.comp hφ_inv.contDiffOn fun v hv => by simpa using hv)).mono
    (s := φ.symm ⁻¹' (c₁.symm.trans c₂).source) fun v hv => ?_
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Homeomorph.transOpenPartialHomeomorph_target, OpenPartialHomeomorph.transHomeomorph_target,
    Homeomorph.transOpenPartialHomeomorph_source, OpenPartialHomeomorph.transHomeomorph_source,
    Homeomorph.transOpenPartialHomeomorph_symm_apply,
    OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
    Homeomorph.apply_symm_apply, mem_inter_iff, mem_preimage] at hv ⊢
  exact hv.1

/-- Smooth diffeomorphism `M ≃ₘ^∞⟮I, 𝓘(ℝ, F)⟯ N` induced by `e : N ≃ₜ M` and `φ : E ≃ₜ F`. -/
@[expose] def diffeomorphOfHomeomorph {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ModelWithCorners ℝ E E) (hI : (⇑I : E → E) = id)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
    [TopologicalSpace N] (e : N ≃ₜ M) (φ : E ≃ₜ F)
    (hφ : ContDiff ℝ ∞ φ) (hφ_inv : ContDiff ℝ ∞ φ.symm) :
    let _ := chartedSpaceOfHomeomorph e φ; M ≃ₘ^∞⟮I, 𝓘(ℝ, F)⟯ N :=
  let _ : ChartedSpace F N := chartedSpaceOfHomeomorph e φ
  have _ := isManifoldOfHomeomorph I hI e φ hφ hφ_inv
  have hIs : (⇑I.symm : E → E) = id := funext fun x => by simpa [hI] using I.left_inv x
  have hchart (z : N) :
      chartAt F z = e.transOpenPartialHomeomorph ((chartAt E (e z)).transHomeomorph φ) := rfl
  { toEquiv := e.symm.toEquiv
    contMDiff_toFun := fun x => by
      rw [contMDiffAt_iff]
      refine ⟨e.symm.continuous.continuousAt, hφ.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_⟩
      · have htgt : (extChartAt I x).target = (chartAt E x).target := by
          ext u; simp only [extChartAt, OpenPartialHomeomorph.extend_target, hI, hIs]
          exact ⟨fun h => h.1, fun h => ⟨h, ⟨u, by simp⟩⟩⟩
        filter_upwards [nhdsWithin_le_nhds ((htgt ▸ (chartAt E x).open_target).mem_nhds
          (mem_extChartAt_target (I := I) x))] with u hu
        simp only [Function.comp_apply, Homeomorph.coe_toEquiv, extChartAt, hchart,
          OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          Homeomorph.transOpenPartialHomeomorph_apply, OpenPartialHomeomorph.transHomeomorph_apply,
          Homeomorph.apply_symm_apply, modelWithCornersSelf_coe, hIs, id_eq]
        exact congrArg φ ((chartAt E x).right_inv (htgt ▸ hu))
      · have hx := ((chartAt E x).extend I).left_inv (mem_extChartAt_source (I := I) x)
        simpa [extChartAt, hchart, hI] using congrArg φ (congrArg (chartAt E x) hx)
    contMDiff_invFun := fun y => by
      rw [contMDiffAt_iff]
      refine ⟨e.continuous.continuousAt, hφ_inv.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_⟩
      · have hopen : IsOpen ((extChartAt 𝓘(ℝ, F) y).target) := by
          have htgt : (extChartAt 𝓘(ℝ, F) y).target = φ '' (chartAt E (e y)).target := by
            ext v; simp only [extChartAt, hchart, OpenPartialHomeomorph.extend_target,
              Homeomorph.transOpenPartialHomeomorph_target,
              OpenPartialHomeomorph.transHomeomorph_target, mem_image]
            exact ⟨fun h => ⟨φ.symm v, by simpa using h.1, φ.apply_symm_apply v⟩,
              fun ⟨w, hw, hwv⟩ => by subst hwv; exact ⟨by simpa using hw, mem_range_self _⟩⟩
          rw [htgt]; exact φ.isOpenMap _ (chartAt E (e y)).open_target
        filter_upwards [nhdsWithin_le_nhds
          (hopen.mem_nhds (mem_extChartAt_target (I := 𝓘(ℝ, F)) y))] with v hv
        have hv' : φ.symm v ∈ (chartAt E (e y)).target := by simpa [extChartAt, hchart] using hv
        simp [extChartAt, hchart, e.apply_symm_apply, (chartAt E (e y)).right_inv hv', hI]
      · simp [extChartAt, hchart, (chartAt E (e y)).left_inv (mem_chart_source E (e y)), hI] }

/-- Smooth manifold atlas on $\mathrm{SU}(2)$ modelled on $\mathbb{R}^3$, transported from $S^3$. -/
scoped instance instChartedSpaceSU2 : ChartedSpace (Fin 3 → ℝ) TauCeti.SU2 :=
  chartedSpaceOfHomeomorph s3HomeoSU2.symm lpEquivFin3.toHomeomorph
/-- Smooth $3$-manifold structure on $\mathrm{SU}(2)$. -/
scoped instance instIsManifoldSU2 : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ TauCeti.SU2 :=
  isManifoldOfHomeomorph (𝓡 3) rfl s3HomeoSU2.symm lpEquivFin3.toHomeomorph
    lpEquivFin3.contDiff lpEquivFin3.symm.contDiff
/-- Smooth diffeomorphism $S^3 \simeq \mathrm{SU}(2)$. -/
@[expose] def s3DiffeoSU2 : S3 ≃ₘ^∞⟮𝓡 3, 𝓘(ℝ, Fin 3 → ℝ)⟯ TauCeti.SU2 :=
  diffeomorphOfHomeomorph (𝓡 3) rfl s3HomeoSU2.symm lpEquivFin3.toHomeomorph
    lpEquivFin3.contDiff lpEquivFin3.symm.contDiff

@[simp] theorem s3DiffeoSU2_apply (x : S3) : s3DiffeoSU2 x = s3EquivSU2 x := rfl
@[simp] theorem s3DiffeoSU2_symm_apply (g : TauCeti.SU2) :
    s3DiffeoSU2.symm g = s3EquivSU2.symm g := rfl

private def negLinearIsometry (E : Type*) [SeminormedAddCommGroup E] [Module ℝ E] : E →ₗᵢ[ℝ] E where
  toLinearMap := -LinearMap.id; norm_map' x := by simp

lemma neg_one_units_smul_s3 (x : S3) : (-1 : ℤˣ) • x = -x := Subtype.ext (by simp)

local instance instContMDiffConstSMulIntUnitsS3 : ContMDiffConstSMul (𝓡 3) ∞ ℤˣ S3 where
  contMDiff_const_smul u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · have hid : (fun x : S3 => (1 : ℤˣ) • x) = id := by ext x; simp
      rw [hid]; exact contMDiff_id
    · have heq : (fun x : S3 => (-1 : ℤˣ) • x) =
          (negLinearIsometry (EuclideanSpace ℝ (Fin 4))).unitSphereMap := by
        ext x : 1; apply Subtype.ext
        rw [neg_one_units_smul_s3, LinearIsometry.coe_unitSphereMap_apply]; rfl
      rw [heq]
      exact ((negLinearIsometry (EuclideanSpace ℝ (Fin 4))).isSmoothEmbedding_unitSphereMap
        (n := 3) (k := ∞)).contMDiff

/-- Orbit quotient `S3 / {±1}` carrying the canonical manifold structure from `TauCeti`. -/
abbrev RP3Quot := MulAction.orbitRel.Quotient ℤˣ S3

/-- Canonical bijection between `TauCeti.RealProjectiveSpace 3` and `RP3Quot`. -/
@[expose] def p3EquivQuot : P3 ≃ RP3Quot where
  toFun := TauCeti.RealProjectiveSpace.lift 3 (Quotient.mk (MulAction.orbitRel ℤˣ S3))
    (fun x => Quotient.sound ⟨-1, neg_one_units_smul_s3 x⟩)
  invFun := Quotient.lift (TauCeti.RealProjectiveSpace.mk 3) (fun x y h => by
    obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h); rw [← hu]
    obtain rfl | rfl := Int.units_eq_one_or u
    · rw [one_smul]
    · rw [neg_one_units_smul_s3, TauCeti.RealProjectiveSpace.mk_neg])
  left_inv p := by induction p using TauCeti.RealProjectiveSpace.inductionOn; simp
  right_inv q := by induction q using Quotient.inductionOn'; simp

/-- Canonical homeomorphism `P3 ≃ₜ RP3Quot`. -/
@[expose] def p3HomeoQuot : P3 ≃ₜ RP3Quot := by
  have hcomp : p3EquivQuot ∘ TauCeti.RealProjectiveSpace.mk 3 =
      Quotient.mk (MulAction.orbitRel ℤˣ S3) := by
    ext x : 1; exact TauCeti.RealProjectiveSpace.lift_mk 3 _ _ x
  have hcont : Continuous p3EquivQuot := by
    rw [(TauCeti.RealProjectiveSpace.isQuotientMap_mk 3).continuous_iff, hcomp]
    exact continuous_quot_mk
  exact hcont.homeoOfEquivCompactToT2

/-- Smooth manifold atlas on $P^3$. -/
scoped instance instChartedSpaceP3 : ChartedSpace (EuclideanSpace ℝ (Fin 3)) P3 :=
  chartedSpaceOfHomeomorph p3HomeoQuot (Homeomorph.refl (EuclideanSpace ℝ (Fin 3)))
/-- Smooth $3$-manifold structure on $P^3$. -/
scoped instance instIsManifoldP3 : IsManifold (𝓡 3) ∞ P3 :=
  isManifoldOfHomeomorph (𝓡 3) rfl p3HomeoQuot (Homeomorph.refl (EuclideanSpace ℝ (Fin 3)))
    contDiff_id contDiff_id
/-- Smooth diffeomorphism `RP3Quot ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P3`. -/
@[expose] def quotDiffeoP3 : RP3Quot ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P3 :=
  have : LocallyCompactSpace S3 := inferInstance
  diffeomorphOfHomeomorph (𝓡 3) rfl p3HomeoQuot (Homeomorph.refl (EuclideanSpace ℝ (Fin 3)))
    contDiff_id contDiff_id

lemma toSO3_s3EquivSU2_neg (x : S3) :
    TauCeti.SU2.toSO3 (s3EquivSU2 (-x)) = TauCeti.SU2.toSO3 (s3EquivSU2 x) := by
  have hker : TauCeti.SU2.toSO3 (s3EquivSU2 (-x) * (s3EquivSU2 x)⁻¹) = 1 := by
    rw [TauCeti.SU2.toSO3_eq_one_iff]; right
    rw [Submonoid.coe_mul, coe_s3EquivSU2_neg, neg_mul, ← Submonoid.coe_mul, mul_inv_cancel,
      Submonoid.coe_one]
  rw [map_mul, map_inv, mul_inv_eq_one] at hker; exact hker

/-- Explicit bijection $P^3 \simeq \mathrm{SO}(3)$ descending $\varpi \circ \Phi_{S^3}$. -/
@[expose] def p3EquivSO3 : P3 ≃ SO3 :=
  Equiv.ofBijective
    (TauCeti.RealProjectiveSpace.lift 3 (fun x => TauCeti.SU2.toSO3 (s3EquivSU2 x))
      toSO3_s3EquivSU2_neg)
    ⟨fun p₁ p₂ hp => by
      induction p₁ using TauCeti.RealProjectiveSpace.inductionOn with
      | h x₁ =>
        induction p₂ using TauCeti.RealProjectiveSpace.inductionOn with
        | h x₂ =>
          simp only [TauCeti.RealProjectiveSpace.lift_mk] at hp
          have hker : TauCeti.SU2.toSO3 (s3EquivSU2 x₁ * (s3EquivSU2 x₂)⁻¹) = 1 := by
            rw [map_mul, map_inv, hp, mul_inv_cancel]
          rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
          rcases (TauCeti.SU2.toSO3_eq_one_iff _).mp hker with hpos | hneg
          · left; exact s3EquivSU2.injective (mul_inv_eq_one.mp (Subtype.ext hpos))
          · right; refine s3EquivSU2.injective (Subtype.ext ?_)
            have hmul := congrArg (· * (s3EquivSU2 x₂ : Matrix (Fin 2) (Fin 2) ℂ)) hneg
            rw [← Submonoid.coe_mul, inv_mul_cancel_right, neg_one_mul,
              ← coe_s3EquivSU2_neg] at hmul; exact hmul,
     fun S => by
      obtain ⟨g, rfl⟩ := TauCeti.SU2.toSO3_surjective S
      exact ⟨TauCeti.RealProjectiveSpace.mk 3 (s3EquivSU2.symm g), by simp⟩⟩

@[simp] theorem p3EquivSO3_mk (x : S3) :
    p3EquivSO3 (TauCeti.RealProjectiveSpace.mk 3 x) = TauCeti.SU2.toSO3 (s3EquivSU2 x) :=
  TauCeti.RealProjectiveSpace.lift_mk 3 (fun y => TauCeti.SU2.toSO3 (s3EquivSU2 y))
    toSO3_s3EquivSU2_neg x

/-- Homeomorphism $P^3 \simeq_t \mathrm{SO}(3)$. -/
@[expose] def p3HomeoSO3 : P3 ≃ₜ SO3 := by
  have hcont : Continuous p3EquivSO3 := by
    rw [(TauCeti.RealProjectiveSpace.isQuotientMap_mk 3).continuous_iff]
    convert TauCeti.SU2.continuous_toSO3.comp s3HomeoSU2.continuous
    ext x : 1; exact p3EquivSO3_mk x
  exact hcont.homeoOfEquivCompactToT2

/-- Smooth manifold atlas on $\mathrm{SO}(3)$ modelled on $\mathbb{R}^3$, transported from $P^3$. -/
scoped instance instChartedSpaceSO3 : ChartedSpace (Fin 3 → ℝ) SO3 :=
  chartedSpaceOfHomeomorph p3HomeoSO3.symm lpEquivFin3.toHomeomorph
/-- Smooth $3$-manifold structure on $\mathrm{SO}(3)$. -/
scoped instance instIsManifoldSO3 : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ SO3 :=
  isManifoldOfHomeomorph (𝓡 3) rfl p3HomeoSO3.symm lpEquivFin3.toHomeomorph
    lpEquivFin3.contDiff lpEquivFin3.symm.contDiff
/-- Smooth diffeomorphism $P^3 \simeq \mathrm{SO}(3)$. -/
@[expose] def p3DiffeoSO3 : P3 ≃ₘ^∞⟮𝓡 3, 𝓘(ℝ, Fin 3 → ℝ)⟯ SO3 :=
  diffeomorphOfHomeomorph (𝓡 3) rfl p3HomeoSO3.symm lpEquivFin3.toHomeomorph
    lpEquivFin3.contDiff lpEquivFin3.symm.contDiff
@[simp] theorem p3DiffeoSO3_apply (p : P3) : p3DiffeoSO3 p = p3EquivSO3 p := rfl

/-- The double cover $\varpi : \mathrm{SU}(2) \to \mathrm{SO}(3)$ is a $C^\infty$ local
diffeomorphism. -/
theorem isLocalDiffeomorph_toSO3 :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ TauCeti.SU2.toSO3 := by
  have : LocallyCompactSpace S3 := inferInstance
  let qmk : S3 → RP3Quot := Quotient.mk (MulAction.orbitRel ℤˣ S3)
  have hcomp : (⇑TauCeti.SU2.toSO3 : TauCeti.SU2 → SO3) =
      (⇑p3DiffeoSO3 ∘ ⇑quotDiffeoP3) ∘ qmk ∘ ⇑s3DiffeoSU2.symm := by
    ext g : 1
    have hq : quotDiffeoP3 (qmk (s3DiffeoSU2.symm g)) =
        TauCeti.RealProjectiveSpace.mk 3 (s3EquivSU2.symm g) := rfl
    simp only [Function.comp_apply, hq, p3DiffeoSO3_apply, p3EquivSO3_mk, Equiv.apply_symm_apply]
  rw [hcomp]
  exact fun g =>
    ((s3DiffeoSU2.symm.isLocalDiffeomorph g).comp (P := RP3Quot) (K := 𝓡 3)
      (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓡 3) (n := ∞) (G := ℤˣ) (M := S3) _)).comp
      (P := SO3) (K := 𝓘(ℝ, Fin 3 → ℝ)) ((quotDiffeoP3.trans p3DiffeoSO3).isLocalDiffeomorph _)

/-! ### 2. Smooth Representation $R$ and Curve $v$ -/

/-- Block-diagonal $14 \times 14$ matrix with $5\times 5$, $7\times 7$, $2\times 2$ blocks. -/
@[expose] def block14Mat (A : Matrix (Fin 5) (Fin 5) ℝ) (B : Matrix (Fin 7) (Fin 7) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.reindex blockEquiv14 blockEquiv14
    (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 C)

private lemma block14Mat_one : block14Mat 1 1 1 = 1 := by
  ext i j
  simp only [block14Mat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  generalize hx : blockEquiv14.symm i = x; generalize hy : blockEquiv14.symm j = y
  have hij : i = j ↔ x = y := by rw [← hx, ← hy]; exact blockEquiv14.symm.injective.eq_iff.symm
  rcases x with (x2 | x3) | x0 <;> rcases y with (y2 | y3) | y0 <;> simp [hij, Matrix.one_apply]

private lemma block14Mat_mul (A A' : Matrix (Fin 5) (Fin 5) ℝ)
    (B B' : Matrix (Fin 7) (Fin 7) ℝ) (C C' : Matrix (Fin 2) (Fin 2) ℝ) :
    block14Mat A B C * block14Mat A' B' C' = block14Mat (A * A') (B * B') (C * C') := by
  simp only [block14Mat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp

/-- The $14$-dimensional real representation $R = \rho_2 \oplus \rho_3 \oplus \mathbf{1}_2 :
\mathrm{SO}(3) \to^* \mathrm{GL}_{14}(\mathbb{R})$. -/
@[expose] def repR : SO3 →* GL (Fin 14) ℝ where
  toFun g :=
    { val := block14Mat (rhoSO3 2 g : Matrix (Fin 5) (Fin 5) ℝ)
        (rhoSO3 3 g : Matrix (Fin 7) (Fin 7) ℝ) 1
      inv := block14Mat (rhoSO3 2 g⁻¹ : Matrix (Fin 5) (Fin 5) ℝ)
        (rhoSO3 3 g⁻¹ : Matrix (Fin 7) (Fin 7) ℝ) 1
      val_inv := by
        rw [block14Mat_mul, mul_one, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
          block14Mat_one]
      inv_val := by
        rw [block14Mat_mul, mul_one, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
          block14Mat_one] }
  map_one' := Units.ext (by simp [block14Mat_one])
  map_mul' g₁ g₂ := Units.ext (by simp [block14Mat_mul])

/-- Agreement of the symbolic and representation-theoretic matrices $d\rho_2(\xi_\alpha)$. -/
theorem dRhoMat_two_eq : dRhoMat 2 = dRhoMat2 := by
  ext α : 1; fin_cases α <;>
    first | exact dRhoMat_two_zero | exact dRhoMat_two_one | exact dRhoMat_two_two

/-- Agreement of the symbolic and representation-theoretic matrices $d\rho_3(\xi_\alpha)$. -/
theorem dRhoMat_three_eq : dRhoMat 3 = dRhoMat3 := by
  ext α : 1; fin_cases α <;>
    first | exact dRhoMat_three_zero | exact dRhoMat_three_one | exact dRhoMat_three_two

/-- Infinitesimal generator derivative $\left.\frac{d}{dt}\right|_{t=0} R(\exp(t\xi_\alpha)) =
X_\alpha$. -/
theorem hasDerivAt_repR_so3Exp (α : Fin 3) :
    HasDerivAt (fun t : ℝ => (repR (so3Exp α t) : Matrix (Fin 14) (Fin 14) ℝ)) (genX α) 0 := by
  have h2 := hasDerivAt_rhoSO3_so3Exp 2 α; rw [dRhoMat_two_eq] at h2
  have h3 := hasDerivAt_rhoSO3_so3Exp 3 α; rw [dRhoMat_three_eq] at h3
  change HasDerivAt (fun t : ℝ => fun i j : Fin 14 =>
    (repR (so3Exp α t) : Matrix (Fin 14) (Fin 14) ℝ) i j)
    (fun i j : Fin 14 => block14Mat (dRhoMat2 α) (dRhoMat3 α) 0 i j) 0
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  simp only [repR, block14Mat, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize blockEquiv14.symm i = x; generalize blockEquiv14.symm j = y
  rcases x with (x2 | x3) | x0 <;> rcases y with (y2 | y3) | y0 <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
    first
    | exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h2 _) _
    | exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h3 _) _
    | exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | exact hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℝ) _ _)

private lemma matPolyAction_X_eq (M : Fin 2 → Fin 2 → ℂ) (i : Fin 2) :
    matPolyAction (Matrix.of M) (X i) = M 0 i • X 0 + M 1 i • X 1 := by
  fin_cases i <;> exact MvPolynomial.aeval_X _ _

private lemma contDiff_matPolyAction_coeff (p : MvPolynomial (Fin 2) ℂ) (μ : Fin 2 →₀ ℕ) :
    ContDiff ℝ ∞ fun M : Fin 2 → Fin 2 → ℂ => (matPolyAction (Matrix.of M) p).coeff μ := by
  have hentry (i j : Fin 2) : ContDiff ℝ ∞ fun M : Fin 2 → Fin 2 → ℂ => M i j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i).contDiff
  have hX (i : Fin 2) (ν : Fin 2 →₀ ℕ) :
      ContDiff ℝ ∞ fun M : Fin 2 → Fin 2 → ℂ => (matPolyAction (Matrix.of M) (X i)).coeff ν := by
    have hfn : (fun M : Fin 2 → Fin 2 → ℂ => (matPolyAction (Matrix.of M) (X i)).coeff ν) =
        fun M => M 0 i * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).coeff ν +
          M 1 i * (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ).coeff ν := by
      ext M; simp [matPolyAction_X_eq, smul_eq_C_mul]
    rw [hfn]; exact ((hentry 0 i).mul contDiff_const).add ((hentry 1 i).mul contDiff_const)
  revert μ; induction p using MvPolynomial.induction_on with
  | C c =>
    intro μ
    have hfn : (fun M : Fin 2 → Fin 2 → ℂ => (matPolyAction (Matrix.of M) (C c)).coeff μ) =
        fun _ => (C c : MvPolynomial (Fin 2) ℂ).coeff μ := by
      ext M; rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hfn]; exact contDiff_const
  | add p q ihp ihq =>
    intro μ; simp only [map_add, AddMonoidAlgebra.coeff_add]; exact (ihp μ).add (ihq μ)
  | mul_X p i ih =>
    intro μ
    have hfn : (fun M : Fin 2 → Fin 2 → ℂ => (matPolyAction (Matrix.of M) (p * X i)).coeff μ) =
        fun M => ∑ x ∈ Finset.antidiagonal μ,
          (matPolyAction (Matrix.of M) p).coeff x.1 *
            (matPolyAction (Matrix.of M) (X i)).coeff x.2 := by
      ext M; simp [map_mul, MvPolynomial.coeff_mul]
    rw [hfn]; exact ContDiff.sum fun x _ => (ih x.1).mul (hX i x.2)

private lemma realCoord_eq (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) (p : MvPolynomial (Fin 2) ℂ) :
    realCoord ℓ r p =
      let idx := if r.1 = 0 then 0 else if r.1 % 2 = 1 then (r.1 + 1) / 2 else r.1 / 2
      let mon := Finsupp.single 0 (ℓ + idx) + Finsupp.single 1 (ℓ - idx)
      if r.1 = 0 then ((Nat.choose (2 * ℓ) ℓ : ℝ))⁻¹ * (p.coeff mon).re
      else if r.1 % 2 = 1 then
        2 * ((Nat.choose (2 * ℓ) (ℓ - (r.1 + 1) / 2) : ℝ))⁻¹ * (p.coeff mon).im
      else 2 * ((Nat.choose (2 * ℓ) (ℓ - r.1 / 2) : ℝ))⁻¹ * (p.coeff mon).re := rfl

private lemma contDiff_su2RepMat_entry (ℓ : ℕ) (r c : Fin (2 * ℓ + 1)) :
    ContDiff ℝ ∞ fun M : Fin 2 → Fin 2 → ℂ =>
      realCoord ℓ r (matPolyAction (Matrix.of M) (realBasis ℓ c)) := by
  rw [funext fun M => realCoord_eq ℓ r _]; dsimp only; split_ifs
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_matPolyAction_coeff _ _))
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp (contDiff_matPolyAction_coeff _ _))
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_matPolyAction_coeff _ _))

private lemma contDiff_toComplexMatrix_pi :
    ContDiff ℝ ∞ fun q : ℍ[ℝ] => fun i j : Fin 2 => Quaternion.toComplexMatrix q i j := by
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  have hcoord (k : Fin 4) : ContDiff ℝ ∞ fun q : ℍ[ℝ] =>
      ((Quaternion.linearIsometryEquivTuple q).ofLp k : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).contDiff.comp
        ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.contDiff.comp
          Quaternion.linearIsometryEquivTuple.contDiff))
  fin_cases i <;> fin_cases j <;> simp only [Quaternion.toComplexMatrix_apply]
  · exact (hcoord 0).add ((hcoord 1).mul contDiff_const)
  · exact (hcoord 2).add ((hcoord 3).mul contDiff_const)
  · exact (hcoord 2).neg.add ((hcoord 3).mul contDiff_const)
  · exact (hcoord 0).sub ((hcoord 1).mul contDiff_const)

private lemma su2RealRepMat_apply (ℓ : ℕ) (g : TauCeti.SU2) (r c : Fin (2 * ℓ + 1)) :
    (su2RealRepMat ℓ g : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℝ) r c =
      realCoord ℓ r ((matPolyAction (g : Matrix (Fin 2) (Fin 2) ℂ)) (realBasis ℓ c)) := rfl

private lemma contMDiff_su2RealRepMat_entry (ℓ : ℕ) (r c : Fin (2 * ℓ + 1)) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞ fun u : TauCeti.SU2 =>
      (su2RealRepMat ℓ u : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℝ) r c := by
  have hsu2_pi : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 4) => fun i j : Fin 2 =>
      Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm w) i j :=
    contDiff_toComplexMatrix_pi.comp Quaternion.linearIsometryEquivTuple.symm.contDiff
  have hfn : (fun u : TauCeti.SU2 =>
      (su2RealRepMat ℓ u : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℝ) r c) =
      ((fun M : Fin 2 → Fin 2 → ℂ =>
        realCoord ℓ r (matPolyAction (Matrix.of M) (realBasis ℓ c))) ∘
        fun w : EuclideanSpace ℝ (Fin 4) => fun i j : Fin 2 =>
          Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm w) i j) ∘
      (Subtype.val ∘ ⇑s3DiffeoSU2.symm) := by
    ext u
    have hmat : Matrix.of (fun i j : Fin 2 => Quaternion.toComplexMatrix
        (Quaternion.linearIsometryEquivTuple.symm
          (s3DiffeoSU2.symm u : EuclideanSpace ℝ (Fin 4))) i j) =
        (u : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply]
    simp only [Function.comp_apply, su2RealRepMat_apply, hmat]
  rw [hfn]; exact ((contDiff_su2RepMat_entry ℓ r c).comp hsu2_pi).contMDiff.comp
    ((contMDiff_coe_sphere (n := 3)).comp s3DiffeoSU2.symm.contMDiff)

/-- Entrywise smoothness of `g ↦ (repR g : Matrix (Fin 14) (Fin 14) ℝ)` on $\mathrm{SO}(3)$. -/
theorem contMDiff_repR_entry (i j : Fin 14) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) ∞
      fun g : SO3 => (repR g : Matrix (Fin 14) (Fin 14) ℝ) i j := by
  rw [← isLocalDiffeomorph_toSO3.contMDiff_comp_iff TauCeti.SU2.toSO3_surjective le_rfl]
  have hcomp : ((fun g : SO3 => (repR g : Matrix (Fin 14) (Fin 14) ℝ) i j) ∘ TauCeti.SU2.toSO3) =
      fun u : TauCeti.SU2 => block14Mat (su2RealRepMat 2 u : Matrix (Fin 5) (Fin 5) ℝ)
        (su2RealRepMat 3 u : Matrix (Fin 7) (Fin 7) ℝ) 1 i j := by ext u; simp [repR, rhoSO3_toSO3]
  rw [hcomp]; simp only [block14Mat, Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize blockEquiv14.symm i = x; generalize blockEquiv14.symm j = y
  rcases x with (x2 | x3) | x0 <;> rcases y with (y2 | y3) | y0 <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
    first
    | exact contMDiff_const
    | exact contMDiff_su2RealRepMat_entry 2 x2 y2
    | exact contMDiff_su2RealRepMat_entry 3 x3 y3

/-- Every matrix $R(g)$ for $g \in \mathrm{SO}(3)$ has determinant $1$. -/
theorem det_repR (g : SO3) : (repR g : Matrix (Fin 14) (Fin 14) ℝ).det = 1 := by
  have : CompactSpace SO3 := p3HomeoSO3.compactSpace
  have : ConnectedSpace SO3 := (Homeomorph.connectedSpace_iff p3HomeoSO3).mp inferInstance
  let φ : SO3 →* ℝ :=
    { toFun := fun h => (repR h : Matrix (Fin 14) (Fin 14) ℝ).det
      map_one' := by simp
      map_mul' := fun a b => by simp [Matrix.det_mul] }
  have hφ_cont : Continuous φ := Continuous.matrix_det (continuous_pi fun i =>
    continuous_pi fun j => (contMDiff_repR_entry i j).continuous)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
  have hle_one : ∀ a : SO3, |φ a| ≤ 1 := by
    intro a; by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max M 1) hgt
    have hb := hM (a ^ n) (mem_univ _)
    rw [Real.norm_eq_abs, map_pow, abs_pow] at hb; linarith [le_max_left M 1]
  have hsq : ∀ a : SO3, φ a ^ 2 = 1 := by
    intro a
    have hmul : |φ a| * |φ a⁻¹| = 1 := by
      rw [← abs_mul, ← map_mul, mul_inv_cancel, map_one, abs_one]
    have habs : |φ a| = 1 := by
      nlinarith [hle_one a, hle_one a⁻¹, abs_nonneg (φ a), abs_nonneg (φ a⁻¹)]
    nlinarith [sq_abs (φ a)]
  have hclopen : IsClopen {a : SO3 | φ a = 1} := by
    refine ⟨isClosed_eq hφ_cont continuous_const, ?_⟩
    have heq : {a : SO3 | φ a = 1} = {a : SO3 | φ a ≠ -1} := by
      ext a; simp only [mem_ofPred_eq, ne_eq]
      refine ⟨fun h => by linarith, fun h => ?_⟩
      rcases mul_eq_zero.mp (by linarith [hsq a] : (φ a - 1) * (φ a + 1) = 0) with h1 | h2
      · linarith
      · exact absurd (by linarith : φ a = -1) h
    rw [heq]; exact isOpen_ne.preimage hφ_cont
  have huniv : {a : SO3 | φ a = 1} = univ := hclopen.eq_univ ⟨1, map_one φ⟩
  exact show g ∈ {a : SO3 | φ a = 1} by rw [huniv]; exact mem_univ g

private lemma ansatzV_apply (a b α β γ z : ℝ) :
    ansatzV a b α β γ z = ![a, 0, 0, α * Real.cos z, α * Real.sin z,
      b, β * Real.cos z, β * Real.sin z, 0, 0, 0, 0, γ * Real.cos z, γ * Real.sin z] := rfl

private lemma ansatzV_periodic (a b α β γ t : ℝ) :
    ansatzV a b α β γ (t + 2 * Real.pi) = ansatzV a b α β γ t := by
  ext i; rw [ansatzV_apply, ansatzV_apply]
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma ansatzV_periodic_zsmul (a b α β γ : ℝ) (m : ℤ) (s : ℝ) :
    ansatzV a b α β γ (s + m • (2 * Real.pi)) = ansatzV a b α β γ s := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, ansatzV_periodic, ih]
  | pred n ih =>
    have hstep : s + (-(n : ℤ) - 1) • (2 * Real.pi) + 2 * Real.pi =
        s + (-(n : ℤ)) • (2 * Real.pi) := by
      simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]; ring
    rw [← ansatzV_periodic a b α β γ (s + (-(n : ℤ) - 1) • (2 * Real.pi)), hstep, ih]

/-- The $2\pi$-periodic curve $v : S^1 \to \mathbb{R}^{14}$ descending `ansatzV a b α β γ`. -/
@[expose] def curveV (a b α β γ : ℝ) : S1 → (Fin 14 → ℝ) :=
  Quotient.lift (ansatzV a b α β γ) (by
    intro x y hxy
    change (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi))) x y at hxy
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hxy
    obtain ⟨k, hk⟩ := hxy; rw [eq_add_of_neg_add_eq hk.symm, ansatzV_periodic_zsmul])

@[simp]
theorem curveV_mk (a b α β γ t : ℝ) : curveV a b α β γ (t : S1) = ansatzV a b α β γ t := rfl

/-- Smoothness of $v : S^1 \to \mathbb{R}^{14}$. -/
theorem contMDiff_curveV (a b α β γ : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin 14 → ℝ) ∞ (curveV a b α β γ) := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : curveV a b α β γ ∘ ((↑) : ℝ → S1) = ansatzV a b α β γ := by ext t; simp
  rw [hcomp, funext (ansatzV_apply a b α β γ)]
  refine ContDiff.contMDiff ?_; rw [contDiff_pi]; intro i
  fin_cases i <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] <;>
    first
    | exact contDiff_const
    | exact contDiff_const.mul Real.contDiff_cos
    | exact contDiff_const.mul Real.contDiff_sin

/-! ### 3. Product Coordinate Charts and Theorem 1 (`thm_main`) -/

/-- Homeomorphism `(Fin 3 → ℝ) × ℝ ≃ₜ (Fin 4 → ℝ)` adjoining the $S^1$ coordinate. -/
@[expose] def fin3ProdRealHomeoFin4 : (Fin 3 → ℝ) × ℝ ≃ₜ (Fin 4 → ℝ) where
  toFun p i := if h : i.1 < 3 then p.1 ⟨i.1, h⟩ else p.2
  invFun w := (fun j => w j.castSucc, w 3)
  left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by simp) rfl
  right_inv w := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => by
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_snd
  continuous_invFun :=
    (continuous_pi fun j => continuous_apply j.castSucc).prodMk (continuous_apply 3)

/-- Homeomorphism `EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ (Fin 4 → ℝ)`. -/
@[expose] def lp3ProdRealHomeoFin4 : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ (Fin 4 → ℝ) :=
  (lpEquivFin3.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans fin3ProdRealHomeoFin4
private lemma contDiff_fin3ProdRealHomeoFin4 : ContDiff ℝ ∞ fin3ProdRealHomeoFin4 := by
  rw [contDiff_pi]; intro i
  change ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℝ => if h : i.1 < 3 then p.1 ⟨i.1, h⟩ else p.2
  split_ifs
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) _).contDiff.comp
      contDiff_fst)
  · exact contDiff_snd
private lemma contDiff_fin3ProdRealHomeoFin4_symm : ContDiff ℝ ∞ fin3ProdRealHomeoFin4.symm := by
  change ContDiff ℝ ∞ fun w : Fin 4 → ℝ => ((fun j : Fin 3 => w j.castSucc), w 3)
  refine ContDiff.prodMk ?_
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff
  rw [contDiff_pi]; intro j
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.castSucc).contDiff
private lemma contDiff_lp3ProdRealHomeoFin4 : ContDiff ℝ ∞ lp3ProdRealHomeoFin4 :=
  contDiff_fin3ProdRealHomeoFin4.comp (lpEquivFin3.contDiff.prodMap contDiff_id)
private lemma contDiff_lp3ProdRealHomeoFin4_symm : ContDiff ℝ ∞ lp3ProdRealHomeoFin4.symm :=
  (lpEquivFin3.symm.contDiff.prodMap contDiff_id).comp contDiff_fin3ProdRealHomeoFin4_symm

private lemma boundaryless_prod_of_coe_id {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (I₁ : ModelWithCorners ℝ E₁ E₁) (hI₁ : (⇑I₁ : E₁ → E₁) = id)
    (I₂ : ModelWithCorners ℝ E₂ E₂) (hI₂ : (⇑I₂ : E₂ → E₂) = id) :
    (I₁.prod I₂).Boundaryless :=
  ⟨Set.range_eq_univ.mpr fun p => ⟨p, by ext <;> simp [ModelWithCorners.prod, hI₁, hI₂]⟩⟩

/-- Homeomorphism forgetting the `ModelProd` type synonym. -/
def modelProdHomeoProd (E F : Type*) [TopologicalSpace E] [TopologicalSpace F] :
    ModelProd E F ≃ₜ E × F := Homeomorph.refl (E × F)

/-- Pushed-forward `ChartedSpace (Fin 4 → ℝ)` on `X × S1` induced by `φ`. -/
abbrev prodS1Charted {E : Type*} [TopologicalSpace E] (X : Type*) [TopologicalSpace X]
    [ChartedSpace E X] (φ : E × ℝ ≃ₜ (Fin 4 → ℝ)) : ChartedSpace (Fin 4 → ℝ) (X × S1) :=
  chartedSpaceOfHomeomorph (Homeomorph.refl (X × S1)) ((modelProdHomeoProd E ℝ).trans φ)

private lemma prodS1Manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ E E) (hI : (⇑I : E → E) = id)
    (X : Type*) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
    (φ : E × ℝ ≃ₜ (Fin 4 → ℝ)) (hφ : ContDiff ℝ ∞ φ) (hφ_inv : ContDiff ℝ ∞ φ.symm) :
    let _ := prodS1Charted X φ; IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (X × S1) :=
  have hman : IsManifold (I.prod 𝓘(ℝ)) ∞ (X × S1) := inferInstance
  let _ : ChartedSpace (E × ℝ) (X × S1) := (inferInstance : ChartedSpace (ModelProd E ℝ) (X × S1))
  have _ : IsManifold (I.prod 𝓘(ℝ)) ∞ (X × S1) := hman
  isManifoldOfHomeomorph (I.prod 𝓘(ℝ)) (by ext p <;> simp [ModelWithCorners.prod, hI])
    (Homeomorph.refl (X × S1)) ((modelProdHomeoProd E ℝ).trans φ) hφ hφ_inv
private def prodS1Diffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ E E) (hI : (⇑I : E → E) = id)
    (X : Type*) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
    (φ : E × ℝ ≃ₜ (Fin 4 → ℝ)) (hφ : ContDiff ℝ ∞ φ) (hφ_inv : ContDiff ℝ ∞ φ.symm) :
    let _ := prodS1Charted X φ; (X × S1) ≃ₘ^∞⟮I.prod 𝓘(ℝ), 𝓘(ℝ, Fin 4 → ℝ)⟯ (X × S1) :=
  have hman : IsManifold (I.prod 𝓘(ℝ)) ∞ (X × S1) := inferInstance
  let _ : ChartedSpace (E × ℝ) (X × S1) := (inferInstance : ChartedSpace (ModelProd E ℝ) (X × S1))
  have _ : IsManifold (I.prod 𝓘(ℝ)) ∞ (X × S1) := hman
  diffeomorphOfHomeomorph (I.prod 𝓘(ℝ)) (by ext p <;> simp [ModelWithCorners.prod, hI])
    (Homeomorph.refl (X × S1)) ((modelProdHomeoProd E ℝ).trans φ) hφ hφ_inv

/-- Scoped `Fin 4 → ℝ` charted-space structure on `SO3 × S1`. -/
scoped instance so3ProdS1ChartedSpace : ChartedSpace (Fin 4 → ℝ) (SO3 × S1) :=
  prodS1Charted SO3 fin3ProdRealHomeoFin4
/-- Scoped `Fin 4 → ℝ` charted-space structure on `TauCeti.SU2 × S1`. -/
scoped instance su2ProdS1ChartedSpace : ChartedSpace (Fin 4 → ℝ) (TauCeti.SU2 × S1) :=
  prodS1Charted TauCeti.SU2 fin3ProdRealHomeoFin4
/-- Scoped `Fin 4 → ℝ` charted-space structure on `P3 × S1`. -/
scoped instance p3ProdS1ChartedSpace : ChartedSpace (Fin 4 → ℝ) (P3 × S1) :=
  prodS1Charted P3 lp3ProdRealHomeoFin4
/-- Scoped `Fin 4 → ℝ` charted-space structure on `S3 × S1`. -/
scoped instance s3ProdS1ChartedSpace : ChartedSpace (Fin 4 → ℝ) (S3 × S1) :=
  prodS1Charted S3 lp3ProdRealHomeoFin4
scoped instance instIsManifoldSO3ProdS1 : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (SO3 × S1) :=
  prodS1Manifold 𝓘(ℝ, Fin 3 → ℝ) rfl SO3 fin3ProdRealHomeoFin4
    contDiff_fin3ProdRealHomeoFin4 contDiff_fin3ProdRealHomeoFin4_symm
scoped instance instIsManifoldSU2ProdS1 : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (TauCeti.SU2 × S1) :=
  prodS1Manifold 𝓘(ℝ, Fin 3 → ℝ) rfl TauCeti.SU2 fin3ProdRealHomeoFin4
    contDiff_fin3ProdRealHomeoFin4 contDiff_fin3ProdRealHomeoFin4_symm
scoped instance instIsManifoldP3ProdS1 : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (P3 × S1) :=
  prodS1Manifold (𝓡 3) rfl P3 lp3ProdRealHomeoFin4
    contDiff_lp3ProdRealHomeoFin4 contDiff_lp3ProdRealHomeoFin4_symm
scoped instance instIsManifoldS3ProdS1 : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (S3 × S1) :=
  prodS1Manifold (𝓡 3) rfl S3 lp3ProdRealHomeoFin4
    contDiff_lp3ProdRealHomeoFin4 contDiff_lp3ProdRealHomeoFin4_symm
private def dSO3ProdS1 : (SO3 × S1) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ), 𝓘(ℝ, Fin 4 → ℝ)⟯ (SO3 × S1) :=
  prodS1Diffeo 𝓘(ℝ, Fin 3 → ℝ) rfl SO3 fin3ProdRealHomeoFin4
    contDiff_fin3ProdRealHomeoFin4 contDiff_fin3ProdRealHomeoFin4_symm
private def dSU2ProdS1 :
    (TauCeti.SU2 × S1) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ), 𝓘(ℝ, Fin 4 → ℝ)⟯ (TauCeti.SU2 × S1) :=
  prodS1Diffeo 𝓘(ℝ, Fin 3 → ℝ) rfl TauCeti.SU2 fin3ProdRealHomeoFin4
    contDiff_fin3ProdRealHomeoFin4 contDiff_fin3ProdRealHomeoFin4_symm
/-- The equivariant map $F(g, z) = R(g) \cdot v(z)$ on $\mathrm{SO}(3) \times S^1$. -/
def immersionSO3 (a b α β γ : ℝ) (p : SO3 × S1) : Fin 14 → ℝ :=
  (repR p.1 : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ curveV a b α β γ p.2
/-- The induced map $F : P^3 \times S^1 \to \mathbb{R}^{14}$ via $P^3 \simeq \mathrm{SO}(3)$. -/
def immersionP3 (a b α β γ : ℝ) (p : P3 × S1) : Fin 14 → ℝ :=
  immersionSO3 a b α β γ (p3DiffeoSO3 p.1, p.2)
/-- The induced map $P^3 \times S^1 \to \mathbb{R}^{14}$ valued in `EuclideanSpace ℝ (Fin 14)`. -/
def immersionP3Euclidean (a b α β γ : ℝ) (p : P3 × S1) : EuclideanSpace ℝ (Fin 14) :=
  (WithLp.equiv 2 (Fin 14 → ℝ)).symm (immersionP3 a b α β γ p)
private def complexMatToQuat (M : Matrix (Fin 2) (Fin 2) ℂ) : ℍ[ℝ] :=
  ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩
private lemma complexMatToQuat_toComplexMatrix (q : ℍ[ℝ]) :
    complexMatToQuat (Quaternion.toComplexMatrix q) = q := by
  ext <;> simp [complexMatToQuat, Quaternion.toComplexMatrix_apply]
section MatrixNormedChart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpNormedAlgebra
/-- Local charted-space instance on `2 × 2` complex matrices under the operator topology. -/
local instance instChartedSpaceMatrix2C' :
    ChartedSpace (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) :=
  chartedSpaceSelf (Matrix (Fin 2) (Fin 2) ℂ)
private def mat2EntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    cont := (continuous_apply j).comp (continuous_apply i) }
private lemma contDiff_complexMatToQuat : ContDiff ℝ ∞ complexMatToQuat := by
  have hfn : complexMatToQuat = fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 fun k : Fin 4 =>
        match k with | 0 => (M 0 0).re | 1 => (M 0 0).im | 2 => (M 0 1).re | 3 => (M 0 1).im) := by
    ext M <;> rfl
  rw [hfn]; refine Quaternion.linearIsometryEquivTuple.symm.contDiff.comp
    ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_)
  rw [contDiff_pi]; intro k; fin_cases k <;>
    first
    | exact Complex.reCLM.contDiff.comp (mat2EntryCLM 0 _).contDiff
    | exact Complex.imCLM.contDiff.comp (mat2EntryCLM 0 _).contDiff
/-- Smoothness of `immersionSO3 a b α β γ` on $\mathrm{SO}(3) \times S^1$ (product model). -/
theorem contMDiff_immersionSO3_prod (a b α β γ : ℝ) :
    ContMDiff (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 14 → ℝ) ∞ (immersionSO3 a b α β γ) := by
  rw [contMDiff_pi_module_iff]; intro i; simp only [immersionSO3, Matrix.mulVec, dotProduct]
  refine ContMDiff.sum fun j _ =>
    ((contMDiff_repR_entry i j).comp
      (contMDiff_fst (I := 𝓘(ℝ, Fin 3 → ℝ)) (J := 𝓘(ℝ)) (M := SO3) (N := S1))).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 => ℝ) j).contDiff.contMDiff.comp
        ((contMDiff_curveV a b α β γ).comp
          (contMDiff_snd (I := 𝓘(ℝ, Fin 3 → ℝ)) (J := 𝓘(ℝ)) (M := SO3) (N := S1))))
/-- Smoothness of `immersionSO3 a b α β γ` on $\mathrm{SO}(3) \times S^1$ (`Fin 4 → ℝ` model). -/
theorem contMDiff_immersionSO3 (a b α β γ : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 14 → ℝ) ∞ (immersionSO3 a b α β γ) := by
  have hsymm (p : SO3 × S1) : dSO3ProdS1.symm p = p := rfl
  convert (contMDiff_immersionSO3_prod a b α β γ).comp dSO3ProdS1.symm.contMDiff
  ext ⟨g, z⟩ i; simp [hsymm]

/-- Left-invariant coordinate chart map $\psi_{g,z} : \mathbb{R}^4 \to \mathrm{SO}(3) \times S^1$
sending $(t_0, t_1, t_2, \theta) \mapsto (g \exp(t_0 \xi_1) \exp(t_1 \xi_2) \exp(t_2 \xi_3),
z + [\theta])$. -/
def leftInvariantCoord (g : SO3) (z : S1) (u : Fin 4 → ℝ) : SO3 × S1 :=
  (g * so3Exp 0 (u 0) * so3Exp 1 (u 1) * so3Exp 2 (u 2), z + ((u 3 : ℝ) : S1))

private lemma contMDiff_leftInvariantCoord (g : SO3) (z : S1) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (leftInvariantCoord g z) := by
  obtain ⟨g₀, rfl⟩ := TauCeti.SU2.toSO3_surjective g
  let eMat (α : Fin 3) (t : ℝ) := NormedSpace.exp (t • TauCeti.SU2.toMatrix (su2Xi α))
  let q₀ : ℍ[ℝ] := ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm g₀ : unitary ℍ[ℝ]) : ℍ[ℝ])
  let qProd : (Fin 4 → ℝ) → ℍ[ℝ] := fun u =>
    q₀ * complexMatToQuat (eMat 0 (u 0)) * complexMatToQuat (eMat 1 (u 1)) *
      complexMatToQuat (eMat 2 (u 2))
  have he_quat (α : Fin 3) (t : ℝ) :
      ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm (su2Exp α t) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        complexMatToQuat (eMat α t) := by
    rw [← complexMatToQuat_toComplexMatrix
      ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm (su2Exp α t) : unitary ℍ[ℝ]) : ℍ[ℝ]),
      Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply]; rfl
  have hqProd_mem (u : Fin 4 → ℝ) : qProd u ∈ unitary ℍ[ℝ] := by
    have he (α : Fin 3) (t : ℝ) : complexMatToQuat (eMat α t) ∈ unitary ℍ[ℝ] := by
      rw [← he_quat]; exact (Quaternion.unitaryEquivSpecialUnitaryGroup.symm (su2Exp α t)).2
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Quaternion.unitaryEquivSpecialUnitaryGroup.symm g₀).2 (he 0 (u 0)))
      (he 1 (u 1))) (he 2 (u 2))
  have hqProd_cd : ContDiff ℝ ∞ fun u : Fin 4 → ℝ =>
      Quaternion.linearIsometryEquivTuple (qProd u) := by
    have hterm (α : Fin 3) (i : Fin 4) : ContDiff ℝ ∞ fun u : Fin 4 → ℝ =>
        complexMatToQuat (eMat α (u i)) :=
      contDiff_complexMatToQuat.comp ((NormedSpace.contDiff_exp ℝ
        (A := Matrix (Fin 2) (Fin 2) ℂ)).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff).smul
          contDiff_const))
    exact Quaternion.linearIsometryEquivTuple.contDiff.comp
      (((contDiff_const.mul (hterm 0 0)).mul (hterm 1 1)).mul (hterm 2 2))
  have hs3_map : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓡 3) ∞ fun u : Fin 4 → ℝ =>
      s3EquivSU2.symm (g₀ * su2Exp 0 (u 0) * su2Exp 1 (u 1) * su2Exp 2 (u 2)) := by
    have hsu2_eq (u : Fin 4 → ℝ) :
        g₀ * su2Exp 0 (u 0) * su2Exp 1 (u 1) * su2Exp 2 (u 2) =
          Quaternion.unitaryEquivSpecialUnitaryGroup ⟨qProd u, hqProd_mem u⟩ := by
      apply Subtype.ext
      have hq₀ : Quaternion.toComplexMatrix q₀ = (g₀ : Matrix (Fin 2) (Fin 2) ℂ) :=
        Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply g₀
      have he_mat (α : Fin 3) (t : ℝ) : Quaternion.toComplexMatrix
          (complexMatToQuat (eMat α t)) = (su2Exp α t : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← he_quat, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply]
      simp only [Submonoid.coe_mul, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, qProd,
        map_mul, hq₀, he_mat]
    convert hqProd_cd.contMDiff.codRestrict_sphere (fun u => by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_unitary_quaternion_iff]
      exact hqProd_mem u) using 1
    ext u i; rw [hsu2_eq u]; simp [s3EquivSU2]
  have hso3_map : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun u : Fin 4 → ℝ =>
      TauCeti.SU2.toSO3 g₀ * so3Exp 0 (u 0) * so3Exp 1 (u 1) * so3Exp 2 (u 2) := by
    convert (isLocalDiffeomorph_toSO3.contMDiff.comp s3DiffeoSU2.contMDiff).comp hs3_map using 1
    ext u : 1; simp [map_mul, toSO3_su2Exp]
  have hs1 : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ fun u : Fin 4 → ℝ => z + ((u 3 : ℝ) : S1) :=
    (contMDiff_const (c := z)).add ((AddCircle.contMDiff_coe (2 * Real.pi) ∞).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff.contMDiff))
  have hfwd (p : SO3 × S1) : dSO3ProdS1 p = p := rfl
  convert dSO3ProdS1.contMDiff.comp (hso3_map.prodMk hs1)
  ext u i <;> simp [leftInvariantCoord, hfwd]

private lemma so3Exp_add (α : Fin 3) (s t : ℝ) : so3Exp α (s + t) = so3Exp α s * so3Exp α t := by
  rw [← toSO3_su2Exp, ← toSO3_su2Exp, ← toSO3_su2Exp, ← map_mul]; congr 1; apply Subtype.ext
  change NormedSpace.exp ((s + t) • TauCeti.SU2.toMatrix (su2Xi α)) =
    NormedSpace.exp (s • TauCeti.SU2.toMatrix (su2Xi α)) *
      NormedSpace.exp (t • TauCeti.SU2.toMatrix (su2Xi α))
  rw [add_smul]; exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

private lemma so3Exp_zero (α : Fin 3) : so3Exp α 0 = 1 := by
  have h1 : su2Exp α 0 = 1 := Subtype.ext (by
    change NormedSpace.exp ((0 : ℝ) • TauCeti.SU2.toMatrix (su2Xi α)) = 1
    rw [zero_smul, NormedSpace.exp_zero])
  rw [← toSO3_su2Exp α 0, h1, map_one]

end MatrixNormedChart

private lemma hasDerivAt_finset_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ}
    (h : ∀ l, HasDerivAt (f l) (f' l) t₀) : HasDerivAt (fun t => ∑ l, f l t) (∑ l, f' l) t₀ := by
  convert HasDerivAt.sum fun l (_ : l ∈ Finset.univ) => h l; simp
private lemma hasDerivAt_mat_mul_const {n m k : ℕ} {M : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {M' : Matrix (Fin n) (Fin m) ℝ} {t₀ : ℝ} (hM : HasDerivAt M M' t₀)
    (B : Matrix (Fin m) (Fin k) ℝ) : HasDerivAt (fun t => M t * B) (M' * B) t₀ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
    hasDerivAt_finset_sum fun l => (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM i) l).mul_const (B l j)
private lemma hasDerivAt_const_mul_mat {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {M : ℝ → Matrix (Fin m) (Fin k) ℝ} {M' : Matrix (Fin m) (Fin k) ℝ} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) : HasDerivAt (fun t => A * M t) (A * M') t₀ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
    hasDerivAt_finset_sum fun l => (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM l) j).const_mul (A i l)
private lemma hasDerivAt_mat_comp_of_eq {n m : ℕ} {g : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {f : ℝ → ℝ} {y f' : ℝ} {g' : Matrix (Fin n) (Fin m) ℝ} (x : ℝ)
    (hg : HasDerivAt g g' y) (hf : HasDerivAt f f' x) (hy : y = f x) :
    HasDerivAt (fun t => g (f t)) (f' • g') x := by
  subst hy; exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg i) j).scomp x hf
private lemma hasDerivAt_comp_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {f : ℝ → ℝ} {y f' : ℝ} {g' : E} (x : ℝ)
    (hg : HasDerivAt g g' y) (hf : HasDerivAt f f' x) (hy : y = f x) :
    HasDerivAt (g ∘ f) (f' • g') x := by subst hy; exact hg.scomp x hf

private lemma hasDerivAt_repR_so3Exp_mul_const (α : Fin 3) (t₀ : ℝ)
    (B : Matrix (Fin 14) (Fin 14) ℝ) :
    HasDerivAt (fun t : ℝ => (repR (so3Exp α t) : Matrix (Fin 14) (Fin 14) ℝ) * B)
      ((repR (so3Exp α t₀) : Matrix (Fin 14) (Fin 14) ℝ) * (genX α * B)) t₀ := by
  have hshift : (fun t : ℝ => (repR (so3Exp α t) : Matrix (Fin 14) (Fin 14) ℝ)) =
      fun t : ℝ => (repR (so3Exp α t₀) : Matrix (Fin 14) (Fin 14) ℝ) *
        (repR (so3Exp α (t - t₀)) : Matrix (Fin 14) (Fin 14) ℝ) := by
    ext t : 1; rw [← Units.val_mul, ← map_mul, ← so3Exp_add, add_sub_cancel]
  have hd0 := hasDerivAt_mat_comp_of_eq t₀
    (hasDerivAt_repR_so3Exp α) ((hasDerivAt_id t₀).sub_const t₀) (sub_self t₀).symm
  dsimp only [id_eq] at hd0; rw [one_smul] at hd0
  have hshift' : (fun t : ℝ => (repR (so3Exp α t) : Matrix (Fin 14) (Fin 14) ℝ) * B) =
      fun t : ℝ => ((repR (so3Exp α t₀) : Matrix (Fin 14) (Fin 14) ℝ) *
        (repR (so3Exp α (t - t₀)) : Matrix (Fin 14) (Fin 14) ℝ)) * B :=
    congrArg (fun f : ℝ → Matrix (Fin 14) (Fin 14) ℝ => fun t => f t * B) hshift
  rw [hshift']
  convert hasDerivAt_mat_mul_const (hasDerivAt_const_mul_mat _ hd0) B using 1; rw [Matrix.mul_assoc]

private lemma hasDerivAt_mulVec_const {n m : ℕ} {M : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {M' : Matrix (Fin n) (Fin m) ℝ} {t₀ : ℝ} (hM : HasDerivAt M M' t₀) (v : Fin m → ℝ) :
    HasDerivAt (fun t => M t *ᵥ v) (M' *ᵥ v) t₀ :=
  hasDerivAt_pi.2 fun i =>
    hasDerivAt_finset_sum fun j => (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul_const (v j)

private lemma hasDerivAt_const_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {v : ℝ → Fin m → ℝ} {v' : Fin m → ℝ} {t₀ : ℝ} (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t => A *ᵥ v t) (A *ᵥ v') t₀ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_finset_sum fun j => (hasDerivAt_pi.mp hv j).const_mul (A i j)

private lemma partialDeriv1_eq_deriv_single {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)}
    {u : Fin m → ℝ} {α : Fin m} {v : Fin q → ℝ} (hf : DifferentiableAt ℝ f u)
    (hd : HasDerivAt (fun s : ℝ => f (u + Pi.single α s)) v 0) : partialDeriv1 f u α = v := by
  have hline : HasDerivAt (fun s : ℝ => u + Pi.single α s) (Pi.single α 1) 0 := by
    convert (hasDerivAt_const (0 : ℝ) u).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single α (1 : ℝ))) using 1
    · ext s j; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : j = α <;> simp [h]
    · simp
  have hf0 : HasFDerivAt f (fderiv ℝ f u) (u + Pi.single α 0) := by simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hline).unique hd

private lemma partialDeriv2_zero_eq_deriv_single {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)}
    {p r : Fin m} {v : Fin q → ℝ} (hf : ContDiff ℝ 2 f)
    (hd : HasDerivAt (fun t : ℝ => partialDeriv1 f (Pi.single p t) r) v 0) :
    partialDeriv2 f 0 p r = v := by
  have hd' : HasDerivAt (fun s : ℝ => (fderiv ℝ f (Pi.single p s)) (Pi.single r 1)) v 0 := hd
  have hd0 : HasDerivAt (fun s : ℝ => (fderiv ℝ f (0 + Pi.single p s)) (Pi.single r 1)) v 0 := by
    simpa [zero_add] using hd'
  exact partialDeriv1_eq_deriv_single
    (((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) 0).clm_apply
      (differentiableAt_const _)) hd0

/-- Index equivalence between `OscIndex 4` and the `14` columns of `osculatingMat`. -/
def oscIndexEquiv14 : OscIndex 4 ≃ Fin 14 where
  toFun
    | Sum.inl 3 => 0 | Sum.inr ⟨(3, 3), _⟩ => 1
    | Sum.inl 0 => 2 | Sum.inl 1 => 3 | Sum.inl 2 => 4
    | Sum.inr ⟨(0, 3), _⟩ => 5 | Sum.inr ⟨(1, 3), _⟩ => 6 | Sum.inr ⟨(2, 3), _⟩ => 7
    | Sum.inr ⟨(0, 0), _⟩ => 8 | Sum.inr ⟨(0, 1), _⟩ => 9 | Sum.inr ⟨(0, 2), _⟩ => 10
    | Sum.inr ⟨(1, 1), _⟩ => 11 | Sum.inr ⟨(1, 2), _⟩ => 12 | Sum.inr ⟨(2, 2), _⟩ => 13
  invFun
    | 0 => Sum.inl 3 | 1 => Sum.inr ⟨(3, 3), le_rfl⟩
    | 2 => Sum.inl 0 | 3 => Sum.inl 1 | 4 => Sum.inl 2
    | 5 => Sum.inr ⟨(0, 3), by decide⟩ | 6 => Sum.inr ⟨(1, 3), by decide⟩
    | 7 => Sum.inr ⟨(2, 3), by decide⟩ | 8 => Sum.inr ⟨(0, 0), le_rfl⟩
    | 9 => Sum.inr ⟨(0, 1), by decide⟩ | 10 => Sum.inr ⟨(0, 2), by decide⟩
    | 11 => Sum.inr ⟨(1, 1), le_rfl⟩ | 12 => Sum.inr ⟨(1, 2), by decide⟩
    | 13 => Sum.inr ⟨(2, 2), le_rfl⟩
  left_inv
    | Sum.inl i => by fin_cases i <;> rfl
    | Sum.inr ⟨(i, j), hij⟩ => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  right_inv j := by fin_cases j <;> rfl

private lemma comp_leftInvariantCoord_eval (a b α β γ : ℝ) (g : SO3) (z₀ : ℝ) (u : Fin 4 → ℝ) :
    (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)) u =
      (repR g : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ
        (((repR (so3Exp 0 (u 0)) : Matrix (Fin 14) (Fin 14) ℝ) *
          (repR (so3Exp 1 (u 1)) : Matrix (Fin 14) (Fin 14) ℝ) *
          (repR (so3Exp 2 (u 2)) : Matrix (Fin 14) (Fin 14) ℝ)) *ᵥ
          ansatzV a b α β γ (z₀ + u 3)) := by
  simp only [Function.comp_apply, immersionSO3, leftInvariantCoord, map_mul, Units.val_mul,
    ← AddCircle.coe_add, curveV_mk, Matrix.mul_assoc, Matrix.mulVec_mulVec]

private lemma contDiff_comp_leftInvariantCoord (a b α β γ : ℝ) (g : SO3) (z₀ : ℝ) :
    ContDiff ℝ ∞ (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)) :=
  contMDiff_iff_contDiff.mp
    ((contMDiff_immersionSO3 a b α β γ).comp (contMDiff_leftInvariantCoord g (z₀ : S1)))

private lemma partialDeriv1_comp_leftInvariantCoord_so3 (a b α β γ : ℝ) (g : SO3) (z₀ : ℝ)
    (i j : Fin 3) (hij : i ≤ j) (t : ℝ) :
    partialDeriv1 (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1))
      (Pi.single i.castSucc t) j.castSucc =
      (repR g : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ
        (((repR (so3Exp i t) : Matrix (Fin 14) (Fin 14) ℝ) * genX j) *ᵥ
          ansatzV a b α β γ z₀) := by
  refine partialDeriv1_eq_deriv_single
    ((contDiff_comp_leftInvariantCoord a b α β γ g z₀).differentiable (by decide) _) ?_
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hfn : (fun s : ℝ => (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1))
        (Pi.single i.castSucc t + Pi.single i.castSucc s)) =
        fun s => (repR g : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ
          (((repR (so3Exp i (t + s)) : Matrix (Fin 14) (Fin 14) ℝ) * 1) *ᵥ
            ansatzV a b α β γ z₀) := by
      ext s : 1; rw [comp_leftInvariantCoord_eval]; fin_cases i <;> simp [so3Exp_zero]
    have hd1 := hasDerivAt_mat_comp_of_eq (0 : ℝ) (hasDerivAt_repR_so3Exp_mul_const i t 1)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add t) (add_zero t).symm
    rw [one_smul] at hd1; rw [hfn]
    simpa using hasDerivAt_const_mulVec (repR g : Matrix (Fin 14) (Fin 14) ℝ)
      (hasDerivAt_mulVec_const hd1 (ansatzV a b α β γ z₀))
  · have hfn : (fun s : ℝ => (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1))
        (Pi.single i.castSucc t + Pi.single j.castSucc s)) =
        fun s => ((repR g : Matrix (Fin 14) (Fin 14) ℝ) *
          (repR (so3Exp i t) : Matrix (Fin 14) (Fin 14) ℝ)) *ᵥ
          (((repR (so3Exp j s) : Matrix (Fin 14) (Fin 14) ℝ) * 1) *ᵥ
            ansatzV a b α β γ z₀) := by
      ext s : 1; rw [comp_leftInvariantCoord_eval, Matrix.mulVec_mulVec]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hlt (by decide) | simp [so3Exp_zero, Matrix.mul_assoc]
    rw [hfn, Matrix.mulVec_mulVec]; simpa [so3Exp_zero, Matrix.mul_assoc] using
      hasDerivAt_const_mulVec
        ((repR g : Matrix (Fin 14) (Fin 14) ℝ) * (repR (so3Exp i t) : Matrix (Fin 14) (Fin 14) ℝ))
        (hasDerivAt_mulVec_const (hasDerivAt_repR_so3Exp_mul_const j 0 1) (ansatzV a b α β γ z₀))

private lemma partialDeriv1_comp_leftInvariantCoord_theta_along (a b α β γ : ℝ) (g : SO3)
    (z₀ : ℝ) (i : Fin 3) (t : ℝ) :
    partialDeriv1 (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1))
      (Pi.single i.castSucc t) 3 =
      (repR g : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ
        ((repR (so3Exp i t) : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ ansatzV' a b α β γ z₀) := by
  refine partialDeriv1_eq_deriv_single
    ((contDiff_comp_leftInvariantCoord a b α β γ g z₀).differentiable (by decide) _) ?_
  have hline : (fun s : ℝ => (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1))
      (Pi.single i.castSucc t + Pi.single 3 s)) =
      fun s => ((repR g : Matrix (Fin 14) (Fin 14) ℝ) *
        (repR (so3Exp i t) : Matrix (Fin 14) (Fin 14) ℝ)) *ᵥ ansatzV a b α β γ (z₀ + s) := by
    ext s : 1; rw [comp_leftInvariantCoord_eval, Matrix.mulVec_mulVec]
    fin_cases i <;> simp [so3Exp_zero]
  rw [hline, Matrix.mulVec_mulVec]
  have hd := hasDerivAt_comp_of_eq (0 : ℝ) (hasDerivAt_ansatzV a b α β γ z₀)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add z₀) (add_zero z₀).symm
  rw [one_smul] at hd; exact hasDerivAt_const_mulVec
    ((repR g : Matrix (Fin 14) (Fin 14) ℝ) * (repR (so3Exp i t) : Matrix (Fin 14) (Fin 14) ℝ)) hd
private lemma partialDeriv1_comp_leftInvariantCoord_theta_shift (a b α β γ : ℝ) (g : SO3)
    (z₀ θ : ℝ) :
    partialDeriv1 (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1))
      (Pi.single 3 θ) 3 =
      (repR g : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ ansatzV' a b α β γ (z₀ + θ) := by
  refine partialDeriv1_eq_deriv_single
    ((contDiff_comp_leftInvariantCoord a b α β γ g z₀).differentiable (by decide) _) ?_
  have hline : (fun s : ℝ => (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1))
      (Pi.single 3 θ + Pi.single 3 s)) =
      fun s => (repR g : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ ansatzV a b α β γ (z₀ + θ + s) := by
    ext s : 1; rw [comp_leftInvariantCoord_eval]; simp [so3Exp_zero, add_assoc]
  rw [hline]; have hd := hasDerivAt_comp_of_eq (0 : ℝ) (hasDerivAt_ansatzV a b α β γ (z₀ + θ))
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z₀ + θ)) (add_zero (z₀ + θ)).symm
  rw [one_smul] at hd; exact hasDerivAt_const_mulVec (repR g : Matrix (Fin 14) (Fin 14) ℝ) hd

/-- In left-invariant coordinates `(t_0, t_1, t_2, θ)` around `(g, z₀)`, the `14` osculating
vectors of `immersionSO3 a b α β γ` are `R(g)` applied to the columns of `osculatingMat`. -/
theorem osculatingFamily_comp_leftInvariantCoord (a b α β γ : ℝ) (g : SO3) (z₀ : ℝ)
    (k : OscIndex 4) :
    osculatingFamily (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)) 0 k =
      (repR g : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ
        osculatingCols a b α β γ z₀ (oscIndexEquiv14 k) := by
  let F := immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)
  let G : Matrix (Fin 14) (Fin 14) ℝ := (repR g : Matrix (Fin 14) (Fin 14) ℝ)
  have hcd2 : ContDiff ℝ 2 F := (contDiff_comp_leftInvariantCoord a b α β γ g z₀).of_le (by decide)
  have h1_i (i : Fin 3) : partialDeriv1 F 0 i.castSucc = G *ᵥ (genX i *ᵥ ansatzV a b α β γ z₀) := by
    simpa [F, G, so3Exp_zero] using
      partialDeriv1_comp_leftInvariantCoord_so3 a b α β γ g z₀ i i le_rfl 0
  have h1_3 : partialDeriv1 F 0 3 = G *ᵥ ansatzV' a b α β γ z₀ := by
    simpa [F, G, so3Exp_zero] using
      partialDeriv1_comp_leftInvariantCoord_theta_along a b α β γ g z₀ 0 0
  have h2_33 : partialDeriv2 F 0 3 3 = G *ᵥ ansatzV'' a b α β γ z₀ := by
    refine partialDeriv2_zero_eq_deriv_single hcd2 ?_
    rw [funext (partialDeriv1_comp_leftInvariantCoord_theta_shift a b α β γ g z₀)]
    have hd := hasDerivAt_comp_of_eq (0 : ℝ) (hasDerivAt_ansatzV' a b α β γ z₀)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add z₀) (add_zero z₀).symm
    rw [one_smul] at hd; exact hasDerivAt_const_mulVec G hd
  have h2_i3 (i : Fin 3) :
      partialDeriv2 F 0 i.castSucc 3 = G *ᵥ (genX i *ᵥ ansatzV' a b α β γ z₀) := by
    refine partialDeriv2_zero_eq_deriv_single hcd2 ?_
    have hline : (fun t : ℝ => partialDeriv1 F (Pi.single i.castSucc t) 3) =
        fun t => G *ᵥ (((repR (so3Exp i t) : Matrix (Fin 14) (Fin 14) ℝ) * 1) *ᵥ
          ansatzV' a b α β γ z₀) := by
      ext t : 1; rw [Matrix.mul_one]
      exact partialDeriv1_comp_leftInvariantCoord_theta_along a b α β γ g z₀ i t
    rw [hline]; simpa [so3Exp_zero] using hasDerivAt_const_mulVec G
      (hasDerivAt_mulVec_const (hasDerivAt_repR_so3Exp_mul_const i 0 1) (ansatzV' a b α β γ z₀))
  have h2_ij (i j : Fin 3) (hij : i ≤ j) :
      partialDeriv2 F 0 i.castSucc j.castSucc =
        G *ᵥ ((genX i * genX j) *ᵥ ansatzV a b α β γ z₀) := by
    refine partialDeriv2_zero_eq_deriv_single hcd2 ?_
    rw [funext (partialDeriv1_comp_leftInvariantCoord_so3 a b α β γ g z₀ i j hij)]
    simpa [so3Exp_zero] using hasDerivAt_const_mulVec G
      (hasDerivAt_mulVec_const (hasDerivAt_repR_so3Exp_mul_const i 0 (genX j))
        (ansatzV a b α β γ z₀))
  rcases k with i | ⟨⟨i, j⟩, hij⟩
  · fin_cases i <;> dsimp only <;>
      first | exact h1_i 0 | exact h1_i 1 | exact h1_i 2 | exact h1_3
  · fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    all_goals first
      | exact absurd hij (by decide)
      | exact h2_ij 0 0 (by decide) | exact h2_ij 0 1 (by decide) | exact h2_ij 0 2 (by decide)
      | exact h2_ij 1 1 (by decide) | exact h2_ij 1 2 (by decide) | exact h2_ij 2 2 (by decide)
      | exact h2_i3 0 | exact h2_i3 1 | exact h2_i3 2 | exact h2_33

/-- Constant osculating determinant of $F(g, z) = R(g) v(z)$ on $\mathrm{SO}(3) \times S^1$. -/
theorem thm_main_const_det (a b α β γ : ℝ) (g : SO3) (z₀ : ℝ) :
    (Matrix.of fun i j : Fin 14 =>
      osculatingFamily (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)) 0
        (oscIndexEquiv14.symm j) i).det =
      -(50625 / 2 : ℝ) * a * b * α ^ 4 * β ^ 6 * γ ^ 2 := by
  have hmat : (Matrix.of fun i j : Fin 14 =>
        osculatingFamily (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)) 0
          (oscIndexEquiv14.symm j) i) =
      (repR g : Matrix (Fin 14) (Fin 14) ℝ) * osculatingMat a b α β γ z₀ := by
    ext i j; simp only [Matrix.of_apply, osculatingFamily_comp_leftInvariantCoord,
      Equiv.apply_symm_apply]; rfl
  rw [hmat, Matrix.det_mul, det_repR, one_mul, det_osculatingMat]
private lemma isFreeAtEuclidean_comp_leftInvariantCoord
    {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (g : SO3) (z₀ : ℝ) :
    IsFreeAtEuclidean (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)) 0 := by
  refine ⟨((contDiff_comp_leftInvariantCoord a b α β γ g z₀).of_le
    (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt, ?_⟩
  let L : (Fin 14 → ℝ) ≃ₗ[ℝ] (Fin 14 → ℝ) :=
    { toLinearMap := Matrix.mulVecLin (repR g : Matrix (Fin 14) (Fin 14) ℝ)
      invFun := fun v => (((repR g)⁻¹ : GL (Fin 14) ℝ) : Matrix (Fin 14) (Fin 14) ℝ) *ᵥ v
      left_inv := fun v => by
        simp only [Matrix.mulVecLin_apply, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      right_inv := fun v => by
        simp only [Matrix.mulVecLin_apply, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] }
  have hfam : osculatingFamily (immersionSO3 a b α β γ ∘ leftInvariantCoord g (z₀ : S1)) 0 =
      L ∘ osculatingCols a b α β γ z₀ ∘ oscIndexEquiv14 := by
    ext k i; exact congrFun (osculatingFamily_comp_leftInvariantCoord a b α β γ g z₀ k) i
  rw [hfam]; exact ((LinearMap.linearIndependent_iff L.toLinearMap (LinearEquiv.ker L)).mpr
    (linearIndependent_osculatingCols ha hb hα hβ hγ z₀)).comp
    oscIndexEquiv14 oscIndexEquiv14.injective
private lemma isFreeAt_iff {m q : ℕ} {H : Type*} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (Fin m → ℝ) H) (f : M → (Fin q → ℝ)) (p : M) :
    IsFreeAt I f p ↔
      IsFreeAtEuclidean (writtenInExtChartAt I 𝓘(ℝ, Fin q → ℝ) p f) (extChartAt I p p) := Iff.rfl
private lemma isFreeAt_model_iff {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ)) (x : Fin m → ℝ) :
    IsFreeAt 𝓘(ℝ, Fin m → ℝ) f x ↔ IsFreeAtEuclidean f x := by
  rw [isFreeAt_iff]; simp [writtenInExtChartAt]

private lemma isFreeAt_of_comp_localDiffeomorphAt {m q : ℕ}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (Fin m → ℝ) M']
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M']
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]
    {φ : M' → M} {p' : M'} (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ φ p')
    {f : M → (Fin q → ℝ)} (hf : IsFreeAt 𝓘(ℝ, Fin m → ℝ) (f ∘ φ) p') :
    IsFreeAt 𝓘(ℝ, Fin m → ℝ) f (φ p') := by
  let c := chartAt (Fin m → ℝ) (φ p')
  obtain ⟨e, he, hp'e, he_ext, hgerm⟩ := hφ.exists_mem_maximalAtlas_extend_eventuallyEq
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin m → ℝ)) (φ p'))
    (mem_chart_source (Fin m → ℝ) (φ p'))
  let u' := extChartAt 𝓘(ℝ, Fin m → ℝ) p' p'
  let χ : (Fin m → ℝ) → (Fin m → ℝ) :=
    (e.extend 𝓘(ℝ, Fin m → ℝ)) ∘ (extChartAt 𝓘(ℝ, Fin m → ℝ) p').symm
  let g : (Fin m → ℝ) → (Fin q → ℝ) := (f ∘ φ) ∘ (e.extend 𝓘(ℝ, Fin m → ℝ)).symm
  have hχ_u' : χ u' = e.extend 𝓘(ℝ, Fin m → ℝ) p' := by simp [χ, u']
  have h1_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
      (extChartAt 𝓘(ℝ, Fin m → ℝ) p').symm u' := by
    simpa [extChartAt, u'] using
      (chartAt (Fin m → ℝ) p').isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin m → ℝ)) p')
        (mem_chart_target (Fin m → ℝ) p')
  have h2_loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
      (e.extend 𝓘(ℝ, Fin m → ℝ)) ((extChartAt 𝓘(ℝ, Fin m → ℝ) p').symm u') := by
    simpa [extChartAt, u'] using e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hp'e
  have hχ_loc := h1_loc.comp (P := Fin m → ℝ) (K := 𝓘(ℝ, Fin m → ℝ)) h2_loc
  have hgerm' : (g ∘ χ) =ᶠ[𝓝 u']
      writtenInExtChartAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin q → ℝ) p' (f ∘ φ) := by
    have hcont : ContinuousAt (extChartAt 𝓘(ℝ, Fin m → ℝ) p').symm u' :=
      continuousAt_extChartAt_symm p'
    rw [ContinuousAt, show (extChartAt 𝓘(ℝ, Fin m → ℝ) p').symm u' = p' by simp [extChartAt, u']]
      at hcont
    filter_upwards [hcont.eventually ((e.isOpen_extend_source (I := 𝓘(ℝ, Fin m → ℝ))).mem_nhds
      (by simpa using hp'e))] with y hy
    simp only [g, χ, writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    rw [(e.extend 𝓘(ℝ, Fin m → ℝ)).left_inv hy]
  have hχ_inv_loc := hχ_loc.localInverse_isLocalDiffeomorphAt
  have hχ_inv_cd0 : ContDiffWithinAt ℝ ∞ hχ_loc.localInverse univ (χ u') := by
    have h2 := (contMDiffAt_iff.mp hχ_inv_loc.contMDiffAt).2
    simp only [extChartAt, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Set.range_id] at h2
    exact h2
  have hχ_inv_cd : ContDiffAt ℝ 2 hχ_loc.localInverse (χ u') :=
    (contDiffWithinAt_univ.mp hχ_inv_cd0).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hχ_inv_inj : Function.Injective (fderiv ℝ hχ_loc.localInverse (χ u')) := by
    intro v₁ v₂ hv
    apply (hχ_inv_loc.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0)).injective
      (a₁ := (v₁ : TangentSpace 𝓘(ℝ, Fin m → ℝ) (χ u')))
      (a₂ := (v₂ : TangentSpace 𝓘(ℝ, Fin m → ℝ) (χ u')))
    change (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) hχ_loc.localInverse (χ u')) v₁ =
      (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) hχ_loc.localInverse (χ u')) v₂
    rw [mfderiv_eq_fderiv]; exact congrArg (NormedSpace.fromTangentSpace _).symm hv
  have h1 : IsFreeAtEuclidean (g ∘ χ) (hχ_loc.localInverse (χ u')) := by
    rw [hχ_loc.localInverse_left_inv hχ_loc.localInverse_mem_target]
    exact ((isFreeAt_iff _ _ _).mp hf).congr_nhds hgerm'.symm
  have hg_free : IsFreeAtEuclidean g (χ u') :=
    (h1.comp hχ_inv_cd hχ_inv_inj).congr_nhds (hχ_loc.localInverse_eventuallyEq_right.fun_comp g)
  have hbase : extChartAt 𝓘(ℝ, Fin m → ℝ) (φ p') (φ p') = χ u' := by
    rw [hχ_u', extChartAt, ← he_ext]
  rw [isFreeAt_iff, hbase]; exact hg_free.congr_nhds
    (by
      rw [hχ_u']
      simpa [g, writtenInExtChartAt, c, extChartAt, Function.comp_assoc] using hgerm.fun_comp f)

private lemma isLocalDiffeomorphAt_leftInvariantCoord (g : SO3) (z : S1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (leftInvariantCoord g z) 0 := by
  have hcoord := contMDiff_leftInvariantCoord g z
  obtain ⟨z₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hfree1 := isFreeAtEuclidean_comp_leftInvariantCoord one_ne_zero one_ne_zero one_ne_zero
    one_ne_zero one_ne_zero g z₀
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hcoord.contMDiffOn
    isOpen_univ (mem_univ 0) BoundarylessManifold.isInteriorPoint (by decide) ?_ rfl
  intro u v huv
  have hchain := mfderiv_comp (0 : Fin 4 → ℝ)
    ((contMDiff_immersionSO3 1 1 1 1 1).mdifferentiableAt (by decide))
    (hcoord.mdifferentiableAt (by decide))
  have h1 := congrArg (fun L => L u) hchain; have h2 := congrArg (fun L => L v) hchain
  rw [ContinuousLinearMap.comp_apply, huv] at h1
  have heq : (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 14 → ℝ)
      (immersionSO3 1 1 1 1 1 ∘ leftInvariantCoord g (z₀ : S1)) 0) u =
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 14 → ℝ)
      (immersionSO3 1 1 1 1 1 ∘ leftInvariantCoord g (z₀ : S1)) 0) v := h1.trans h2.symm
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at heq
  exact hfree1.injective_fderiv ((NormedSpace.fromTangentSpace _).symm.injective heq)

/-- Osculating freeness of $F(g, z) = R(g) \cdot v(z)$ on $\mathrm{SO}(3) \times S^1$ for all
nonzero parameters $a, b, \alpha, \beta, \gamma$. -/
theorem thm_main_free_SO3 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) (immersionSO3 a b α β γ) := by
  refine ⟨(contMDiff_immersionSO3 a b α β γ).of_le (by decide), fun ⟨g, z⟩ => ?_⟩
  obtain ⟨z₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hp0 : leftInvariantCoord g (z₀ : S1) 0 = (g, (z₀ : S1)) := by
    simp [leftInvariantCoord, so3Exp_zero]
  rw [← hp0]; exact isFreeAt_of_comp_localDiffeomorphAt
    (isLocalDiffeomorphAt_leftInvariantCoord g (z₀ : S1))
    ((isFreeAt_model_iff _ _).mpr (isFreeAtEuclidean_comp_leftInvariantCoord ha hb hα hβ hγ g z₀))

private lemma isImmersion_of_idDiffeo {H₁ H₂ F : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {I₁ : ModelWithCorners ℝ H₁ H₁} [I₁.Boundaryless]
    {I₂ : ModelWithCorners ℝ H₂ H₂} {M : Type*} [TopologicalSpace M]
    {c₁ : ChartedSpace H₁ M} [IsManifold I₁ ∞ M] {c₂ : ChartedSpace H₂ M}
    (d : M ≃ₘ^∞⟮I₁, I₂⟯ M) (hd_id : ∀ x, d x = x) {f : M → F}
    (hf : Manifold.IsImmersion I₂ 𝓘(ℝ, F) 2 f) : Manifold.IsImmersion I₁ 𝓘(ℝ, F) 2 f := by
  have hcd := d.contMDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞); have hf_cd := hf.contMDiff
  have himm : Manifold.IsImmersion I₁ 𝓘(ℝ, F) 2 (f ∘ d) := by
    refine (hf_cd.comp hcd).isImmersion_of_injective_mfderiv (by decide) fun x => ?_
    change Function.Injective (mfderiv I₁ 𝓘(ℝ, F) (f ∘ d) x)
    rw [mfderiv_comp x (hf_cd.mdifferentiableAt (by decide)) (hcd.mdifferentiableAt (by decide))]
    exact ((TauCeti.isImmersion_iff_forall_isImmersionAt.mp hf (d x)).mfderiv_injective
      (by decide)).comp
      ((d.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by decide)).injective
  rwa [show f ∘ d = f from funext fun x => congrArg f (hd_id x)] at himm

private lemma isImmersion_prodS1 {E X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ E E) (hI : (⇑I : E → E) = id)
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
    (φ : E × ℝ ≃ₜ (Fin 4 → ℝ)) (hφ : ContDiff ℝ ∞ φ) (hφ_inv : ContDiff ℝ ∞ φ.symm)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : X × S1 → F}
    (hf : let _ := prodS1Charted X φ; Manifold.IsImmersion 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, F) 2 f) :
    Manifold.IsImmersion (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) 2 f :=
  have hman : IsManifold (I.prod 𝓘(ℝ)) ∞ (X × S1) := inferInstance
  let _ : ChartedSpace (E × ℝ) (X × S1) := (inferInstance : ChartedSpace (ModelProd E ℝ) (X × S1))
  have _ : IsManifold (I.prod 𝓘(ℝ)) ∞ (X × S1) := hman
  have _ := boundaryless_prod_of_coe_id I hI 𝓘(ℝ) rfl
  isImmersion_of_idDiffeo (c₂ := prodS1Charted X φ)
    (prodS1Diffeo I hI X φ hφ hφ_inv) (fun _ => rfl) hf
private lemma isImmersion_fin3S1 {X F : Type*} [TopologicalSpace X] [ChartedSpace (Fin 3 → ℝ) X]
    [IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : X × S1 → F}
    (hf : let _ := prodS1Charted X fin3ProdRealHomeoFin4
      Manifold.IsImmersion 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, F) 2 f) :
    Manifold.IsImmersion (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) 2 f :=
  isImmersion_prodS1 𝓘(ℝ, Fin 3 → ℝ) rfl fin3ProdRealHomeoFin4
    contDiff_fin3ProdRealHomeoFin4 contDiff_fin3ProdRealHomeoFin4_symm hf
private lemma isImmersion_sphereS1 {X F : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : X × S1 → F}
    (hf : let _ := prodS1Charted X lp3ProdRealHomeoFin4
      Manifold.IsImmersion 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, F) 2 f) :
    Manifold.IsImmersion ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, F) 2 f :=
  isImmersion_prodS1 (𝓡 3) rfl lp3ProdRealHomeoFin4
    contDiff_lp3ProdRealHomeoFin4 contDiff_lp3ProdRealHomeoFin4_symm hf
private lemma isFreeMap_of_sphereDiffeo {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X₁] [IsManifold (𝓡 3) ∞ X₁]
    [TopologicalSpace X₂] [ChartedSpace (Fin 3 → ℝ) X₂] [IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ X₂]
    (ψ : X₁ ≃ₘ^∞⟮𝓡 3, 𝓘(ℝ, Fin 3 → ℝ)⟯ X₂) {f : X₂ × S1 → (Fin 14 → ℝ)}
    (hf : let _ := prodS1Charted X₂ fin3ProdRealHomeoFin4; IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) f) :
    let _ := prodS1Charted X₁ lp3ProdRealHomeoFin4
    IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) (fun p : X₁ × S1 => f (ψ p.1, p.2)) := by
  have _ := boundaryless_prod_of_coe_id (𝓡 3) rfl 𝓘(ℝ) rfl
  have _ := boundaryless_prod_of_coe_id 𝓘(ℝ, Fin 3 → ℝ) rfl 𝓘(ℝ) rfl
  let d₁ := prodS1Diffeo (𝓡 3) rfl X₁ lp3ProdRealHomeoFin4
    contDiff_lp3ProdRealHomeoFin4 contDiff_lp3ProdRealHomeoFin4_symm
  let d₂ := prodS1Diffeo 𝓘(ℝ, Fin 3 → ℝ) rfl X₂ fin3ProdRealHomeoFin4
    contDiff_fin3ProdRealHomeoFin4 contDiff_fin3ProdRealHomeoFin4_symm
  let _ : ChartedSpace (Fin 4 → ℝ) (X₁ × S1) := prodS1Charted X₁ lp3ProdRealHomeoFin4
  let _ : ChartedSpace (Fin 4 → ℝ) (X₂ × S1) := prodS1Charted X₂ fin3ProdRealHomeoFin4
  let _ : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (X₁ × S1) :=
    prodS1Manifold (𝓡 3) rfl X₁ lp3ProdRealHomeoFin4
      contDiff_lp3ProdRealHomeoFin4 contDiff_lp3ProdRealHomeoFin4_symm
  let _ : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ (X₂ × S1) :=
    prodS1Manifold 𝓘(ℝ, Fin 3 → ℝ) rfl X₂ fin3ProdRealHomeoFin4
      contDiff_fin3ProdRealHomeoFin4 contDiff_fin3ProdRealHomeoFin4_symm
  let Φinf := (d₁.symm.trans (ψ.prodCongr (Diffeomorph.refl (I := 𝓘(ℝ)) (M := S1) ∞))).trans d₂
  have hΦ : ∀ p : X₁ × S1, Φinf p = (ψ p.1, p.2) := fun _ => rfl
  convert (IsFreeMap_comp_diffeomorph_iff
    { toEquiv := Φinf.toEquiv, contMDiff_toFun := Φinf.contMDiff.of_le (by decide)
      contMDiff_invFun := Φinf.symm.contMDiff.of_le (by decide) } f).mpr hf
  exact congrArg f (hΦ _).symm
/-- $C^2$ immersion property of $F(g, z) = R(g) \cdot v(z)$ on $\mathrm{SO}(3) \times S^1$. -/
theorem thm_main_immersion_SO3 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : Manifold.IsImmersion (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 14 → ℝ) 2
      (immersionSO3 a b α β γ) :=
  isImmersion_fin3S1 (thm_main_free_SO3 ha hb hα hβ hγ).isImmersion
/-- Osculating freeness of the induced map $P^3 \times S^1 \to \mathbb{R}^{14}$. -/
theorem thm_main_free_P3 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) (immersionP3 a b α β γ) :=
  isFreeMap_of_sphereDiffeo p3DiffeoSO3 (thm_main_free_SO3 ha hb hα hβ hγ)
/-- $C^2$ immersion property of the induced map $P^3 \times S^1 \to \mathbb{R}^{14}$. -/
theorem thm_main_immersion_P3 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : Manifold.IsImmersion ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 14 → ℝ) 2
      (immersionP3 a b α β γ) :=
  isImmersion_sphereS1 (thm_main_free_P3 ha hb hα hβ hγ).isImmersion
/-- Osculating freeness on $P^3 \times S^1$ valued in `EuclideanSpace ℝ (Fin 14)`. -/
theorem thm_main_free_P3Euclidean {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    IsFreeMapEuclideanSpace 𝓘(ℝ, Fin 4 → ℝ) (immersionP3Euclidean a b α β γ) :=
  thm_main_free_P3 ha hb hα hβ hγ
/-- $C^2$ immersion property on $P^3 \times S^1$ valued in `EuclideanSpace ℝ (Fin 14)`. -/
theorem thm_main_immersion_P3Euclidean {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Manifold.IsImmersion ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) 2
      (immersionP3Euclidean a b α β γ) :=
  isImmersion_sphereS1 (thm_main_free_P3Euclidean ha hb hα hβ hγ).isImmersion
/-! ### 4. Corollary 2 (`cor_main`) on $\mathrm{SU}(2) \times S^1$ and $S^3 \times S^1$ -/
/-- The lifted map $F \circ (\varpi \times \mathrm{id}) : \mathrm{SU}(2) \times S^1 \to
\mathbb{R}^{14}$ along the double cover $\varpi : \mathrm{SU}(2) \to \mathrm{SO}(3)$. -/
def immersionSU2 (a b α β γ : ℝ) (p : TauCeti.SU2 × S1) : Fin 14 → ℝ :=
  immersionSO3 a b α β γ (TauCeti.SU2.toSO3 p.1, p.2)
/-- The induced map $S^3 \times S^1 \to \mathbb{R}^{14}$ via $S^3 \simeq \mathrm{SU}(2)$. -/
def immersionS3 (a b α β γ : ℝ) (p : S3 × S1) : Fin 14 → ℝ :=
  immersionSU2 a b α β γ (s3DiffeoSU2 p.1, p.2)
/-- The induced map $S^3 \times S^1 \to \mathbb{R}^{14}$ valued in `EuclideanSpace ℝ (Fin 14)`. -/
def immersionS3Euclidean (a b α β γ : ℝ) (p : S3 × S1) : EuclideanSpace ℝ (Fin 14) :=
  (WithLp.equiv 2 (Fin 14 → ℝ)).symm (immersionS3 a b α β γ p)
private lemma isLocalDiffeomorph_prodMap_toSO3 :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (Prod.map TauCeti.SU2.toSO3 (id : S1 → S1)) := by
  have _ := boundaryless_prod_of_coe_id 𝓘(ℝ, Fin 3 → ℝ) rfl 𝓘(ℝ) rfl
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : S1 → S1) := fun z => by
    convert (Diffeomorph.refl (I := 𝓘(ℝ)) (M := S1) ∞).isLocalDiffeomorph z; ext x; rfl
  have hfwd (q : SO3 × S1) : dSO3ProdS1 q = q := rfl
  have hsymm (q : TauCeti.SU2 × S1) : dSU2ProdS1.symm q = q := rfl
  intro p
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (⇑dSO3ProdS1 ∘ Prod.map TauCeti.SU2.toSO3 (id : S1 → S1) ∘ ⇑dSU2ProdS1.symm) p :=
    ((dSU2ProdS1.symm.isLocalDiffeomorph p).comp (P := SO3 × S1)
      (K := 𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) ((isLocalDiffeomorph_toSO3.prodMap hid) _)).comp
      (P := SO3 × S1) (K := 𝓘(ℝ, Fin 4 → ℝ)) (dSO3ProdS1.isLocalDiffeomorph _)
  rwa [show (⇑dSO3ProdS1 ∘ Prod.map TauCeti.SU2.toSO3 (id : S1 → S1) ∘ ⇑dSU2ProdS1.symm) =
    Prod.map TauCeti.SU2.toSO3 (id : S1 → S1) by
    ext ⟨u, z⟩ <;> simp [hfwd, hsymm]] at h1

private lemma isFreeAt_comp_localDiffeomorphAt {m q : ℕ}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (Fin m → ℝ) M']
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M']
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]
    {φ : M' → M} {p' : M'} (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ φ p')
    {f : M → (Fin q → ℝ)} (hf : IsFreeAt 𝓘(ℝ, Fin m → ℝ) f (φ p')) :
    IsFreeAt 𝓘(ℝ, Fin m → ℝ) (f ∘ φ) p' := by
  have hcont : ContinuousAt (extChartAt 𝓘(ℝ, Fin m → ℝ) (φ p')).symm
      (extChartAt 𝓘(ℝ, Fin m → ℝ) (φ p') (φ p')) := continuousAt_extChartAt_symm (φ p')
  rw [ContinuousAt, show (extChartAt 𝓘(ℝ, Fin m → ℝ) (φ p')).symm
    (extChartAt 𝓘(ℝ, Fin m → ℝ) (φ p') (φ p')) = φ p' by simp [extChartAt]] at hcont
  have hres := isFreeAt_of_comp_localDiffeomorphAt (f := f ∘ φ) hφ.localInverse_isLocalDiffeomorphAt
    (((isFreeAt_iff _ _ _).mp hf).congr_nhds
      ((hφ.localInverse_eventuallyEq_right.fun_comp f).symm.comp_tendsto hcont))
  rwa [hφ.localInverse_left_inv hφ.localInverse_mem_target] at hres

/-- Osculating freeness of the lifted map on $\mathrm{SU}(2) \times S^1$. -/
theorem cor_main_free_SU2 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) (immersionSU2 a b α β γ) := by
  have hcov := isLocalDiffeomorph_prodMap_toSO3
  have hfreeSO3 := thm_main_free_SO3 ha hb hα hβ hγ
  have hcomp : immersionSU2 a b α β γ =
      immersionSO3 a b α β γ ∘ Prod.map TauCeti.SU2.toSO3 (id : S1 → S1) := by ext ⟨u, z⟩; rfl
  rw [hcomp]; exact ⟨hfreeSO3.1.comp (hcov.contMDiff.of_le (by decide)), fun p =>
    isFreeAt_comp_localDiffeomorphAt (f := immersionSO3 a b α β γ) (hcov p)
      (hfreeSO3.2 (Prod.map TauCeti.SU2.toSO3 (id : S1 → S1) p))⟩

/-- $C^2$ immersion property of the lifted map on $\mathrm{SU}(2) \times S^1$. -/
theorem cor_main_immersion_SU2 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : Manifold.IsImmersion (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 14 → ℝ) 2
      (immersionSU2 a b α β γ) :=
  isImmersion_fin3S1 (cor_main_free_SU2 ha hb hα hβ hγ).isImmersion
/-- Osculating freeness of the induced map $S^3 \times S^1 \to \mathbb{R}^{14}$. -/
theorem cor_main_free_S3 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) (immersionS3 a b α β γ) :=
  isFreeMap_of_sphereDiffeo s3DiffeoSU2 (cor_main_free_SU2 ha hb hα hβ hγ)
/-- $C^2$ immersion property of the induced map $S^3 \times S^1 \to \mathbb{R}^{14}$. -/
theorem cor_main_immersion_S3 {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) : Manifold.IsImmersion ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 14 → ℝ) 2
      (immersionS3 a b α β γ) :=
  isImmersion_sphereS1 (cor_main_free_S3 ha hb hα hβ hγ).isImmersion
/-- Osculating freeness on $S^3 \times S^1$ valued in `EuclideanSpace ℝ (Fin 14)`. -/
theorem cor_main_free_S3Euclidean {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    IsFreeMapEuclideanSpace 𝓘(ℝ, Fin 4 → ℝ) (immersionS3Euclidean a b α β γ) :=
  cor_main_free_S3 ha hb hα hβ hγ
/-- $C^2$ immersion property on $S^3 \times S^1$ valued in `EuclideanSpace ℝ (Fin 14)`. -/
theorem cor_main_immersion_S3Euclidean {a b α β γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Manifold.IsImmersion ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) 2
      (immersionS3Euclidean a b α β γ) :=
  isImmersion_sphereS1 (cor_main_free_S3Euclidean ha hb hα hβ hγ).isImmersion

/-- Constant osculating determinant of the lifted map on $\mathrm{SU}(2) \times S^1$. -/
theorem cor_main_const_det (a b α β γ : ℝ) (u : TauCeti.SU2) (z₀ : ℝ) :
    (Matrix.of fun i j : Fin 14 =>
      osculatingFamily (immersionSU2 a b α β γ ∘ fun w : Fin 4 → ℝ =>
        (u * su2Exp 0 (w 0) * su2Exp 1 (w 1) * su2Exp 2 (w 2), (z₀ : S1) + ((w 3 : ℝ) : S1)))
        0 (oscIndexEquiv14.symm j) i).det =
      -(50625 / 2 : ℝ) * a * b * α ^ 4 * β ^ 6 * γ ^ 2 := by
  have hfn : (immersionSU2 a b α β γ ∘ fun w : Fin 4 → ℝ =>
      (u * su2Exp 0 (w 0) * su2Exp 1 (w 1) * su2Exp 2 (w 2), (z₀ : S1) + ((w 3 : ℝ) : S1))) =
      immersionSO3 a b α β γ ∘ leftInvariantCoord (TauCeti.SU2.toSO3 u) (z₀ : S1) := by
    ext w i; simp [immersionSU2, leftInvariantCoord, map_mul, toSO3_su2Exp]
  rw [hfn]; exact thm_main_const_det a b α β γ (TauCeti.SU2.toSO3 u) z₀

/-! ### 5. Non-Vacuity Witness at Unit Parameters -/

/-- Non-vacuity witness at `(a, b, α, β, γ) = (1, 1, 1, 1, 1)`. -/
theorem main_unit_parameters_witness :
    IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) (immersionP3 1 1 1 1 1) ∧
    Manifold.IsImmersion ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 14 → ℝ) 2 (immersionP3 1 1 1 1 1) ∧
    IsFreeMap 𝓘(ℝ, Fin 4 → ℝ) (immersionS3 1 1 1 1 1) ∧
    Manifold.IsImmersion ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 14 → ℝ) 2 (immersionS3 1 1 1 1 1) ∧
    (∀ (g : SO3) (z₀ : ℝ),
      (Matrix.of fun i j : Fin 14 =>
        osculatingFamily (immersionSO3 1 1 1 1 1 ∘ leftInvariantCoord g (z₀ : S1)) 0
          (oscIndexEquiv14.symm j) i).det = -(50625 / 2 : ℝ)) ∧
    (-(50625 / 2 : ℝ) ≠ 0) :=
  ⟨thm_main_free_P3 one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero,
   thm_main_immersion_P3 one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero,
   cor_main_free_S3 one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero,
   cor_main_immersion_S3 one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero,
   fun g z₀ => by simpa using thm_main_const_det 1 1 1 1 1 g z₀, by norm_num⟩

end

end Papers.arxiv_2609_24777
