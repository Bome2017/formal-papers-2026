module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RepresentationTheory.SU2.RotationDescent
public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2609_27192.ComplexSphericalHarmonics
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.RepresentationTheory.Compact.Invariants
import TauCeti.RepresentationTheory.Continuous.Character
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import TauCeti.RepresentationTheory.Continuous.Transport
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Irreducibility and Identification of the `SO(3)` Spherical Harmonic Representations

This module constructs the continuous `SO(3)`-representations on $\mathcal{H}_\ell(S^2)$ and
$\mathcal{H}_\ell^{L^2}(S^2)$, proves strong continuity of `so3ActCont` and `so3ActLp` as well
as operator-norm continuity and unitarity on $\mathcal{H}_\ell^{L^2}(S^2)$, establishes the axial
torus weight-vector identities for `standardHarmonicPoly ℓ r`, bounds the $SO(2)$-invariant
dimension by `1`, and proves irreducibility and equivalence with `TauCeti.SU2.so3SymPowerModel ℓ`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_27192.so3ActCont_mem_sphericalHarmonicCSubmodule`,
  `Papers.arxiv_2609_27192.so3ActLp_mem_sphericalHarmonicCLpSubmodule`
- `Papers.arxiv_2609_27192.so3HarmonicContRep`, `Papers.arxiv_2609_27192.so3HarmonicLpRep`,
  `Papers.arxiv_2609_27192.isUnitary_so3HarmonicLpRep`,
  `Papers.arxiv_2609_27192.sphericalHarmonicEquivContLp`
- `Papers.arxiv_2609_27192.so3ActCont_torusExp_standardHarmonicPoly`,
  `Papers.arxiv_2609_27192.sphereEvalC_standardHarmonicPoly_ne_zero`
- `Papers.arxiv_2609_27192.finrank_invariants_so3HarmonicLpRep_restrict_le_one`,
  `Papers.arxiv_2609_27192.finrank_invariants_so3SymPowerModel_stabilizer_pos`
- `Papers.arxiv_2609_27192.isIrreducible_so3HarmonicLpRep`,
  `Papers.arxiv_2609_27192.isIrreducible_so3HarmonicContRep`,
  `Papers.arxiv_2609_27192.nonempty_equiv_so3HarmonicLpRep_so3SymPowerModel`

## Source correspondence

Supports Section 4.4 of `RotTransSC2_revised.tex`
(`arXiv:2609.27192v1`, lines 574–680).
-/

public section

open scoped InnerProductSpace ComplexConjugate ENNReal Matrix
open MeasureTheory Metric Set

namespace Papers.arxiv_2609_27192

/-! ### Part 1: `SO(3)` invariance and continuous representations on spherical harmonics -/

private lemma so3ActCont_sphereEvalC (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p : MvPolynomial (Fin 3) ℂ) :
    so3ActCont g (sphereEvalC p) =
      sphereEvalC (MvPolynomial.linearSubst
        (((g⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).map
          Complex.ofRealHom) p) := by
  ext u
  rw [so3ActCont_apply, sphereEvalC_apply, sphereEvalC_apply, MvPolynomial.eval_linearSubst]
  refine congrArg (fun v ↦ MvPolynomial.eval v p) (funext fun i ↦ ?_)
  rw [Matrix.SpecialOrthogonalGroup.coe_actSphere,
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, Complex.ofReal_sum]
  simp [Matrix.mulVec, dotProduct, Complex.ofReal_mul]

/-- The `SO(3)` action `so3ActCont` preserves `sphericalHarmonicCSubmodule ℓ`. -/
theorem so3ActCont_mem_sphericalHarmonicCSubmodule {ℓ : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {Y : C(SphereS2, ℂ)}
    (hY : Y ∈ sphericalHarmonicCSubmodule ℓ) :
    so3ActCont g Y ∈ sphericalHarmonicCSubmodule ℓ := by
  rcases (mem_sphericalHarmonicCSubmodule_iff).mp hY with ⟨p, hp, rfl⟩
  let M₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    ((g⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  have hM₀ : M₀ * M₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (g⁻¹).2.1
  have hM : M₀.map Complex.ofRealHom * (M₀.map Complex.ofRealHom)ᵀ = 1 := by
    ext i j
    have hij := congrFun (congrFun hM₀ i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using
      congrArg Complex.ofReal hij
  rw [so3ActCont_sphereEvalC]
  exact sphereEvalC_mem_sphericalHarmonicCSubmodule
    (MvPolynomial.linearSubst_mem_harmonicSubmodule hM hp)

/-- The `SO(3)` action `so3ActLp` preserves `sphericalHarmonicCLpSubmodule ℓ`. -/
theorem so3ActLp_mem_sphericalHarmonicCLpSubmodule {ℓ : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ sphericalHarmonicCLpSubmodule ℓ) :
    so3ActLp g F ∈ sphericalHarmonicCLpSubmodule ℓ := by
  rcases (mem_sphericalHarmonicCLpSubmodule_iff).mp hF with ⟨Y, hY, rfl⟩
  rw [sphereS2ToLpCLM_apply, ← toLp_so3ActCont g Y, ← sphereS2ToLpCLM_apply]
  rw [mem_sphericalHarmonicCLpSubmodule_iff]
  exact ⟨so3ActCont g Y, so3ActCont_mem_sphericalHarmonicCSubmodule g hY, rfl⟩

/-- Identity law for `so3ActCont`. -/
@[simp]
theorem so3ActCont_one : so3ActCont 1 = ContinuousLinearMap.id ℂ C(SphereS2, ℂ) := by
  ext f u
  simp [so3ActCont_apply]

/-- Multiplicativity law for `so3ActCont`. -/
theorem so3ActCont_mul (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3ActCont (g₁ * g₂) = (so3ActCont g₁).comp (so3ActCont g₂) := by
  ext f u
  simp [so3ActCont_apply, mul_inv_rev, Matrix.SpecialOrthogonalGroup.actSphere_mul]

/-- Identity law for `so3ActLp`. -/
@[simp]
theorem so3ActLp_one :
    so3ActLp 1 = ContinuousLinearMap.id ℂ
      (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) := by
  refine DFunLike.coe_injective <| (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℂ
      (by norm_num)).equalizer (so3ActLp 1).continuous
      (ContinuousLinearMap.id ℂ _).continuous (funext fun f ↦ ?_)
  change so3ActLp 1 (ContinuousMap.toLp (E := ℂ) 2 _ ℂ f) = ContinuousMap.toLp (E := ℂ) 2 _ ℂ f
  rw [← toLp_so3ActCont, so3ActCont_one, ContinuousLinearMap.id_apply]

/-- Multiplicativity law for `so3ActLp`. -/
theorem so3ActLp_mul (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3ActLp (g₁ * g₂) = (so3ActLp g₁).comp (so3ActLp g₂) := by
  refine DFunLike.coe_injective <| (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℂ
      (by norm_num)).equalizer (so3ActLp (g₁ * g₂)).continuous
      ((so3ActLp g₁).comp (so3ActLp g₂)).continuous (funext fun f ↦ ?_)
  change so3ActLp (g₁ * g₂) (ContinuousMap.toLp (E := ℂ) 2 _ ℂ f) =
    (so3ActLp g₁).comp (so3ActLp g₂) (ContinuousMap.toLp (E := ℂ) 2 _ ℂ f)
  rw [ContinuousLinearMap.comp_apply, ← toLp_so3ActCont, ← toLp_so3ActCont, ← toLp_so3ActCont,
    so3ActCont_mul, ContinuousLinearMap.comp_apply]

/-- Isometry property of `so3ActLp g`. -/
@[simp]
theorem norm_so3ActLp (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    ‖so3ActLp g F‖ = ‖F‖ := by
  rw [so3ActLp_def]
  exact (Lp.compMeasurePreservingₗᵢ ℂ (Matrix.SpecialOrthogonalGroup.actSphere g⁻¹)
    (Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere g⁻¹)).norm_map F

/-- The ambient `SO(3)`-representation on $C(S^2, \mathbb{C})$ induced by `so3ActCont`. -/
noncomputable def so3ContRep :
    ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ) C(SphereS2, ℂ) :=
  .ofMonoidHom
    { toFun := so3ActCont
      map_one' := so3ActCont_one
      map_mul' := so3ActCont_mul }

/-- Underlying action of `so3ContRep`. -/
@[simp, grind =]
theorem so3ContRep_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f : C(SphereS2, ℂ)) :
    so3ContRep g f = so3ActCont g f := (rfl)

/-- The ambient `SO(3)`-representation on $L^2(S^2, \sigma_{S^2}; \mathbb{C})$ induced by
`so3ActLp`. -/
noncomputable def so3LpRep :
    ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :=
  .ofMonoidHom
    { toFun := so3ActLp
      map_one' := so3ActLp_one
      map_mul' := so3ActLp_mul }

/-- Underlying action of `so3LpRep`. -/
@[simp, grind =]
theorem so3LpRep_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    so3LpRep g F = so3ActLp g F := (rfl)

/-- The continuous `SO(3)`-representation on `sphericalHarmonicCSubmodule ℓ`. -/
noncomputable def so3HarmonicContRep (ℓ : ℕ) :
    ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (sphericalHarmonicCSubmodule ℓ) :=
  so3ContRep.subrepresentation (sphericalHarmonicCSubmodule ℓ)
    (fun g _ hv ↦ so3ActCont_mem_sphericalHarmonicCSubmodule g hv)

/-- Definitional unfolding of `so3HarmonicContRep`. -/
theorem so3HarmonicContRep_def (ℓ : ℕ) :
    so3HarmonicContRep ℓ =
      so3ContRep.subrepresentation (sphericalHarmonicCSubmodule ℓ)
        (fun g _ hv ↦ by
          rw [so3ContRep_apply]
          exact so3ActCont_mem_sphericalHarmonicCSubmodule g hv) := (rfl)

/-- Underlying action of `so3HarmonicContRep ℓ`. -/
@[simp, grind =]
theorem so3HarmonicContRep_apply (ℓ : ℕ) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : sphericalHarmonicCSubmodule ℓ) :
    ((so3HarmonicContRep ℓ g v : sphericalHarmonicCSubmodule ℓ) : C(SphereS2, ℂ)) =
      so3ActCont g (v : C(SphereS2, ℂ)) :=
  ContRepresentation.coe_subrepresentation_apply _ _

/-- The continuous `SO(3)`-representation on `sphericalHarmonicCLpSubmodule ℓ`. -/
noncomputable def so3HarmonicLpRep (ℓ : ℕ) :
    ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (sphericalHarmonicCLpSubmodule ℓ) :=
  so3LpRep.subrepresentation (sphericalHarmonicCLpSubmodule ℓ)
    (fun g _ hv ↦ so3ActLp_mem_sphericalHarmonicCLpSubmodule g hv)

/-- Definitional unfolding of `so3HarmonicLpRep`. -/
theorem so3HarmonicLpRep_def (ℓ : ℕ) :
    so3HarmonicLpRep ℓ =
      so3LpRep.subrepresentation (sphericalHarmonicCLpSubmodule ℓ)
        (fun g _ hv ↦ by
          rw [so3LpRep_apply]
          exact so3ActLp_mem_sphericalHarmonicCLpSubmodule g hv) := (rfl)

/-- Underlying action of `so3HarmonicLpRep ℓ`. -/
@[simp, grind =]
theorem so3HarmonicLpRep_apply (ℓ : ℕ) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : sphericalHarmonicCLpSubmodule ℓ) :
    ((so3HarmonicLpRep ℓ g v : sphericalHarmonicCLpSubmodule ℓ) :
        Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
      so3ActLp g (v :
        Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :=
  ContRepresentation.coe_subrepresentation_apply _ _

/-- Strong continuity of `g ↦ so3ActCont g f` on $C(S^2, \mathbb{C})$. -/
@[continuity, fun_prop]
theorem continuous_so3ActCont_apply (f : C(SphereS2, ℂ)) :
    Continuous fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ so3ActCont g f := by
  let F : C(Matrix.specialOrthogonalGroup (Fin 3) ℝ × SphereS2, ℂ) :=
    ⟨fun p ↦ f (Matrix.SpecialOrthogonalGroup.actSphere p.1⁻¹ p.2),
      f.continuous.comp (Matrix.SpecialOrthogonalGroup.continuous_actSphere.comp
        ((continuous_inv.comp continuous_fst).prodMk continuous_snd))⟩
  have heq : (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ so3ActCont g f) =
      ContinuousMap.curry F := by
    funext g
    ext u
    simp [F, ContinuousMap.curry_apply]
  rw [heq]
  exact (ContinuousMap.curry F).continuous

/-- Strong continuity of `g ↦ so3ActLp g F` on $L^2(S^2, \sigma_{S^2}; \mathbb{C})$. -/
@[continuity, fun_prop]
theorem continuous_so3ActLp_apply
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    Continuous fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ so3ActLp g F := by
  let Φ : C(Matrix.specialOrthogonalGroup (Fin 3) ℝ × SphereS2, SphereS2) :=
    ⟨fun p ↦ Matrix.SpecialOrthogonalGroup.actSphere p.1⁻¹ p.2,
      Matrix.SpecialOrthogonalGroup.continuous_actSphere.comp
        ((continuous_inv.comp continuous_fst).prodMk continuous_snd)⟩
  let γ : Matrix.specialOrthogonalGroup (Fin 3) ℝ → C(SphereS2, SphereS2) :=
    ContinuousMap.curry Φ
  have hγ : Continuous γ := (ContinuousMap.curry Φ).continuous
  have hmp : ∀ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      MeasurePreserving (γ g)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
    fun g ↦ Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere g⁻¹
  have hc := Continuous.compMeasurePreservingLp (continuous_const (y := F)) hγ hmp
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  refine hc.congr fun g ↦ ?_
  rw [so3ActLp_def]
  rfl

/-- Operator-norm continuity of `so3HarmonicLpRep ℓ`. -/
theorem continuous_so3HarmonicLpRep (ℓ : ℕ) : Continuous (so3HarmonicLpRep ℓ) :=
  continuous_clm_apply.mpr (ContRepresentation.continuous_subrepresentation_apply
    (π := so3LpRep) continuous_so3ActLp_apply)

/-- Operator-norm continuity of `so3HarmonicContRep ℓ`. -/
theorem continuous_so3HarmonicContRep (ℓ : ℕ) : Continuous (so3HarmonicContRep ℓ) :=
  continuous_clm_apply.mpr (ContRepresentation.continuous_subrepresentation_apply
    (π := so3ContRep) continuous_so3ActCont_apply)

/-- Unitarity of `so3HarmonicLpRep ℓ`. -/
theorem isUnitary_so3HarmonicLpRep (ℓ : ℕ) : (so3HarmonicLpRep ℓ).IsUnitary := by
  have hso3 : so3LpRep.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map so3LpRep).mpr fun g F ↦ norm_so3ActLp g F
  exact hso3.subrepresentation (fun g _ hv ↦ so3ActLp_mem_sphericalHarmonicCLpSubmodule g hv)

/-- Equivalence of continuous `SO(3)`-representations between `so3HarmonicContRep ℓ` and
`so3HarmonicLpRep ℓ`. -/
noncomputable def sphericalHarmonicEquivContLp (ℓ : ℕ) :
    (so3HarmonicContRep ℓ).Equiv (so3HarmonicLpRep ℓ) :=
  ContRepresentation.Equiv.mk (sphericalHarmonicCEquivLp ℓ) fun g ↦
    ContinuousLinearMap.ext fun v ↦ Subtype.ext <| by
      change (sphericalHarmonicCEquivLp ℓ (so3HarmonicContRep ℓ g v) :
          Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
        (so3HarmonicLpRep ℓ g (sphericalHarmonicCEquivLp ℓ v) :
          Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
      rw [coe_sphericalHarmonicCEquivLp_apply, so3HarmonicContRep_apply, so3HarmonicLpRep_apply,
        coe_sphericalHarmonicCEquivLp_apply, sphereS2ToLpCLM_apply, sphereS2ToLpCLM_apply,
        toLp_so3ActCont]

/-! ### Part 2: Axial torus weights, nonvanishing, and $SO(2)$-invariant bounds -/

private lemma circle_exp_sq_re_im (α : ℝ) :
    ((Circle.exp α : ℂ) ^ 2).re = Real.cos (2 * α) ∧
      ((Circle.exp α : ℂ) ^ 2).im = Real.sin (2 * α) := by
  have hsq : ((Circle.exp α : ℂ) ^ 2) =
      (Real.cos (2 * α) : ℂ) + (Real.sin (2 * α) : ℂ) * Complex.I := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul,
      show (2 : ℕ) * ((α : ℂ) * Complex.I) = ((2 * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hsq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

private lemma coe_toSO3_torusExp_inv (θ : ℝ) :
    (((TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ))⁻¹ :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![Real.cos (2 * θ), -Real.sin (2 * θ), 0;
         Real.sin (2 * θ),  Real.cos (2 * θ), 0;
         0, 0, 1] := by
  rw [← map_inv, ← TauCeti.SU2.torusExp_neg, TauCeti.SU2.torusExp_def,
    TauCeti.SU2.coe_toSO3_torusHom]
  have h := circle_exp_sq_re_im (-θ)
  rw [show 2 * (-θ) = -(2 * θ) by ring, Real.cos_neg, Real.sin_neg] at h
  rw [h.1, h.2, neg_neg]

/-- Axial rotation weight identity: `standardHarmonicPoly ℓ r` is a weight vector of weight `2r`
under `toSO3 (torusExp θ)`. -/
theorem so3ActCont_torusExp_standardHarmonicPoly (ℓ : ℕ) {r : ℤ} (hr : r.natAbs ≤ ℓ) (θ : ℝ) :
    so3ActCont (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ))
        (sphereEvalC (standardHarmonicPoly ℓ r)) =
      Complex.exp (2 * (r : ℂ) * (θ * Complex.I)) •
        sphereEvalC (standardHarmonicPoly ℓ r) := by
  ext u
  rw [so3ActCont_apply, ContinuousMap.smul_apply, smul_eq_mul, sphereEvalC_apply, sphereEvalC_apply,
    standardHarmonicPoly_def]
  simp only [hr, ↓reduceIte, map_mul, map_pow, map_sum]
  set v : SphereS2 :=
    Matrix.SpecialOrthogonalGroup.actSphere (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ))⁻¹ u
  let x : Fin 3 → ℂ := fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)
  let y : Fin 3 → ℂ := fun i ↦ ((v : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)
  have hv_all (i : Fin 3) : y i =
      ![(Real.cos (2 * θ) : ℂ) * x 0 - (Real.sin (2 * θ) : ℂ) * x 1,
        (Real.sin (2 * θ) : ℂ) * x 0 + (Real.cos (2 * θ) : ℂ) * x 1, x 2] i := by
    change ((v : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ) = _
    rw [Matrix.SpecialOrthogonalGroup.coe_actSphere,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, coe_toSO3_torusExp_inv,
      Fin.sum_univ_three]
    fin_cases i <;> simp [x, sub_eq_add_neg]
  have hv0 : y 0 = (Real.cos (2 * θ) : ℂ) * x 0 - (Real.sin (2 * θ) : ℂ) * x 1 := by
    simpa using hv_all 0
  have hv1 : y 1 = (Real.sin (2 * θ) : ℂ) * x 0 + (Real.cos (2 * θ) : ℂ) * x 1 := by
    simpa using hv_all 1
  have hv2 : y 2 = x 2 := by simpa using hv_all 2
  have hnormSq_y : MvPolynomial.eval y (MvPolynomial.normSq (Fin 3) ℂ) = 1 := by
    rw [← sphereEvalC_apply, sphereEvalC_normSq, ContinuousMap.one_apply]
  have hnormSq_x : MvPolynomial.eval x (MvPolynomial.normSq (Fin 3) ℂ) = 1 := by
    rw [← sphereEvalC_apply, sphereEvalC_normSq, ContinuousMap.one_apply]
  have hsum :
      (∑ j ∈ Finset.range ((ℓ - r.natAbs) / 2 + 1),
        MvPolynomial.eval y (MvPolynomial.C
          ((((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).coeff
              (ℓ - r.natAbs - 2 * j)) : ℝ) : ℂ)) *
          MvPolynomial.eval y (MvPolynomial.X 2) ^ (ℓ - r.natAbs - 2 * j) *
          MvPolynomial.eval y (MvPolynomial.normSq (Fin 3) ℂ) ^ j) =
      (∑ j ∈ Finset.range ((ℓ - r.natAbs) / 2 + 1),
        MvPolynomial.eval x (MvPolynomial.C
          ((((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).coeff
              (ℓ - r.natAbs - 2 * j)) : ℝ) : ℂ)) *
          MvPolynomial.eval x (MvPolynomial.X 2) ^ (ℓ - r.natAbs - 2 * j) *
          MvPolynomial.eval x (MvPolynomial.normSq (Fin 3) ℂ) ^ j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, hnormSq_y, hnormSq_x, hv2]
  change (MvPolynomial.eval y _ ^ r.natAbs) * _ = _
  rw [hsum]
  rcases le_or_gt 0 r with hr0 | hr0
  · have hlin :
        MvPolynomial.eval y (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) =
          Complex.exp (2 * (θ : ℂ) * Complex.I) *
            MvPolynomial.eval x
              (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
      rw [show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hv0, hv1]
      ring_nf; simp only [Complex.I_sq]; ring
    simp only [hr0, ↓reduceIte, hlin, mul_pow, ← Complex.exp_nat_mul]
    have hnat : ((r.natAbs : ℕ) : ℂ) = (r : ℂ) := by
      rw [← Int.cast_natCast (R := ℂ), Int.natAbs_of_nonneg hr0]
    rw [show ((r.natAbs : ℕ) : ℂ) * (2 * (θ : ℂ) * Complex.I) =
      2 * (r : ℂ) * ((θ : ℂ) * Complex.I) by rw [hnat]; ring]
    ring
  · have hlin :
        MvPolynomial.eval y (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) =
          Complex.exp (-(2 * (θ : ℂ) * Complex.I)) *
            MvPolynomial.eval x
              (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
      rw [show -(2 * (θ : ℂ) * Complex.I) = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.cos_neg, Real.sin_neg]
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hv0, hv1,
        Complex.ofReal_neg]
      ring_nf; simp only [Complex.I_sq]; ring
    simp only [not_le_of_gt hr0, ↓reduceIte, hlin, mul_pow, ← Complex.exp_nat_mul]
    have hnat : -((r.natAbs : ℕ) : ℂ) = (r : ℂ) := by
      exact_mod_cast (by omega : -(r.natAbs : ℤ) = r)
    rw [show ((r.natAbs : ℕ) : ℂ) * -(2 * (θ : ℂ) * Complex.I) =
      2 * (r : ℂ) * ((θ : ℂ) * Complex.I) by rw [← hnat]; ring]
    ring

/-- Every standard harmonic polynomial `standardHarmonicPoly ℓ r` with `|r| ≤ ℓ` restricts
nontrivially to $S^2$. -/
theorem sphereEvalC_standardHarmonicPoly_ne_zero (ℓ : ℕ) {r : ℤ} (hr : r.natAbs ≤ ℓ) :
    sphereEvalC (standardHarmonicPoly ℓ r) ≠ 0 := by
  let p : Polynomial ℝ := Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (ℓ - r.natAbs)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hr,
      nsmul_eq_mul] at hcoeff
    have hdesc : (ℓ.descFactorial r.natAbs : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr).ne'
    have hlead : (Polynomial.legendre ℓ).coeff ℓ ≠ 0 := by
      have hne := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero ℓ)
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre ℓ] at hne
    exact mul_ne_zero hdesc hlead hcoeff
  intro hzero
  have hroot : Set.Ioo (-1 : ℝ) 1 ⊆ {t : ℝ | p.IsRoot t} := by
    intro t ht
    let φ : ℝ := Real.arccos t
    let uVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ]
    have hu_norm : ‖uVec‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsq : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
      simp [uVec, Fin.sum_univ_three, hsq]
    let u : SphereS2 := ⟨uVec, mem_sphere_zero_iff_norm.mpr hu_norm⟩
    have hu_eval := congrArg (fun f : C(SphereS2, ℂ) ↦ f u) hzero
    rw [ContinuousMap.zero_apply, sphereEvalC_apply] at hu_eval
    have hmatch : (fun i : Fin 3 ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)) =
        ![((Real.sin φ * Real.cos 0 : ℝ) : ℂ), ((Real.sin φ * Real.sin 0 : ℝ) : ℂ),
          ((Real.cos φ : ℝ) : ℂ)] := by
      ext i; fin_cases i <;> simp [u, uVec]
    rw [hmatch, eval_standardHarmonicPoly_spherical hr 0 φ] at hu_eval
    have hsin : 0 < Real.sin φ := by
      rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
    have hpe : ((p.eval (Real.cos φ) : ℝ) : ℂ) = 0 := by
      by_contra hp0
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hsin.ne'))
          (Complex.exp_ne_zero _))
        hp0 hu_eval
    have hcos : Real.cos φ = t := Real.cos_arccos (by linarith [ht.1]) (by linarith [ht.2])
    exact Polynomial.IsRoot.def.mpr (hcos ▸ Complex.ofReal_eq_zero.mp hpe)
  exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1))
    ((Polynomial.finite_setOfPred_isRoot hp_ne).subset hroot)

private lemma invariants_le_span_of_eigenvector_basis
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ι : Type*} [Fintype ι]
    (T : Module.End ℂ W) (y : ι → W) (μ : ι → ℂ)
    (hy_ne : ∀ r, y r ≠ 0) (hTy : ∀ r, T (y r) = μ r • y r)
    (hμ_inj : Function.Injective μ) (hcard : Fintype.card ι = Module.finrank ℂ W)
    (r₀ : ι) (hr₀ : μ r₀ = 1) (v : W) (hv : T v = v) :
    v ∈ Submodule.span ℂ {y r₀} := by
  classical
  have hy_li : LinearIndependent ℂ y :=
    T.eigenvectors_linearIndependent' μ hμ_inj y fun r ↦
      ⟨Module.End.mem_eigenspace_iff.mpr (hTy r), hy_ne r⟩
  have hspan : Submodule.span ℂ (Set.range y) = ⊤ :=
    hy_li.span_eq_top_of_card_eq_finrank' hcard
  have hv_mem : v ∈ Submodule.span ℂ (Set.range y) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv_mem
  have hTv : T v = ∑ r : ι, (μ r * c r) • y r := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, hTy r, smul_smul, mul_comm]
  have hdiff : ∑ s : ι, (c s - μ s * c s) • y s = 0 := by
    have hsub : ∀ s : ι, (c s - μ s * c s) • y s = c s • y s - (μ s * c s) • y s :=
      fun s ↦ sub_smul (c s) (μ s * c s) (y s)
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, hc, ← hTv, hv, sub_self]
  have hμ_ne_one : ∀ r : ι, r ≠ r₀ → μ r ≠ 1 := fun r hr h1 ↦ hr (hμ_inj (h1.trans hr₀.symm))
  have hzero : ∀ r : ι, r ≠ r₀ → c r = 0 := fun r hr ↦ by
    have hz := sub_eq_zero.mp (linearIndependent_iff'.mp hy_li Finset.univ
      (fun s ↦ c s - μ s * c s) hdiff r (Finset.mem_univ r))
    have hmul : (μ r - 1) * c r = 0 := by linear_combination -hz
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hμ_ne_one r hr))
  have hv_eq : v = c r₀ • y r₀ := by
    rw [← hc]
    exact Finset.sum_eq_single r₀ (fun r _ hr ↦ by rw [hzero r hr, zero_smul])
      (fun h ↦ (h (Finset.mem_univ r₀)).elim)
  rw [hv_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The `SO(2)`-invariant subspace of `so3HarmonicLpRep ℓ` has dimension at most `1`. -/
theorem finrank_invariants_so3HarmonicLpRep_restrict_le_one (ℓ : ℕ) :
    Module.finrank ℂ
      ((so3HarmonicLpRep ℓ).restrict (TauCeti.SU2.toSO3.comp TauCeti.SU2.torusHom)).invariants ≤
        1 := by
  let φ : Circle →* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    TauCeti.SU2.toSO3.comp TauCeti.SU2.torusHom
  let θ₀ : ℝ := Real.pi / (2 * (ℓ : ℝ) + 1)
  let z₀ : Circle := Circle.exp θ₀
  let T : Module.End ℂ (sphericalHarmonicCLpSubmodule ℓ) :=
    (((so3HarmonicLpRep ℓ).restrict φ) z₀ : sphericalHarmonicCLpSubmodule ℓ →ₗ[ℂ] _)
  let ι := Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)
  have hmem (r : ι) : r.1.natAbs ≤ ℓ := by have h := Finset.mem_Icc.mp r.2; omega
  let y : ι → sphericalHarmonicCLpSubmodule ℓ := fun r ↦
    ⟨sphereS2ToLpCLM (sphereEvalC (standardHarmonicPoly ℓ r.1)),
      (mem_sphericalHarmonicCLpSubmodule_iff).mpr ⟨sphereEvalC (standardHarmonicPoly ℓ r.1),
        sphereEvalC_mem_sphericalHarmonicCSubmodule
          (standardHarmonicPoly_mem_harmonicSubmodule ℓ r.1),
        rfl⟩⟩
  let μ : ι → ℂ := fun r ↦ Complex.exp (2 * (r.1 : ℂ) * (θ₀ * Complex.I))
  have hy_ne (r : ι) : y r ≠ 0 := by
    intro h0
    have h0' := congrArg Subtype.val h0
    change sphereS2ToLpCLM (sphereEvalC (standardHarmonicPoly ℓ r.1)) = 0 at h0'
    rw [← sphereS2ToLpCLM.map_zero] at h0'
    exact sphereEvalC_standardHarmonicPoly_ne_zero ℓ (hmem r) (injective_sphereS2ToLpCLM h0')
  have hTy (r : ι) : T (y r) = μ r • y r := by
    apply Subtype.ext
    dsimp only [T, φ, z₀]
    rw [ContRepresentation.restrict_apply, MonoidHom.comp_apply, ← TauCeti.SU2.torusExp_def]
    change ((so3HarmonicLpRep ℓ (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ₀)) (y r) :
        sphericalHarmonicCLpSubmodule ℓ) :
        Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
      μ r • (y r :
        Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
    rw [so3HarmonicLpRep_apply]
    change so3ActLp (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ₀))
        (sphereS2ToLpCLM (sphereEvalC (standardHarmonicPoly ℓ r.1))) =
      μ r • sphereS2ToLpCLM (sphereEvalC (standardHarmonicPoly ℓ r.1))
    rw [sphereS2ToLpCLM_apply, ← toLp_so3ActCont,
      so3ActCont_torusExp_standardHarmonicPoly ℓ (hmem r) θ₀, map_smul]
  have hμ_inj : Function.Injective μ := by
    intro r₁ r₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hmul : 2 * (r₁.1 : ℝ) * θ₀ = 2 * (r₂.1 : ℝ) * θ₀ + 2 * (k : ℝ) * Real.pi := by
      have him := congrArg Complex.im hk
      have h1 : 2 * (r₁.1 : ℂ) * (θ₀ * Complex.I) =
          ((2 * (r₁.1 : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : 2 * (r₂.1 : ℂ) * (θ₀ * Complex.I) =
          ((2 * (r₂.1 : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h3 : (k : ℂ) * (2 * Real.pi * Complex.I) =
          ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, h3] at him
      simpa [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re] using him
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    have hreal : ((r₁.1 - r₂.1 : ℤ) : ℝ) = ((k * (2 * (ℓ : ℤ) + 1) : ℤ) : ℝ) := by
      dsimp only [θ₀] at hmul
      push_cast
      have : 2 * ((r₁.1 : ℝ) - (r₂.1 : ℝ)) * (Real.pi / (2 * (ℓ : ℝ) + 1)) =
          2 * (k : ℝ) * Real.pi := by linear_combination hmul
      field_simp [hpi, hden] at this ⊢
      linarith
    have hint : r₁.1 - r₂.1 = k * (2 * (ℓ : ℤ) + 1) := Int.cast_injective hreal
    have hr₁ := Finset.mem_Icc.mp r₁.2
    have hr₂ := Finset.mem_Icc.mp r₂.2
    have hk0 : k = 0 := by nlinarith
    subst hk0
    exact Subtype.ext (by omega)
  have hcard : Fintype.card ι = Module.finrank ℂ (sphericalHarmonicCLpSubmodule ℓ) := by
    rw [Fintype.card_coe, Int.card_Icc, finrank_sphericalHarmonicCLpSubmodule]; omega
  let r₀ : ι := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hle : ((so3HarmonicLpRep ℓ).restrict φ).invariants ≤ Submodule.span ℂ {y r₀} :=
    fun v hv ↦ invariants_le_span_of_eigenvector_basis T y μ hy_ne hTy hμ_inj hcard r₀
      (by simp [μ, r₀]) v (hv z₀)
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton (hy_ne r₀)).le

private lemma stabilizerEmb_so2Rotation_eq_toSO3_torusExp (γ : ℝ) :
    Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3)
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) =
      TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp (-γ / 2)) := by
  ext i j
  rw [TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom]
  have h := circle_exp_sq_re_im (-γ / 2)
  rw [show 2 * (-γ / 2) = -γ by ring, Real.cos_neg, Real.sin_neg] at h
  rw [h.1, h.2, neg_neg]
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialOrthogonalGroup.stabilizerEmb_apply]

/-- The $SO(2)$-stabilizer invariant subspace of `TauCeti.SU2.so3SymPowerModel m` is nontrivial
(in fact `1`-dimensional). -/
theorem finrank_invariants_so3SymPowerModel_stabilizer_pos (m : ℕ) :
    0 < Module.finrank ℂ
      ((TauCeti.SU2.so3SymPowerModel m).restrict
        (Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3))).invariants := by
  let emb := Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3)
  let ρ := (TauCeti.SU2.so3SymPowerModel m).restrict emb
  have hρ : Continuous ρ :=
    (TauCeti.SU2.continuous_so3SymPowerModel m).comp
      (Matrix.SpecialOrthogonalGroup.continuous_stabilizerEmb _)
  have hhaar2 : TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin 2) ℝ) =
      Matrix.SpecialOrthogonalGroup.haarProbMeasure 2 :=
    Matrix.SpecialOrthogonalGroup.eq_haarProbMeasure_of_isMulLeftInvariant 2 _
  have hfin : (Module.finrank ℂ ρ.invariants : ℂ) = 1 := by
    rw [← ContRepresentation.integral_character_eq_finrank_invariants ρ hρ, hhaar2,
      Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_two]
    have heq :
        (fun γ : ℝ ↦ ContRepresentation.character ρ hρ
          (Matrix.SpecialOrthogonalGroup.so2Rotation γ)) =
        fun γ : ℝ ↦ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          Complex.exp ((-(k : ℂ) * Complex.I) * (γ : ℂ)) := by
      funext γ
      rw [ContRepresentation.character_apply, ContRepresentation.restrict_apply]
      change (TauCeti.SU2.so3SymPowerModel m).toRepresentation.character
          (emb (Matrix.SpecialOrthogonalGroup.so2Rotation γ)) = _
      rw [stabilizerEmb_so2Rotation_eq_toSO3_torusExp,
        TauCeti.SU2.character_so3SymPowerModel_toSO3_torusExp_Icc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; push_cast; ring
    rw [heq, intervalIntegral.integral_finsetSum fun k _ ↦
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    have hterm : ∀ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (∫ γ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((-(k : ℂ) * Complex.I) * (γ : ℂ))) =
          if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
      intro k _
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte]
        have hc : -(k : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk)) Complex.I_ne_zero
        rw [integral_exp_mul_complex hc]
        have hexp : Complex.exp (-(k : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
          rw [show -(k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
              ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I (-k)
        rw [show (-(k : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
            -(k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) by push_cast; ring,
          hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [h0, ↓reduceIte, Complex.real_smul]
    push_cast
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
    field_simp [h2pi]
  have hfin_nat : Module.finrank ℂ ρ.invariants = 1 := by exact_mod_cast hfin
  change 0 < Module.finrank ℂ ρ.invariants; rw [hfin_nat]; exact Nat.zero_lt_one

/-! ### Part 3: Irreducibility and identification with `TauCeti.SU2.so3SymPowerModel ℓ` -/

private lemma exists_ne_zero_invariants_of_nontrivial
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [Nontrivial W]
    (π : ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ) W)
    (hπ : Continuous π) :
    ∃ w : W, w ≠ 0 ∧ w ∈ (π.restrict (TauCeti.SU2.toSO3.comp TauCeti.SU2.torusHom)).invariants := by
  obtain ⟨τ, -, hirr_τ⟩ := Representation.exists_isIrreducible_subrepresentation π.toRepresentation
  let π_τ : ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ) τ.toSubmodule :=
    π.subrepresentation τ.toSubmodule
      (fun g _ hv ↦ τ.contRepresentation_apply_mem_toSubmodule g _ hv)
  have hπ_τ : Continuous π_τ := ContRepresentation.continuous_subrepresentation hπ
  have hirr_πτ : Representation.IsIrreducible π_τ.toRepresentation := by
    rwa [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
  obtain ⟨m, ⟨e⟩⟩ := TauCeti.SU2.exists_nonempty_equiv_so3SymPowerModel π_τ hπ_τ hirr_πτ
  have hpos := finrank_invariants_so3SymPowerModel_stabilizer_pos m
  rw [Module.finrank_pos_iff_exists_ne_zero] at hpos
  obtain ⟨⟨u, hu_inv⟩, hu_ne⟩ := hpos
  have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  refine ⟨(e u : W),
    fun h ↦ hu0 (e.toLinearEquiv.injective (Subtype.ext (by simpa using h))), fun z ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  change π ((TauCeti.SU2.toSO3.comp TauCeti.SU2.torusHom) (Circle.exp θ)) (e u : W) = (e u : W)
  rw [MonoidHom.comp_apply, ← TauCeti.SU2.torusExp_def,
    show θ = -(-2 * θ) / 2 by ring, ← stabilizerEmb_so2Rotation_eq_toSO3_torusExp (-2 * θ)]
  have hinv := congrArg (fun x ↦ ((e x : τ.toSubmodule) : W))
    (hu_inv (Matrix.SpecialOrthogonalGroup.so2Rotation (-2 * θ)))
  have h1 := LinearMap.congr_fun
    (e.toIntertwiningMap.isIntertwining'
      (Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3)
        (Matrix.SpecialOrthogonalGroup.so2Rotation (-2 * θ)))) u
  change e (TauCeti.SU2.so3SymPowerModel m _ u) = π_τ _ (e u) at h1
  have h2 := congrArg Subtype.val h1
  dsimp only [π_τ] at h2
  rw [ContRepresentation.coe_subrepresentation_apply] at h2
  exact h2.symm.trans hinv

private lemma linearIndependent_pair_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ⟪x, y⟫_ℂ = 0) :
    LinearIndependent ℂ ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h01 : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    have hi := congrArg (⟪x, ·⟫_ℂ) h01
    rw [inner_add_right, inner_smul_right, inner_smul_right, hxy, mul_zero, add_zero,
      inner_zero_right] at hi
    exact (mul_eq_zero.mp hi).resolve_right (inner_self_ne_zero.mpr hx)
  have hc1 : c 1 = 0 := by
    have hi := congrArg (⟪y, ·⟫_ℂ) h01
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_eq_zero_symm.mp hxy,
      mul_zero, zero_add, inner_zero_right] at hi
    exact (mul_eq_zero.mp hi).resolve_right (inner_self_ne_zero.mpr hy)
  intro i; fin_cases i <;> assumption

/-- Irreducibility of `so3HarmonicLpRep ℓ` for every `ℓ : ℕ`. -/
theorem isIrreducible_so3HarmonicLpRep (ℓ : ℕ) :
    Representation.IsIrreducible (so3HarmonicLpRep ℓ).toRepresentation := by
  have hnt : Nontrivial (sphericalHarmonicCLpSubmodule ℓ) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_sphericalHarmonicCLpSubmodule]; omega)
  refine ⟨fun σ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hbot, htop⟩ := hnot
  have hW₁ : σ.toSubmodule ≠ ⊥ := fun h ↦
    hbot (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  have hW₁_top : σ.toSubmodule ≠ ⊤ := fun h ↦
    htop (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_top.symm))
  have hW₂ : σ.toSubmoduleᗮ ≠ ⊥ := fun h ↦ hW₁_top (Submodule.orthogonal_eq_bot_iff.mp h)
  have : Nontrivial σ.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hW₁
  have : Nontrivial σ.toSubmoduleᗮ := Submodule.nontrivial_iff_ne_bot.mpr hW₂
  have hW₁_inv : ∀ g, ∀ v ∈ σ.toSubmodule, so3HarmonicLpRep ℓ g v ∈ σ.toSubmodule :=
    fun g _ hv ↦ σ.apply_mem_toSubmodule g hv
  have hW₂_inv : ∀ g, ∀ v ∈ σ.toSubmoduleᗮ, so3HarmonicLpRep ℓ g v ∈ σ.toSubmoduleᗮ :=
    fun g _ hv ↦ (isUnitary_so3HarmonicLpRep ℓ).apply_mem_orthogonal hW₁_inv g hv
  let π₁ := (so3HarmonicLpRep ℓ).subrepresentation σ.toSubmodule hW₁_inv
  let π₂ := (so3HarmonicLpRep ℓ).subrepresentation σ.toSubmoduleᗮ hW₂_inv
  obtain ⟨v₁, hv₁_ne, hv₁_inv⟩ :=
    exists_ne_zero_invariants_of_nontrivial π₁
      (ContRepresentation.continuous_subrepresentation
        (W := σ.toSubmodule) (hW := hW₁_inv) (continuous_so3HarmonicLpRep ℓ))
  obtain ⟨v₂, hv₂_ne, hv₂_inv⟩ :=
    exists_ne_zero_invariants_of_nontrivial π₂
      (ContRepresentation.continuous_subrepresentation
        (W := σ.toSubmoduleᗮ) (hW := hW₂_inv) (continuous_so3HarmonicLpRep ℓ))
  let Inv :=
    ((so3HarmonicLpRep ℓ).restrict (TauCeti.SU2.toSO3.comp TauCeti.SU2.torusHom)).invariants
  have hw₁_inv : (v₁ : sphericalHarmonicCLpSubmodule ℓ) ∈ Inv := by
    intro z
    have hz := congrArg Subtype.val (hv₁_inv z)
    change ((π₁ (TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z)) v₁ : σ.toSubmodule) :
        sphericalHarmonicCLpSubmodule ℓ) = v₁ at hz
    rwa [ContRepresentation.coe_subrepresentation_apply] at hz
  have hw₂_inv : (v₂ : sphericalHarmonicCLpSubmodule ℓ) ∈ Inv := by
    intro z
    have hz := congrArg Subtype.val (hv₂_inv z)
    change ((π₂ (TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z)) v₂ : σ.toSubmoduleᗮ) :
        sphericalHarmonicCLpSubmodule ℓ) = v₂ at hz
    rwa [ContRepresentation.coe_subrepresentation_apply] at hz
  let x₁ : Inv := ⟨v₁, hw₁_inv⟩
  let x₂ : Inv := ⟨v₂, hw₂_inv⟩
  have horth : ⟪x₁, x₂⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal σ.toSubmodule _).mp v₂.2 _ v₁.2
  have hw_li : LinearIndependent ℂ ![x₁, x₂] :=
    linearIndependent_pair_of_orthogonal
      (fun h ↦ hv₁_ne (Subtype.ext (show (v₁ : sphericalHarmonicCLpSubmodule ℓ) = 0 from
        congrArg Subtype.val h)))
      (fun h ↦ hv₂_ne (Subtype.ext (show (v₂ : sphericalHarmonicCLpSubmodule ℓ) = 0 from
        congrArg Subtype.val h)))
      horth
  have h2le : 2 ≤ Module.finrank ℂ Inv := by
    simpa [Fintype.card_fin] using hw_li.fintype_card_le_finrank
  have hle1 : Module.finrank ℂ Inv ≤ 1 := finrank_invariants_so3HarmonicLpRep_restrict_le_one ℓ
  omega

/-- Irreducibility of `so3HarmonicContRep ℓ` for every `ℓ : ℕ`. -/
theorem isIrreducible_so3HarmonicContRep (ℓ : ℕ) :
    Representation.IsIrreducible (so3HarmonicContRep ℓ).toRepresentation := by
  let e := sphericalHarmonicEquivContLp ℓ
  refine Representation.isIrreducible_of_linearEquiv
    (e.toContinuousLinearEquiv.symm.toLinearEquiv) (fun g v ↦ ?_)
    (isIrreducible_so3HarmonicLpRep ℓ)
  have h := LinearMap.congr_fun (e.toContIntertwiningMap.toIntertwiningMap.isIntertwining' g)
    (e.toContinuousLinearEquiv.symm v)
  have h1 := congrArg e.toContinuousLinearEquiv.symm h
  simpa using h1.symm

/-- Canonical `SO(3)`-representation equivalence between `so3HarmonicLpRep ℓ` and
`TauCeti.SU2.so3SymPowerModel ℓ`. -/
theorem nonempty_equiv_so3HarmonicLpRep_so3SymPowerModel (ℓ : ℕ) :
    Nonempty ((so3HarmonicLpRep ℓ).toRepresentation.Equiv
      (TauCeti.SU2.so3SymPowerModel ℓ).toRepresentation) := by
  obtain ⟨m, ⟨e⟩⟩ := TauCeti.SU2.exists_nonempty_equiv_so3SymPowerModel
    (so3HarmonicLpRep ℓ) (continuous_so3HarmonicLpRep ℓ) (isIrreducible_so3HarmonicLpRep ℓ)
  have hrank := e.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, finrank_sphericalHarmonicCLpSubmodule] at hrank
  have hm : m = ℓ := by omega
  subst hm; exact ⟨e.symm⟩

end Papers.arxiv_2609_27192
