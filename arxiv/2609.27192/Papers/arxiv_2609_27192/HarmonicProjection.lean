module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27192.SO3HarmonicIrrep
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Compact.Character.Projection
import TauCeti.RepresentationTheory.Compact.Integrated
import TauCeti.RepresentationTheory.Continuous.Character
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Schur

/-!
# Orthogonal Harmonic Projection and Invariant Subspaces on $S^2$

This module defines the $L^2$-orthogonal projection `harmonicProj ℓ` onto the degree-$\ell$
complex spherical harmonics $\mathcal{H}_\ell^{L^2}(S^2)$, proves the Haar character-integral
projection formula, and deduces both preservation of closed `SO(3)`-invariant subspaces
(Lemma 4.8, `\label{l1OO1}`) and continuity of harmonic components of $L^2$ elements in
$\mathcal{V}_{2,3}$ (Lemma 4.10, `\label{harmoniccomponent}`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_27192.harmonicProj`, `Papers.arxiv_2609_27192.harmonicProj_def`,
  `Papers.arxiv_2609_27192.harmonicProj_mem`, `Papers.arxiv_2609_27192.harmonicProj_eq_self`,
  `Papers.arxiv_2609_27192.harmonicProj_eq_zero_of_mem_of_ne`,
  `Papers.arxiv_2609_27192.harmonicProj_eq_zero_iff`
- `Papers.arxiv_2609_27192.harmonicProj_eq_character_integral`
- `Papers.arxiv_2609_27192.harmonicProj_mem_of_isClosed_so3Invariant`,
  `Papers.arxiv_2609_27192.harmonicProj_mem_vanishingMode23LpClosure`
- `Papers.arxiv_2609_27192.harmonicProj_mem_vanishingMode23ContSubmodule`

## Source correspondence

Formalizes `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`):
- Section 4.4: Lemma 4.8 (`\label{l1OO1}`) and Lemma 4.10 (`\label{harmoniccomponent}`,
  lines 583–678).
-/

public section

namespace Papers.arxiv_2609_27192

open scoped InnerProductSpace ComplexConjugate ENNReal Matrix Topology BoundedContinuousFunction
open MeasureTheory Metric Set Filter

/-! ### Part 1: The orthogonal harmonic projection `harmonicProj ℓ` -/

/-- The $L^2(S^2, \sigma_{S^2}; \mathbb{C})$-orthogonal projection onto the degree-`ℓ` complex
spherical harmonic subspace `sphericalHarmonicCLpSubmodule ℓ`. -/
noncomputable def harmonicProj (ℓ : ℕ) :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  (sphericalHarmonicCLpSubmodule ℓ).starProjection

/-- Definitional unfolding of `harmonicProj`. -/
theorem harmonicProj_def (ℓ : ℕ) :
    harmonicProj ℓ = (sphericalHarmonicCLpSubmodule ℓ).starProjection :=
  (rfl)

/-- The image of `harmonicProj ℓ` lies in `sphericalHarmonicCLpSubmodule ℓ`. -/
@[simp]
theorem harmonicProj_mem (ℓ : ℕ)
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    harmonicProj ℓ F ∈ sphericalHarmonicCLpSubmodule ℓ :=
  (sphericalHarmonicCLpSubmodule ℓ).starProjection_apply_mem F

/-- `harmonicProj ℓ` fixes elements of `sphericalHarmonicCLpSubmodule ℓ`. -/
@[simp]
theorem harmonicProj_eq_self {ℓ : ℕ}
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ sphericalHarmonicCLpSubmodule ℓ) :
    harmonicProj ℓ F = F :=
  Submodule.starProjection_eq_self_iff.mpr hF

/-- `harmonicProj ℓ` vanishes on `sphericalHarmonicCLpSubmodule m` whenever `m ≠ ℓ`. -/
theorem harmonicProj_eq_zero_of_mem_of_ne {ℓ m : ℕ} (hm : m ≠ ℓ)
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ sphericalHarmonicCLpSubmodule m) :
    harmonicProj ℓ F = 0 := by
  rw [harmonicProj_def, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro Y hY
  exact inner_sphericalHarmonicCLp_eq_zero_of_ne hm.symm hY hF

/-- `harmonicProj ℓ F = 0` if and only if `F` is orthogonal to `sphericalHarmonicCLpSubmodule ℓ`. -/
theorem harmonicProj_eq_zero_iff (ℓ : ℕ)
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    harmonicProj ℓ F = 0 ↔ F ∈ (sphericalHarmonicCLpSubmodule ℓ)ᗮ :=
  Submodule.starProjection_apply_eq_zero_iff (sphericalHarmonicCLpSubmodule ℓ)

/-! ### Part 2: Haar character-integral formula for `harmonicProj ℓ` -/

private lemma isEmpty_equiv_so3HarmonicLpRep_of_ne {m ℓ : ℕ} (hm : m ≠ ℓ) :
    IsEmpty ((so3HarmonicLpRep m).Equiv (so3HarmonicLpRep ℓ)) := by
  refine ⟨fun e ↦ ?_⟩
  have hrank := e.toLinearEquiv.finrank_eq
  rw [finrank_sphericalHarmonicCLpSubmodule, finrank_sphericalHarmonicCLpSubmodule] at hrank
  omega

private lemma isUnitary_so3LpRep : so3LpRep.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map so3LpRep).mpr fun g v ↦ by
    rw [so3LpRep_apply]
    exact norm_so3ActLp g v

private lemma orthogonalProjectionOnto_so3ActLp_comm (m : ℕ)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    (sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto (so3ActLp g v) =
      so3HarmonicLpRep m g ((sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto v) := by
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply, so3HarmonicLpRep_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, ← so3LpRep_apply g v,
    ← so3LpRep_apply g ((sphericalHarmonicCLpSubmodule m).starProjection v)]
  exact isUnitary_so3LpRep.starProjection_apply_comm
    (fun g' _ hv ↦ by rw [so3LpRep_apply]; exact so3ActLp_mem_sphericalHarmonicCLpSubmodule g' hv)
    g v

private lemma orthogonalProjectionOnto_character_integral (ℓ m : ℕ)
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    (sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto
        ((2 * ℓ + 1 : ℂ) •
          ∫ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
            (so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ) g⁻¹ • so3ActLp g F
              ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
      ((2 * ℓ + 1 : ℂ) • ContRepresentation.integratedOperator (so3HarmonicLpRep m)
        (continuous_so3HarmonicLpRep m)
        (star ((so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ))))
        ((sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto F) := by
  let G := Matrix.specialOrthogonalGroup (Fin 3) ℝ
  let χ := (so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ)
  let Q := (sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto
  let integrand :
      G → Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
    fun g ↦ χ g⁻¹ • so3ActLp g F
  have hint : Integrable integrand (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G
      ⟨integrand, (χ.continuous.comp continuous_inv).smul (continuous_so3ActLp_apply F)⟩
  have hcomm := Q.integral_comp_comm hint
  have hint_eq :
      ∫ x : G, Q (integrand x) ∂TauCeti.haarProb G =
        ContRepresentation.integratedOperator (so3HarmonicLpRep m)
          (continuous_so3HarmonicLpRep m) (star χ) (Q F) := by
    refine (integral_congr_ae (Eventually.of_forall fun g ↦ ?_)).trans
      (ContRepresentation.integratedOperator_apply (so3HarmonicLpRep m)
        (continuous_so3HarmonicLpRep m) (star χ) (Q F)).symm
    have h1 : Q (integrand g) = χ g⁻¹ • Q (so3ActLp g F) := Q.map_smul (χ g⁻¹) (so3ActLp g F)
    have h2 : Q (so3ActLp g F) = so3HarmonicLpRep m g (Q F) :=
      orthogonalProjectionOnto_so3ActLp_comm m g F
    have h3 : χ g⁻¹ = (star χ) g :=
      (ContRepresentation.character_apply_inv (so3HarmonicLpRep ℓ)
        (continuous_so3HarmonicLpRep ℓ) (isUnitary_so3HarmonicLpRep ℓ) g).trans
        (by rw [ContinuousMap.star_apply, RCLike.star_def])
    exact h1.trans (congrArg₂ (· • ·) h3 h2)
  exact (Q.map_smul (2 * ℓ + 1 : ℂ) _).trans
    (congrArg ((2 * ℓ + 1 : ℂ) • ·) (hcomm.symm.trans hint_eq))

private lemma orthogonalProjectionOnto_character_integral_sub (ℓ m : ℕ)
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    (sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto
        (((2 * ℓ + 1 : ℂ) •
          ∫ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
            (so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ) g⁻¹ • so3ActLp g F
              ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) -
          harmonicProj ℓ F) = 0 := by
  rw [map_sub, orthogonalProjectionOnto_character_integral ℓ m F]
  by_cases hm : m = ℓ
  · subst hm
    have hdim : (2 * (m : ℂ) + 1) =
        (Module.finrank ℂ (sphericalHarmonicCLpSubmodule m) : ℂ) := by
      rw [finrank_sphericalHarmonicCLpSubmodule m]
      push_cast
      ring
    have hid := ContRepresentation.finrank_smul_integratedOperator_star_character_self
      (so3HarmonicLpRep m) (continuous_so3HarmonicLpRep m)
      (isIrreducible_so3HarmonicLpRep m)
    have hid_app :
        ((2 * (m : ℂ) + 1) • ContRepresentation.integratedOperator (so3HarmonicLpRep m)
          (continuous_so3HarmonicLpRep m)
          (star ((so3HarmonicLpRep m).character (continuous_so3HarmonicLpRep m))))
          ((sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto F) =
        (sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto F :=
      (congrArg (fun c : ℂ ↦
        (c • ContRepresentation.integratedOperator (so3HarmonicLpRep m)
          (continuous_so3HarmonicLpRep m)
          (star ((so3HarmonicLpRep m).character (continuous_so3HarmonicLpRep m))))
          ((sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto F)) hdim).trans
        ((DFunLike.congr_fun hid
            ((sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto F)).trans
          (ContinuousLinearMap.id_apply _))
    refine (congrArg (· - (sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto
      (harmonicProj m F)) hid_app).trans (sub_eq_zero.mpr (Subtype.ext ?_))
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ← harmonicProj_def]
    exact (harmonicProj_eq_self (harmonicProj_mem m F)).symm
  · have hempty := isEmpty_equiv_so3HarmonicLpRep_of_ne hm
    have hdistinct : ∀ φ : ContIntertwiningMap (so3HarmonicLpRep m) (so3HarmonicLpRep ℓ),
        φ.toContinuousLinearMap = 0 := fun φ ↦ congrArg ContIntertwiningMap.toContinuousLinearMap
      (ContRepresentation.eq_zero_of_isEmpty_equiv (isIrreducible_so3HarmonicLpRep m)
        (isIrreducible_so3HarmonicLpRep ℓ) hempty φ)
    have hop0 := ContRepresentation.integratedOperator_star_character_eq_zero
      (so3HarmonicLpRep ℓ) (continuous_so3HarmonicLpRep ℓ)
      (so3HarmonicLpRep m) (continuous_so3HarmonicLpRep m)
      hdistinct
    have hproj_zero :
        (sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto (harmonicProj ℓ F) = 0 := by
      refine Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ?_
      rw [Submodule.mem_orthogonal]
      intro Y hY
      exact inner_sphericalHarmonicCLp_eq_zero_of_ne hm hY (harmonicProj_mem ℓ F)
    have hop0_app :
        ((2 * (ℓ : ℂ) + 1) • ContRepresentation.integratedOperator (so3HarmonicLpRep m)
          (continuous_so3HarmonicLpRep m)
          (star ((so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ))))
          ((sphericalHarmonicCLpSubmodule m).orthogonalProjectionOnto F) = 0 := by
      have h0 :
          ((2 * (ℓ : ℂ) + 1) • ContRepresentation.integratedOperator (so3HarmonicLpRep m)
            (continuous_so3HarmonicLpRep m)
            (star ((so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ)))) = 0 :=
        (congrArg ((2 * (ℓ : ℂ) + 1) • ·) hop0).trans (smul_zero _)
      exact DFunLike.congr_fun h0 _
    exact (congrArg₂ (· - ·) hop0_app hproj_zero).trans (sub_zero 0)

/-- Haar character-integral formula for the orthogonal projection onto degree-`ℓ` complex
spherical harmonics:
$$\mathrm{proj}_{\mathcal{H}_\ell}(F) =
  (2\ell + 1) \int_{SO(3)} \chi_\ell(g^{-1}) (g \cdot F)\, dg.$$ -/
theorem harmonicProj_eq_character_integral (ℓ : ℕ)
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    harmonicProj ℓ F =
      (2 * ℓ + 1 : ℂ) •
        ∫ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ) g⁻¹ • so3ActLp g F
            ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  have horth :
      ((2 * ℓ + 1 : ℂ) •
          ∫ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
            (so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ) g⁻¹ • so3ActLp g F
              ∂TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) -
        harmonicProj ℓ F ∈ (⨆ m : ℕ, sphericalHarmonicCLpSubmodule m)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem m x hx =>
      have hx0 := orthogonalProjectionOnto_character_integral_sub ℓ m F
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal] at hx0
      exact hx0 x hx
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  rw [orthogonal_iSup_sphericalHarmonicCLpSubmodule_eq_bot, Submodule.mem_bot, sub_eq_zero]
    at horth
  exact horth.symm

/-! ### Part 3: Lemma 4.8 and Lemma 4.10 -/

/-- **Lemma 4.8 (`\label{l1OO1}`)**: every closed `SO(3)`-invariant `ℂ`-submodule
`W ≤ L^2(S^2, σ_{S^2}; ℂ)` is preserved by `harmonicProj ℓ`. -/
theorem harmonicProj_mem_of_isClosed_so3Invariant
    (W : Submodule ℂ
      (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))))
    (hclosed : IsClosed (W : Set
      (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))))
    (hinv : ∀ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ v ∈ W, so3ActLp g v ∈ W)
    (ℓ : ℕ)
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ W) :
    harmonicProj ℓ F ∈ W := by
  let G := Matrix.specialOrthogonalGroup (Fin 3) ℝ
  let χ := (so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ)
  let integrand :
      G → Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
    fun g ↦ χ g⁻¹ • so3ActLp g F
  have hint_cont : Continuous integrand :=
    (χ.continuous.comp continuous_inv).smul (continuous_so3ActLp_apply F)
  have hint : Integrable integrand (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨integrand, hint_cont⟩
  have hmem_ae : ∀ᵐ g ∂TauCeti.haarProb G, integrand g ∈ (W : Set _) :=
    Eventually.of_forall fun g ↦ W.smul_mem (χ g⁻¹) (hinv g F hF)
  have hint_mem : (∫ g : G, integrand g ∂TauCeti.haarProb G) ∈ W :=
    (W.restrictScalars ℝ).convex.integral_mem hclosed hmem_ae hint
  rw [harmonicProj_eq_character_integral]
  exact W.smul_mem _ hint_mem

/-- Specialization of Lemma 4.8 (`\label{l1OO1}`): `harmonicProj ℓ` preserves
`vanishingMode23LpClosure`. -/
theorem harmonicProj_mem_vanishingMode23LpClosure (ℓ : ℕ)
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ vanishingMode23LpClosure) :
    harmonicProj ℓ F ∈ vanishingMode23LpClosure :=
  harmonicProj_mem_of_isClosed_so3Invariant vanishingMode23LpClosure
    isClosed_vanishingMode23LpClosure (fun g _ hv ↦ so3ActLp_mem_vanishingMode23LpClosure g hv)
    ℓ hF

private lemma harmonicProj_sphereS2ToLpCLM_mem_vanishingMode23Cont (ℓ : ℕ)
    {f : C(SphereS2, ℂ)} (hf : f ∈ vanishingMode23ContSubmodule) :
    ∃ h ∈ vanishingMode23ContSubmodule, sphereS2ToLpCLM h = harmonicProj ℓ (sphereS2ToLpCLM f) := by
  let G := Matrix.specialOrthogonalGroup (Fin 3) ℝ
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  let χ := (so3HarmonicLpRep ℓ).character (continuous_so3HarmonicLpRep ℓ)
  let L : C(SphereS2, ℂ) ≃ₗᵢ[ℂ] (SphereS2 →ᵇ ℂ) :=
    ContinuousMap.linearIsometryBoundedOfCompact SphereS2 ℂ ℂ
  let Vb : Submodule ℂ (SphereS2 →ᵇ ℂ) :=
    vanishingMode23ContSubmodule.map L.toLinearEquiv.toLinearMap
  have hVb_closed : IsClosed (Vb : Set (SphereS2 →ᵇ ℂ)) := by
    have heq : (Vb : Set (SphereS2 →ᵇ ℂ)) = L.symm ⁻¹' (vanishingMode23ContSubmodule : Set _) := by
      ext b
      simp only [SetLike.mem_coe, Vb, Submodule.mem_map, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, mem_preimage]
      constructor
      · rintro ⟨f₀, hf₀, rfl⟩
        simpa using hf₀
      · intro hb
        exact ⟨L.symm b, hb, L.apply_symm_apply b⟩
    rw [heq]
    exact isClosed_vanishingMode23ContSubmodule.preimage L.symm.continuous
  let integrand : G → (SphereS2 →ᵇ ℂ) := fun g ↦ χ g⁻¹ • L (so3ActCont g f)
  have hint_cont : Continuous integrand :=
    (χ.continuous.comp continuous_inv).smul (L.continuous.comp (continuous_so3ActCont_apply f))
  have hint : Integrable integrand (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨integrand, hint_cont⟩
  have hmem_ae : ∀ᵐ g ∂TauCeti.haarProb G, integrand g ∈ (Vb : Set _) :=
    Eventually.of_forall fun g ↦ Vb.smul_mem (χ g⁻¹)
      ⟨so3ActCont g f, so3ActCont_mem_vanishingMode23ContSubmodule g hf, rfl⟩
  let hb : SphereS2 →ᵇ ℂ := (2 * ℓ + 1 : ℂ) • ∫ g : G, integrand g ∂TauCeti.haarProb G
  have hb_mem : hb ∈ Vb :=
    Vb.smul_mem _ ((Vb.restrictScalars ℝ).convex.integral_mem hVb_closed hmem_ae hint)
  have h_mem : L.symm hb ∈ vanishingMode23ContSubmodule := by
    rcases hb_mem with ⟨f₀, hf₀, hf₀_eq⟩
    have : L.symm hb = f₀ := by rw [← hf₀_eq]; exact L.symm_apply_apply f₀
    rwa [this]
  refine ⟨L.symm hb, h_mem, ?_⟩
  let T : (SphereS2 →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ := BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
  have hT_L (g₀ : C(SphereS2, ℂ)) : T (L g₀) = sphereS2ToLpCLM g₀ := by
    rw [sphereS2ToLpCLM_apply, ContinuousMap.toLp_def]
  have hsymm_eq : sphereS2ToLpCLM (L.symm hb) = T hb := by
    rw [← hT_L, L.apply_symm_apply]
  rw [hsymm_eq, harmonicProj_eq_character_integral]
  dsimp only [hb]
  rw [map_smul, ← T.integral_comp_comm hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only [integrand]
  rw [map_smul, hT_L, sphereS2ToLpCLM_apply, toLp_so3ActCont, ← sphereS2ToLpCLM_apply]

/-- **Lemma 4.10 (`\label{harmoniccomponent}`)**: for every $F \in \mathcal{V}_{2,3}$ and every
$\ell \in \mathbb{N}$, the degree-$\ell$ harmonic projection `harmonicProj ℓ F` admits a continuous
representative $H \in \mathcal{H}_\ell(S^2) \cap V_{2,3}$. -/
theorem harmonicProj_mem_vanishingMode23ContSubmodule (ℓ : ℕ)
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ vanishingMode23LpClosure) :
    ∃ H ∈ sphericalHarmonicCSubmodule ℓ,
      H ∈ vanishingMode23ContSubmodule ∧ sphereS2ToLpCLM H = harmonicProj ℓ F := by
  obtain ⟨H, hH_harm, hH_eq⟩ := (mem_sphericalHarmonicCLpSubmodule_iff).mp (harmonicProj_mem ℓ F)
  refine ⟨H, hH_harm, ?_, hH_eq⟩
  have hF_cl : F ∈ closure
      (vanishingMode23ContSubmodule.map sphereS2ToLpCLM.toLinearMap : Set _) := by
    rwa [vanishingMode23LpClosure_def] at hF
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hF_cl
  choose f hf_mem hf_eq using hu_mem
  have hh_exists (n : ℕ) :
      ∃ h ∈ vanishingMode23ContSubmodule,
        sphereS2ToLpCLM h = harmonicProj ℓ (sphereS2ToLpCLM (f n)) :=
    harmonicProj_sphereS2ToLpCLM_mem_vanishingMode23Cont ℓ (hf_mem n)
  choose h hh_mem hh_eq using hh_exists
  have hproj_tendsto :
      Tendsto (fun n ↦ harmonicProj ℓ (sphereS2ToLpCLM (f n))) atTop
        (𝓝 (harmonicProj ℓ F)) := by
    have hfun : (fun n ↦ harmonicProj ℓ (sphereS2ToLpCLM (f n))) =
        fun n ↦ harmonicProj ℓ (u n) := funext fun n ↦ congrArg (harmonicProj ℓ) (hf_eq n)
    rw [hfun]
    exact (harmonicProj ℓ).continuous.continuousAt.tendsto.comp hu_tendsto
  let y : ℕ → sphericalHarmonicCLpSubmodule ℓ := fun n ↦
    ⟨harmonicProj ℓ (sphereS2ToLpCLM (f n)), harmonicProj_mem ℓ _⟩
  let y_lim : sphericalHarmonicCLpSubmodule ℓ := ⟨harmonicProj ℓ F, harmonicProj_mem ℓ F⟩
  have hy_tendsto : Tendsto y atTop (𝓝 y_lim) := tendsto_subtype_rng.mpr hproj_tendsto
  let e := (sphericalHarmonicCEquivLp ℓ).symm
  have he_tendsto :
      Tendsto (fun n ↦ (e (y n) : C(SphereS2, ℂ))) atTop (𝓝 (e y_lim : C(SphereS2, ℂ))) :=
    (continuous_subtype_val.comp e.continuous).continuousAt.tendsto.comp hy_tendsto
  have he_n (n : ℕ) : (e (y n) : C(SphereS2, ℂ)) = h n := by
    apply injective_sphereS2ToLpCLM
    rw [← coe_sphericalHarmonicCEquivLp_apply, (sphericalHarmonicCEquivLp ℓ).apply_symm_apply]
    exact (hh_eq n).symm
  have he_lim : (e y_lim : C(SphereS2, ℂ)) = H := by
    apply injective_sphereS2ToLpCLM
    rw [← coe_sphericalHarmonicCEquivLp_apply, (sphericalHarmonicCEquivLp ℓ).apply_symm_apply]
    exact hH_eq.symm
  simp_rw [he_n, he_lim] at he_tendsto
  exact isClosed_vanishingMode23ContSubmodule.mem_of_tendsto he_tendsto
    (Eventually.of_forall hh_mem)

end Papers.arxiv_2609_27192
