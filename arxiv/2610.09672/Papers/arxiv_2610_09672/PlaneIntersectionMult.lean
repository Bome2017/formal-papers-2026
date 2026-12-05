module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.HermitianRelativeCurve
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import PaperLib.AlgebraicGeometry.Curves.PlaneBezout

/-!
# Local Plane-Curve Intersection Multiplicity and Bézout Multiplicity Sum

Local intersection multiplicities of projective plane curves, chart independence, `GL(3)`
invariance, positivity on common projective zeros, and the Bézout local-multiplicity sum formula
over algebraically closed fields, supporting Section 2 of `arXiv:2610.09672v1` under standard
Lean axioms via `PaperLib.AlgebraicGeometry.Curves.PlaneBezout`.

## Main declarations

* `Papers.«arxiv-2610.09672».localIntersectionMult`,
  `Papers.«arxiv-2610.09672».localIntersectionMult_def`
* `Papers.«arxiv-2610.09672».localIntersectionMult_eq_of_mem_affineOpen`
* `Papers.«arxiv-2610.09672».localIntersectionMult_linearSubst`
* `Papers.«arxiv-2610.09672».localIntersectionMult_eq_zero_of_notMem`
* `Papers.«arxiv-2610.09672».finsum_localIntersectionMult_eq_mul`
* `Papers.«arxiv-2610.09672».one_le_localIntersectionMult_of_mem`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`):
  * Lemma (`\label{mirror-inter}`, lines 128--137): local plane-curve intersection multiplicity
    `i(C_1 · C_2; P)` and Bézout's theorem in sum-of-local-multiplicities form.
-/

public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

section LocalIntersection

/-- Local intersection multiplicity of ternary polynomials `F₁, F₂ : MvPolynomial (Fin 3) K` at a
point `P ∈ ℙ²(K)`, defined as `MvPolynomial.projIntersectionMult K P F₁ F₂`. -/
noncomputable abbrev localIntersectionMult {K : Type*} [Field K]
    (F₁ F₂ : MvPolynomial (Fin 3) K) (P : ℙ K (Fin 3 → K)) : ℕ :=
  MvPolynomial.projIntersectionMult K P F₁ F₂

/-- Definitional unfolding of `localIntersectionMult`. -/
theorem localIntersectionMult_def {K : Type*} [Field K]
    (F₁ F₂ : MvPolynomial (Fin 3) K) (P : ℙ K (Fin 3 → K)) :
    localIntersectionMult F₁ F₂ P = MvPolynomial.projIntersectionMult K P F₁ F₂ := rfl

/-- Chart-independence of `localIntersectionMult`: on any standard affine chart `i` containing `P`,
`localIntersectionMult F₁ F₂ P` equals the `K`-dimension of the local quotient at `affineChart i P`.
-/
theorem localIntersectionMult_eq_of_mem_affineOpen {K : Type*} [Field K]
    {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 3) K}
    (hF₁ : F₁.IsHomogeneous d₁) (hF₂ : F₂.IsHomogeneous d₂)
    {P : ℙ K (Fin 3 → K)} {i : Fin 3} (hP : P ∈ Projectivization.affineOpen i) :
    localIntersectionMult F₁ F₂ P =
      Module.finrank K (Localization.AtPrime
          (MvPolynomial.vanishingIdeal K {Projectivization.affineChart i P}) ⧸
        (Ideal.span {TauCeti.dehomogenize i F₁, TauCeti.dehomogenize i F₂}).map
          (algebraMap (MvPolynomial (Fin 2) K)
            (Localization.AtPrime
              (MvPolynomial.vanishingIdeal K {Projectivization.affineChart i P})))) := by
  have hi : P.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i P).mp hP
  have hchart : MvPolynomial.projChartCoord i P = Projectivization.affineChart i P := by
    have hPsrc : P ∈ (Projectivization.affineChart i).source := by
      rwa [Projectivization.affineChart_source]
    have hPsymm : (Projectivization.affineChart i).symm (Projectivization.affineChart i P) = P :=
      (Projectivization.affineChart i).left_inv hPsrc
    conv_lhs => rw [← hPsymm, Projectivization.affineChart_symm_apply]
    rw [MvPolynomial.projChartCoord_mk]
    ext j
    simp
  have hid : MvPolynomial.pointMaximalIdeal (Projectivization.affineChart i P) =
      MvPolynomial.vanishingIdeal K {Projectivization.affineChart i P} := by
    ext p
    rw [MvPolynomial.mem_pointMaximalIdeal_iff, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      MvPolynomial.aeval_eq_eval]
  rw [localIntersectionMult, MvPolynomial.projIntersectionMult_eq_chart i hi hF₁ hF₂,
    MvPolynomial.affineIntersectionMult_def, hchart]
  let a := Projectivization.affineChart i P
  let m₁ := MvPolynomial.pointMaximalIdeal a
  let m₂ := MvPolynomial.vanishingIdeal K {a}
  let eLoc : Localization.AtPrime m₁ ≃ₐ[K] Localization.AtPrime m₂ :=
    Localization.localAlgEquiv m₁ m₂ AlgEquiv.refl
      (by change m₁ = Ideal.comap (RingHom.id _) m₂; rw [Ideal.comap_id]; exact hid)
  let I₁ : Ideal (Localization.AtPrime m₁) :=
    Ideal.span
      {algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime m₁) (TauCeti.dehomogenize i F₁),
       algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime m₁) (TauCeti.dehomogenize i F₂)}
  let I₂ : Ideal (Localization.AtPrime m₂) :=
    (Ideal.span {TauCeti.dehomogenize i F₁, TauCeti.dehomogenize i F₂}).map
      (algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime m₂))
  have hI : I₁.map eLoc.toRingHom = I₂ := by
    have halg : ∀ h : MvPolynomial (Fin 2) K,
        eLoc (algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime m₁) h) =
          algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime m₂) h := fun h ↦ by
      simp [eLoc, Localization.localAlgEquiv, Localization.localAlgHom,
        Localization.localRingEquiv, Localization.localRingHom]
    dsimp only [I₁, I₂]
    rw [Ideal.map_span, Ideal.map_span]
    congr 1
    ext x
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, ← halg]
  exact (Ideal.quotientEquivAlg I₁ I₂ eLoc hI.symm).toLinearEquiv.finrank_eq

/-- `GL(3, K)`-invariance of `localIntersectionMult` under homogeneous linear coordinate changes. -/
theorem localIntersectionMult_linearSubst {K : Type*} [Field K]
    {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 3) K}
    (hF₁ : F₁.IsHomogeneous d₁) (hF₂ : F₂.IsHomogeneous d₂)
    (M : GeneralLinearGroup (Fin 3) K) (Q : ℙ K (Fin 3 → K)) :
    localIntersectionMult (MvPolynomial.linearSubst M.1 F₁)
        (MvPolynomial.linearSubst M.1 F₂) Q =
      localIntersectionMult F₁ F₂
        (MvPolynomial.generalLinearProjectivizationEquiv K M Q) :=
  MvPolynomial.projIntersectionMult_linearSubst M Q hF₁ hF₂

/-- Outside the common projective zero set of `F₁` and `F₂`, `localIntersectionMult` vanishes. -/
theorem localIntersectionMult_eq_zero_of_notMem {K : Type*} [Field K]
    {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 3) K}
    (hF₁ : F₁.IsHomogeneous d₁) (hF₂ : F₂.IsHomogeneous d₂)
    {P : ℙ K (Fin 3 → K)}
    (hP : P ∉ F₁.projectiveZeroSet K ∩ F₂.projectiveZeroSet K) :
    localIntersectionMult F₁ F₂ P = 0 :=
  MvPolynomial.projIntersectionMult_eq_zero_of_notMem_inter hF₁ hF₂ hP

/-- **Bézout's theorem in local-multiplicity sum form**: over an algebraically closed field `K`,
if `F₁, F₂ : MvPolynomial (Fin 3) K` are homogeneous of degrees `d₁, d₂` with `Irreducible F₁` and
`¬ (F₁ ∣ F₂)`, then the sum of `localIntersectionMult F₁ F₂ P` over `P : ℙ²(K)` equals `d₁ * d₂`.
-/
theorem finsum_localIntersectionMult_eq_mul {K : Type*} [Field K] [IsAlgClosed K]
    {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 3) K}
    (hF₁ : F₁.IsHomogeneous d₁) (hirr : Irreducible F₁)
    (hF₂ : F₂.IsHomogeneous d₂) (hndvd : ¬ F₁ ∣ F₂) :
    ∑ᶠ P : ℙ K (Fin 3 → K), localIntersectionMult F₁ F₂ P = d₁ * d₂ :=
  MvPolynomial.projective_bezout hF₁ hF₂ (hirr.isRelPrime_iff_not_dvd.mpr hndvd)

/-- At every common projective zero `P ∈ V₊(F₁) ∩ V₊(F₂)` of coprime homogeneous forms (`Irreducible
F₁`, `¬ (F₁ ∣ F₂)`) over a field `K`, the local intersection multiplicity is at least `1`. -/
theorem one_le_localIntersectionMult_of_mem {K : Type*} [Field K]
    {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 3) K}
    (hF₁ : F₁.IsHomogeneous d₁) (hirr : Irreducible F₁)
    (hF₂ : F₂.IsHomogeneous d₂) (hndvd : ¬ F₁ ∣ F₂)
    {P : ℙ K (Fin 3 → K)} (hP : P ∈ F₁.projectiveZeroSet K ∩ F₂.projectiveZeroSet K) :
    1 ≤ localIntersectionMult F₁ F₂ P :=
  (MvPolynomial.projIntersectionMult_pos_iff_of_isRelPrime hF₁ hF₂
    (hirr.isRelPrime_iff_not_dvd.mpr hndvd)).mpr hP

end LocalIntersection

end Papers.arxiv_2610_09672
