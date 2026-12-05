module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "Seshadri slope
   $\K$-semistability for the blow-up of projective space along a linear subspace",
   arXiv:2609.12319, https://arxiv.org/abs/2609.12319. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Split Projective Bundle Geometry

This module constructs the canonical scheme-theoretic objects underlying the split projective
bundle $\pi : \mathbb{P}(\mathcal{E}) \to \mathbb{P}^s_R$ for
$\mathcal{E} = \mathcal{O}_{\mathbb{P}^s}^{\oplus r} \oplus \mathcal{O}_{\mathbb{P}^s}(a)$ over
any commutative ring `R`, together with its tautological line bundle
$\mathcal{O}_{\mathbb{P}(\mathcal{E})}(1)$, base pullback $\pi^*\mathcal{O}_{\mathbb{P}^s}(1)$,
exceptional and canonical Picard classes, and the distinguished closed subscheme
$\mathbb{P}(\mathcal{O}_{\mathbb{P}^s}^{\oplus r}) \hookrightarrow \mathbb{P}(\mathcal{E})$
(the exceptional divisor for $a = 1$, where
$\mathbb{P}(\mathcal{E}) \simeq \mathrm{Bl}_{\mathbb{P}^{r-1}}(\mathbb{P}^{r+s})$).

All results are proved under standard Lean axioms.

## Main declarations

- `projSpaceTwistingSheaf`, `projSpaceTwistingInvertibleSheaf`: the twisting sheaves
  $\mathcal{O}_{\mathbb{P}^s}(d)$ on `projectiveSpace R s`.
- `splitVectorBundle`, `splitVectorBundleQcoh`: the finite locally free and quasi-coherent sheaves
  representing
  $\mathcal{E} = \mathcal{O}_{\mathbb{P}^s}^{\oplus r} \oplus \mathcal{O}_{\mathbb{P}^s}(a)$.
- `splitProjBundle`, `splitProjBundleToBase`: the projective bundle
  $\pi : \mathbb{P}(\mathcal{E}) \to \mathbb{P}^s$ and its separatedness, properness,
  projectivity, quasi-compactness, and local finite-type properties.
- `tautologicalLineBundle`, `tautologicalPicardClass`, `basePullbackLineBundle`,
  `basePullbackPicardClass`, `exceptionalPicardClass`, `canonicalPicardClass`: the line bundles
  and Picard classes $M, N, E, K$ on $\mathbb{P}(\mathcal{E})$.
- `trivialRankBundleQcoh`, `splitBundleToTrivialProj`, `exceptionalSubscheme`,
  `exceptionalSubschemeι`: the split-epimorphic quotient
  $\mathcal{E} \twoheadrightarrow \mathcal{O}_{\mathbb{P}^s}^{\oplus r}$ and the induced closed
  immersion
  $\mathbb{P}(\mathcal{O}_{\mathbb{P}^s}^{\oplus r}) \hookrightarrow \mathbb{P}(\mathcal{E})$
  over $\mathbb{P}^s$.
-/

public section

universe u

namespace Papers.arxiv_2609_12319

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" R:arg s:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (s + 1)) R))

/-! ### Twisting sheaves on projective space -/

section TwistingSheaf

private theorem iSup_basicOpen_ulift_botHomIdeal (R : Type u) [CommRing R] (s : ℕ) :
    ⨆ i : ULift.{u} (Fin (s + 1)),
      Proj.basicOpen (botHomIdeal R s).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal R s).toIdeal (MvPolynomial.X i.down)) = ⊤ := by
  rw [← (botHomIdeal R s).iSup_basicOpen_eq_top]
  exact le_antisymm
    (iSup_le fun i ↦ le_iSup (fun j : Fin (s + 1) ↦
      Proj.basicOpen (botHomIdeal R s).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal R s).toIdeal (MvPolynomial.X j))) i.down)
    (iSup_le fun i ↦ le_iSup (fun j : ULift.{u} (Fin (s + 1)) ↦
      Proj.basicOpen (botHomIdeal R s).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal R s).toIdeal (MvPolynomial.X j.down))) ⟨i⟩)

/-- The twisting sheaf `𝒪_{ℙˢ}(d)` on `projectiveSpace R s` as an `𝒪_{ℙˢ}`-module. -/
noncomputable def projSpaceTwistingSheaf (R : Type u) [CommRing R] (s : ℕ) (d : ℤ) :
    (projectiveSpace R s).Modules :=
  Proj.twistingSheaf (botHomIdeal R s).quotientGrading d

/-- Definitional unfolding of `projSpaceTwistingSheaf R s d`. -/
theorem projSpaceTwistingSheaf_def (R : Type u) [CommRing R] (s : ℕ) (d : ℤ) :
    projSpaceTwistingSheaf R s d = Proj.twistingSheaf (botHomIdeal R s).quotientGrading d := by
  rfl

/-- Every twisting sheaf `𝒪_{ℙˢ}(d)` on `projectiveSpace R s` is invertible. -/
theorem isInvertible_projSpaceTwistingSheaf (R : Type u) [CommRing R] (s : ℕ) (d : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (projectiveSpace R s)
      (projSpaceTwistingSheaf R s d) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun i : ULift.{u} (Fin (s + 1)) ↦
      Ideal.Quotient.mk (botHomIdeal R s).toIdeal (MvPolynomial.X i.down))
    (fun i ↦ (botHomIdeal R s).mk_X_mem_quotientGrading i.down)
    (iSup_basicOpen_ulift_botHomIdeal R s) d

/-- The twisting sheaf `𝒪_{ℙˢ}(d)` on `projectiveSpace R s` as an `InvertibleSheaf`. -/
noncomputable def projSpaceTwistingInvertibleSheaf (R : Type u) [CommRing R] (s : ℕ) (d : ℤ) :
    InvertibleSheaf (projectiveSpace R s) :=
  ⟨projSpaceTwistingSheaf R s d, isInvertible_projSpaceTwistingSheaf R s d⟩

/-- Definitional unfolding of `projSpaceTwistingInvertibleSheaf R s d`. -/
theorem projSpaceTwistingInvertibleSheaf_def (R : Type u) [CommRing R] (s : ℕ) (d : ℤ) :
    projSpaceTwistingInvertibleSheaf R s d =
      ⟨projSpaceTwistingSheaf R s d, isInvertible_projSpaceTwistingSheaf R s d⟩ := by
  rfl

/-- The underlying `𝒪_{ℙˢ}`-module of `projSpaceTwistingInvertibleSheaf R s d`. -/
@[simp]
theorem projSpaceTwistingInvertibleSheaf_obj (R : Type u) [CommRing R] (s : ℕ) (d : ℤ) :
    (projSpaceTwistingInvertibleSheaf R s d).obj = projSpaceTwistingSheaf R s d := by
  rfl

/-- In the Picard group of `projectiveSpace R s`, `[𝒪(d)] = [𝒪(1)] ^ d`. -/
theorem lineBundleClass_projSpaceTwistingInvertibleSheaf_eq_zpow
    (R : Type u) [CommRing R] (s : ℕ) (d : ℤ) :
    LineBundleClass.mk (projSpaceTwistingInvertibleSheaf R s d) =
      LineBundleClass.mk (projSpaceTwistingInvertibleSheaf R s 1) ^ d :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin (s + 1)) ↦
      Ideal.Quotient.mk (botHomIdeal R s).toIdeal (MvPolynomial.X i.down))
    (fun i ↦ (botHomIdeal R s).mk_X_mem_quotientGrading i.down)
    (iSup_basicOpen_ulift_botHomIdeal R s) d

end TwistingSheaf

/-! ### The split vector bundle `ℰ = 𝒪_{ℙˢ}^{⊕ r} ⊕ 𝒪_{ℙˢ}(a)` -/

section SplitVectorBundle

/-- The split vector bundle `ℰ = 𝒪_{ℙˢ}^{⊕ r} ⊕ 𝒪_{ℙˢ}(a)` as a finite locally free sheaf on
`projectiveSpace R s`. -/
@[expose]
noncomputable def splitVectorBundle (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    FiniteLocallyFreeSheaf (projectiveSpace R s) :=
  FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r)) ⊞
    (InvertibleSheaf.toFiniteLocallyFree (projectiveSpace R s)).obj
      (projSpaceTwistingInvertibleSheaf R s a)

/-- Definitional unfolding of `splitVectorBundle R r s a`. -/
theorem splitVectorBundle_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitVectorBundle R r s a =
      (FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r)) ⊞
        (InvertibleSheaf.toFiniteLocallyFree (projectiveSpace R s)).obj
          (projSpaceTwistingInvertibleSheaf R s a)) := by
  rfl

/-- The split vector bundle `ℰ = 𝒪_{ℙˢ}^{⊕ r} ⊕ 𝒪_{ℙˢ}(a)` regarded as a quasi-coherent sheaf
on `projectiveSpace R s`. -/
@[expose]
noncomputable def splitVectorBundleQcoh (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    QuasicoherentSheaf (projectiveSpace R s) :=
  (FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace R s)).obj
    (splitVectorBundle R r s a)

/-- Definitional unfolding of `splitVectorBundleQcoh R r s a`. -/
theorem splitVectorBundleQcoh_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitVectorBundleQcoh R r s a =
      (FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace R s)).obj
        (splitVectorBundle R r s a) := by
  rfl

/-- The underlying `𝒪_{ℙˢ}`-module of `splitVectorBundleQcoh R r s a` agrees with that of
`splitVectorBundle R r s a`. -/
@[simp]
theorem splitVectorBundleQcoh_obj (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    (splitVectorBundleQcoh R r s a).obj = (splitVectorBundle R r s a).obj := by
  rfl

/-- The quasi-coherent sheaf `splitVectorBundleQcoh R r s a` is finite locally free. -/
theorem isFiniteLocallyFree_splitVectorBundleQcoh (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    QuasicoherentSheaf.isFiniteLocallyFree (projectiveSpace R s)
      (splitVectorBundleQcoh R r s a) :=
  (splitVectorBundle R r s a).property

/-- The underlying `𝒪_{ℙˢ}`-module of `splitVectorBundleQcoh R r s a` is of finite type. -/
theorem isFiniteType_splitVectorBundleQcoh (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    (splitVectorBundleQcoh R r s a).obj.IsFiniteType :=
  QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree
    (isFiniteLocallyFree_splitVectorBundleQcoh R r s a)

end SplitVectorBundle

/-! ### The projective bundle `π : ℙ(ℰ) → ℙˢ` -/

section ProjectiveBundle

/-- The projective bundle `ℙ(ℰ) = Proj(Sym•(ℰ))` over `projectiveSpace R s` for
`ℰ = 𝒪_{ℙˢ}^{⊕ r} ⊕ 𝒪_{ℙˢ}(a)`. -/
@[expose]
noncomputable def splitProjBundle (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) : Scheme.{u} :=
  (projectiveSpace R s).projectiveBundle (splitVectorBundleQcoh R r s a)

/-- Definitional unfolding of `splitProjBundle R r s a`. -/
theorem splitProjBundle_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitProjBundle R r s a =
      (projectiveSpace R s).projectiveBundle (splitVectorBundleQcoh R r s a) :=
  rfl

/-- The canonical projection `π : ℙ(ℰ) → ℙˢ`. -/
noncomputable def splitProjBundleToBase (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitProjBundle R r s a ⟶ projectiveSpace R s :=
  (projectiveSpace R s).projectiveBundleToBase (splitVectorBundleQcoh R r s a)

/-- Definitional unfolding of `splitProjBundleToBase R r s a`. -/
theorem splitProjBundleToBase_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitProjBundleToBase R r s a =
      (projectiveSpace R s).projectiveBundleToBase (splitVectorBundleQcoh R r s a) := by
  rfl

/-- The bundle projection `π : ℙ(ℰ) → ℙˢ` is separated. -/
theorem isSeparated_splitProjBundleToBase (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    IsSeparated (splitProjBundleToBase R r s a) := by
  rw [splitProjBundleToBase_def]
  exact Scheme.isSeparated_projectiveBundleToBase (projectiveSpace R s)
    (splitVectorBundleQcoh R r s a)

/-- The bundle projection `π : ℙ(ℰ) → ℙˢ` is proper. -/
theorem isProper_splitProjBundleToBase (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    IsProper (splitProjBundleToBase R r s a) := by
  rw [splitProjBundleToBase_def]
  exact Scheme.isProper_projectiveBundleToBase_of_finiteLocallyFree
    (isFiniteLocallyFree_splitVectorBundleQcoh R r s a)

/-- The bundle projection `π : ℙ(ℰ) → ℙˢ` is projective. -/
theorem isProjective_splitProjBundleToBase (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    IsProjective (splitProjBundleToBase R r s a) := by
  rw [splitProjBundleToBase_def]
  exact Scheme.isProjective_projectiveBundleToBase_of_finiteLocallyFree
    (isFiniteLocallyFree_splitVectorBundleQcoh R r s a)

/-- The bundle projection `π : ℙ(ℰ) → ℙˢ` is quasi-compact. -/
theorem quasiCompact_splitProjBundleToBase (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    QuasiCompact (splitProjBundleToBase R r s a) := by
  rw [splitProjBundleToBase_def]
  exact Scheme.quasiCompact_projectiveBundleToBase_of_finiteLocallyFree
    (isFiniteLocallyFree_splitVectorBundleQcoh R r s a)

/-- The bundle projection `π : ℙ(ℰ) → ℙˢ` is locally of finite type. -/
theorem locallyOfFiniteType_splitProjBundleToBase (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    LocallyOfFiniteType (splitProjBundleToBase R r s a) := by
  rw [splitProjBundleToBase_def]
  exact Scheme.locallyOfFiniteType_projectiveBundleToBase_of_finiteLocallyFree
    (isFiniteLocallyFree_splitVectorBundleQcoh R r s a)

/-- The structure morphism `ℙ(ℰ) → ℙˢ → Spec R` is proper. -/
theorem isProper_splitProjBundle_toSpec (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    IsProper (splitProjBundleToBase R r s a ≫ (projectiveSpace R s ↘ Spec (.of R))) := by
  have := isProper_splitProjBundleToBase R r s a
  infer_instance

end ProjectiveBundle

/-! ### Canonical line bundles and Picard classes on `ℙ(ℰ)` -/

section LineBundles

/-- The tautological invertible sheaf `𝒪_{ℙ(ℰ)}(1)` on `splitProjBundle R r s a`. -/
noncomputable def tautologicalLineBundle (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    InvertibleSheaf (splitProjBundle R r s a) :=
  (projectiveSpace R s).projectiveBundleTwistingInvertibleSheaf
    (splitVectorBundleQcoh R r s a) 1

/-- Definitional unfolding of `tautologicalLineBundle R r s a`. -/
theorem tautologicalLineBundle_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    tautologicalLineBundle R r s a =
      (projectiveSpace R s).projectiveBundleTwistingInvertibleSheaf
        (splitVectorBundleQcoh R r s a) 1 := by
  rfl

/-- The Picard class `M = [𝒪_{ℙ(ℰ)}(1)]` on `splitProjBundle R r s a`. -/
noncomputable def tautologicalPicardClass (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    LineBundleClass (splitProjBundle R r s a) :=
  LineBundleClass.mk (tautologicalLineBundle R r s a)

/-- Definitional unfolding of `tautologicalPicardClass R r s a`. -/
theorem tautologicalPicardClass_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    tautologicalPicardClass R r s a = LineBundleClass.mk (tautologicalLineBundle R r s a) := by
  rfl

/-- `tautologicalPicardClass R r s a` agrees with `Scheme.projectiveBundleTwistingClass` at
degree `1`. -/
theorem tautologicalPicardClass_eq_projectiveBundleTwistingClass
    (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    tautologicalPicardClass R r s a =
      (projectiveSpace R s).projectiveBundleTwistingClass (splitVectorBundleQcoh R r s a) 1 := by
  rw [tautologicalPicardClass_def, tautologicalLineBundle_def,
    Scheme.projectiveBundleTwistingClass_one]
  rfl

/-- The pullback invertible sheaf `π* 𝒪_{ℙˢ}(1)` on `splitProjBundle R r s a`. -/
noncomputable def basePullbackLineBundle (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    InvertibleSheaf (splitProjBundle R r s a) :=
  (InvertibleSheaf.pullback (splitProjBundleToBase R r s a)).obj
    (projSpaceTwistingInvertibleSheaf R s 1)

/-- Definitional unfolding of `basePullbackLineBundle R r s a`. -/
theorem basePullbackLineBundle_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    basePullbackLineBundle R r s a =
      (InvertibleSheaf.pullback (splitProjBundleToBase R r s a)).obj
        (projSpaceTwistingInvertibleSheaf R s 1) := by
  rfl

/-- The Picard class `N = [π* 𝒪_{ℙˢ}(1)]` on `splitProjBundle R r s a`. -/
noncomputable def basePullbackPicardClass (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    LineBundleClass (splitProjBundle R r s a) :=
  LineBundleClass.mk (basePullbackLineBundle R r s a)

/-- Definitional unfolding of `basePullbackPicardClass R r s a`. -/
theorem basePullbackPicardClass_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    basePullbackPicardClass R r s a = LineBundleClass.mk (basePullbackLineBundle R r s a) := by
  rfl

/-- `basePullbackPicardClass R r s a` is the Picard pullback of `[𝒪_{ℙˢ}(1)]` along `π`. -/
theorem basePullbackPicardClass_eq_pullback (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    basePullbackPicardClass R r s a =
      LineBundleClass.pullback (splitProjBundleToBase R r s a)
        (LineBundleClass.mk (projSpaceTwistingInvertibleSheaf R s 1)) := by
  rw [basePullbackPicardClass_def, basePullbackLineBundle_def, LineBundleClass.pullback_mk]

/-- The exceptional Picard class `E = M · N⁻¹` (additively `E = M - N`) on
`splitProjBundle R r s a`. -/
noncomputable def exceptionalPicardClass (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    LineBundleClass (splitProjBundle R r s a) :=
  tautologicalPicardClass R r s a * (basePullbackPicardClass R r s a)⁻¹

/-- Definitional unfolding of `exceptionalPicardClass R r s a`. -/
theorem exceptionalPicardClass_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    exceptionalPicardClass R r s a =
      tautologicalPicardClass R r s a * (basePullbackPicardClass R r s a)⁻¹ := by
  rfl

/-- Multiplying the exceptional class `E` by `N` recovers the tautological class `M`. -/
theorem exceptionalPicardClass_mul_basePullbackPicardClass
    (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    exceptionalPicardClass R r s a * basePullbackPicardClass R r s a =
      tautologicalPicardClass R r s a := by
  rw [exceptionalPicardClass_def, inv_mul_cancel_right]

/-- The canonical Picard class `K = M^{-(r+1)} · N^{-(s+1-a)}` (additively
`K = -(r + 1) M - (s + 1 - a) N`) on `splitProjBundle R r s a`. -/
noncomputable def canonicalPicardClass (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    LineBundleClass (splitProjBundle R r s a) :=
  tautologicalPicardClass R r s a ^ (-((r : ℤ) + 1)) *
    basePullbackPicardClass R r s a ^ (-((s : ℤ) + 1 - a))

/-- Definitional unfolding of `canonicalPicardClass R r s a`. -/
theorem canonicalPicardClass_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    canonicalPicardClass R r s a =
      tautologicalPicardClass R r s a ^ (-((r : ℤ) + 1)) *
        basePullbackPicardClass R r s a ^ (-((s : ℤ) + 1 - a)) := by
  rfl

/-- For `a = 1`, the canonical Picard class simplifies to `M^{-(r+1)} · N^{-s}`. -/
theorem canonicalPicardClass_one (R : Type u) [CommRing R] (r s : ℕ) :
    canonicalPicardClass R r s 1 =
      tautologicalPicardClass R r s 1 ^ (-((r : ℤ) + 1)) *
        basePullbackPicardClass R r s 1 ^ (-(s : ℤ)) := by
  rw [canonicalPicardClass_def]
  congr 2
  ring

end LineBundles

/-! ### The distinguished quotient subscheme `ℙ(𝒪_{ℙˢ}^{⊕ r}) ↪ ℙ(ℰ)` -/

section ExceptionalSubscheme

/-- The trivial rank-`r` bundle `𝒪_{ℙˢ}^{⊕ r}` regarded as a quasi-coherent sheaf on
`projectiveSpace R s`. -/
@[expose]
noncomputable def trivialRankBundleQcoh (R : Type u) [CommRing R] (r s : ℕ) :
    QuasicoherentSheaf (projectiveSpace R s) :=
  (FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace R s)).obj
    (FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r)))

/-- Definitional unfolding of `trivialRankBundleQcoh R r s`. -/
theorem trivialRankBundleQcoh_def (R : Type u) [CommRing R] (r s : ℕ) :
    trivialRankBundleQcoh R r s =
      (FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace R s)).obj
        (FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r))) := by
  rfl

/-- The trivial rank-`r` quasi-coherent sheaf `trivialRankBundleQcoh R r s` is finite locally
free. -/
theorem isFiniteLocallyFree_trivialRankBundleQcoh (R : Type u) [CommRing R] (r s : ℕ) :
    QuasicoherentSheaf.isFiniteLocallyFree (projectiveSpace R s)
      (trivialRankBundleQcoh R r s) :=
  (FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r))).property

/-- The underlying `𝒪_{ℙˢ}`-module of `trivialRankBundleQcoh R r s` is of finite type. -/
theorem isFiniteType_trivialRankBundleQcoh (R : Type u) [CommRing R] (r s : ℕ) :
    (trivialRankBundleQcoh R r s).obj.IsFiniteType :=
  QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree
    (isFiniteLocallyFree_trivialRankBundleQcoh R r s)

/-- The split projection `ℰ = 𝒪_{ℙˢ}^{⊕ r} ⊕ 𝒪_{ℙˢ}(a) ⟶ 𝒪_{ℙˢ}^{⊕ r}` in
`QuasicoherentSheaf (projectiveSpace R s)`. -/
noncomputable def splitBundleToTrivialProj (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitVectorBundleQcoh R r s a ⟶ trivialRankBundleQcoh R r s :=
  (FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace R s)).map
    (biprod.fst (X := FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r)))
      (Y := (InvertibleSheaf.toFiniteLocallyFree (projectiveSpace R s)).obj
        (projSpaceTwistingInvertibleSheaf R s a)))

/-- Definitional unfolding of `splitBundleToTrivialProj R r s a`. -/
theorem splitBundleToTrivialProj_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitBundleToTrivialProj R r s a =
      (FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace R s)).map
        (biprod.fst (X := FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r)))
          (Y := (InvertibleSheaf.toFiniteLocallyFree (projectiveSpace R s)).obj
            (projSpaceTwistingInvertibleSheaf R s a))) := by
  rfl

/-- The underlying `𝒪_{ℙˢ}`-module morphism of `splitBundleToTrivialProj R r s a` is an
epimorphism (it is a split epimorphism induced by `biprod.fst`). -/
theorem epi_splitBundleToTrivialProj (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    Epi (splitBundleToTrivialProj R r s a).hom := by
  let X := FiniteLocallyFreeSheaf.free (projectiveSpace R s) (ULift.{u} (Fin r))
  let Y := (InvertibleSheaf.toFiniteLocallyFree (projectiveSpace R s)).obj
    (projSpaceTwistingInvertibleSheaf R s a)
  have hsplit : SplitEpi (biprod.fst (X := X) (Y := Y)) :=
    ⟨biprod.inl, biprod.inl_fst⟩
  have hqcoh : SplitEpi (splitBundleToTrivialProj R r s a) :=
    hsplit.map (FiniteLocallyFreeSheaf.toQuasicoherent (projectiveSpace R s))
  have hmod : SplitEpi (splitBundleToTrivialProj R r s a).hom :=
    hqcoh.map (ObjectProperty.ι _)
  exact hmod.epi

/-- The projective bundle `ℙ(𝒪_{ℙˢ}^{⊕ r})` over `projectiveSpace R s`, which realizes the
distinguished quotient subscheme (the exceptional divisor for `a = 1`). -/
@[expose]
noncomputable def exceptionalSubscheme (R : Type u) [CommRing R] (r s : ℕ) : Scheme.{u} :=
  (projectiveSpace R s).projectiveBundle (trivialRankBundleQcoh R r s)

/-- Definitional unfolding of `exceptionalSubscheme R r s`. -/
theorem exceptionalSubscheme_def (R : Type u) [CommRing R] (r s : ℕ) :
    exceptionalSubscheme R r s =
      (projectiveSpace R s).projectiveBundle (trivialRankBundleQcoh R r s) := by
  rfl

/-- The bundle projection `ℙ(𝒪_{ℙˢ}^{⊕ r}) → ℙˢ`. -/
noncomputable def exceptionalSubschemeToBase (R : Type u) [CommRing R] (r s : ℕ) :
    exceptionalSubscheme R r s ⟶ projectiveSpace R s :=
  (projectiveSpace R s).projectiveBundleToBase (trivialRankBundleQcoh R r s)

/-- Definitional unfolding of `exceptionalSubschemeToBase R r s`. -/
theorem exceptionalSubschemeToBase_def (R : Type u) [CommRing R] (r s : ℕ) :
    exceptionalSubschemeToBase R r s =
      (projectiveSpace R s).projectiveBundleToBase (trivialRankBundleQcoh R r s) := by
  rfl

/-- The projection `ℙ(𝒪_{ℙˢ}^{⊕ r}) → ℙˢ` is proper. -/
theorem isProper_exceptionalSubschemeToBase (R : Type u) [CommRing R] (r s : ℕ) :
    IsProper (exceptionalSubschemeToBase R r s) := by
  rw [exceptionalSubschemeToBase_def]
  exact Scheme.isProper_projectiveBundleToBase_of_finiteLocallyFree
    (isFiniteLocallyFree_trivialRankBundleQcoh R r s)

/-- The projection `ℙ(𝒪_{ℙˢ}^{⊕ r}) → ℙˢ` is projective. -/
theorem isProjective_exceptionalSubschemeToBase (R : Type u) [CommRing R] (r s : ℕ) :
    IsProjective (exceptionalSubschemeToBase R r s) := by
  rw [exceptionalSubschemeToBase_def]
  exact Scheme.isProjective_projectiveBundleToBase_of_finiteLocallyFree
    (isFiniteLocallyFree_trivialRankBundleQcoh R r s)

/-- The canonical closed immersion `ℙ(𝒪_{ℙˢ}^{⊕ r}) ↪ ℙ(ℰ)` induced by the split surjection
`ℰ ↠ 𝒪_{ℙˢ}^{⊕ r}`. -/
noncomputable def exceptionalSubschemeι (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    exceptionalSubscheme R r s ⟶ splitProjBundle R r s a :=
  have := epi_splitBundleToTrivialProj R r s a
  Scheme.projectiveBundleMapOfEpi (splitBundleToTrivialProj R r s a)

/-- Definitional unfolding of `exceptionalSubschemeι R r s a`. -/
theorem exceptionalSubschemeι_def (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    have := epi_splitBundleToTrivialProj R r s a
    exceptionalSubschemeι R r s a =
      Scheme.projectiveBundleMapOfEpi (splitBundleToTrivialProj R r s a) := by
  rfl

/-- The distinguished morphism `exceptionalSubschemeι R r s a : ℙ(𝒪_{ℙˢ}^{⊕ r}) ⟶ ℙ(ℰ)` is a
closed immersion. -/
theorem isClosedImmersion_exceptionalSubschemeι (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    IsClosedImmersion (exceptionalSubschemeι R r s a) := by
  have := epi_splitBundleToTrivialProj R r s a
  rw [exceptionalSubschemeι_def]
  exact Scheme.isClosedImmersion_projectiveBundleMapOfEpi (splitBundleToTrivialProj R r s a)

/-- The closed immersion `ℙ(𝒪_{ℙˢ}^{⊕ r}) ↪ ℙ(ℰ)` commutes with the projections to `ℙˢ`. -/
theorem exceptionalSubschemeι_toBase (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    exceptionalSubschemeι R r s a ≫ splitProjBundleToBase R r s a =
      exceptionalSubschemeToBase R r s := by
  have := epi_splitBundleToTrivialProj R r s a
  rw [exceptionalSubschemeι_def, splitProjBundleToBase_def, exceptionalSubschemeToBase_def]
  exact Scheme.projectiveBundleMapOfEpi_toBase (splitBundleToTrivialProj R r s a)

/-- Pulling back the base class `N = [π* 𝒪_{ℙˢ}(1)]` along `exceptionalSubschemeι` agrees with
pulling back `[𝒪_{ℙˢ}(1)]` along the projection `ℙ(𝒪_{ℙˢ}^{⊕ r}) → ℙˢ`. -/
theorem pullback_basePullbackPicardClass_exceptionalSubschemeι
    (R : Type u) [CommRing R] (r s : ℕ) (a : ℤ) :
    LineBundleClass.pullback (exceptionalSubschemeι R r s a)
        (basePullbackPicardClass R r s a) =
      LineBundleClass.pullback (exceptionalSubschemeToBase R r s)
        (LineBundleClass.mk (projSpaceTwistingInvertibleSheaf R s 1)) := by
  rw [basePullbackPicardClass_eq_pullback, LineBundleClass.pullback_comp,
    exceptionalSubschemeι_toBase]

end ExceptionalSubscheme

end Papers.arxiv_2609_12319
