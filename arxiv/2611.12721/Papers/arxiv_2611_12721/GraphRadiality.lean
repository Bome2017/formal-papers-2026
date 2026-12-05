module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12721.Defs
public import Papers.arxiv_2611_12721.IrregularWellposedness

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# $E$-Radiality of Graph-Constrained DAEs (Theorem 4)

This module formalizes the conjugation lemma and Theorem 4 of
`arXiv:2611.12721v1`: under the hypotheses of Theorem 1 with `E = diag(I, 0)` and `Q = I`, when
the algebraic component is reconstructed via a bounded operator `A_a : X₁ →L[ℂ] X₂` on `D`, the
graph subspace `X_c` and `Z_c = X₁ × {0}` are closed Hilbert subspaces, and `A_D = A|_D : D ⊂ X_c
→ Z_c` is closed, densely defined, and `E`-radial on `(X_c, Z_c)`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`), lines 734--836.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2611_12721

/-! ### Conjugation helper for closedness, density, and E-radiality -/

section ConjugateHelpers

theorem adjoint_equiv_injective {X Z : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Z]
    [InnerProductSpace ℂ Z] [CompleteSpace Z] (Q : X ≃L[ℂ] Z) :
    Function.Injective (Q : X →L[ℂ] Z).adjoint := by
  intro z₁ z₂ h
  refine ext_inner_left ℂ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Q.surjective y
  rw [← ContinuousLinearEquiv.coe_coe Q,
    ← ContinuousLinearMap.adjoint_inner_right (Q : X →L[ℂ] Z) x z₁, h,
    ContinuousLinearMap.adjoint_inner_right (Q : X →L[ℂ] Z) x z₂]

private lemma pow_conjugate_succ {Y Xc : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Xc] [NormedSpace ℂ Xc] (J : Y ≃L[ℂ] Xc) (R : Y →L[ℂ] Y) (n : ℕ) :
    ((J : Y →L[ℂ] Xc).comp (R.comp (J.symm : Xc →L[ℂ] Y))) ^ (n + 1) =
      (J : Y →L[ℂ] Xc).comp ((R ^ (n + 1)).comp (J.symm : Xc →L[ℂ] Y)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext x
    change (J : Y →L[ℂ] Xc) ((R ^ (k + 1)) (J.symm (J (R (J.symm x))))) =
      (J : Y →L[ℂ] Xc) ((R ^ (k + 1) * R) (J.symm x))
    rw [J.symm_apply_apply]
    rfl

theorem isClosed_dense_isERadial_of_conjugate {Y Xc Zc : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Xc] [NormedSpace ℂ Xc]
    [NormedAddCommGroup Zc] [NormedSpace ℂ Zc]
    {B : Y →ₗ.[ℂ] Y} (hB : GeneratesContractionSemigroup B)
    (J : Y ≃L[ℂ] Xc) (E_Y : Y ≃L[ℂ] Zc) (E_c : Xc →L[ℂ] Zc) (A_c : Xc →ₗ.[ℂ] Zc)
    (hE : ∀ y : Y, E_c (J y) = E_Y y)
    (hdom : ∀ x : Xc, x ∈ A_c.domain ↔ J.symm x ∈ B.domain)
    (hA : ∀ (y : Y) (hyB : y ∈ B.domain) (hyA : J y ∈ A_c.domain),
      A_c ⟨J y, hyA⟩ = E_Y (B ⟨y, hyB⟩)) :
    A_c.IsClosed ∧ Dense (A_c.domain : Set Xc) ∧ IsERadial E_c A_c := by
  rw [generatesContractionSemigroup_def] at hB
  rcases hB with ⟨S, hS, rfl⟩
  have hBcl : (S.toStronglyContinuousSemigroup.complexGenerator hS).IsClosed :=
    S.toStronglyContinuousSemigroup.isClosed_complexGenerator hS
  have hBdense : Dense ((S.toStronglyContinuousSemigroup.complexGenerator hS).domain : Set Y) := by
    rw [S.toStronglyContinuousSemigroup.complexGenerator_domain hS]
    exact S.toStronglyContinuousSemigroup.dense_complexDomain hS
  have hAcl : A_c.IsClosed := by
    rw [LinearPMap.IsClosed]
    let Φ : Xc × Zc → Y × Y := fun p ↦ (J.symm p.1, E_Y.symm p.2)
    have hΦ : Continuous Φ :=
      (J.symm.continuous.comp continuous_fst).prodMk (E_Y.symm.continuous.comp continuous_snd)
    have hgraph :
        (A_c.graph : Set (Xc × Zc)) =
          Φ ⁻¹' ((S.toStronglyContinuousSemigroup.complexGenerator hS).graph : Set (Y × Y)) := by
      ext ⟨x, z⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage, Φ]
      constructor
      · rintro ⟨x', hx', rfl⟩
        have hyB :
            J.symm (x' : Xc) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain :=
          (hdom (x' : Xc)).mp x'.2
        have hyA : J (J.symm (x' : Xc)) ∈ A_c.domain := by
          rw [J.apply_symm_apply]; exact x'.2
        have hx'eq : x' = ⟨J (J.symm (x' : Xc)), hyA⟩ :=
          Subtype.ext (J.apply_symm_apply _).symm
        have hAeq :
            A_c x' =
              E_Y ((S.toStronglyContinuousSemigroup.complexGenerator hS)
                ⟨J.symm (x' : Xc), hyB⟩) := by
          rw [← hA (J.symm (x' : Xc)) hyB hyA]
          exact congrArg A_c hx'eq
        refine ⟨⟨J.symm (x' : Xc), hyB⟩, by simp [← hx'], ?_⟩
        rw [hAeq, E_Y.symm_apply_apply]
      · rintro ⟨y, hy1, hy2⟩
        have hxA : x ∈ A_c.domain := (hdom x).mpr (by rw [← hy1]; exact y.2)
        refine ⟨⟨x, hxA⟩, rfl, ?_⟩
        have hxJ : x = J (y : Y) := by rw [hy1, J.apply_symm_apply]
        have hyA : J (y : Y) ∈ A_c.domain := by rw [← hxJ]; exact hxA
        have hxsub : (⟨x, hxA⟩ : A_c.domain) = ⟨J (y : Y), hyA⟩ := Subtype.ext hxJ
        rw [hxsub, hA (y : Y) y.2 hyA, hy2, E_Y.apply_symm_apply]
    rw [hgraph]
    exact hBcl.preimage hΦ
  have hAdense : Dense (A_c.domain : Set Xc) := by
    have himg :
        (J.toHomeomorph : Y → Xc) ''
            ((S.toStronglyContinuousSemigroup.complexGenerator hS).domain : Set Y) =
          (A_c.domain : Set Xc) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, hdom]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨J.symm x, hx, J.apply_symm_apply x⟩
    rw [← himg, dense_iff_closure_eq, ← J.toHomeomorph.image_closure, hBdense.closure_eq,
      Set.image_univ, J.toHomeomorph.surjective.range_eq]
  have hres : ∀ s : ℝ, 0 < s → (s : ℂ) ∈ eResolventSet E_c A_c := by
    intro s hs
    rw [mem_eResolventSet_iff]
    have hsB :
        (s : ℂ) ∈ LinearPMap.resolventSet (S.toStronglyContinuousSemigroup.complexGenerator hS) :=
      S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS S.hasGrowthBound
        (by simpa using hs)
    let RB := LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS) (s : ℂ)
    have hRB :
        LinearPMap.IsResolventAt (S.toStronglyContinuousSemigroup.complexGenerator hS) (s : ℂ) RB :=
      LinearPMap.isResolventAt_resolvent hsB
    let Rc : Zc →L[ℂ] Xc := (J : Y →L[ℂ] Xc).comp (RB.comp (E_Y.symm : Zc →L[ℂ] Y))
    refine ⟨Rc, ⟨fun z ↦ ?_, fun z ↦ ?_, fun x ↦ ?_⟩⟩
    · rw [hdom]
      simpa [Rc] using hRB.mem_domain (E_Y.symm z)
    · have hyB :
          RB (E_Y.symm z) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain :=
        hRB.mem_domain (E_Y.symm z)
      have hyA : Rc z ∈ A_c.domain := (hdom (Rc z)).mpr (by simpa [Rc] using hyB)
      have hyA' : J (RB (E_Y.symm z)) ∈ A_c.domain := hyA
      have hsub : (⟨Rc z, hyA⟩ : A_c.domain) = ⟨J (RB (E_Y.symm z)), hyA'⟩ := rfl
      rw [hsub, hA (RB (E_Y.symm z)) hyB hyA']
      change (s : ℂ) • E_c (J (RB (E_Y.symm z))) -
          E_Y ((S.toStronglyContinuousSemigroup.complexGenerator hS) ⟨RB (E_Y.symm z), hyB⟩) = z
      rw [hE, ← map_smul, ← map_sub, hRB.smul_sub_apply (E_Y.symm z), E_Y.apply_symm_apply]
    · have hyB : J.symm (x : Xc) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain :=
        (hdom (x : Xc)).mp x.2
      have hxJ : (x : Xc) = J (J.symm (x : Xc)) := (J.apply_symm_apply _).symm
      have hyA : J (J.symm (x : Xc)) ∈ A_c.domain := by rw [← hxJ]; exact x.2
      have hsub : x = ⟨J (J.symm (x : Xc)), hyA⟩ := Subtype.ext hxJ
      conv_lhs => rw [hsub]
      rw [hA (J.symm (x : Xc)) hyB hyA, hE, ← map_smul, ← map_sub]
      dsimp only [Rc]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, E_Y.symm_apply_apply,
        hRB.apply_smul_sub ⟨J.symm (x : Xc), hyB⟩]
      exact J.apply_symm_apply (x : Xc)
  let K : ℝ :=
    max 1 (max (‖(J : Y →L[ℂ] Xc)‖ * ‖(J.symm : Xc →L[ℂ] Y)‖)
      (‖(E_Y : Y →L[ℂ] Zc)‖ * ‖(E_Y.symm : Zc →L[ℂ] Y)‖))
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hAcl, hAdense, ?_⟩
  rw [isERadial_def]
  refine ⟨hres, K, hKpos, fun n s hs ↦ ?_⟩
  have hsB :
      (s : ℂ) ∈ LinearPMap.resolventSet (S.toStronglyContinuousSemigroup.complexGenerator hS) :=
    S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS S.hasGrowthBound
      (by simpa using hs)
  let RB := LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS) (s : ℂ)
  have hRB :
      LinearPMap.IsResolventAt (S.toStronglyContinuousSemigroup.complexGenerator hS) (s : ℂ) RB :=
    LinearPMap.isResolventAt_resolvent hsB
  let Rc : Zc →L[ℂ] Xc := (J : Y →L[ℂ] Xc).comp (RB.comp (E_Y.symm : Zc →L[ℂ] Y))
  have hRc_is : IsEResolventAt E_c A_c (s : ℂ) Rc := by
    refine ⟨fun z ↦ (hdom _).mpr (by simpa [Rc] using hRB.mem_domain (E_Y.symm z)), fun z ↦ ?_,
      fun x ↦ ?_⟩
    · have hyB := hRB.mem_domain (E_Y.symm z)
      have hyA : J (RB (E_Y.symm z)) ∈ A_c.domain := (hdom _).mpr (by simpa using hyB)
      change (s : ℂ) • E_c (J (RB (E_Y.symm z))) - A_c ⟨J (RB (E_Y.symm z)), hyA⟩ = z
      rw [hA (RB (E_Y.symm z)) hyB hyA, hE, ← map_smul, ← map_sub,
        hRB.smul_sub_apply (E_Y.symm z), E_Y.apply_symm_apply]
    · have hyB := (hdom (x : Xc)).mp x.2
      have hxJ : (x : Xc) = J (J.symm (x : Xc)) := (J.apply_symm_apply _).symm
      have hyA : J (J.symm (x : Xc)) ∈ A_c.domain := by rw [← hxJ]; exact x.2
      have hsub : x = ⟨J (J.symm (x : Xc)), hyA⟩ := Subtype.ext hxJ
      conv_lhs => rw [hsub]
      rw [hA (J.symm (x : Xc)) hyB hyA, hE, ← map_smul, ← map_sub]
      dsimp only [Rc]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, E_Y.symm_apply_apply,
        hRB.apply_smul_sub ⟨J.symm (x : Xc), hyB⟩]
      exact J.apply_symm_apply (x : Xc)
  have heRes : eResolvent E_c A_c (s : ℂ) = Rc := eResolvent_eq_of_isEResolventAt hRc_is
  have hRight_eq :
      rightEResolvent E_c A_c (s : ℂ) =
        (J : Y →L[ℂ] Xc).comp (RB.comp (J.symm : Xc →L[ℂ] Y)) := by
    rw [rightEResolvent_def, heRes]
    ext x
    change J (RB (E_Y.symm (E_c x))) = J (RB (J.symm x))
    have hEc : E_c x = E_Y (J.symm x) := by
      conv_lhs => rw [← J.apply_symm_apply x]
      exact hE (J.symm x)
    rw [hEc, E_Y.symm_apply_apply]
  have hLeft_eq :
      leftEResolvent E_c A_c (s : ℂ) =
        (E_Y : Y →L[ℂ] Zc).comp (RB.comp (E_Y.symm : Zc →L[ℂ] Y)) := by
    rw [leftEResolvent_def, heRes]
    ext z
    change E_c (J (RB (E_Y.symm z))) = E_Y (RB (E_Y.symm z))
    exact hE (RB (E_Y.symm z))
  have hpowB : ‖RB ^ n‖ ≤ 1 / s ^ n := by
    have h := S.toStronglyContinuousSemigroup.norm_resolvent_complexGenerator_pow_le hS
      S.hasGrowthBound (lambda := (s : ℂ)) (by simpa using hs) n
    simpa [RB] using h
  cases n with
  | zero =>
    have h1K : ‖(1 : Xc →L[ℂ] Xc)‖ ≤ K :=
      ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
    have h1K' : ‖(1 : Zc →L[ℂ] Zc)‖ ≤ K :=
      ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
    simpa [pow_zero, div_one] using ⟨h1K, h1K'⟩
  | succ k =>
    have hspow : 0 < s ^ (k + 1) := pow_pos hs (k + 1)
    have hRpow :
        ‖rightEResolvent E_c A_c (s : ℂ) ^ (k + 1)‖ ≤ K / s ^ (k + 1) := by
      rw [hRight_eq, pow_conjugate_succ]
      have h1 :
          ‖(J : Y →L[ℂ] Xc).comp ((RB ^ (k + 1)).comp (J.symm : Xc →L[ℂ] Y))‖ ≤
            ‖(J : Y →L[ℂ] Xc)‖ * ‖RB ^ (k + 1)‖ * ‖(J.symm : Xc →L[ℂ] Y)‖ := by
        calc ‖(J : Y →L[ℂ] Xc).comp ((RB ^ (k + 1)).comp (J.symm : Xc →L[ℂ] Y))‖
            ≤ ‖(J : Y →L[ℂ] Xc)‖ * ‖(RB ^ (k + 1)).comp (J.symm : Xc →L[ℂ] Y)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(J : Y →L[ℂ] Xc)‖ * (‖RB ^ (k + 1)‖ * ‖(J.symm : Xc →L[ℂ] Y)‖) := by
              gcongr
              exact ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖(J : Y →L[ℂ] Xc)‖ * ‖RB ^ (k + 1)‖ * ‖(J.symm : Xc →L[ℂ] Y)‖ := by ring
      calc ‖(J : Y →L[ℂ] Xc).comp ((RB ^ (k + 1)).comp (J.symm : Xc →L[ℂ] Y))‖
          ≤ (‖(J : Y →L[ℂ] Xc)‖ * ‖(J.symm : Xc →L[ℂ] Y)‖) * ‖RB ^ (k + 1)‖ := by
            linarith [h1, show ‖(J : Y →L[ℂ] Xc)‖ * ‖RB ^ (k + 1)‖ * ‖(J.symm : Xc →L[ℂ] Y)‖ =
              (‖(J : Y →L[ℂ] Xc)‖ * ‖(J.symm : Xc →L[ℂ] Y)‖) * ‖RB ^ (k + 1)‖ by ring]
        _ ≤ K * (1 / s ^ (k + 1)) := by
            gcongr
            exact (le_max_left _ _).trans (le_max_right _ _)
        _ = K / s ^ (k + 1) := by ring
    have hLpow :
        ‖leftEResolvent E_c A_c (s : ℂ) ^ (k + 1)‖ ≤ K / s ^ (k + 1) := by
      rw [hLeft_eq, pow_conjugate_succ]
      have h1 :
          ‖(E_Y : Y →L[ℂ] Zc).comp ((RB ^ (k + 1)).comp (E_Y.symm : Zc →L[ℂ] Y))‖ ≤
            ‖(E_Y : Y →L[ℂ] Zc)‖ * ‖RB ^ (k + 1)‖ * ‖(E_Y.symm : Zc →L[ℂ] Y)‖ := by
        calc ‖(E_Y : Y →L[ℂ] Zc).comp ((RB ^ (k + 1)).comp (E_Y.symm : Zc →L[ℂ] Y))‖
            ≤ ‖(E_Y : Y →L[ℂ] Zc)‖ * ‖(RB ^ (k + 1)).comp (E_Y.symm : Zc →L[ℂ] Y)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(E_Y : Y →L[ℂ] Zc)‖ * (‖RB ^ (k + 1)‖ * ‖(E_Y.symm : Zc →L[ℂ] Y)‖) := by
              gcongr
              exact ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖(E_Y : Y →L[ℂ] Zc)‖ * ‖RB ^ (k + 1)‖ * ‖(E_Y.symm : Zc →L[ℂ] Y)‖ := by ring
      calc ‖(E_Y : Y →L[ℂ] Zc).comp ((RB ^ (k + 1)).comp (E_Y.symm : Zc →L[ℂ] Y))‖
          ≤ (‖(E_Y : Y →L[ℂ] Zc)‖ * ‖(E_Y.symm : Zc →L[ℂ] Y)‖) * ‖RB ^ (k + 1)‖ := by
            linarith [h1, show ‖(E_Y : Y →L[ℂ] Zc)‖ * ‖RB ^ (k + 1)‖ * ‖(E_Y.symm : Zc →L[ℂ] Y)‖ =
              (‖(E_Y : Y →L[ℂ] Zc)‖ * ‖(E_Y.symm : Zc →L[ℂ] Y)‖) * ‖RB ^ (k + 1)‖ by ring]
        _ ≤ K * (1 / s ^ (k + 1)) := by
            gcongr
            exact (le_max_right _ _).trans (le_max_right _ _)
        _ = K / s ^ (k + 1) := by ring
    exact ⟨hRpow, hLpow⟩

end ConjugateHelpers

/-! ### Theorem 4: E-radiality on graph-constrained subspaces -/

section Theorem4

/-- The dynamic codomain subspace `Z_c := E X_c = X₁ × {0}`. -/
def ZcSubmodule (X₁ X₂ : Type*) [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] : Submodule ℂ (WithLp 2 (X₁ × X₂)) :=
  LinearMap.range (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
    WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂))

theorem ZcSubmodule_def (X₁ X₂ : Type*) [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] :
    ZcSubmodule X₁ X₂ =
      LinearMap.range (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) := by
  rfl

@[simp]
theorem mem_ZcSubmodule_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] (z : WithLp 2 (X₁ × X₂)) :
    z ∈ ZcSubmodule X₁ X₂ ↔ z.snd = 0 := by
  rw [ZcSubmodule_def, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact blockE_snd _ x
  · intro hz
    refine ⟨WithLp.toLp 2 (z.fst, (0 : X₂)), ?_⟩
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext ?_ ?_)
    · change (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)
        (WithLp.toLp 2 (z.fst, (0 : X₂)))).fst = z.fst
      rw [blockE_fst, ContinuousLinearMap.id_apply, WithLp.toLp_fst]
    · change (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)
        (WithLp.toLp 2 (z.fst, (0 : X₂)))).snd = z.snd
      rw [blockE_snd, hz]

theorem isClosed_ZcSubmodule (X₁ X₂ : Type*) [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] :
    IsClosed (ZcSubmodule X₁ X₂ : Set (WithLp 2 (X₁ × X₂))) := by
  have hset :
      (ZcSubmodule X₁ X₂ : Set (WithLp 2 (X₁ × X₂))) = (WithLp.sndL 2 ℂ X₁ X₂) ⁻¹' {0} := by
    ext z
    simp only [SetLike.mem_coe, mem_ZcSubmodule_iff, Set.mem_preimage, Set.mem_singleton_iff,
      WithLp.sndL_apply]
  rw [hset]
  exact isClosed_singleton.preimage (WithLp.sndL 2 ℂ X₁ X₂).continuous

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂]

/-- The closed graph subspace `X_c := { (x₁, A_a x₁) : x₁ ∈ X₁ }` of `WithLp 2 (X₁ × X₂)`. -/
def XcSubmodule (A_a : X₁ →L[ℂ] X₂) : Submodule ℂ (WithLp 2 (X₁ × X₂)) :=
  LinearMap.range
    (((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℂ X₁).prod A_a) : X₁ →ₗ[ℂ] WithLp 2 (X₁ × X₂)))

theorem XcSubmodule_def (A_a : X₁ →L[ℂ] X₂) :
    XcSubmodule A_a =
      LinearMap.range
        (((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℂ X₁).prod A_a) : X₁ →ₗ[ℂ] WithLp 2 (X₁ × X₂))) := by
  rfl

@[simp]
theorem mem_XcSubmodule_iff (A_a : X₁ →L[ℂ] X₂) (x : WithLp 2 (X₁ × X₂)) :
    x ∈ XcSubmodule A_a ↔ x.snd = A_a x.fst := by
  rw [XcSubmodule_def, LinearMap.mem_range]
  constructor
  · rintro ⟨x₁, rfl⟩
    rfl
  · intro hx
    refine ⟨x.fst, ?_⟩
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext rfl hx.symm)

theorem isClosed_XcSubmodule (A_a : X₁ →L[ℂ] X₂) :
    IsClosed (XcSubmodule A_a : Set (WithLp 2 (X₁ × X₂))) := by
  let Φ : WithLp 2 (X₁ × X₂) →L[ℂ] X₂ :=
    WithLp.sndL 2 ℂ X₁ X₂ - A_a.comp (WithLp.fstL 2 ℂ X₁ X₂)
  have hset : (XcSubmodule A_a : Set (WithLp 2 (X₁ × X₂))) = Φ ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, mem_XcSubmodule_iff, Set.mem_preimage, Set.mem_singleton_iff,
      sub_apply, ContinuousLinearMap.comp_apply, WithLp.sndL_apply, WithLp.fstL_apply,
      sub_eq_zero, Φ]
  rw [hset]
  exact isClosed_singleton.preimage Φ.continuous

/-- Bounded isomorphism `J : X₁ ≃L[ℂ] X_c` given by `x₁ ↦ (x₁, A_a x₁)`. -/
def graphIso (A_a : X₁ →L[ℂ] X₂) : X₁ ≃L[ℂ] XcSubmodule A_a where
  toLinearEquiv :=
    { toFun := fun x₁ ↦ ⟨WithLp.toLp 2 (x₁, A_a x₁), (mem_XcSubmodule_iff A_a _).mpr rfl⟩
      invFun := fun x ↦ (x : WithLp 2 (X₁ × X₂)).fst
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext ((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective
        (Prod.ext rfl ((mem_XcSubmodule_iff A_a x.1).mp x.2).symm))
      map_add' := fun x₁ y₁ ↦ Subtype.ext ((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective
        (Prod.ext rfl (map_add A_a x₁ y₁)))
      map_smul' := fun c x₁ ↦ Subtype.ext ((WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective
        (Prod.ext rfl (map_smul A_a c x₁))) }
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm.continuous.comp ?_
    exact continuous_id.prodMk A_a.continuous
  continuous_invFun := (WithLp.fstL 2 ℂ X₁ X₂).continuous.comp continuous_subtype_val

@[simp]
theorem graphIso_apply (A_a : X₁ →L[ℂ] X₂) (x₁ : X₁) :
    (graphIso A_a x₁ : WithLp 2 (X₁ × X₂)) = WithLp.toLp 2 (x₁, A_a x₁) := by
  rfl

@[simp]
theorem graphIso_symm_apply (A_a : X₁ →L[ℂ] X₂) (x : XcSubmodule A_a) :
    (graphIso A_a).symm x = (x : WithLp 2 (X₁ × X₂)).fst := by
  rfl

/-- Restriction `E|_{X_c} : X_c →L[ℂ] Z_c` of `E = diag(I, 0)`. -/
def blockERestrictXc (A_a : X₁ →L[ℂ] X₂) : XcSubmodule A_a →L[ℂ] ZcSubmodule X₁ X₂ :=
  ((blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).codRestrict (ZcSubmodule X₁ X₂)
    fun x ↦ ⟨x, rfl⟩).comp (XcSubmodule A_a).subtypeL

@[simp]
theorem blockERestrictXc_apply (A_a : X₁ →L[ℂ] X₂) (x : XcSubmodule A_a) :
    (blockERestrictXc A_a x : WithLp 2 (X₁ × X₂)) =
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) (x : WithLp 2 (X₁ × X₂)) := by
  rfl

lemma refl_eq_blockQ_refl (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    ContinuousLinearEquiv.refl ℂ (WithLp 2 (H₁ × H₂)) =
      blockQ (ContinuousLinearEquiv.refl ℂ H₁) (ContinuousLinearEquiv.refl ℂ H₂) := by
  apply ContinuousLinearEquiv.ext
  ext p
  refine (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).injective (Prod.ext ?_ ?_)
  · simp [blockQ_fst]
  · simp [blockQ_snd]

/-- Restriction `A_D : D ⊂ X_c → Z_c` of `A` to `D ∩ X_c`. -/
def constrainedOpXc [CompleteSpace X₁] [CompleteSpace X₂]
    (A : WithLp 2 (X₁ × X₂) →ₗ.[ℂ] WithLp 2 (X₁ × X₂)) (A_a : X₁ →L[ℂ] X₂) :
    XcSubmodule A_a →ₗ.[ℂ] ZcSubmodule X₁ X₂ where
  domain :=
    (constrainedDom (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) A).comap
      (XcSubmodule A_a).subtype
  toFun :=
    { toFun := fun x ↦
        let E := blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)
        let Q := ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))
        let hx := (mem_constrainedDom_iff E Q A (x : WithLp 2 (X₁ × X₂))).mp x.2
        ⟨A ⟨(x : WithLp 2 (X₁ × X₂)), hx.1⟩, by
          have hDyn : A ⟨(x : WithLp 2 (X₁ × X₂)), hx.1⟩ ∈ dynSubspace E Q := by
            have hQid : (Q : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)) =
                ContinuousLinearMap.id ℂ _ := rfl
            have hadj := hx.2
            change (Q : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint
              (A ⟨(x : WithLp 2 (X₁ × X₂)), hx.1⟩) ∈ dynSubspace E Q at hadj
            rwa [hQid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hadj
          have hQblk :
              Q = blockQ (ContinuousLinearEquiv.refl ℂ X₁) (ContinuousLinearEquiv.refl ℂ X₂) :=
            refl_eq_blockQ_refl X₁ X₂
          have hDyn' :
              A ⟨(x : WithLp 2 (X₁ × X₂)), hx.1⟩ ∈
                dynSubspace E (blockQ (ContinuousLinearEquiv.refl ℂ X₁)
                  (ContinuousLinearEquiv.refl ℂ X₂)) := hQblk ▸ hDyn
          exact (mem_ZcSubmodule_iff _).mpr
            ((mem_dynSubspace_block_iff isUnit_one _ _ _).mp hDyn')⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        dsimp only [Submodule.coe_add]
        have hdom :
            (⟨((x + y : XcSubmodule A_a) : WithLp 2 (X₁ × X₂)),
              ((mem_constrainedDom_iff _ _ A _).mp (x + y).2).1⟩ : A.domain) =
              ⟨(x : WithLp 2 (X₁ × X₂)), ((mem_constrainedDom_iff _ _ A _).mp x.2).1⟩ +
              ⟨(y : WithLp 2 (X₁ × X₂)), ((mem_constrainedDom_iff _ _ A _).mp y.2).1⟩ := by
          ext; rfl
        have hA :
            A ⟨((x + y : XcSubmodule A_a) : WithLp 2 (X₁ × X₂)),
                ((mem_constrainedDom_iff _ _ A _).mp (x + y).2).1⟩ =
              A (⟨(x : WithLp 2 (X₁ × X₂)), ((mem_constrainedDom_iff _ _ A _).mp x.2).1⟩ +
                ⟨(y : WithLp 2 (X₁ × X₂)), ((mem_constrainedDom_iff _ _ A _).mp y.2).1⟩) :=
          congrArg A hdom
        change A ⟨((x + y : XcSubmodule A_a) : WithLp 2 (X₁ × X₂)), _⟩ =
          A ⟨(x : WithLp 2 (X₁ × X₂)), _⟩ + A ⟨(y : WithLp 2 (X₁ × X₂)), _⟩
        rw [hA, A.map_add]
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        dsimp only [SetLike.val_smul, RingHom.id_apply]
        have hdom :
            (⟨((c • x : XcSubmodule A_a) : WithLp 2 (X₁ × X₂)),
              ((mem_constrainedDom_iff _ _ A _).mp (c • x).2).1⟩ : A.domain) =
              c • ⟨(x : WithLp 2 (X₁ × X₂)), ((mem_constrainedDom_iff _ _ A _).mp x.2).1⟩ := by
          ext; rfl
        have hA :
            A ⟨((c • x : XcSubmodule A_a) : WithLp 2 (X₁ × X₂)),
                ((mem_constrainedDom_iff _ _ A _).mp (c • x).2).1⟩ =
              A (c • ⟨(x : WithLp 2 (X₁ × X₂)), ((mem_constrainedDom_iff _ _ A _).mp x.2).1⟩) :=
          congrArg A hdom
        change A ⟨((c • x : XcSubmodule A_a) : WithLp 2 (X₁ × X₂)), _⟩ =
          c • A ⟨(x : WithLp 2 (X₁ × X₂)), _⟩
        rw [hA, A.map_smul] }

@[simp]
theorem mem_constrainedOpXc_domain_iff [CompleteSpace X₁] [CompleteSpace X₂]
    (A : WithLp 2 (X₁ × X₂) →ₗ.[ℂ] WithLp 2 (X₁ × X₂)) (A_a : X₁ →L[ℂ] X₂)
    (x : XcSubmodule A_a) :
    x ∈ (constrainedOpXc A A_a).domain ↔
      (x : WithLp 2 (X₁ × X₂)) ∈
        constrainedDom (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
          (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) A := by
  rfl

@[simp]
theorem constrainedOpXc_apply [CompleteSpace X₁] [CompleteSpace X₂]
    (A : WithLp 2 (X₁ × X₂) →ₗ.[ℂ] WithLp 2 (X₁ × X₂)) (A_a : X₁ →L[ℂ] X₂)
    (x : (constrainedOpXc A A_a).domain)
    (hx : (x : WithLp 2 (X₁ × X₂)) ∈ A.domain) :
    (constrainedOpXc A A_a x : WithLp 2 (X₁ × X₂)) =
      A ⟨(x : WithLp 2 (X₁ × X₂)), hx⟩ := by
  rfl

private lemma isPositive_id_adjoint_id (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    ((ContinuousLinearEquiv.refl ℂ H : H →L[ℂ] H).adjoint ∘L
      ContinuousLinearMap.id ℂ H).IsPositive := by
  rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun _ _ ↦ rfl, fun x ↦ ?_⟩
  change (0 : ℂ) ≤ ⟪x, x⟫_ℂ
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · rw [Complex.zero_re, ← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
    exact sq_nonneg _
  · have him : (@inner ℂ _ _ x x).im = 0 := by
      simpa [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) x
    rw [Complex.zero_im, him]

private lemma dynSpace_block_snd_zero [CompleteSpace X₁] [CompleteSpace X₂]
    (hEclosed : IsClosed (LinearMap.range
      (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) :
      Set (WithLp 2 (X₁ × X₂))))
    (hEQ : ((ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)) :
        WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint ∘L
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).IsPositive)
    (x₁ : DynSpace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) hEclosed hEQ) :
    (x₁.val : WithLp 2 (X₁ × X₂)).snd = 0 := by
  have hQblk := refl_eq_blockQ_refl X₁ X₂
  have hx : (x₁.val : WithLp 2 (X₁ × X₂)) ∈
      dynSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
        (blockQ (ContinuousLinearEquiv.refl ℂ X₁) (ContinuousLinearEquiv.refl ℂ X₂)) :=
    hQblk ▸ x₁.val.2
  exact (mem_dynSubspace_block_iff isUnit_one _ _ _).mp hx

private lemma mem_dynSubspace_block_of_snd_zero [CompleteSpace X₁] [CompleteSpace X₂]
    (z : WithLp 2 (X₁ × X₂)) (hz : z.snd = 0) :
    z ∈ dynSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) := by
  rw [refl_eq_blockQ_refl X₁ X₂]
  exact (mem_dynSubspace_block_iff isUnit_one _ _ _).mpr hz

private def dynBlockToX₁InvFun [CompleteSpace X₁] [CompleteSpace X₂]
    (hEclosed : IsClosed (LinearMap.range
      (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) :
      Set (WithLp 2 (X₁ × X₂))))
    (hEQ : ((ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)) :
        WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint ∘L
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).IsPositive)
    (u₁ : X₁) :
    DynSpace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) hEclosed hEQ :=
  have _ : CompleteSpace (dynSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)))) :=
    (isClosed_dynSubspace _ _ hEclosed).completeSpace_coe
  EnergySpace.toUnderlying.symm
    ⟨WithLp.toLp 2 (u₁, (0 : X₂)), mem_dynSubspace_block_of_snd_zero _ rfl⟩

private def dynBlockToX₁ [CompleteSpace X₁] [CompleteSpace X₂]
    (hEclosed : IsClosed (LinearMap.range
      (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) :
      Set (WithLp 2 (X₁ × X₂))))
    (hEQ : ((ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)) :
        WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint ∘L
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).IsPositive) :
    DynSpace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) hEclosed hEQ ≃L[ℂ] X₁ :=
  have _ : CompleteSpace (dynSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)))) :=
    (isClosed_dynSubspace _ _ hEclosed).completeSpace_coe
  { toLinearEquiv :=
      { toFun := fun x₁ ↦ ((EnergySpace.toUnderlying x₁ : _).1).fst
        invFun := dynBlockToX₁InvFun hEclosed hEQ
        left_inv := fun x₁ ↦ by
          apply EnergySpace.ext
          apply Subtype.ext
          dsimp only [dynBlockToX₁InvFun]
          rw [EnergySpace.toUnderlying_symm_val, EnergySpace.toUnderlying_apply]
          exact (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective
            (Prod.ext rfl (dynSpace_block_snd_zero hEclosed hEQ x₁).symm)
        right_inv := fun u₁ ↦ by
          dsimp only [dynBlockToX₁InvFun]
          rw [EnergySpace.toUnderlying_apply, EnergySpace.toUnderlying_symm_val]
          rfl
        map_add' := fun x₁ y₁ ↦ by
          simp only [map_add, Submodule.coe_add, WithLp.add_fst]
        map_smul' := fun c x₁ ↦ by
          simp only [map_smul, SetLike.val_smul, WithLp.smul_fst, RingHom.id_apply] }
    continuous_toFun :=
      (WithLp.fstL 2 ℂ X₁ X₂).continuous.comp
        (continuous_subtype_val.comp EnergySpace.toUnderlying.continuous)
    continuous_invFun := by
      refine EnergySpace.toUnderlying.symm.continuous.comp ?_
      refine Continuous.subtype_mk ?_ _
      refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).symm.continuous.comp ?_
      exact continuous_id.prodMk continuous_const }

private lemma dynBlockToX₁_apply [CompleteSpace X₁] [CompleteSpace X₂]
    (hEclosed : IsClosed (LinearMap.range
      (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) :
      Set (WithLp 2 (X₁ × X₂))))
    (hEQ : ((ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)) :
        WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint ∘L
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).IsPositive)
    (x₁ : DynSpace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) hEclosed hEQ) :
    dynBlockToX₁ hEclosed hEQ x₁ = (x₁.val : WithLp 2 (X₁ × X₂)).fst := by
  change ((EnergySpace.toUnderlying x₁ : _).1).fst = _
  rw [EnergySpace.toUnderlying_apply]

private lemma dynBlockToX₁_symm_val [CompleteSpace X₁] [CompleteSpace X₂]
    (hEclosed : IsClosed (LinearMap.range
      (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) :
      Set (WithLp 2 (X₁ × X₂))))
    (hEQ : ((ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)) :
        WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint ∘L
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).IsPositive)
    (u₁ : X₁) :
    ((dynBlockToX₁ hEclosed hEQ).symm u₁).val =
      ⟨WithLp.toLp 2 (u₁, (0 : X₂)), mem_dynSubspace_block_of_snd_zero _ rfl⟩ := by
  have h : (dynBlockToX₁ hEclosed hEQ).symm u₁ = dynBlockToX₁InvFun hEclosed hEQ u₁ := rfl
  rw [h]
  dsimp only [dynBlockToX₁InvFun]
  exact EnergySpace.toUnderlying_symm_val _

private def dynBlockToZc [CompleteSpace X₁] [CompleteSpace X₂]
    (hEclosed : IsClosed (LinearMap.range
      (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) :
      Set (WithLp 2 (X₁ × X₂))))
    (hEQ : ((ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)) :
        WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint ∘L
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).IsPositive) :
    DynSpace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) hEclosed hEQ ≃L[ℂ]
      ZcSubmodule X₁ X₂ :=
  have _ : CompleteSpace (dynSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)))) :=
    (isClosed_dynSubspace _ _ hEclosed).completeSpace_coe
  { toLinearEquiv :=
      { toFun := fun x₁ ↦
          ⟨((EnergySpace.toUnderlying x₁ : _).1),
            (mem_ZcSubmodule_iff _).mpr (by
              rw [EnergySpace.toUnderlying_apply]; exact dynSpace_block_snd_zero hEclosed hEQ x₁)⟩
        invFun := fun z ↦
          EnergySpace.toUnderlying.symm ⟨(z : WithLp 2 (X₁ × X₂)),
            mem_dynSubspace_block_of_snd_zero (z : WithLp 2 (X₁ × X₂))
              ((mem_ZcSubmodule_iff (z : WithLp 2 (X₁ × X₂))).mp z.2)⟩
        left_inv := fun x₁ ↦ by
          apply EnergySpace.ext
          apply Subtype.ext
          exact (congrArg Subtype.val
            (EnergySpace.toUnderlying_symm_val ⟨(EnergySpace.toUnderlying x₁ : _).1, _⟩)).trans
            (congrArg Subtype.val (EnergySpace.toUnderlying_apply x₁))
        right_inv := fun z ↦ by
          apply Subtype.ext
          have hz : (z : WithLp 2 (X₁ × X₂)) ∈
              dynSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
                (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) :=
            mem_dynSubspace_block_of_snd_zero (z : WithLp 2 (X₁ × X₂))
              ((mem_ZcSubmodule_iff (z : WithLp 2 (X₁ × X₂))).mp z.2)
          let yz : dynSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
              (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) :=
            ⟨(z : WithLp 2 (X₁ × X₂)), hz⟩
          exact (congrArg Subtype.val
            (EnergySpace.toUnderlying_apply (EnergySpace.toUnderlying.symm yz))).trans
            (congrArg Subtype.val (EnergySpace.toUnderlying_symm_val yz))
        map_add' := fun x₁ y₁ ↦ by
          apply Subtype.ext
          simp only [map_add, Submodule.coe_add]
        map_smul' := fun c x₁ ↦ by
          apply Subtype.ext
          simp only [map_smul, SetLike.val_smul, RingHom.id_apply] }
    continuous_toFun :=
      Continuous.subtype_mk (continuous_subtype_val.comp EnergySpace.toUnderlying.continuous) _
    continuous_invFun :=
      EnergySpace.toUnderlying.symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _) }

private lemma dynBlockToZc_apply [CompleteSpace X₁] [CompleteSpace X₂]
    (hEclosed : IsClosed (LinearMap.range
      (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) :
        WithLp 2 (X₁ × X₂) →ₗ[ℂ] WithLp 2 (X₁ × X₂)) :
      Set (WithLp 2 (X₁ × X₂))))
    (hEQ : ((ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂)) :
        WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).adjoint ∘L
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)).IsPositive)
    (x₁ : DynSpace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) hEclosed hEQ) :
    (dynBlockToZc hEclosed hEQ x₁ : WithLp 2 (X₁ × X₂)) = x₁.val :=
  congrArg Subtype.val (EnergySpace.toUnderlying_apply x₁)

/-- **Theorem 4**: under the hypotheses of Theorem 1 with `E = diag(I, 0)`
and `Q = I`, if there exists `A_a : X₁ →L[ℂ] X₂` reconstructing `x₂ = A_a x₁` on `D`, then
`X_c` and `Z_c` are closed Hilbert subspaces, `A_D : D ⊂ X_c → Z_c` is closed and densely
defined, and `A_D` is `E`-radial with respect to `(X_c, Z_c)`. -/
theorem constrained_graph_eRadial [CompleteSpace X₁] [CompleteSpace X₂]
    (A : WithLp 2 (X₁ × X₂) →ₗ.[ℂ] WithLp 2 (X₁ × X₂))
    (hdiss : ∀ x : WithLp 2 (X₁ × X₂),
      (hx : x ∈ constrainedDom (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
        (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) A) →
      (⟪A ⟨x, ((mem_constrainedDom_iff _ _ A x).mp hx).1⟩, x⟫_ℂ).re ≤ 0)
    (hker : algSubspace (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)) ⊓
      constrainedDom (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
        (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) A = ⊥)
    (hrange : ∀ y : WithLp 2 (X₁ × X₂), ∃ x : WithLp 2 (X₁ × X₂), ∃ hx : x ∈ A.domain,
      blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) x - A ⟨x, hx⟩ =
        blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁) y)
    (A_a : X₁ →L[ℂ] X₂)
    (hAa : ∀ x ∈ constrainedDom (blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁))
      (ContinuousLinearEquiv.refl ℂ (WithLp 2 (X₁ × X₂))) A, x.snd = A_a x.fst) :
    IsClosed (XcSubmodule A_a : Set (WithLp 2 (X₁ × X₂))) ∧
      IsClosed (ZcSubmodule X₁ X₂ : Set (WithLp 2 (X₁ × X₂))) ∧
      (constrainedOpXc A A_a).IsClosed ∧
      Dense ((constrainedOpXc A A_a).domain : Set (XcSubmodule A_a)) ∧
      IsERadial (blockERestrictXc A_a) (constrainedOpXc A A_a) := by
  let X := WithLp 2 (X₁ × X₂)
  let E := blockE (X₂ := X₂) (ContinuousLinearMap.id ℂ X₁)
  let Q := ContinuousLinearEquiv.refl ℂ X
  have hQblk :
      Q = blockQ (ContinuousLinearEquiv.refl ℂ X₁) (ContinuousLinearEquiv.refl ℂ X₂) :=
    refl_eq_blockQ_refl X₁ X₂
  have hEclosed : IsClosed (LinearMap.range (E : X →ₗ[ℂ] X) : Set X) :=
    isClosed_range_blockE isUnit_one
  have hEQ : ((Q : X →L[ℂ] X).adjoint ∘L E).IsPositive := by
    rw [hQblk]
    exact blockQ_adjoint_comp_blockE_isPositive (isPositive_id_adjoint_id X₁)
  have hAr_gen : GeneratesContractionSemigroup (reducedOp E Q A hEclosed hEQ hker) := by
    refine reducedOp_generatesContractionSemigroup E Q A hEclosed hEQ ?_ hker ?_
    · intro x hx
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact hdiss x hx
    · intro y
      obtain ⟨x, hx, hEq⟩ := hrange y
      exact ⟨x, hx, hEq⟩
  have hclXc : IsClosed (XcSubmodule A_a : Set X) := isClosed_XcSubmodule A_a
  have hclZc : IsClosed (ZcSubmodule X₁ X₂ : Set X) := isClosed_ZcSubmodule X₁ X₂
  have _ : CompleteSpace (XcSubmodule A_a) := hclXc.completeSpace_coe
  have _ : CompleteSpace (ZcSubmodule X₁ X₂) := hclZc.completeSpace_coe
  have _ : CompleteSpace (dynSubspace E Q) :=
    (isClosed_dynSubspace E Q hEclosed).completeSpace_coe
  let J : DynSpace E Q hEclosed hEQ ≃L[ℂ] XcSubmodule A_a :=
    (dynBlockToX₁ hEclosed hEQ).trans (graphIso A_a)
  let E_Y : DynSpace E Q hEclosed hEQ ≃L[ℂ] ZcSubmodule X₁ X₂ := dynBlockToZc hEclosed hEQ
  have hE_comm : ∀ y : DynSpace E Q hEclosed hEQ, blockERestrictXc A_a (J y) = E_Y y := by
    intro y
    apply Subtype.ext
    have hy0 : (y.val : X).snd = 0 := dynSpace_block_snd_zero hEclosed hEQ y
    have hJy : (J y : X) = WithLp.toLp 2 ((y.val : X).fst, A_a (y.val : X).fst) := by
      change (graphIso A_a (dynBlockToX₁ hEclosed hEQ y) : X) = _
      rw [graphIso_apply, dynBlockToX₁_apply]
    have hEy : (E_Y y : X) = (y.val : X) := dynBlockToZc_apply hEclosed hEQ y
    rw [blockERestrictXc_apply, hJy, hEy]
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext ?_ ?_)
    · change (E (WithLp.toLp 2 ((y.val : X).fst, A_a (y.val : X).fst))).fst = (y.val : X).fst
      rw [blockE_fst, ContinuousLinearMap.id_apply, WithLp.toLp_fst]
    · change (E (WithLp.toLp 2 ((y.val : X).fst, A_a (y.val : X).fst))).snd = (y.val : X).snd
      rw [blockE_snd, hy0]
  have hJsymm :
      ∀ x : XcSubmodule A_a, ((J.symm x).val : X) = WithLp.toLp 2 ((x : X).fst, (0 : X₂)) := by
    intro x
    change ((dynBlockToX₁ hEclosed hEQ).symm ((graphIso A_a).symm x)).val.1 = _
    rw [dynBlockToX₁_symm_val]
    rfl
  have hdom_comm :
      ∀ x : XcSubmodule A_a,
        x ∈ (constrainedOpXc A A_a).domain ↔
          J.symm x ∈ (reducedOp E Q A hEclosed hEQ hker).domain := by
    intro x
    rw [mem_constrainedOpXc_domain_iff, reducedOp_domain, mem_reducedDom_iff]
    constructor
    · intro hxD
      refine ⟨WithLp.toLp 2 ((0 : X₁), (x : X).snd), ?_, ?_⟩
      · exact (mem_algSubspace_block_iff isUnit_one _).mpr rfl
      · have hsum :
            ((J.symm x).val : X) + WithLp.toLp 2 ((0 : X₁), (x : X).snd) = (x : X) := by
          rw [hJsymm x]
          refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext ?_ ?_)
          · simp [WithLp.prodContinuousLinearEquiv_apply]
          · simp [WithLp.prodContinuousLinearEquiv_apply]
        rwa [hsum]
    · rintro ⟨x₂, hx₂, hxD⟩
      have hx₂fst : x₂.fst = 0 := (mem_algSubspace_block_iff isUnit_one x₂).mp hx₂
      have hx₂snd : (((J.symm x).val : X) + x₂).snd = A_a (((J.symm x).val : X) + x₂).fst :=
        hAa _ hxD
      have hfst : (((J.symm x).val : X) + x₂).fst = (x : X).fst := by
        rw [hJsymm x]
        change (x : X).fst + x₂.fst = (x : X).fst
        rw [hx₂fst, add_zero]
      have hsnd : (((J.symm x).val : X) + x₂).snd = x₂.snd := by
        rw [hJsymm x]
        change (0 : X₂) + x₂.snd = x₂.snd
        rw [zero_add]
      have hx₂eq : x₂.snd = A_a (x : X).fst := by rw [← hsnd, hx₂snd, hfst]
      have hxsnd : (x : X).snd = A_a (x : X).fst := (mem_XcSubmodule_iff A_a (x : X)).mp x.2
      have heq : ((J.symm x).val : X) + x₂ = (x : X) := by
        refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext hfst ?_)
        change (((J.symm x).val : X) + x₂).snd = (x : X).snd
        rw [hsnd, hx₂eq, hxsnd]
      rwa [← heq]
  have hA_comm :
      ∀ (y : DynSpace E Q hEclosed hEQ)
        (hyB : y ∈ (reducedOp E Q A hEclosed hEQ hker).domain)
        (hyA : J y ∈ (constrainedOpXc A A_a).domain),
        constrainedOpXc A A_a ⟨J y, hyA⟩ =
          E_Y ((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩) := by
    intro y hyB hyA
    apply Subtype.ext
    have hxDom : (J y : X) ∈ A.domain :=
      ((mem_constrainedDom_iff E Q A (J y : X)).mp hyA).1
    rw [constrainedOpXc_apply A A_a ⟨J y, hyA⟩ hxDom]
    have hx₂mem : WithLp.toLp 2 ((0 : X₁), A_a (y.val : X).fst) ∈ algSubspace E :=
      (mem_algSubspace_block_iff isUnit_one _).mpr rfl
    have hy0 : (y.val : X).snd = 0 := dynSpace_block_snd_zero hEclosed hEQ y
    have hJy : (J y : X) = WithLp.toLp 2 ((y.val : X).fst, A_a (y.val : X).fst) := by
      change (graphIso A_a (dynBlockToX₁ hEclosed hEQ y) : X) = _
      rw [graphIso_apply, dynBlockToX₁_apply]
    have hsum :
        (y.val : X) + WithLp.toLp 2 ((0 : X₁), A_a (y.val : X).fst) = (J y : X) := by
      rw [hJy]
      refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext ?_ ?_)
      · change (y.val : X).fst + 0 = (y.val : X).fst; rw [add_zero]
      · change (y.val : X).snd + A_a (y.val : X).fst = A_a (y.val : X).fst
        rw [hy0, zero_add]
    have hyD : (y.val : X) + WithLp.toLp 2 ((0 : X₁), A_a (y.val : X).fst) ∈
        constrainedDom E Q A := by
      rw [hsum]
      exact (mem_constrainedOpXc_domain_iff A A_a (J y)).mp hyA
    have hred := reducedOp_apply_eq E Q A hEclosed hEQ hker ⟨y, hyB⟩ hx₂mem hyD
    have hval := congrArg Subtype.val hred
    rw [coe_tildeE_apply] at hval
    have hQid : ∀ z : X, (Q : X →L[ℂ] X).adjoint z = z := fun z ↦ by
      have h : (Q : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := rfl
      rw [h, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    have hQval : ∀ z : X, Q z = z := fun _ ↦ rfl
    dsimp only at hval
    rw [hQid, hQid] at hval
    have hE_eq :
        E (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X) =
          (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X) := by
      have hmem : (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X).snd = 0 :=
        dynSpace_block_snd_zero hEclosed hEQ _
      refine (WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂).injective (Prod.ext ?_ ?_)
      · change (E (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X)).fst =
          (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X).fst
        rw [blockE_fst, ContinuousLinearMap.id_apply]
      · change (E (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X)).snd =
          (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X).snd
        rw [blockE_snd, hmem]
    have hdomEq :
        (⟨(J y : X), hxDom⟩ : A.domain) =
          ⟨Q ((y.val : X) + WithLp.toLp 2 ((0 : X₁), A_a (y.val : X).fst)),
            ((mem_constrainedDom_iff E Q A _).mp hyD).1⟩ :=
      Subtype.ext (by dsimp only; rw [hQval, hsum])
    have hEY :
        (E_Y ((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩) : X) =
          (((reducedOp E Q A hEclosed hEQ hker) ⟨y, hyB⟩).val : X) :=
      dynBlockToZc_apply hEclosed hEQ _
    rw [hEY, ← hE_eq, hval]
    dsimp only
    exact congrArg A hdomEq
  obtain ⟨hAcl, hAdense, hERad⟩ :=
    isClosed_dense_isERadial_of_conjugate hAr_gen J E_Y (blockERestrictXc A_a)
      (constrainedOpXc A A_a) hE_comm hdom_comm hA_comm
  exact ⟨hclXc, hclZc, hAcl, hAdense, hERad⟩

end Theorem4

end Papers.arxiv_2611_12721

end
