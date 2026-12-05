module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Tambara, "The space of
   two-dimensional vectors over a four-dimensional division algebra over $F_2$",
   arXiv:2607.20932, https://arxiv.org/abs/2607.20932. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20932.Defs
public import Papers.arxiv_2607_20932.SplitTypeV.Setup
public import Papers.arxiv_2607_20932.SplitTypeV.CaseTwoThree
public import Papers.arxiv_2607_20932.SplitTypeV.CaseFour
public import PaperLib.FieldTheory.Galois.TensorSpectrum

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Classification of Left Orbits for Algebras of Type V and Split Type V

Completion of Section 4 (Theorems 4.1 and 4.5), Section 5 (descent from split type V to type V),
Section 1 division-ring criterion for type V, Section 2 Theorem 2.1, and Introduction Theorem 1
over $\mathbf{F}_4 / \mathbf{F}_2$ in Daisuke Tambara, *"The space of two-dimensional vectors
over a four-dimensional division algebra over $\mathbf{F}_2$"* (`arXiv:2607.20932`).

## Main declarations

- `splitTypeVMat_inv_mul_eq_iff`: full characterization of
  $M_{c,d}^{-1} M_{a,b} = M_{c',d'}^{-1} M_{a',b'}$ in the split algebra of type V
  (Theorem 4.1).
- `splitTypeVMat_inv_mul_eq_iff_symm`: symmetrical form of Theorem 4.1 when $M_{a,b}$ and
  $M_{a',b'}$ are also invertible (Theorem 4.5).
- `TypeVAlgebra.isUnit_mulLeft_iff`, `TypeVAlgebra.isDivisionRing_of_quad_no_root`,
  `TypeVAlgebra.isDivisionRing_f4`: left multiplication invertibility via
  $N(a)^2 - 3 N(a) N(b) + N(b)^2 \ne 0$ and division-algebra criterion when $t^2 - 3t + 1$ has
  no roots in $F$, in particular for $F = \mathbf{F}_2$ (`fddaf2.tex:213-215`).
- `TypeVAlgebra.basis`, `TypeVAlgebra.finrank_eq_four`: four-dimensional $F$-basis of
  `TypeVAlgebra E σ` (`fddaf2.tex:198`).
- `leftOrbitSubmodule_typeV_eq_iff`: necessary and sufficient conditions for
  $A(x, y) = A(x', y')$ in `TypeVAlgebra E σ` (Theorem 2.1).
- `leftOrbitSubmodule_typeV_f4_eq_iff`: specialization to $F = \mathbf{F}_2$ and
  $E = \mathbf{F}_4$ (Introduction Theorem 1).

## Source correspondence

- `fddaf2.tex`: Introduction Theorem 1 (lines 75–97), Section 1
  (lines 198–215), Section 2 Theorem 2.1 (lines 233–265), Section 4 Theorems 4.1 & 4.5
  (lines 383–405, 1585–1608), and Section 5 (`The non-split algebra of type V`,
  lines 1761–1903).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20932

open scoped TensorProduct

section SplitTypeVTheorems

variable {F : Type*} [Field F]

/-- **Theorem 4.1** (`fddaf2.tex:383-405`): let $(a, b), (c, d), (a', b'), (c', d') \in
\mathrm{SplitTypeVAlgebra}(F)$ with $M_{c,d}, M_{c',d'}$ invertible and $a, b, c, d, a', c', d'$
satisfying $(\star)$ (condition $(\star)$ on $b'$ is not needed). Then
$M_{c,d}^{-1} M_{a,b} = M_{c',d'}^{-1} M_{a',b'}$ if and only if one of conditions `(i)`–`(iv)`
holds. -/
theorem splitTypeVMat_inv_mul_eq_iff
    {a b c d a' b' c' d' : F × F}
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (ha : starCond a) (hb : starCond b) (hc_star : starCond c) (hd : starCond d)
    (ha' : starCond a') (hc'_star : starCond c') (hd' : starCond d') :
    splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d' ↔
      SplitTypeVCond1 a b c d a' b' c' d' ∨
      SplitTypeVCond2 a b c d a' b' c' d' ∨
      SplitTypeVCond3 a b c d a' b' c' d' ∨
      SplitTypeVCond4 a b c d a' b' c' d' := by
  constructor
  · intro hH
    by_cases hh21 : splitTypeVHMat a b c d 1 0 = 0
    · by_cases hh12 : splitTypeVHMat a b c d 0 1 = 0
      · exact splitTypeV_necessity_case4 hH hc hc' hb hc_star hd hc'_star hd' hh21 hh12
      · exact Or.inl
          (splitTypeV_necessity_case2 hH hc hc' ha hc_star hd ha' hc'_star hd' hh21 hh12)
    · by_cases hh12 : splitTypeVHMat a b c d 0 1 = 0
      · exact Or.inl
          (splitTypeV_necessity_case3 hH hc hc' ha hc_star hd ha' hc'_star hd' hh21 hh12)
      · exact Or.inl (splitTypeV_necessity_case1 hH hc hc' hh21 hh12)
  · rintro (h1 | h2 | h3 | h4)
    · exact splitTypeVHMat_eq_of_cond hc hc' (Or.inl h1)
    · exact splitTypeVHMat_eq_of_cond hc hc' (Or.inr (Or.inl h2))
    · exact splitTypeVHMat_eq_of_cond hc hc' (Or.inr (Or.inr (Or.inl h3)))
    · exact splitTypeVHMat_eq_of_cond hc hc' (Or.inr (Or.inr (Or.inr h4)))

/-- **Theorem 4.5** (`fddaf2.tex:1585-1608`): when $M_{a,b}, M_{c,d}, M_{a',b'}, M_{c',d'}$
are all invertible and each of $a, b, \dots, c', d'$ satisfies $(\star)$,
$M_{c,d}^{-1} M_{a,b} = M_{c',d'}^{-1} M_{a',b'}$ if and only if one of `(i)`, `(ii)` (with
$m \in F^\times$), `(iii)`, or the symmetrical condition `(iv)` (`SplitTypeVCond4Symm`) holds. -/
theorem splitTypeVMat_inv_mul_eq_iff_symm
    {a b c d a' b' c' d' : F × F}
    (hab : IsUnit (splitTypeVMat a b)) (hcd : IsUnit (splitTypeVMat c d))
    (hab' : IsUnit (splitTypeVMat a' b')) (hcd' : IsUnit (splitTypeVMat c' d'))
    (ha : starCond a) (hb : starCond b) (hc : starCond c) (hd : starCond d)
    (ha' : starCond a') (hb' : starCond b') (hc' : starCond c') (hd' : starCond d') :
    splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d' ↔
      SplitTypeVCond1 a b c d a' b' c' d' ∨
      (∃ m : Fˣ, a = (m : F) • c ∧ b = (m : F) • d ∧
        a' = (m : F) • c' ∧ b' = (m : F) • d') ∨
      SplitTypeVCond3 a b c d a' b' c' d' ∨
      SplitTypeVCond4Symm a b c d a' b' c' d' := by
  rw [splitTypeVMat_inv_mul_eq_iff hcd hcd' ha hb hc hd ha' hc' hd']
  have hcond2 : SplitTypeVCond2 a b c d a' b' c' d' ↔
      ∃ m : Fˣ, a = (m : F) • c ∧ b = (m : F) • d ∧ a' = (m : F) • c' ∧ b' = (m : F) • d' := by
    constructor
    · rintro ⟨m, h1, h2, h3, h4⟩
      have hm : m ≠ 0 := by
        intro hm0
        apply (isUnit_splitTypeVMat_iff_det_ne_zero a b).mp hab
        simp [det_splitTypeVMat, h1, h2, hm0]
      exact ⟨Units.mk0 m hm, h1, h2, h3, h4⟩
    · rintro ⟨m, h1, h2, h3, h4⟩
      exact ⟨(m : F), h1, h2, h3, h4⟩
  have hcond4 : SplitTypeVCond4 a b c d a' b' c' d' ↔ SplitTypeVCond4Symm a b c d a' b' c' d' := by
    constructor
    · intro h4
      obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, _,
        ha'1, ha'2, _, hb'2, _, _, _, _⟩ :=
        splitTypeVCond4_all_ne_zero hab hcd hab' hcd' ha hb hc hd ha' hb' hc' hd' h4
      exact (splitTypeVCond4_iff_symm ha1 ha2 hb1 hb2 hc1 hc2 hd1 ha'1 ha'2 hb'2).mp h4
    · intro h4
      obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, _,
        ha'1, ha'2, _, hb'2, _, _, _, _⟩ :=
        splitTypeVCond4Symm_all_ne_zero hab hcd hab' hcd' ha hb hc hd ha' hb' hc' hd' h4
      exact (splitTypeVCond4_iff_symm ha1 ha2 hb1 hb2 hc1 hc2 hd1 ha'1 ha'2 hb'2).mpr h4
  rw [hcond2, hcond4]

end SplitTypeVTheorems

section TypeVDivisionAndBasis

private def splitTypeVLeftMat {F : Type*} [Field F] (a b : F × F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a.1 | 0, 2 => b.1
    | 1, 1 => a.2 | 1, 3 => b.2
    | 2, 0 => b.2 | 2, 2 => a.2 | 2, 3 => b.1
    | 3, 1 => b.1 | 3, 2 => b.2 | 3, 3 => a.1
    | _, _ => 0

private theorem splitTypeVLeftMat_apply {F : Type*} [Field F] (a b : F × F) (i j : Fin 4) :
    splitTypeVLeftMat a b i j =
      match i, j with
      | 0, 0 => a.1 | 0, 2 => b.1
      | 1, 1 => a.2 | 1, 3 => b.2
      | 2, 0 => b.2 | 2, 2 => a.2 | 2, 3 => b.1
      | 3, 1 => b.1 | 3, 2 => b.2 | 3, 3 => a.1
      | _, _ => 0 := rfl

private theorem splitTypeVCoordEquiv_mul_left {F : Type*} [Field F] (x y : SplitTypeVAlgebra F) :
    splitTypeVCoordEquiv (x * y) =
      Matrix.vecMul (splitTypeVCoordEquiv y) (splitTypeVLeftMat x.fst x.snd) := by
  ext i
  fin_cases i <;>
    simp [splitTypeVCoordEquiv_apply, splitTypeVLeftMat_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four] <;> ring

private theorem det_splitTypeVLeftMat {F : Type*} [Field F] (a b : F × F) :
    (splitTypeVLeftMat a b).det =
      a.1 ^ 2 * a.2 ^ 2 - 3 * a.1 * a.2 * b.1 * b.2 + b.1 ^ 2 * b.2 ^ 2 := by
  simp only [Matrix.det_fin_four, splitTypeVLeftMat_apply]
  ring

private theorem isUnit_mulLeft_splitTypeV_iff {F : Type*} [Field F] (x : SplitTypeVAlgebra F) :
    IsUnit (LinearMap.mulLeft F x) ↔ IsUnit (splitTypeVLeftMat x.fst x.snd) := by
  have hconj : splitTypeVCoordEquiv.conj (LinearMap.mulLeft F x) =
      Matrix.vecMulLinear (splitTypeVLeftMat x.fst x.snd) := by
    ext v i
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.mulLeft_apply, splitTypeVCoordEquiv_mul_left, LinearEquiv.apply_symm_apply,
      Matrix.vecMulLinear_apply]
  have hunit_conj : IsUnit (splitTypeVCoordEquiv.conj (LinearMap.mulLeft F x)) ↔
      IsUnit (LinearMap.mulLeft F x) := by
    simp only [Module.End.isUnit_iff, LinearEquiv.conj_apply]
    exact ⟨fun h ↦ ⟨fun x₁ x₂ hx ↦ splitTypeVCoordEquiv.injective
        (h.1 (by
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hx])),
      fun z ↦ let ⟨w, hw⟩ := h.2 (splitTypeVCoordEquiv z);
        ⟨splitTypeVCoordEquiv.symm w, splitTypeVCoordEquiv.injective hw⟩⟩,
      fun h ↦ ⟨fun v₁ v₂ hv ↦ splitTypeVCoordEquiv.symm.injective
        (h.1 (splitTypeVCoordEquiv.injective hv)),
      fun w ↦ let ⟨z, hz⟩ := h.2 (splitTypeVCoordEquiv.symm w);
        ⟨splitTypeVCoordEquiv z, by
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [LinearEquiv.symm_apply_apply, hz, LinearEquiv.apply_symm_apply]⟩⟩⟩
  rw [← hunit_conj, hconj]
  set M := splitTypeVLeftMat x.fst x.snd
  constructor
  · intro hu
    let f : (Fin 4 → F) →ₗ[F] (Fin 4 → F) := (hu.unit⁻¹ : ((Fin 4 → F) →ₗ[F] (Fin 4 → F))ˣ)
    let N : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j ↦ f (Pi.single i 1) j
    have hf_eq : ∀ v : Fin 4 → F, Matrix.vecMulLinear N v = f v := by
      intro v
      have hv : v = ∑ i : Fin 4, v i • Pi.single i 1 := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext j
      simp [Matrix.vecMul, dotProduct, Pi.single_apply, N]
    have hMN : M * N = 1 := by
      ext i j
      have hinv : (↑hu.unit⁻¹ : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) *
          (hu.unit : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) = 1 := by
        exact_mod_cast Units.inv_mul hu.unit
      have h1 : Matrix.vecMulLinear N (Matrix.vecMul (Pi.single i 1) M) = Pi.single i 1 := by
        rw [hf_eq]; exact LinearMap.congr_fun hinv (Pi.single i 1)
      rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul] at h1
      have h2 := congrFun h1 j
      by_cases hij : i = j
      · subst hij; simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using h2
      · simpa [hij, Matrix.vecMul, dotProduct, Pi.single_apply] using h2
    have hNM : N * M = 1 := by
      ext i j
      have hmul : (hu.unit : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) *
          (↑hu.unit⁻¹ : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) = 1 := by
        exact_mod_cast Units.mul_inv hu.unit
      have h1 : Matrix.vecMul (Matrix.vecMulLinear N (Pi.single i 1)) M = Pi.single i 1 := by
        rw [hf_eq]; exact LinearMap.congr_fun hmul (Pi.single i 1)
      rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul] at h1
      have h2 := congrFun h1 j
      by_cases hij : i = j
      · subst hij; simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using h2
      · simpa [hij, Matrix.vecMul, dotProduct, Pi.single_apply] using h2
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  · rintro ⟨u, huM⟩
    rw [← huM]
    let g : (Fin 4 → F) →ₗ[F] (Fin 4 → F) := Matrix.vecMulLinear (↑u⁻¹)
    have hfg : Matrix.vecMulLinear (u : Matrix (Fin 4) (Fin 4) F) * g = 1 := by
      refine LinearMap.ext fun v ↦ ?_; ext j
      simp only [mul_apply_eq_comp, Matrix.vecMulLinear_apply, g, Matrix.vecMul_vecMul,
        Units.inv_mul, Matrix.vecMul_one, one_apply_eq_self]
    have hgf : g * Matrix.vecMulLinear (u : Matrix (Fin 4) (Fin 4) F) = 1 := by
      refine LinearMap.ext fun v ↦ ?_; ext j
      simp only [mul_apply_eq_comp, Matrix.vecMulLinear_apply, g, Matrix.vecMul_vecMul,
        Units.mul_inv, Matrix.vecMul_one, one_apply_eq_self]
    exact ⟨⟨Matrix.vecMulLinear (u : Matrix (Fin 4) (Fin 4) F), g, hfg, hgf⟩, rfl⟩

namespace TypeVAlgebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}

/-- Left multiplication by $y \in \mathrm{TypeVAlgebra}(E, \sigma)$ is invertible if and only if
$N(y_1)^2 - 3 N(y_1) N(y_2) + N(y_2)^2 \ne 0$ (`fddaf2.tex:213-215`). -/
theorem isUnit_mulLeft_iff
    (hE : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (y : TypeVAlgebra E σ) :
    IsUnit (LinearMap.mulLeft F y) ↔
      quadNorm σ y.fst ^ 2 - 3 * quadNorm σ y.fst * quadNorm σ y.snd +
        quadNorm σ y.snd ^ 2 ≠ 0 := by
  let i₁ : E →ₐ[F] E := AlgHom.id F E
  let i₂ : E →ₐ[F] E := σ.toAlgHom
  have hne : i₁ ≠ i₂ := fun h ↦
    hσ (AlgEquiv.ext fun x ↦ (AlgHom.congr_fun h x).symm)
  have h12 : ∀ a : E, i₁ (σ a) = i₂ a := fun _ ↦ rfl
  have h21 : ∀ a : E, i₂ (σ a) = i₁ a := quadAut_involutive hE σ hσ
  let e := baseChangeSplitTypeVLinearEquiv (K := E) hE i₁ i₂ hne σ
  have hconj_apply : ∀ w : E ⊗[F] TypeVAlgebra E σ,
      e (((LinearMap.mulLeft F y).baseChange E) w) =
        LinearMap.mulLeft E (toSplitTypeV σ i₁ i₂ y) (e w) := by
    intro w
    induction w with
    | tmul k x =>
      have h1 : ((LinearMap.mulLeft F y).baseChange E) (k ⊗ₜ x) = k ⊗ₜ (y * x) := rfl
      rw [h1, baseChangeSplitTypeVLinearEquiv_tmul, baseChangeSplitTypeVLinearEquiv_tmul,
        toSplitTypeV_mul σ i₁ i₂ h12 h21, LinearMap.mulLeft_apply, mul_smul_comm]
    | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hdet :
      (splitTypeVLeftMat (toSplitTypeV σ i₁ i₂ y).fst (toSplitTypeV σ i₁ i₂ y).snd).det =
        quadNorm σ y.fst ^ 2 - 3 * quadNorm σ y.fst * quadNorm σ y.snd +
          quadNorm σ y.snd ^ 2 := by
    rw [det_splitTypeVLeftMat]
    simp only [toSplitTypeV_fst, toSplitTypeV_snd, i₁, i₂, AlgHom.coe_id, id_eq,
      AlgEquiv.coe_toAlgHom, quadNorm_def]
    ring
  have : FiniteDimensional F (TypeVAlgebra E σ) := by
    have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hE
    let lin : TypeVAlgebra E σ ≃ₗ[F] E × E :=
      { toFun := fun z ↦ (z.fst, z.snd)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact lin.symm.finiteDimensional
  have hbase_iff :
      IsUnit (LinearMap.mulLeft E (toSplitTypeV σ i₁ i₂ y)) ↔
        IsUnit (LinearMap.mulLeft F y) := by
    simp only [Module.End.isUnit_iff]
    constructor
    · intro hbijE
      have hinj : Function.Injective (LinearMap.mulLeft F y) := by
        intro x₁ x₂ hx
        have h0 : y * (x₁ - x₂) = 0 := by rw [mul_sub, sub_eq_zero]; exact hx
        have hsplit0 : toSplitTypeV σ i₁ i₂ y * toSplitTypeV σ i₁ i₂ (x₁ - x₂) = 0 := by
          rw [← toSplitTypeV_mul σ i₁ i₂ h12 h21, h0]
          ext <;> simp
        have hsplit0' : toSplitTypeV σ i₁ i₂ 0 = 0 := by ext <;> simp
        have hsplit_eq : toSplitTypeV σ i₁ i₂ (x₁ - x₂) = toSplitTypeV σ i₁ i₂ 0 := by
          apply hbijE.1
          rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hsplit0', mul_zero]
          exact hsplit0
        exact sub_eq_zero.mp (toSplitTypeV_injective σ i₁ i₂ hsplit_eq)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    · intro hbij
      let eqv : TypeVAlgebra E σ ≃ₗ[F] TypeVAlgebra E σ :=
        LinearEquiv.ofBijective (LinearMap.mulLeft F y) hbij
      have hleft : ∀ w : E ⊗[F] TypeVAlgebra E σ,
          (eqv.symm.toLinearMap.baseChange E) (((LinearMap.mulLeft F y).baseChange E) w) = w := by
        intro w
        induction w with
        | tmul k x =>
          change k ⊗ₜ eqv.symm (y * x) = k ⊗ₜ x
          have hxy : eqv x = y * x := rfl
          rw [← hxy, LinearEquiv.symm_apply_apply]
        | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      have hright : ∀ w : E ⊗[F] TypeVAlgebra E σ,
          ((LinearMap.mulLeft F y).baseChange E) ((eqv.symm.toLinearMap.baseChange E) w) = w := by
        intro w
        induction w with
        | tmul k x =>
          change k ⊗ₜ (y * eqv.symm x) = k ⊗ₜ x
          have hxy : eqv (eqv.symm x) = y * eqv.symm x := rfl
          rw [← hxy, LinearEquiv.apply_symm_apply]
        | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      constructor
      · intro z₁ z₂ hz
        apply e.symm.injective
        have hz' : LinearMap.mulLeft E (toSplitTypeV σ i₁ i₂ y) (e (e.symm z₁)) =
            LinearMap.mulLeft E (toSplitTypeV σ i₁ i₂ y) (e (e.symm z₂)) := by
          simpa using hz
        rw [← hconj_apply, ← hconj_apply] at hz'
        calc e.symm z₁
            = (eqv.symm.toLinearMap.baseChange E)
                (((LinearMap.mulLeft F y).baseChange E) (e.symm z₁)) := (hleft (e.symm z₁)).symm
          _ = (eqv.symm.toLinearMap.baseChange E)
                (((LinearMap.mulLeft F y).baseChange E) (e.symm z₂)) :=
              congrArg (eqv.symm.toLinearMap.baseChange E) (e.injective hz')
          _ = e.symm z₂ := hleft (e.symm z₂)
      · intro z
        refine ⟨e ((eqv.symm.toLinearMap.baseChange E) (e.symm z)), ?_⟩
        rw [← hconj_apply, hright, LinearEquiv.apply_symm_apply]
  rw [← hbase_iff, isUnit_mulLeft_splitTypeV_iff,
    Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]

/-- **Division-algebra criterion for type V** (`fddaf2.tex:215`): if $t^2 - 3t + 1$ has no roots in
$F$, then `TypeVAlgebra E σ` is a division ring. -/
theorem isDivisionRing_of_quad_no_root
    (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hirr : ∀ t : F, t ^ 2 - 3 * t + 1 ≠ 0) :
    NonAssocRing.IsDivisionRing (TypeVAlgebra E σ) := by
  have hdet_ne : ∀ y : TypeVAlgebra E σ, y ≠ 0 →
      quadNorm σ y.fst ^ 2 - 3 * quadNorm σ y.fst * quadNorm σ y.snd +
        quadNorm σ y.snd ^ 2 ≠ 0 := by
    intro y hy
    obtain ⟨na, hna⟩ := quadNorm_mem_range hE σ hσ y.fst
    obtain ⟨nb, hnb⟩ := quadNorm_mem_range hE σ hσ y.snd
    by_cases hb : y.snd = 0
    · have ha : y.fst ≠ 0 := fun ha0 ↦ hy (TypeVAlgebra.ext ha0 hb)
      have hna_ne : quadNorm σ y.fst ≠ 0 := mt (quadNorm_eq_zero_iff σ).mp ha
      simp [hb, hna_ne]
    · have hnb_ne : quadNorm σ y.snd ≠ 0 := mt (quadNorm_eq_zero_iff σ).mp hb
      have hnb0 : nb ≠ 0 := fun h0 ↦ hnb_ne (by rw [← hnb, h0, map_zero])
      rw [← hna, ← hnb]
      have hid : algebraMap F E na ^ 2 - 3 * algebraMap F E na * algebraMap F E nb +
          algebraMap F E nb ^ 2 =
          algebraMap F E (nb ^ 2 * ((na / nb) ^ 2 - 3 * (na / nb) + 1)) := by
        simp only [map_add, map_sub, map_mul, map_pow, map_div₀, map_ofNat, map_one]
        have hnbE : algebraMap F E nb ≠ 0 :=
          (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).mpr hnb0
        field_simp [hnbE]
      rw [hid, map_ne_zero_iff (algebraMap F E) (RingHom.injective _)]
      exact mul_ne_zero (pow_ne_zero 2 hnb0) (hirr (na / nb))
  exact
    { toNontrivial := inferInstance
      bijective_mul_left := fun x hx ↦
        (Module.End.isUnit_iff (LinearMap.mulLeft F x)).mp
          ((isUnit_mulLeft_iff hE σ hσ x).mpr (hdet_ne x hx))
      bijective_mul_right := fun y hy ↦
        (Module.End.isUnit_iff (LinearMap.mulRight F y)).mp
          ((isUnit_mulRight_typeV_iff hE σ hσ y).mpr (hdet_ne y hy)) }

/-- **Division-algebra criterion for type V** (`fddaf2.tex:123, 215`): `TypeVAlgebra E σ` is a
division ring if and only if $t^2 - 3t + 1$ has no roots in $F$. -/
theorem isDivisionRing_iff_quad_no_root
    (hE : Module.finrank F E = 2) (hσ : σ ≠ 1) :
    NonAssocRing.IsDivisionRing (TypeVAlgebra E σ) ↔
      ∀ t : F, t ^ 2 - 3 * t + 1 ≠ 0 := by
  refine ⟨fun hdiv t ht ↦ ?_, isDivisionRing_of_quad_no_root hE hσ⟩
  let y : TypeVAlgebra E σ := ⟨algebraMap F E (t - 1), 1⟩
  have hy : y ≠ 0 := by
    intro h0
    have h1 : (1 : E) = 0 := congrArg TypeVAlgebra.snd h0
    exact one_ne_zero h1
  have hunit : IsUnit (LinearMap.mulLeft F y) :=
    (Module.End.isUnit_iff (LinearMap.mulLeft F y)).mpr (hdiv.bijective_mul_left y hy)
  have hdet_ne := (isUnit_mulLeft_iff hE σ hσ y).mp hunit
  apply hdet_ne
  have hfst : quadNorm σ y.fst = algebraMap F E ((t - 1) ^ 2) := by
    simp only [y, quadNorm_def, AlgEquiv.commutes, sq, map_mul]
  have hsnd : quadNorm σ y.snd = 1 := quadNorm_one σ
  rw [hfst, hsnd]
  have hid : algebraMap F E ((t - 1) ^ 2) ^ 2 -
      3 * algebraMap F E ((t - 1) ^ 2) * 1 + 1 ^ 2 =
      algebraMap F E ((t ^ 2 - 3 * t + 1) * (t ^ 2 - t - 1)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    ring
  rw [hid, ht, zero_mul, map_zero]

/-- Over $F = \mathbf{F}_2$ and $E = \mathbf{F}_4$, `TypeVAlgebra` is a division ring
(`fddaf2.tex:50-57, 215`). -/
theorem isDivisionRing_f4 :
    NonAssocRing.IsDivisionRing
      (TypeVAlgebra (GaloisField 2 2) (GaloisField.quadraticFrobeniusAlgEquiv 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isDivisionRing_of_quad_no_root (GaloisField.finrank 2 (by decide))
    (GaloisField.quadraticFrobeniusAlgEquiv_ne_one 2) fun t ↦ ?_
  fin_cases t <;> decide

/-- Four-dimensional $F$-basis $((1, 0), (u, 0), (0, 1), (0, u))$ of `TypeVAlgebra E σ` for any
$u \in E \setminus F$ (`fddaf2.tex:198`). -/
noncomputable def basis (hE : Module.finrank F E = 2)
    {u : E} (hu : u ∉ Set.range (algebraMap F E)) :
    Module.Basis (Fin 4) F (TypeVAlgebra E σ) := by
  have hli2 : LinearIndependent F ![1, u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hu
      refine ⟨-(g 0 / g 1), ?_⟩
      have h1' : algebraMap F E (g 1) ≠ 0 :=
        (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).mpr h1
      have hmul : algebraMap F E (g 1) * u = -algebraMap F E (g 0) :=
        eq_neg_of_add_eq_zero_right hg
      calc algebraMap F E (-(g 0 / g 1))
          = -(algebraMap F E (g 0) / algebraMap F E (g 1)) := by rw [map_neg, map_div₀]
        _ = (-algebraMap F E (g 0)) / algebraMap F E (g 1) := (neg_div _ _).symm
        _ = (algebraMap F E (g 1) * u) / algebraMap F E (g 1) := by rw [hmul]
        _ = u := mul_div_cancel_left₀ u h1'
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      exact (map_eq_zero_iff (algebraMap F E) (RingHom.injective _)).mp hg
    intro i; fin_cases i <;> assumption
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hE
  have hspan2 : Submodule.span F (Set.range (![1, u] : Fin 2 → E)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli2, Fintype.card_fin, hE]
  have hmem2 : ∀ a : E, ∃ c₀ c₁ : F, algebraMap F E c₀ + algebraMap F E c₁ * u = a := by
    intro a
    have ha : a ∈ Submodule.span F (Set.range (![1, u] : Fin 2 → E)) := hspan2 ▸ Submodule.mem_top
    have hrange : Set.range (![1, u] : Fin 2 → E) = {1, u} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hrange, Submodule.mem_span_pair] at ha
    rcases ha with ⟨c₀, c₁, hc⟩
    exact ⟨c₀, c₁, by simpa [Algebra.smul_def, mul_one] using hc⟩
  let vecs : Fin 4 → TypeVAlgebra E σ := ![⟨1, 0⟩, ⟨u, 0⟩, ⟨0, 1⟩, ⟨0, u⟩]
  have hli4 : LinearIndependent F vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, vecs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hg
    have hfst : algebraMap F E (g 0) + algebraMap F E (g 1) * u = 0 := by
      have h := congrArg TypeVAlgebra.fst hg
      simpa [Algebra.smul_def, mul_one] using h
    have hsnd : algebraMap F E (g 2) + algebraMap F E (g 3) * u = 0 := by
      have h := congrArg TypeVAlgebra.snd hg
      simpa [Algebra.smul_def, mul_one] using h
    have h01 := (Fintype.linearIndependent_iff.mp hli2) ![g 0, g 1] (by
      simpa [Fin.sum_univ_two, Algebra.smul_def, mul_one] using hfst)
    have h23 := (Fintype.linearIndependent_iff.mp hli2) ![g 2, g 3] (by
      simpa [Fin.sum_univ_two, Algebra.smul_def, mul_one] using hsnd)
    intro i
    fin_cases i
    · exact h01 0
    · exact h01 1
    · exact h23 0
    · exact h23 1
  have hspan4 : ⊤ ≤ Submodule.span F (Set.range vecs) := by
    intro x _
    rcases hmem2 x.fst with ⟨c₀, c₁, hc⟩
    rcases hmem2 x.snd with ⟨d₀, d₁, hd⟩
    have hdecomp : x =
        c₀ • vecs 0 + c₁ • vecs 1 + d₀ • vecs 2 + d₁ • vecs 3 := by
      ext
      · simp [vecs, Algebra.smul_def, ← hc]
      · simp [vecs, Algebra.smul_def, ← hd]
    rw [hdecomp]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  exact Module.Basis.mk hli4 hspan4

/-- `TypeVAlgebra E σ` has $F$-dimension $4$ (`fddaf2.tex:198`). -/
theorem finrank_eq_four (hE : Module.finrank F E = 2) (hσ : σ ≠ 1) :
    Module.finrank F (TypeVAlgebra E σ) = 4 := by
  obtain ⟨u, hu⟩ : ∃ u : E, σ u ≠ u := by
    by_contra h; push Not at h; exact hσ (AlgEquiv.ext h)
  have hu_not_mem : u ∉ Set.range (algebraMap F E) := by
    rintro ⟨c, rfl⟩; exact hu (σ.commutes c)
  rw [Module.finrank_eq_card_basis (basis (σ := σ) hE hu_not_mem), Fintype.card_fin]

end TypeVAlgebra

end TypeVDivisionAndBasis

section Section5Descent

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem mulRight_inv_eq_iff_splitTypeVHMat_eq
    (hE : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    {x y x' y' : TypeVAlgebra E σ}
    (hx : IsUnit (LinearMap.mulRight F x)) (hy : IsUnit (LinearMap.mulRight F y))
    (hx' : IsUnit (LinearMap.mulRight F x')) (hy' : IsUnit (LinearMap.mulRight F y')) :
    hx.unit * hy.unit⁻¹ = hx'.unit * hy'.unit⁻¹ ↔
      splitTypeVHMat (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom x).fst
          (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom x).snd
          (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom y).fst
          (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom y).snd =
        splitTypeVHMat (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom x').fst
          (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom x').snd
          (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom y').fst
          (toSplitTypeV σ (AlgHom.id F E) σ.toAlgHom y').snd := by
  let i₁ : E →ₐ[F] E := AlgHom.id F E
  let i₂ : E →ₐ[F] E := σ.toAlgHom
  have hne : i₁ ≠ i₂ := fun h ↦
    hσ (AlgEquiv.ext fun z ↦ (AlgHom.congr_fun h z).symm)
  have h12 : ∀ a : E, i₁ (σ a) = i₂ a := fun _ ↦ rfl
  have h21 : ∀ a : E, i₂ (σ a) = i₁ a := quadAut_involutive hE σ hσ
  let e := baseChangeSplitTypeVLinearEquiv (K := E) hE i₁ i₂ hne σ
  have hconj : ∀ (z : TypeVAlgebra E σ) (w : E ⊗[F] TypeVAlgebra E σ),
      e (((LinearMap.mulRight F z).baseChange E) w) =
        LinearMap.mulRight E (toSplitTypeV σ i₁ i₂ z) (e w) := by
    intro z w
    induction w with
    | tmul k u =>
      have h1 : ((LinearMap.mulRight F z).baseChange E) (k ⊗ₜ u) = k ⊗ₜ (u * z) := rfl
      rw [h1, baseChangeSplitTypeVLinearEquiv_tmul, baseChangeSplitTypeVLinearEquiv_tmul,
        toSplitTypeV_mul σ i₁ i₂ h12 h21, LinearMap.mulRight_apply, smul_mul_assoc]
    | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hunit_split : ∀ {z : TypeVAlgebra E σ},
      IsUnit (LinearMap.mulRight F z) → IsUnit (LinearMap.mulRight E (toSplitTypeV σ i₁ i₂ z)) := by
    intro z hz
    rw [isUnit_mulRight_typeV_iff hE σ hσ] at hz
    rw [isUnit_mulRight_splitTypeV_iff, Matrix.isUnit_iff_isUnit_det, det_splitTypeVMat,
      isUnit_iff_ne_zero]
    convert hz using 1
    simp only [toSplitTypeV_fst, toSplitTypeV_snd, i₁, i₂, AlgHom.coe_id, id_eq,
      AlgEquiv.coe_toAlgHom, quadNorm_def]
    ring
  have hxS := hunit_split hx
  have hyS := hunit_split hy
  have hx'S := hunit_split hx'
  have hy'S := hunit_split hy'
  have hconj_unit : ∀ {z : TypeVAlgebra E σ} (hz : IsUnit (LinearMap.mulRight F z))
      (hzS : IsUnit (LinearMap.mulRight E (toSplitTypeV σ i₁ i₂ z))) (v : SplitTypeVAlgebra E),
      e (((hz.unit : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) (e.symm v)) =
        (hzS.unit : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) v := by
    intro z hz hzS v
    rw [hz.unit_spec, hzS.unit_spec, hconj, LinearEquiv.apply_symm_apply]
  have hconj_inv : ∀ {z : TypeVAlgebra E σ} (hz : IsUnit (LinearMap.mulRight F z))
      (hzS : IsUnit (LinearMap.mulRight E (toSplitTypeV σ i₁ i₂ z))) (v : SplitTypeVAlgebra E),
      e (((↑hz.unit⁻¹ : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) (e.symm v)) =
        (↑hzS.unit⁻¹ : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) v := by
    intro z hz hzS v
    apply ((Module.End.isUnit_iff _).mp hzS).1
    have h1 : LinearMap.mulRight E (toSplitTypeV σ i₁ i₂ z)
        ((↑hzS.unit⁻¹ : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) v) = v := by
      have hmul : (hzS.unit : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) *
          (↑hzS.unit⁻¹ : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) = 1 := by
        exact_mod_cast Units.mul_inv hzS.unit
      simpa only [hzS.unit_spec, mul_apply_eq_comp, one_apply_eq_self] using
        LinearMap.congr_fun hmul v
    rw [h1, ← hzS.unit_spec, ← hconj_unit hz hzS, LinearEquiv.symm_apply_apply]
    have hmulF : (hz.unit : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ) *
        (↑hz.unit⁻¹ : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ) = 1 := by
      exact_mod_cast Units.mul_inv hz.unit
    have hbase_mul :
        ((hz.unit : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E)
          (((↑hz.unit⁻¹ : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) (e.symm v)) =
        e.symm v := by
      change (((hz.unit : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) *
        ((↑hz.unit⁻¹ : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E)) (e.symm v) =
        e.symm v
      rw [← LinearMap.baseChange_mul, hmulF, LinearMap.baseChange_one]
      rfl
    exact (congrArg e hbase_mul).trans (LinearEquiv.apply_symm_apply e v)
  have hop_iff :
      hx.unit * hy.unit⁻¹ = hx'.unit * hy'.unit⁻¹ ↔
        hxS.unit * hyS.unit⁻¹ = hx'S.unit * hy'S.unit⁻¹ := by
    constructor
    · intro h
      refine Units.ext (LinearMap.ext fun v ↦ ?_)
      have h' : (((hx.unit * hy.unit⁻¹ : (TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ)ˣ) :
          TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) (e.symm v) =
          (((hx'.unit * hy'.unit⁻¹ : (TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ)ˣ) :
          TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) (e.symm v) := by
        rw [h]
      have h'' := congrArg e h'
      simp only [Units.val_mul, LinearMap.baseChange_mul, mul_apply_eq_comp] at h''
      rw [← LinearEquiv.symm_apply_apply e
            (((↑hy.unit⁻¹ : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) (e.symm v)),
          hconj_unit hx hxS, hconj_inv hy hyS,
          ← LinearEquiv.symm_apply_apply e
            (((↑hy'.unit⁻¹ : TypeVAlgebra E σ →ₗ[F] TypeVAlgebra E σ).baseChange E) (e.symm v)),
          hconj_unit hx' hx'S, hconj_inv hy' hy'S] at h''
      simp only [Units.val_mul, mul_apply_eq_comp]
      exact h''
    · intro h
      refine Units.ext (LinearMap.ext fun a ↦ ?_)
      have h1 := LinearMap.congr_fun (congrArg Units.val h) (e (1 ⊗ₜ a))
      simp only [Units.val_mul, mul_apply_eq_comp] at h1
      rw [← hconj_inv hy hyS, LinearEquiv.symm_apply_apply,
        ← hconj_unit hx hxS, LinearEquiv.symm_apply_apply,
        ← hconj_inv hy' hy'S, LinearEquiv.symm_apply_apply,
        ← hconj_unit hx' hx'S, LinearEquiv.symm_apply_apply] at h1
      have h2 := e.injective h1
      simp only [LinearMap.baseChange_tmul] at h2
      obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range (Algebra.linearMap F E))
      let proj := Submodule.projectionOnto (LinearMap.range (Algebra.linearMap F E)) W hcompl
      let equiv := LinearEquiv.ofInjective (Algebra.linearMap F E)
        (RingHom.injective (algebraMap F E))
      let π : E →ₗ[F] F := equiv.symm.toLinearMap.comp proj
      have hπ1 : π 1 = 1 := by
        have hmem : (1 : E) ∈ LinearMap.range (Algebra.linearMap F E) :=
          ⟨1, map_one (algebraMap F E)⟩
        have hp : proj 1 = ⟨1, hmem⟩ :=
          Submodule.projectionOnto_apply_left hcompl ⟨1, hmem⟩
        simp only [π, LinearMap.comp_apply, hp, LinearEquiv.coe_coe]
        exact equiv.symm_apply_eq.mpr (Subtype.ext (map_one (algebraMap F E)).symm)
      have hmap := congrArg (LinearMap.rTensor (TypeVAlgebra E σ) π) h2
      simp only [LinearMap.rTensor_tmul, hπ1] at hmap
      have h3 := congrArg (TensorProduct.lid F (TypeVAlgebra E σ)) hmap
      simp only [TensorProduct.lid_tmul, one_smul, Units.val_mul, mul_apply_eq_comp] at h3 ⊢
      exact h3
  have hmat_vec : ∀ {z w : TypeVAlgebra E σ}
      (hzS : IsUnit (LinearMap.mulRight E (toSplitTypeV σ i₁ i₂ z)))
      (hwS : IsUnit (LinearMap.mulRight E (toSplitTypeV σ i₁ i₂ w)))
      (u : SplitTypeVAlgebra E),
      splitTypeVCoordEquiv
          (((hzS.unit * hwS.unit⁻¹ : (SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E)ˣ) :
            SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) u) =
        Matrix.vecMul (splitTypeVCoordEquiv u)
          (splitTypeVHMat (toSplitTypeV σ i₁ i₂ z).fst (toSplitTypeV σ i₁ i₂ z).snd
            (toSplitTypeV σ i₁ i₂ w).fst (toSplitTypeV σ i₁ i₂ w).snd) := by
    intro z w hzS hwS u
    set zw := toSplitTypeV σ i₁ i₂ w
    set zz := toSplitTypeV σ i₁ i₂ z
    set q := (↑hwS.unit⁻¹ : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) u
    have hq_mul : q * zw = u := by
      have hmul : (hwS.unit : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) *
          (↑hwS.unit⁻¹ : SplitTypeVAlgebra E →ₗ[E] SplitTypeVAlgebra E) = 1 := by
        exact_mod_cast Units.mul_inv hwS.unit
      have h := LinearMap.congr_fun hmul u
      simp only [mul_apply_eq_comp, hwS.unit_spec, LinearMap.mulRight_apply,
        one_apply_eq_self] at h
      exact h
    have hq_vec : splitTypeVCoordEquiv q =
        Matrix.vecMul (splitTypeVCoordEquiv u) (splitTypeVMat zw.fst zw.snd)⁻¹ := by
      have h1 := congrArg (fun v ↦ Matrix.vecMul v (splitTypeVMat zw.fst zw.snd)⁻¹)
        (splitTypeVCoordEquiv_mul_right q zw)
      rw [hq_mul, Matrix.vecMul_vecMul] at h1
      have hM : IsUnit (splitTypeVMat zw.fst zw.snd) :=
        (isUnit_mulRight_splitTypeV_iff zw).mp hwS
      have hMM : splitTypeVMat zw.fst zw.snd * (splitTypeVMat zw.fst zw.snd)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM)
      rw [hMM, Matrix.vecMul_one] at h1
      exact h1.symm
    simp only [Units.val_mul, mul_apply_eq_comp, hzS.unit_spec, LinearMap.mulRight_apply,
      splitTypeVCoordEquiv_mul_right]
    change Matrix.vecMul (splitTypeVCoordEquiv q) (splitTypeVMat zz.fst zz.snd) =
      Matrix.vecMul (splitTypeVCoordEquiv u) (splitTypeVHMat zz.fst zz.snd zw.fst zw.snd)
    rw [hq_vec, Matrix.vecMul_vecMul, splitTypeVHMat_def]
  rw [hop_iff]
  constructor
  · intro h
    ext i j
    have hvec := congrFun (hmat_vec hxS hyS (splitTypeVCoordEquiv.symm (Pi.single i 1))) j
    have hvec' := congrFun (hmat_vec hx'S hy'S (splitTypeVCoordEquiv.symm (Pi.single i 1))) j
    rw [h] at hvec
    rw [splitTypeVCoordEquiv.apply_symm_apply] at hvec hvec'
    have h1 := hvec.symm.trans hvec'
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, i₁, i₂, AlgHom.coe_id, id_eq,
      AlgEquiv.coe_toAlgHom] using h1
  · intro h
    refine Units.ext (LinearMap.ext fun u ↦ ?_)
    apply splitTypeVCoordEquiv.injective
    rw [hmat_vec hxS hyS, hmat_vec hx'S hy'S, h]

/-- **Theorem 2.1** (`fddaf2.tex:237-261, 1761-1903`): let $E/F$ be a quadratic field extension
with nontrivial automorphism $\sigma$, and let $A = \mathrm{TypeVAlgebra}(E, \sigma)$. For
$x = (a, b), y = (c, d), x' = (a', b'), y' = (c', d') \in A$ such that $R_x, R_y, R_{x'}, R_{y'}$
are invertible, $A(x, y) = A(x', y')$ if and only if one of `(i)`–`(iv)` holds. -/
theorem leftOrbitSubmodule_typeV_eq_iff
    (hE : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    {x y x' y' : TypeVAlgebra E σ}
    (hx : IsUnit (LinearMap.mulRight F x)) (hy : IsUnit (LinearMap.mulRight F y))
    (hx' : IsUnit (LinearMap.mulRight F x')) (hy' : IsUnit (LinearMap.mulRight F y')) :
    leftOrbitSubmodule F x y = leftOrbitSubmodule F x' y' ↔
      (∃ t : Fˣ, x' = (t : F) • x ∧ y' = (t : F) • y) ∨
      (∃ m : Fˣ, x = (m : F) • y ∧ x' = (m : F) • y') ∨
      (x.snd = 0 ∧ y.snd = 0 ∧ x'.snd = 0 ∧ y'.snd = 0 ∧
        ∃ t : Eˣ, x'.fst = (t : E) * x.fst ∧ y'.fst = (t : E) * y.fst) ∨
      (∃ l m t : Eˣ,
        (σ x.fst = (l : E) * x.snd ∧ σ x.snd = (l : E) * x.fst ∧
          σ x'.fst = (l : E) * x'.snd ∧ σ x'.snd = (l : E) * x'.fst) ∧
        (σ y.fst = (m : E) * y.snd ∧ σ y.snd = (m : E) * y.fst ∧
          σ y'.fst = (m : E) * y'.snd ∧ σ y'.snd = (m : E) * y'.fst) ∧
        (y.fst = (t : E) * x.fst ∧ y.snd = (t : E) * x.snd ∧
          y'.fst = (t : E) * x'.fst ∧ y'.snd = (t : E) * x'.snd)) := by
  have hx_ne : x ≠ 0 := by
    rintro rfl
    have h0 : LinearMap.mulRight F (0 : TypeVAlgebra E σ) = 0 := LinearMap.ext fun w ↦ mul_zero w
    rw [h0] at hx
    exact not_isUnit_zero hx
  have hy_ne : y ≠ 0 := by
    rintro rfl
    have h0 : LinearMap.mulRight F (0 : TypeVAlgebra E σ) = 0 := LinearMap.ext fun w ↦ mul_zero w
    rw [h0] at hy
    exact not_isUnit_zero hy
  let i₁ : E →ₐ[F] E := AlgHom.id F E
  let i₂ : E →ₐ[F] E := σ.toAlgHom
  have hstar : ∀ z : E, starCond (i₁ z, i₂ z) :=
    starCond_pair_of_injective i₁ i₂ (fun z ↦ by simp [i₁]) (fun z ↦ by simp [i₂])
  have hunit_mat : ∀ {z : TypeVAlgebra E σ},
      IsUnit (LinearMap.mulRight F z) →
      IsUnit (splitTypeVMat (toSplitTypeV σ i₁ i₂ z).fst (toSplitTypeV σ i₁ i₂ z).snd) := by
    intro z hz
    rw [isUnit_mulRight_typeV_iff hE σ hσ] at hz
    rw [isUnit_splitTypeVMat_iff_det_ne_zero, det_splitTypeVMat]
    convert hz using 1
    simp only [toSplitTypeV_fst, toSplitTypeV_snd, i₁, i₂, AlgHom.coe_id, id_eq,
      AlgEquiv.coe_toAlgHom, quadNorm_def]
    ring
  rw [leftOrbitSubmodule_eq_iff_mulRight_inv F hx hy hx' hy',
    mulRight_inv_eq_iff_mul_inv_eq F hx hy hx' hy',
    mulRight_inv_eq_iff_splitTypeVHMat_eq hE σ hσ hx hy hx' hy',
    splitTypeVMat_inv_mul_eq_iff_symm (hunit_mat hx) (hunit_mat hy) (hunit_mat hx') (hunit_mat hy')
      (hstar x.fst) (hstar x.snd) (hstar y.fst) (hstar y.snd)
      (hstar x'.fst) (hstar x'.snd) (hstar y'.fst) (hstar y'.snd)]
  have hfix_param : ∀ {z z' : E} (hz : z ≠ 0) (u : Eˣ),
      z' = (u : E) * z → σ z' = (u : E) * σ z → ∃ u₀ : Fˣ, algebraMap F E u₀ = (u : E) := by
    intro z z' hz u h1 h2
    have hfix : σ (u : E) = (u : E) := by
      apply mul_right_cancel₀ (show σ z ≠ 0 by simp [hz])
      rw [← map_mul σ, ← h1, h2]
    obtain ⟨u₀, hu₀⟩ := (quadAut_fixed_iff hE σ hσ (u : E)).mp hfix
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hu₀, h0, map_zero])
    exact ⟨Units.mk0 u₀ hu₀_ne, hu₀⟩
  have hcond1 :
      SplitTypeVCond1 (toSplitTypeV σ i₁ i₂ x).fst (toSplitTypeV σ i₁ i₂ x).snd
        (toSplitTypeV σ i₁ i₂ y).fst (toSplitTypeV σ i₁ i₂ y).snd
        (toSplitTypeV σ i₁ i₂ x').fst (toSplitTypeV σ i₁ i₂ x').snd
        (toSplitTypeV σ i₁ i₂ y').fst (toSplitTypeV σ i₁ i₂ y').snd ↔
      ∃ t : Fˣ, x' = (t : F) • x ∧ y' = (t : F) • y := by
    constructor
    · rintro ⟨t, ha', hb', hc', hd'⟩
      have ha1 : x'.fst = (t : E) * x.fst := congrArg Prod.fst ha'
      have ha2 : σ x'.fst = (t : E) * σ x.fst := congrArg Prod.snd ha'
      have hb1 : x'.snd = (t : E) * x.snd := congrArg Prod.fst hb'
      have hb2 : σ x'.snd = (t : E) * σ x.snd := congrArg Prod.snd hb'
      have hc1 : y'.fst = (t : E) * y.fst := congrArg Prod.fst hc'
      have hd1 : y'.snd = (t : E) * y.snd := congrArg Prod.fst hd'
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fˣ, algebraMap F E t₀ = (t : E) := by
        by_cases ha0 : x.fst = 0
        · have hb0 : x.snd ≠ 0 := fun hb0 ↦ hx_ne (TypeVAlgebra.ext ha0 hb0)
          exact hfix_param hb0 t hb1 hb2
        · exact hfix_param ha0 t ha1 ha2
      refine ⟨t₀, ?_, ?_⟩
      · ext <;> simp [Algebra.smul_def, ht₀, ha1, hb1]
      · ext <;> simp [Algebra.smul_def, ht₀, hc1, hd1]
    · rintro ⟨t₀, hx_eq, hy_eq⟩
      refine ⟨Units.map (algebraMap F E).toMonoidHom t₀, ?_, ?_, ?_, ?_⟩
      · ext <;> simp [hx_eq, Algebra.smul_def]
      · ext <;> simp [hx_eq, Algebra.smul_def]
      · ext <;> simp [hy_eq, Algebra.smul_def]
      · ext <;> simp [hy_eq, Algebra.smul_def]
  have hcond2 :
      (∃ m : Eˣ,
        (toSplitTypeV σ i₁ i₂ x).fst = (m : E) • (toSplitTypeV σ i₁ i₂ y).fst ∧
        (toSplitTypeV σ i₁ i₂ x).snd = (m : E) • (toSplitTypeV σ i₁ i₂ y).snd ∧
        (toSplitTypeV σ i₁ i₂ x').fst = (m : E) • (toSplitTypeV σ i₁ i₂ y').fst ∧
        (toSplitTypeV σ i₁ i₂ x').snd = (m : E) • (toSplitTypeV σ i₁ i₂ y').snd) ↔
      ∃ m : Fˣ, x = (m : F) • y ∧ x' = (m : F) • y' := by
    constructor
    · rintro ⟨m, ha, hb, ha', hb'⟩
      have ha1 : x.fst = (m : E) * y.fst := congrArg Prod.fst ha
      have ha2 : σ x.fst = (m : E) * σ y.fst := congrArg Prod.snd ha
      have hb1 : x.snd = (m : E) * y.snd := congrArg Prod.fst hb
      have hb2 : σ x.snd = (m : E) * σ y.snd := congrArg Prod.snd hb
      have ha'1 : x'.fst = (m : E) * y'.fst := congrArg Prod.fst ha'
      have hb'1 : x'.snd = (m : E) * y'.snd := congrArg Prod.fst hb'
      obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fˣ, algebraMap F E m₀ = (m : E) := by
        by_cases hc0 : y.fst = 0
        · have hd0 : y.snd ≠ 0 := fun hd0 ↦ hy_ne (TypeVAlgebra.ext hc0 hd0)
          exact hfix_param hd0 m hb1 hb2
        · exact hfix_param hc0 m ha1 ha2
      refine ⟨m₀, ?_, ?_⟩
      · ext <;> simp [Algebra.smul_def, hm₀, ha1, hb1]
      · ext <;> simp [Algebra.smul_def, hm₀, ha'1, hb'1]
    · rintro ⟨m₀, hx_eq, hx'_eq⟩
      refine ⟨Units.map (algebraMap F E).toMonoidHom m₀, ?_, ?_, ?_, ?_⟩
      · ext <;> simp [hx_eq, Algebra.smul_def]
      · ext <;> simp [hx_eq, Algebra.smul_def]
      · ext <;> simp [hx'_eq, Algebra.smul_def]
      · ext <;> simp [hx'_eq, Algebra.smul_def]
  have hcond3 :
      SplitTypeVCond3 (toSplitTypeV σ i₁ i₂ x).fst (toSplitTypeV σ i₁ i₂ x).snd
        (toSplitTypeV σ i₁ i₂ y).fst (toSplitTypeV σ i₁ i₂ y).snd
        (toSplitTypeV σ i₁ i₂ x').fst (toSplitTypeV σ i₁ i₂ x').snd
        (toSplitTypeV σ i₁ i₂ y').fst (toSplitTypeV σ i₁ i₂ y').snd ↔
      (x.snd = 0 ∧ y.snd = 0 ∧ x'.snd = 0 ∧ y'.snd = 0 ∧
        ∃ t : Eˣ, x'.fst = (t : E) * x.fst ∧ y'.fst = (t : E) * y.fst) := by
    constructor
    · rintro ⟨hb, hb', hd, hd', t₁, t₂, ha'1, hc'1, _, _⟩
      exact ⟨congrArg Prod.fst hb, congrArg Prod.fst hd, congrArg Prod.fst hb',
        congrArg Prod.fst hd', t₁, ha'1, hc'1⟩
    · rintro ⟨hb, hd, hb', hd', t, ha', hc'⟩
      refine ⟨by ext <;> simp [hb], by ext <;> simp [hb'],
        by ext <;> simp [hd], by ext <;> simp [hd'],
        t, Units.map σ.toMonoidHom t, ha', hc', ?_, ?_⟩
      · simp [i₂, ha', map_mul]
      · simp [i₂, hc', map_mul]
  have hcond4 :
      SplitTypeVCond4Symm (toSplitTypeV σ i₁ i₂ x).fst (toSplitTypeV σ i₁ i₂ x).snd
        (toSplitTypeV σ i₁ i₂ y).fst (toSplitTypeV σ i₁ i₂ y).snd
        (toSplitTypeV σ i₁ i₂ x').fst (toSplitTypeV σ i₁ i₂ x').snd
        (toSplitTypeV σ i₁ i₂ y').fst (toSplitTypeV σ i₁ i₂ y').snd ↔
      (∃ l m t : Eˣ,
        (σ x.fst = (l : E) * x.snd ∧ σ x.snd = (l : E) * x.fst ∧
          σ x'.fst = (l : E) * x'.snd ∧ σ x'.snd = (l : E) * x'.fst) ∧
        (σ y.fst = (m : E) * y.snd ∧ σ y.snd = (m : E) * y.fst ∧
          σ y'.fst = (m : E) * y'.snd ∧ σ y'.snd = (m : E) * y'.fst) ∧
        (y.fst = (t : E) * x.fst ∧ y.snd = (t : E) * x.snd ∧
          y'.fst = (t : E) * x'.fst ∧ y'.snd = (t : E) * x'.snd)) := by
    rw [splitTypeVCond4Symm_def]
    constructor
    · rintro ⟨l, m, t₁, _, hab, hcd, ht₁, _⟩
      exact ⟨l, m, t₁, hab, hcd, ht₁⟩
    · rintro ⟨l, m, t, hab, hcd, ht⟩
      refine ⟨l, m, t, Units.map σ.toMonoidHom t, hab, hcd, ht, ?_⟩
      simp [i₂, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, map_mul]
  rw [hcond1, hcond2, hcond3, hcond4]

/-- Remark in Theorem 2.1 (`fddaf2.tex:260`): when $(a, b) \ne (0, 0)$, the parameters
$l, m, t \in E^\times$ in condition `(iv)` satisfy $l t^\sigma = m t$. -/
theorem typeVCond4_mul_eq
    (σ : E ≃ₐ[F] E) {a b c d : E} (hab_ne : a ≠ 0 ∨ b ≠ 0) {l m t : Eˣ}
    (hab : σ a = (l : E) * b ∧ σ b = (l : E) * a)
    (hcd : σ c = (m : E) * d ∧ σ d = (m : E) * c)
    (ht : c = (t : E) * a ∧ d = (t : E) * b) :
    (l : E) * σ (t : E) = (m : E) * (t : E) := by
  rcases hab_ne with ha | hb
  · have h1 : ((l : E) * σ (t : E)) * a = ((m : E) * (t : E)) * a := by
      calc ((l : E) * σ (t : E)) * a
          = σ (t : E) * ((l : E) * a) := by ring
        _ = σ (t : E) * σ b := by rw [hab.2]
        _ = σ ((t : E) * b) := (map_mul σ _ _).symm
        _ = σ d := by rw [ht.2]
        _ = (m : E) * c := hcd.2
        _ = ((m : E) * (t : E)) * a := by rw [ht.1]; ring
    exact mul_right_cancel₀ ha h1
  · have h1 : ((l : E) * σ (t : E)) * b = ((m : E) * (t : E)) * b := by
      calc ((l : E) * σ (t : E)) * b
          = σ (t : E) * ((l : E) * b) := by ring
        _ = σ (t : E) * σ a := by rw [hab.1]
        _ = σ ((t : E) * a) := (map_mul σ _ _).symm
        _ = σ c := by rw [ht.1]
        _ = (m : E) * d := hcd.1
        _ = ((m : E) * (t : E)) * b := by rw [ht.2]; ring
    exact mul_right_cancel₀ hb h1

/-- **Introduction Theorem 1** (`fddaf2.tex:75-97`): specialization of Theorem 2.1 to
$F = \mathbf{F}_2$, $E = \mathbf{F}_4$, and $\sigma(a) = a^2$. -/
theorem leftOrbitSubmodule_typeV_f4_eq_iff
    {x y x' y' : TypeVAlgebra (GaloisField 2 2) (GaloisField.quadraticFrobeniusAlgEquiv 2)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x' ≠ 0) (hy' : y' ≠ 0) :
    leftOrbitSubmodule (ZMod 2) x y = leftOrbitSubmodule (ZMod 2) x' y' ↔
      (x = y ∧ x' = y') ∨
      (x = x' ∧ y = y') ∨
      (x.snd = 0 ∧ y.snd = 0 ∧ x'.snd = 0 ∧ y'.snd = 0 ∧
        ∃ k : (GaloisField 2 2)ˣ,
          y.fst = (k : GaloisField 2 2) * x.fst ∧
          y'.fst = (k : GaloisField 2 2) * x'.fst) ∨
      (∃ l m t : (GaloisField 2 2)ˣ,
        (GaloisField.quadraticFrobeniusAlgEquiv 2 x.fst = (l : GaloisField 2 2) * x.snd ∧
          GaloisField.quadraticFrobeniusAlgEquiv 2 x.snd = (l : GaloisField 2 2) * x.fst ∧
          GaloisField.quadraticFrobeniusAlgEquiv 2 x'.fst = (l : GaloisField 2 2) * x'.snd ∧
          GaloisField.quadraticFrobeniusAlgEquiv 2 x'.snd = (l : GaloisField 2 2) * x'.fst) ∧
        (GaloisField.quadraticFrobeniusAlgEquiv 2 y.fst = (m : GaloisField 2 2) * y.snd ∧
          GaloisField.quadraticFrobeniusAlgEquiv 2 y.snd = (m : GaloisField 2 2) * y.fst ∧
          GaloisField.quadraticFrobeniusAlgEquiv 2 y'.fst = (m : GaloisField 2 2) * y'.snd ∧
          GaloisField.quadraticFrobeniusAlgEquiv 2 y'.snd = (m : GaloisField 2 2) * y'.fst) ∧
        (y.fst = (t : GaloisField 2 2) * x.fst ∧
          y.snd = (t : GaloisField 2 2) * x.snd ∧
          y'.fst = (t : GaloisField 2 2) * x'.fst ∧
          y'.snd = (t : GaloisField 2 2) * x'.snd)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv := TypeVAlgebra.isDivisionRing_f4
  rw [leftOrbitSubmodule_typeV_eq_iff (GaloisField.finrank 2 (by decide))
    (GaloisField.quadraticFrobeniusAlgEquiv 2)
    (GaloisField.quadraticFrobeniusAlgEquiv_ne_one 2)
    ((Module.End.isUnit_iff _).mpr (hdiv.bijective_mul_right x hx))
    ((Module.End.isUnit_iff _).mpr (hdiv.bijective_mul_right y hy))
    ((Module.End.isUnit_iff _).mpr (hdiv.bijective_mul_right x' hx'))
    ((Module.End.isUnit_iff _).mpr (hdiv.bijective_mul_right y' hy'))]
  have hunit_zmod2 : ∀ u : (ZMod 2)ˣ, u = 1 := by
    intro u
    fin_cases u
    rfl
  have h1 : (∃ t : (ZMod 2)ˣ, x' = (t : ZMod 2) • x ∧ y' = (t : ZMod 2) • y) ↔
      (x = x' ∧ y = y') := by
    constructor
    · rintro ⟨t, ht1, ht2⟩
      rw [hunit_zmod2 t, Units.val_one, one_smul] at ht1 ht2
      exact ⟨ht1.symm, ht2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨1, by simp, by simp⟩
  have h2 : (∃ m : (ZMod 2)ˣ, x = (m : ZMod 2) • y ∧ x' = (m : ZMod 2) • y') ↔
      (x = y ∧ x' = y') := by
    constructor
    · rintro ⟨m, hm1, hm2⟩
      rw [hunit_zmod2 m, Units.val_one, one_smul] at hm1 hm2
      exact ⟨hm1, hm2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨1, by simp, by simp⟩
  have h3 :
      (x.snd = 0 ∧ y.snd = 0 ∧ x'.snd = 0 ∧ y'.snd = 0 ∧
        ∃ t : (GaloisField 2 2)ˣ,
          x'.fst = (t : GaloisField 2 2) * x.fst ∧
          y'.fst = (t : GaloisField 2 2) * y.fst) ↔
      (x.snd = 0 ∧ y.snd = 0 ∧ x'.snd = 0 ∧ y'.snd = 0 ∧
        ∃ k : (GaloisField 2 2)ˣ,
          y.fst = (k : GaloisField 2 2) * x.fst ∧
          y'.fst = (k : GaloisField 2 2) * x'.fst) := by
    refine and_congr_right fun hxb ↦ and_congr_right fun hyb ↦
      and_congr_right fun hx'b ↦ and_congr_right fun _ ↦ ?_
    have hx0 : x.fst ≠ 0 := fun h0 ↦ hx (TypeVAlgebra.ext h0 hxb)
    have hy0 : y.fst ≠ 0 := fun h0 ↦ hy (TypeVAlgebra.ext h0 hyb)
    have hx'0 : x'.fst ≠ 0 := fun h0 ↦ hx' (TypeVAlgebra.ext h0 hx'b)
    constructor
    · rintro ⟨t, hxt, hyt⟩
      refine ⟨Units.mk0 y.fst hy0 * (Units.mk0 x.fst hx0)⁻¹, ?_, ?_⟩
      · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
          inv_mul_cancel_right₀ hx0 _]
      · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, hxt, hyt]
        field_simp [hx0, t.ne_zero]
    · rintro ⟨k, hyk, hy'k⟩
      refine ⟨Units.mk0 x'.fst hx'0 * (Units.mk0 x.fst hx0)⁻¹, ?_, ?_⟩
      · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
          inv_mul_cancel_right₀ hx0 _]
      · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, hyk, hy'k]
        field_simp [hx0]
  refine ⟨?_, ?_⟩
  · rintro (c1 | c2 | c3 | c4)
    · exact Or.inr (Or.inl (h1.mp c1))
    · exact Or.inl (h2.mp c2)
    · exact Or.inr (Or.inr (Or.inl (h3.mp c3)))
    · exact Or.inr (Or.inr (Or.inr c4))
  · rintro (c2 | c1 | c3 | c4)
    · exact Or.inr (Or.inl (h2.mpr c2))
    · exact Or.inl (h1.mpr c1)
    · exact Or.inr (Or.inr (Or.inl (h3.mpr c3)))
    · exact Or.inr (Or.inr (Or.inr c4))

end Section5Descent

end Papers.arxiv_2607_20932
