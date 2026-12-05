module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caden Young, "Sharp Exponential Asymptotics
   for Normal Sign Matrices", arXiv:2607.15294, https://arxiv.org/abs/2607.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15294.RationalCanonicalModel
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Rational Canonical Classification over `𝔽₂`

This module formalizes the rational canonical classification and similarity characterization of
`n × n` matrices over `𝔽₂` under standard Lean axioms (`arXiv:2607.15294`):

* Isomorphisms `matrixCentralizerEquivEnd` and `glCentralizerEquivAut` identifying matrix and
  `GL_n(𝔽₂)` centralizers of `T` with `𝔽₂[X]`-module endomorphisms and automorphisms of
  `Module.AEval' (Matrix.toLin' T)`.
* `GL_n(𝔽₂)`-similarity characterization `aevalEquiv_iff_exists_gl_conj` and
  `hasRationalCanonicalType_iff_exists_gl_conj`.
* Existence and uniqueness of rational canonical types over `𝔽₂`
  (`hasRationalCanonicalType_unique`, `exists_hasRationalCanonicalType`,
  `existsUnique_hasRationalCanonicalType`, `rationalCanonicalTypeOf`).

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Subsection 5.1 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open Polynomial
open scoped Matrix DirectSum

/-! ## Centralizer intertwiners and rational canonical classification over `𝔽₂` -/

private abbrev PrimQuot (φ : MonicIrreducibleF2) (a : ℕ) : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))

private noncomputable abbrev powSmul (W : Type*) [AddCommGroup W] [Module (ZMod 2) W]
    [Module (Polynomial (ZMod 2)) W] [IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) W]
    (φ : MonicIrreducibleF2) (k : ℕ) : W →ₗ[ZMod 2] W :=
  Algebra.lsmul (ZMod 2) (ZMod 2) W (φ.1 ^ k)

private noncomputable def intertwinerToAEvalHom {n : ℕ} {T₁ T₂ Z : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hZ : Z * T₁ = T₂ * Z) :
    Module.AEval' (Matrix.toLin' T₁) →ₗ[Polynomial (ZMod 2)] Module.AEval' (Matrix.toLin' T₂) :=
  LinearMap.ofAEval (Matrix.toLin' T₁)
    ((Module.AEval'.of (Matrix.toLin' T₂)).toLinearMap ∘ₗ Matrix.toLin' Z)
    fun v ↦ by
      change (Module.AEval'.of (Matrix.toLin' T₂)) (Z *ᵥ (T₁ *ᵥ v)) =
        (X : Polynomial (ZMod 2)) • (Module.AEval'.of (Matrix.toLin' T₂)) (Z *ᵥ v)
      rw [Matrix.mulVec_mulVec, hZ, ← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply,
        ← Module.AEval'.X_smul_of]

private noncomputable def aevalHomToMatrix {n : ℕ} {T₁ T₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (φ : Module.AEval' (Matrix.toLin' T₁) →ₗ[Polynomial (ZMod 2)]
      Module.AEval' (Matrix.toLin' T₂)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  LinearMap.toMatrix' ((Module.AEval'.of (Matrix.toLin' T₂)).symm.toLinearMap ∘ₗ
    φ.restrictScalars (ZMod 2) ∘ₗ (Module.AEval'.of (Matrix.toLin' T₁)).toLinearMap)

private theorem aevalHomToMatrix_intertwines {n : ℕ} {T₁ T₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (φ : Module.AEval' (Matrix.toLin' T₁) →ₗ[Polynomial (ZMod 2)]
      Module.AEval' (Matrix.toLin' T₂)) :
    aevalHomToMatrix φ * T₁ = T₂ * aevalHomToMatrix φ := by
  apply Matrix.toLin'.injective
  ext v
  simp only [aevalHomToMatrix, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.restrictScalars_apply, ← Module.AEval'.X_smul_of, map_smul,
    Module.AEval'.of_symm_X_smul]

private theorem aevalHomToMatrix_intertwinerToAEvalHom {n : ℕ}
    {T₁ T₂ Z : Matrix (Fin n) (Fin n) (ZMod 2)} (hZ : Z * T₁ = T₂ * Z) :
    aevalHomToMatrix (intertwinerToAEvalHom hZ) = Z := by
  apply Matrix.toLin'.injective
  ext v
  simp [aevalHomToMatrix, intertwinerToAEvalHom, LinearMap.ofAEval]

private theorem intertwinerToAEvalHom_aevalHomToMatrix {n : ℕ}
    {T₁ T₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (φ : Module.AEval' (Matrix.toLin' T₁) →ₗ[Polynomial (ZMod 2)]
      Module.AEval' (Matrix.toLin' T₂)) :
    intertwinerToAEvalHom (aevalHomToMatrix_intertwines φ) = φ := by
  ext m
  simp [intertwinerToAEvalHom, aevalHomToMatrix, LinearMap.ofAEval]

private theorem intertwinerToAEvalHom_comp {n : ℕ}
    {T₁ T₂ T₃ Z₁ Z₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hZ₁ : Z₁ * T₂ = T₃ * Z₁) (hZ₂ : Z₂ * T₁ = T₂ * Z₂) :
    (intertwinerToAEvalHom hZ₁).comp (intertwinerToAEvalHom hZ₂) =
      intertwinerToAEvalHom (show (Z₁ * Z₂) * T₁ = T₃ * (Z₁ * Z₂) by
        rw [mul_assoc, hZ₂, ← mul_assoc, hZ₁, mul_assoc]) := by
  ext m
  simp [intertwinerToAEvalHom, LinearMap.ofAEval, Matrix.mulVec_mulVec]

private theorem intertwinerToAEvalHom_one {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    intertwinerToAEvalHom (show (1 : Matrix (Fin n) (Fin n) (ZMod 2)) * T = T * 1 by simp) =
      LinearMap.id := by
  ext m
  simp [intertwinerToAEvalHom, LinearMap.ofAEval]

/-- `𝔽₂`-linear isomorphism between `matrixCentralizerSubmodule T` and the `𝔽₂[X]`-endomorphism
algebra of `Module.AEval' (Matrix.toLin' T)`. -/
noncomputable def matrixCentralizerEquivEnd {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matrixCentralizerSubmodule T ≃ₗ[ZMod 2]
      (Module.AEval' (Matrix.toLin' T) →ₗ[Polynomial (ZMod 2)]
        Module.AEval' (Matrix.toLin' T)) where
  toFun Z := intertwinerToAEvalHom (mem_matrixCentralizerSubmodule_iff.mp Z.2)
  invFun φ := ⟨aevalHomToMatrix φ,
    mem_matrixCentralizerSubmodule_iff.mpr (aevalHomToMatrix_intertwines φ)⟩
  left_inv Z := Subtype.ext
    (aevalHomToMatrix_intertwinerToAEvalHom (mem_matrixCentralizerSubmodule_iff.mp Z.2))
  right_inv φ := intertwinerToAEvalHom_aevalHomToMatrix φ
  map_add' _ _ := by ext m; simp [intertwinerToAEvalHom, LinearMap.ofAEval]
  map_smul' _ _ := by ext m; simp [intertwinerToAEvalHom, LinearMap.ofAEval]

/-- Group isomorphism between `glCentralizer T` and the `𝔽₂[X]`-automorphism group of
`Module.AEval' (Matrix.toLin' T)`. -/
noncomputable def glCentralizerEquivAut {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    glCentralizer T ≃*
      (Module.AEval' (Matrix.toLin' T) ≃ₗ[Polynomial (ZMod 2)]
        Module.AEval' (Matrix.toLin' T)) where
  toFun g := LinearEquiv.ofLinearMap
    (intertwinerToAEvalHom (mem_glCentralizer_iff.mp g.2))
    (intertwinerToAEvalHom (mem_glCentralizer_iff.mp ((glCentralizer T).inv_mem g.2)))
    (by
      refine (intertwinerToAEvalHom_comp _ _).trans ?_
      convert intertwinerToAEvalHom_one T
      exact Units.mul_inv g.1)
    (by
      refine (intertwinerToAEvalHom_comp _ _).trans ?_
      convert intertwinerToAEvalHom_one T
      exact Units.inv_mul g.1)
  invFun e :=
    ⟨⟨aevalHomToMatrix e.toLinearMap, aevalHomToMatrix e.symm.toLinearMap,
      Matrix.toLin'.injective (by ext v; simp [aevalHomToMatrix, Matrix.toLin'_mul]),
      Matrix.toLin'.injective (by ext v; simp [aevalHomToMatrix, Matrix.toLin'_mul])⟩,
      mem_glCentralizer_iff.mpr (aevalHomToMatrix_intertwines e.toLinearMap)⟩
  left_inv g := by
    ext1; ext1
    exact aevalHomToMatrix_intertwinerToAEvalHom (mem_glCentralizer_iff.mp g.2)
  right_inv e := by
    ext m
    exact DFunLike.congr_fun (intertwinerToAEvalHom_aevalHomToMatrix e.toLinearMap) m
  map_mul' g₁ g₂ := by
    ext m
    exact DFunLike.congr_fun
      (intertwinerToAEvalHom_comp
        (mem_glCentralizer_iff.mp g₁.2) (mem_glCentralizer_iff.mp g₂.2)).symm m

/-- Two matrices `T, T' ∈ M_n(𝔽₂)` induce isomorphic `𝔽₂[X]`-modules iff `T'` is `GL_n(𝔽₂)`-similar
to `T`. -/
theorem aevalEquiv_iff_exists_gl_conj {n : ℕ} {T T' : Matrix (Fin n) (Fin n) (ZMod 2)} :
    Nonempty
        (Module.AEval' (Matrix.toLin' T') ≃ₗ[Polynomial (ZMod 2)]
          Module.AEval' (Matrix.toLin' T)) ↔
      ∃ g : GL (Fin n) (ZMod 2),
        (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
          (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) = T' := by
  constructor
  · rintro ⟨e⟩
    have hZW : aevalHomToMatrix e.toLinearMap * aevalHomToMatrix e.symm.toLinearMap = 1 :=
      Matrix.toLin'.injective (by ext v; simp [aevalHomToMatrix, Matrix.toLin'_mul])
    have hWZ : aevalHomToMatrix e.symm.toLinearMap * aevalHomToMatrix e.toLinearMap = 1 :=
      Matrix.toLin'.injective (by ext v; simp [aevalHomToMatrix, Matrix.toLin'_mul])
    refine ⟨⟨aevalHomToMatrix e.toLinearMap, aevalHomToMatrix e.symm.toLinearMap, hZW, hWZ⟩, ?_⟩
    change aevalHomToMatrix e.symm.toLinearMap * T * aevalHomToMatrix e.toLinearMap = T'
    rw [mul_assoc, ← aevalHomToMatrix_intertwines e.toLinearMap, ← mul_assoc, hWZ, one_mul]
  · rintro ⟨g, rfl⟩
    have hZ : (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) *
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T * (↑g : Matrix (Fin n) (Fin n) (ZMod 2))) =
        T * (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp [← mul_assoc]
    have hW : (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T =
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T * (↑g : Matrix (Fin n) (Fin n) (ZMod 2))) *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp [mul_assoc]
    refine ⟨LinearEquiv.ofLinearMap (intertwinerToAEvalHom hZ) (intertwinerToAEvalHom hW) ?_ ?_⟩
    · refine (intertwinerToAEvalHom_comp hZ hW).trans ?_
      convert intertwinerToAEvalHom_one T
      exact Units.mul_inv g
    · refine (intertwinerToAEvalHom_comp hW hZ).trans ?_
      convert intertwinerToAEvalHom_one
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T * (↑g : Matrix (Fin n) (Fin n) (ZMod 2)))
      exact Units.inv_mul g

/-- Matrices of a fixed rational canonical type `Λ` form a single `GL_n(𝔽₂)`-similarity class. -/
theorem hasRationalCanonicalType_iff_exists_gl_conj {n : ℕ}
    {T T' : Matrix (Fin n) (Fin n) (ZMod 2)} {Λ : RationalCanonicalType n}
    (hT : HasRationalCanonicalType T Λ) :
    HasRationalCanonicalType T' Λ ↔
      ∃ g : GL (Fin n) (ZMod 2),
        (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T *
          (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) = T' := by
  rcases hasRationalCanonicalType_iff.mp hT with ⟨eT⟩
  rw [hasRationalCanonicalType_iff, ← aevalEquiv_iff_exists_gl_conj]
  exact ⟨fun ⟨eT'⟩ ↦ ⟨eT'.trans eT.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans eT⟩⟩

/-- The `𝔽₂`-dimension of the `φ^k`-torsion submodule of `𝔽₂[X] / (ψ^a)` equals
`deg(φ) * min(k, a)` when `ψ = φ`, and `0` when `ψ ≠ φ`. -/
theorem finrank_ker_pow_smul_quotient (φ ψ : MonicIrreducibleF2) (k a : ℕ) :
    Module.finrank (ZMod 2)
      (LinearMap.ker
        (Algebra.lsmul (ZMod 2) (ZMod 2)
          (Polynomial (ZMod 2) ⧸ Ideal.span ({ψ.1 ^ a} : Set (Polynomial (ZMod 2))))
          (φ.1 ^ k))) =
      if ψ = φ then φ.1.natDegree * min k a else 0 := by
  have hfin : Module.Finite (ZMod 2) (PrimQuot ψ a) :=
    moduleFinite_quotient_span_of_ne_zero (pow_ne_zero a ψ.ne_zero)
  rcases eq_or_ne φ ψ with rfl | hne
  · simp only [↓reduceIte]
    rcases le_total k a with hka | hak
    · rw [min_eq_left hka]
      let Ik : Ideal (Polynomial (ZMod 2)) := Ideal.span {φ.1 ^ k}
      let Ia : Ideal (Polynomial (ZMod 2)) := Ideal.span {φ.1 ^ a}
      let α : PrimQuot φ k →ₗ[Polynomial (ZMod 2)] PrimQuot φ a :=
        Submodule.liftQ Ik
          (Submodule.mkQ Ia ∘ₗ LinearMap.mulLeft (Polynomial (ZMod 2)) (φ.1 ^ (a - k)))
          fun p hp ↦ by
            rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
            rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
            exact ⟨q, by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hka]⟩
      have hinj : Function.Injective (α.restrictScalars (ZMod 2)) := by
        intro x y hxy
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        have h0 : α (Ideal.Quotient.mk Ik (p - q)) = 0 := by
          rw [map_sub, map_sub, sub_eq_zero]
          exact hxy
        have hdvd : φ.1 ^ a ∣ φ.1 ^ (a - k) * (p - q) :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        have hpow : φ.1 ^ a = φ.1 ^ (a - k) * φ.1 ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hka]
        rw [hpow, mul_dvd_mul_iff_left (pow_ne_zero _ φ.ne_zero)] at hdvd
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)
      have hrange :
          LinearMap.range (α.restrictScalars (ZMod 2)) =
            LinearMap.ker (powSmul (PrimQuot φ a) φ k) := by
        ext x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.mem_range, LinearMap.mem_ker, Algebra.lsmul_coe,
          LinearMap.restrictScalars_apply]
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [← hy]
          change Ideal.Quotient.mk Ia (φ.1 ^ k * (φ.1 ^ (a - k) * p)) = 0
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hka,
            Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact dvd_mul_right _ _
        · intro hq
          have hdvd : φ.1 ^ a ∣ φ.1 ^ k * q :=
            Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
          have hpow : φ.1 ^ a = φ.1 ^ k * φ.1 ^ (a - k) := by
            rw [← pow_add, Nat.add_sub_of_le hka]
          rw [hpow, mul_dvd_mul_iff_left (pow_ne_zero _ φ.ne_zero)] at hdvd
          rcases hdvd with ⟨p, rfl⟩
          exact ⟨Ideal.Quotient.mk Ik p, rfl⟩
      have hker :=
        ((LinearEquiv.ofInjective (α.restrictScalars (ZMod 2)) hinj).trans
          (LinearEquiv.ofEq _ _ hrange)).symm
      rw [hker.finrank_eq, finrank_quotient_span_monic_pow]
    · rw [min_eq_right hak]
      have htop : LinearMap.ker (powSmul (PrimQuot φ a) φ k) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk _ (φ.1 ^ k * q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (pow_dvd_pow φ.1 hak).trans (dvd_mul_right _ _)
      rw [htop, finrank_top, finrank_quotient_span_monic_pow]
  · simp only [hne.symm, ↓reduceIte]
    have hbot : LinearMap.ker (powSmul (PrimQuot ψ a) φ k) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (φ.1 ^ k * q) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact (MonicIrreducibleF2.isCoprime_pow_of_ne hne.symm a k).dvd_of_dvd_mul_left hx
    rw [hbot, finrank_bot]

private theorem finrank_ker_pow_smul_rationalCanonicalModel {n : ℕ}
    (Λ : RationalCanonicalType n) (φ : MonicIrreducibleF2) (k : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker (powSmul (RationalCanonicalModel Λ) φ k)) =
      φ.1.natDegree * ((Λ.partition φ).parts.map (min k)).sum := by
  have hfin : ∀ (ψ : Λ.partSize.support) (i : Fin (Λ.sortedParts ψ.1).length),
      Module.Finite (ZMod 2) (PrimQuot ψ.1 (Λ.sortedParts ψ.1)[i]) :=
    fun ψ _ ↦ moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ ψ.1.ne_zero)
  let eKer : LinearMap.ker (powSmul (RationalCanonicalModel Λ) φ k) ≃ₗ[ZMod 2]
      ∀ (ψ : Λ.partSize.support) (i : Fin (Λ.sortedParts ψ.1).length),
        LinearMap.ker (powSmul (PrimQuot ψ.1 (Λ.sortedParts ψ.1)[i]) φ k) :=
    { toFun := fun x ψ i ↦ ⟨x.1 ψ i, congr_fun (congr_fun x.2 ψ) i⟩
      invFun := fun y ↦ ⟨fun ψ i ↦ (y ψ i).1, by ext ψ i; exact (y ψ i).2⟩
      left_inv := fun _ ↦ by ext ψ i; rfl
      right_inv := fun _ ↦ by ext ψ i; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [eKer.finrank_eq, Module.finrank_pi_fintype]
  have hψ : ∀ ψ : Λ.partSize.support,
      Module.finrank (ZMod 2) (∀ i : Fin (Λ.sortedParts ψ.1).length,
        LinearMap.ker (powSmul (PrimQuot ψ.1 (Λ.sortedParts ψ.1)[i]) φ k)) =
      if ψ.1 = φ then φ.1.natDegree * ((Λ.partition φ).parts.map (min k)).sum else 0 := by
    intro ψ
    rw [Module.finrank_pi_fintype]
    simp_rw [finrank_ker_pow_smul_quotient]
    split_ifs with h
    · subst h
      rw [← Finset.mul_sum]
      congr 1
      rw [← Λ.ofList_sortedParts ψ.1, Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
    · simp
  simp_rw [hψ]
  by_cases hmem : φ ∈ Λ.partSize.support
  · rw [Finset.sum_eq_single (⟨φ, hmem⟩ : Λ.partSize.support)]
    · simp
    · intro ψ _ hne
      simp [show ψ.1 ≠ φ from fun h ↦ hne (Subtype.ext h)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [Λ.parts_eq_zero_of_notMem_support hmem]
    · intro ψ _
      simp [show ψ.1 ≠ φ from fun h ↦ hmem (h ▸ ψ.2)]

/-- Uniqueness of rational canonical types: if `T` has both type `Λ₁` and type `Λ₂`, then
`Λ₁ = Λ₂`. -/
theorem hasRationalCanonicalType_unique {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ₁ Λ₂ : RationalCanonicalType n}
    (h₁ : HasRationalCanonicalType T Λ₁) (h₂ : HasRationalCanonicalType T Λ₂) :
    Λ₁ = Λ₂ := by
  rcases hasRationalCanonicalType_iff.mp h₁ with ⟨e₁⟩
  rcases hasRationalCanonicalType_iff.mp h₂ with ⟨e₂⟩
  let e := e₁.symm.trans e₂
  have hmin : ∀ (φ : MonicIrreducibleF2) (k : ℕ),
      ((Λ₁.partition φ).parts.map (min k)).sum =
        ((Λ₂.partition φ).parts.map (min k)).sum := by
    intro φ k
    let eK : LinearMap.ker (powSmul (RationalCanonicalModel Λ₁) φ k) ≃ₗ[ZMod 2]
        LinearMap.ker (powSmul (RationalCanonicalModel Λ₂) φ k) :=
      { toFun := fun x ↦ ⟨e x.1, by
          have hx : (φ.1 ^ k) • x.1 = 0 := x.2
          simp only [LinearMap.mem_ker, Algebra.lsmul_coe, ← e.map_smul, hx, map_zero]⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          have hy : (φ.1 ^ k) • y.1 = 0 := y.2
          simp only [LinearMap.mem_ker, Algebra.lsmul_coe, ← e.symm.map_smul, hy, map_zero]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun c x ↦
          Subtype.ext ((e.toLinearMap.restrictScalars (ZMod 2)).map_smul c x.1) }
    have heq := eK.finrank_eq
    rw [finrank_ker_pow_smul_rationalCanonicalModel,
      finrank_ker_pow_smul_rationalCanonicalModel] at heq
    exact Nat.eq_of_mul_eq_mul_left φ.natDegree_pos heq
  have hsum_id : ∀ {m : ℕ} (p : m.Partition) {k : ℕ}, m ≤ k →
      (p.parts.map (min k)).sum = m := by
    intro m p k hmk
    conv_rhs => rw [← p.parts_sum, ← Multiset.map_id' p.parts]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦
      min_eq_right ((Multiset.le_sum_of_mem ha).trans (p.parts_sum.le.trans hmk)))
  have hsize : Λ₁.partSize = Λ₂.partSize := by
    ext φ
    let k := max (Λ₁.partSize φ) (Λ₂.partSize φ)
    rw [← hsum_id (Λ₁.partition φ) (le_max_left _ _),
      ← hsum_id (Λ₂.partition φ) (le_max_right _ _), hmin φ k]
  cases Λ₁ with
  | mk s₁ p₁ hs₁ =>
    cases Λ₂ with
    | mk s₂ p₂ hs₂ =>
      dsimp at hsize
      subst hsize
      ext φ : 2
      dsimp
      have hdom₁₂ : (p₁ φ).Dominates (p₂ φ) :=
        Nat.Partition.dominates_iff_forall_sum_map_min_le.mpr fun k ↦ (hmin φ k).le
      have hdom₂₁ : (p₂ φ).Dominates (p₁ φ) :=
        Nat.Partition.dominates_iff_forall_sum_map_min_le.mpr fun k ↦ (hmin φ k).ge
      rw [hdom₁₂.antisymm hdom₂₁]

private theorem exists_fin_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[σ i] = l₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons _ l₁ l₂ _ ih =>
    rcases ih with ⟨σ, hσ⟩
    refine ⟨(finSuccEquiv l₁.length).trans
      ((Equiv.optionCongr σ).trans (finSuccEquiv l₂.length).symm), fun i ↦ ?_⟩
    refine Fin.cases (by simp) (fun j ↦ by simpa using hσ j) i
  | @swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)), fun i ↦ ?_⟩
    refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun k ↦ ?_) j) i
    have h0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
    have h1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) :=
      Fin.succ_inj.not.mpr (Fin.succ_ne_zero _)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, hσ₁⟩
    rcases ih₂ with ⟨σ₂, hσ₂⟩
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₂ (σ₁ i)).trans (hσ₁ i)⟩

private theorem exists_model_equiv_of_parts {n : ℕ} (ι' : Type*) [Fintype ι']
    (φ_fn : ι' → MonicIrreducibleF2) (e' : ι' → ℕ) (Λ : RationalCanonicalType n)
    (hperm_fn : ∀ (φ : Λ.partSize.support)
      (e₀ : Fin (Fintype.card {j : ι' // φ_fn j = φ.1}) ≃ {j : ι' // φ_fn j = φ.1}),
      (List.ofFn fun k ↦ e' (e₀ k).1).Perm (Λ.sortedParts φ.1))
    (hmem_support_iff : ∀ φ, φ ∈ Λ.partSize.support ↔ ∃ j : ι', φ_fn j = φ) :
    Nonempty ((∀ j : ι', PrimQuot (φ_fn j) (e' j)) ≃ₗ[Polynomial (ZMod 2)]
      RationalCanonicalModel Λ) := by
  classical
  have hbij : ∀ φ : Λ.partSize.support,
      ∃ τ : {j : ι' // φ_fn j = φ.1} ≃ Fin (Λ.sortedParts φ.1).length,
        ∀ x : {j : ι' // φ_fn j = φ.1}, (Λ.sortedParts φ.1)[τ x] = e' x.1 := by
    intro φ
    let γ := {j : ι' // φ_fn j = φ.1}
    let e₀ := (Fintype.equivFin γ).symm
    let L₁ := List.ofFn fun k : Fin (Fintype.card γ) ↦ e' (e₀ k).1
    rcases exists_fin_equiv_of_perm (hperm_fn φ e₀) with ⟨σ, hσ⟩
    let e₁ : γ ≃ Fin L₁.length := (Fintype.equivFin γ).trans (finCongr List.length_ofFn.symm)
    exact ⟨e₁.trans σ, fun x ↦ (hσ (e₁ x)).trans (by simp [L₁, e₁, e₀])⟩
  choose τ hτ using hbij
  have hFib : Nonempty ((∀ j : ι', PrimQuot (φ_fn j) (e' j)) ≃ₗ[Polynomial (ZMod 2)]
      ∀ (φ : MonicIrreducibleF2) (x : {j : ι' // φ_fn j = φ}), PrimQuot (φ_fn x.1) (e' x.1)) :=
    ⟨(LinearEquiv.piCongrLeft (Polynomial (ZMod 2))
      (fun j : ι' ↦ PrimQuot (φ_fn j) (e' j)) (Equiv.sigmaFiberEquiv φ_fn)).symm.trans
      (LinearEquiv.piCurry (Polynomial (ZMod 2))
        fun (φ : MonicIrreducibleF2) (x : {j : ι' // φ_fn j = φ}) ↦
          PrimQuot (φ_fn x.1) (e' x.1))⟩
  have hSupp : Nonempty ((∀ (φ : MonicIrreducibleF2) (x : {j : ι' // φ_fn j = φ}),
        PrimQuot (φ_fn x.1) (e' x.1)) ≃ₗ[Polynomial (ZMod 2)]
      ∀ (φ : Λ.partSize.support) (x : {j : ι' // φ_fn j = φ.1}),
        PrimQuot (φ_fn x.1) (e' x.1)) :=
    ⟨{ toFun := fun f φ x ↦ f φ.1 x
       invFun := fun g φ x ↦ g ⟨φ, (hmem_support_iff φ).mpr ⟨x.1, x.2⟩⟩ x
       left_inv := fun _ ↦ by ext φ x; rfl
       right_inv := fun _ ↦ by ext ⟨φ, _⟩ x; rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl }⟩
  have hSort : Nonempty ((∀ (φ : Λ.partSize.support) (x : {j : ι' // φ_fn j = φ.1}),
        PrimQuot (φ_fn x.1) (e' x.1)) ≃ₗ[Polynomial (ZMod 2)]
      RationalCanonicalModel Λ) :=
    ⟨LinearEquiv.piCongrRight fun φ ↦
      have heq_span : ∀ x : {j : ι' // φ_fn j = φ.1},
          Ideal.span ({(φ_fn x.1).1 ^ e' x.1} : Set (Polynomial (ZMod 2))) =
            Ideal.span ({φ.1.1 ^ (Λ.sortedParts φ.1)[τ φ x]} : Set (Polynomial (ZMod 2))) :=
        fun x ↦ by rw [x.2, hτ φ x]
      (LinearEquiv.piCongrRight fun x ↦ Submodule.quotEquivOfEq _ _ (heq_span x)).trans
        (LinearEquiv.piCongrLeft (Polynomial (ZMod 2))
          (fun i : Fin (Λ.sortedParts φ.1).length ↦ PrimQuot φ.1 (Λ.sortedParts φ.1)[i])
          (τ φ))⟩
  rcases hFib with ⟨eFib⟩
  rcases hSupp with ⟨eSupp⟩
  rcases hSort with ⟨eSort⟩
  exact ⟨(eFib.trans eSupp).trans eSort⟩

private theorem exists_type_of_indexed {n : ℕ} (ι' : Type*) [Fintype ι']
    (φ_fn : ι' → MonicIrreducibleF2) (e' : ι' → ℕ) (he' : ∀ j : ι', 0 < e' j)
    (hrank : n = ∑ j : ι', (φ_fn j).1.natDegree * e' j) :
    ∃ Λ : RationalCanonicalType n,
      Nonempty ((∀ j : ι', PrimQuot (φ_fn j) (e' j)) ≃ₗ[Polynomial (ZMod 2)]
        RationalCanonicalModel Λ) := by
  classical
  let partsOf : MonicIrreducibleF2 → Multiset ℕ := fun φ ↦
    (Finset.univ.filter fun j : ι' ↦ φ_fn j = φ).val.map e'
  have hparts_pos : ∀ (φ : MonicIrreducibleF2) {a : ℕ}, a ∈ partsOf φ → 0 < a := by
    intro φ a ha
    rcases Multiset.mem_map.mp ha with ⟨j, -, rfl⟩
    exact he' j
  have hsupp : ∀ φ, (partsOf φ).sum ≠ 0 → φ ∈ Finset.univ.image φ_fn := by
    intro φ hne
    have hne' : (Finset.univ.filter fun j : ι' ↦ φ_fn j = φ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      dsimp only [partsOf]
      rw [hempty]
      simp
    rcases hne' with ⟨j, hj⟩
    exact (Finset.mem_filter.mp hj).2 ▸ Finset.mem_image_of_mem φ_fn (Finset.mem_univ j)
  let partSize : MonicIrreducibleF2 →₀ ℕ :=
    Finsupp.onFinset (Finset.univ.image φ_fn) (fun φ ↦ (partsOf φ).sum) hsupp
  have hmem_support_iff : ∀ φ, φ ∈ partSize.support ↔ ∃ j : ι', φ_fn j = φ := by
    intro φ
    rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply]
    refine ⟨fun hne ↦ by rcases Finset.mem_image.mp (hsupp φ hne) with ⟨j, -, hj⟩; exact ⟨j, hj⟩,
      fun ⟨j, hj⟩ ↦ ?_⟩
    subst hj
    have hmem : e' j ∈ partsOf (φ_fn j) :=
      Multiset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
    exact ((he' j).trans_le (Multiset.le_sum_of_mem hmem)).ne'
  have hsum_deg : (partSize.sum fun φ m ↦ φ.1.natDegree * m) = n := by
    rw [hrank, Finsupp.sum]
    have hfiber : ∀ φ ∈ partSize.support, φ.1.natDegree * partSize φ =
        ∑ j ∈ Finset.univ.filter (fun j : ι' ↦ φ_fn j = φ), (φ_fn j).1.natDegree * e' j := by
      intro φ _
      rw [Finsupp.onFinset_apply]
      change φ.1.natDegree * ((Finset.univ.filter fun j : ι' ↦ φ_fn j = φ).sum e') = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hfiber, ← Finset.sum_biUnion]
    · exact Finset.sum_congr (by ext j; simp [hmem_support_iff]) fun _ _ ↦ rfl
    · intro φ₁ _ φ₂ _ hne s hs₁ hs₂ j hj
      exact absurd ((Finset.mem_filter.mp (hs₁ hj)).2.symm.trans
        (Finset.mem_filter.mp (hs₂ hj)).2) hne
  let Λ : RationalCanonicalType n :=
    { partSize := partSize
      partition := fun φ ↦ ⟨partsOf φ, hparts_pos φ, by simp [partSize]⟩
      sum_deg_mul_size := hsum_deg }
  refine ⟨Λ, exists_model_equiv_of_parts ι' φ_fn e' Λ (fun φ e₀ ↦ ?_) hmem_support_iff⟩
  let γ := {j : ι' // φ_fn j = φ.1}
  rw [← Multiset.coe_eq_coe, Λ.ofList_sortedParts]
  change Multiset.ofList (List.ofFn fun k ↦ e' (e₀ k).1) = partsOf φ.1
  have hset_γ : (Finset.univ.filter fun j : ι' ↦ φ_fn j = φ.1) =
      (Finset.univ : Finset γ).map ⟨Subtype.val, Subtype.val_injective⟩ := by ext j; simp [γ]
  have hmap : (Finset.univ.filter fun j : ι' ↦ φ_fn j = φ.1).val =
      (Finset.univ : Finset γ).val.map Subtype.val := by rw [hset_γ]; rfl
  have huniv : (Finset.univ : Finset γ).val =
      (Multiset.ofList (List.finRange (Fintype.card γ))).map e₀ := by
    have hset : (Finset.univ : Finset γ) =
        (Finset.univ : Finset (Fin (Fintype.card γ))).map e₀.toEmbedding := by ext x; simp
    rw [hset]; rfl
  dsimp only [partsOf]
  rw [hmap, huniv, Multiset.map_map, Multiset.map_map, Multiset.map_coe, ← List.ofFn_eq_map]
  rfl

/-- Every matrix `T ∈ M_n(𝔽₂)` admits a rational canonical type of size `n`. -/
theorem exists_hasRationalCanonicalType {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃ Λ : RationalCanonicalType n, HasRationalCanonicalType T Λ := by
  classical
  let M := Module.AEval' (Matrix.toLin' T)
  have hTorsion : Module.IsTorsion (Polynomial (ZMod 2)) M := fun m ↦ by
    refine ⟨⟨(Matrix.toLin' T).charpoly,
      mem_nonZeroDivisors_of_ne_zero (LinearMap.charpoly_monic (Matrix.toLin' T)).ne_zero⟩, ?_⟩
    apply (Module.AEval'.of (Matrix.toLin' T)).symm.injective
    change (Module.AEval'.of (Matrix.toLin' T)).symm ((Matrix.toLin' T).charpoly • m) =
      (Module.AEval'.of (Matrix.toLin' T)).symm 0
    rw [map_zero, Module.AEval.of_symm_smul, LinearMap.aeval_self_charpoly, zero_smul]
  obtain ⟨ι, _, p, hp, e, ⟨eMod⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := Polynomial (ZMod 2)) (M := M) hTorsion
  let ι' := {i : ι // 0 < e i}
  let φ_fn : ι' → MonicIrreducibleF2 := fun j ↦
    ⟨p j.1, ⟨monic_of_ne_zero_zmod2 (hp j.1).ne_zero, hp j.1⟩⟩
  have hPos : Nonempty
      ((⨁ i : ι, Polynomial (ZMod 2) ⧸ (Polynomial (ZMod 2) ∙ p i ^ e i)) ≃ₗ[Polynomial (ZMod 2)]
        ∀ j : ι', PrimQuot (φ_fn j) (e j.1)) :=
    ⟨(DirectSum.linearEquivFunOnFintype (Polynomial (ZMod 2)) ι _).trans
      { toFun := fun x j ↦ x j.1
        invFun := fun y i ↦ if hi : 0 < e i then y ⟨i, hi⟩ else 0
        left_inv := fun x ↦ by
          ext i
          dsimp only
          split_ifs with hi
          · rfl
          · have hsub : Subsingleton (Polynomial (ZMod 2) ⧸ (Polynomial (ZMod 2) ∙ p i ^ e i)) := by
              rw [Nat.eq_zero_of_not_pos hi, pow_zero]
              exact Submodule.Quotient.subsingleton_iff.mpr (by simp)
            exact Subsingleton.elim _ _
        right_inv := fun y ↦ by ext ⟨i, hi⟩; dsimp only; simp [hi]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }⟩
  rcases hPos with ⟨ePos⟩
  have hfinι' : ∀ j : ι', Module.Finite (ZMod 2) (PrimQuot (φ_fn j) (e j.1)) :=
    fun j ↦ moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ (φ_fn j).ne_zero)
  have hrank := ((Module.AEval'.of (Matrix.toLin' T)).trans
    ((eMod.trans ePos).restrictScalars (ZMod 2))).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at hrank
  simp_rw [finrank_quotient_span_monic_pow] at hrank
  rcases exists_type_of_indexed ι' φ_fn (fun j ↦ e j.1) (fun j ↦ j.2) hrank with ⟨Λ, ⟨eModel⟩⟩
  exact ⟨Λ, hasRationalCanonicalType_iff.mpr ⟨(eMod.trans ePos).trans eModel⟩⟩

/-- Every matrix `T ∈ M_n(𝔽₂)` has a unique rational canonical type of size `n`. -/
theorem existsUnique_hasRationalCanonicalType {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃! Λ : RationalCanonicalType n, HasRationalCanonicalType T Λ := by
  rcases exists_hasRationalCanonicalType T with ⟨Λ, hΛ⟩
  exact ⟨Λ, hΛ, fun Λ' hΛ' ↦ hasRationalCanonicalType_unique hΛ' hΛ⟩

/-- The unique rational canonical type of a matrix `T ∈ M_n(𝔽₂)`. -/
noncomputable def rationalCanonicalTypeOf {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    RationalCanonicalType n :=
  (existsUnique_hasRationalCanonicalType T).choose

/-- `T` has rational canonical type `rationalCanonicalTypeOf T`. -/
theorem rationalCanonicalTypeOf_spec {n : ℕ} (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    HasRationalCanonicalType T (rationalCanonicalTypeOf T) :=
  (existsUnique_hasRationalCanonicalType T).choose_spec.1

/-- `rationalCanonicalTypeOf T = Λ` holds iff `T` has rational canonical type `Λ`. -/
@[simp]
theorem rationalCanonicalTypeOf_eq_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} :
    rationalCanonicalTypeOf T = Λ ↔ HasRationalCanonicalType T Λ :=
  ⟨fun h ↦ h ▸ rationalCanonicalTypeOf_spec T,
    fun h ↦ ((existsUnique_hasRationalCanonicalType T).choose_spec.2 Λ h).symm⟩

end Papers.arxiv_2607_15294
