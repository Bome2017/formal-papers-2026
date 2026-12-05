module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2608_08246.CliffordGroup
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.RepresentationTheory.Irreducible

/-!
# Matrix Fourier Analysis for Finite Groups and Operator-Norm Bounds

This module formalizes the finite-group matrix Fourier machinery of Section 4.3 of Pellegrino and
Raposo:
1. Unitarization of finite-group representations over $\mathbb{C}$ via uniform averaging, and
   construction of a complete unitary irreducible dual $\widehat{G}$ of a finite group $G$ with
   Schur orthogonality and the regular-character completeness identity;
2. Matrix-valued Fourier blocks $\widehat{f}(\pi) = \mathbb{E}_{g \in G}[f(g) \otimes \pi(g)]$,
   the matrix Plancherel identities, and the cubic trace identity;
3. Operator-norm bound $\|\widehat{f}(\pi)\|_{\mathrm{op}} \le \sqrt{d / d_\pi}$ for
   unitary-valued maps $f : G \to U(d)$ via spectral diagonalization and Schur orthogonality;
4. Cubic Fourier support bound, existence of a $\pi(z) = -I$ representation, and the
   central-involution homomorphism defect lower bound.

## Main declarations

* `Papers.arxiv_2608_08246.UnitaryDual`, `Papers.arxiv_2608_08246.irrepDeg`,
  `Papers.arxiv_2608_08246.irrepMatrix`, `Papers.arxiv_2608_08246.irrepRepresentation`,
  `Papers.arxiv_2608_08246.fourierBlock`: unitary dual and matrix Fourier blocks of a finite
  group.
* `Papers.arxiv_2608_08246.matrix_plancherel_inner`,
  `Papers.arxiv_2608_08246.matrix_plancherel`,
  `Papers.arxiv_2608_08246.cubic_fourier_identity`: matrix Plancherel identities and the cubic
  Fourier trace identity.
* `Papers.arxiv_2608_08246.fourierBlock_opNorm_le`,
  `Papers.arxiv_2608_08246.cubic_fourier_support_le`,
  `Papers.arxiv_2608_08246.exists_irrepRepresentation_eq_neg_id`,
  `Papers.arxiv_2608_08246.central_character_obstruction`: operator-norm bound on Fourier blocks,
  support estimate, and central-character obstruction.

## Source correspondence

* Section 4.3 (middle): matrix Plancherel and cubic identity, Fourier block operator norm bound,
  Fourier support estimate, and central-character lower bound, proved in Lean with standard axioms.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexConjugate InnerProductSpace Kronecker MonoidAlgebra

namespace Papers.arxiv_2608_08246

/-! ### 4. Finite-group unitary dual and matrix Plancherel / Fourier estimates -/

section MatrixFourier

open scoped Matrix.Norms.Frobenius

/-- A complete set $\widehat{G}$ of unitary irreducible representations of a finite group $G$,
indexed by `Fin (Nat.card (ConjClasses G))`. -/
abbrev UnitaryDual (G : Type*) [Group G] : Type :=
  Fin (Nat.card (ConjClasses G))

/-- Dimension $d_\pi = \dim \pi \ge 1$ of the irreducible representation $\pi \in \widehat{G}$. -/
noncomputable def irrepDeg {G : Type*} [Group G] [Fintype G] (π : UnitaryDual G) : ℕ :=
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  TauCeti.characterDegree ℂ π

theorem irrepDeg_pos {G : Type*} [Group G] [Fintype G] (π : UnitaryDual G) :
    0 < irrepDeg π := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact TauCeti.characterDegree_pos ℂ π

/-- Unitarization helper: given a complex representation on `Fin m → ℂ`, averaging the standard
inner product over $G$ yields an equivalent unitary matrix homomorphism $G \to U(m)$. -/
private noncomputable def unitarizeMatrixRep {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (ρ : Representation ℂ G (Fin m → ℂ)) :
    { M : G →* Matrix.unitaryGroup (Fin m) ℂ //
      ∀ g, (M g).1.trace = ρ.character g } := by
  classical
  let eL : (Fin m → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℂ).symm.toLinearEquiv
  let ρE : Representation ℂ G (EuclideanSpace ℂ (Fin m)) :=
    { toFun := fun g ↦ eL.toLinearMap ∘ₗ ρ g ∘ₗ eL.symm.toLinearMap
      map_one' := by ext v; simp
      map_mul' := fun g h ↦ by ext v; simp [Module.End.mul_eq_comp] }
  let S : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    ((Nat.card G : ℂ)⁻¹) • ∑ g : G,
      (LinearMap.toContinuousLinearMap (ρE g)).adjoint.comp
        (LinearMap.toContinuousLinearMap (ρE g))
  have hS_inner : ∀ u v : EuclideanSpace ℂ (Fin m),
      ⟪u, S v⟫_ℂ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, ⟪ρE g u, ρE g v⟫_ℂ := fun u v ↦ by
    simp only [S, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', inner_smul_right, inner_sum,
      ContinuousLinearMap.adjoint_inner_right]
  have hS_symm : (S : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)).IsSymmetric := by
    intro u v
    rw [← inner_conj_symm]
    change starRingEnd ℂ ⟪v, S u⟫_ℂ = ⟪u, S v⟫_ℂ
    rw [hS_inner, hS_inner, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun g _ ↦ inner_conj_symm _ _
  have hS_pos : ∀ v : EuclideanSpace ℂ (Fin m), v ≠ 0 → 0 < Complex.re ⟪S v, v⟫_ℂ := by
    intro v hv
    have hinv_pos : 0 < (Nat.card G : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
    have hre_symm : Complex.re ⟪S v, v⟫_ℂ = Complex.re ⟪v, S v⟫_ℂ := by
      rw [← inner_conj_symm]; rfl
    rw [hre_symm, hS_inner]
    have hre : Complex.re ((Nat.card G : ℂ)⁻¹ * ∑ g : G, ⟪ρE g v, ρE g v⟫_ℂ) =
        (Nat.card G : ℝ)⁻¹ * ∑ g : G, ‖ρE g v‖ ^ 2 := by
      rw [show (Nat.card G : ℂ)⁻¹ = (((Nat.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
      congr 1
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre]
    refine mul_pos hinv_pos ?_
    have h1_pos : 0 < ‖ρE 1 v‖ ^ 2 := by
      rw [map_one]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    exact lt_of_lt_of_le h1_pos (Finset.single_le_sum (f := fun g ↦ ‖ρE g v‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : G)))
  have hex : ∃ A : EuclideanSpace ℂ (Fin m) ≃L[ℂ] EuclideanSpace ℂ (Fin m),
      ∀ x y : EuclideanSpace ℂ (Fin m), ⟪S (A x), A y⟫_ℂ = ⟪x, y⟫_ℂ :=
    TauCeti.exists_continuousLinearEquiv_inner_map_map S hS_symm hS_pos
  let A := Classical.choose hex
  have hA : ∀ x y : EuclideanSpace ℂ (Fin m), ⟪S (A x), A y⟫_ℂ = ⟪x, y⟫_ℂ :=
    Classical.choose_spec hex
  have hS_inv : ∀ g u v, ⟪ρE g u, S (ρE g v)⟫_ℂ = ⟪u, S v⟫_ℂ := fun g u v ↦ by
    rw [hS_inner, hS_inner]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
    have hm : ρE (h * g) = ρE h ∘ₗ ρE g := by rw [map_mul, Module.End.mul_eq_comp]
    simp [hm]
  let σ : Representation ℂ G (EuclideanSpace ℂ (Fin m)) :=
    { toFun := fun g ↦ A.symm.toLinearMap ∘ₗ ρE g ∘ₗ A.toLinearMap
      map_one' := by ext v; simp [map_one]
      map_mul' := fun g h ↦ by ext v; simp [Module.End.mul_eq_comp] }
  have hσ_unit : ∀ g u v, ⟪σ g u, σ g v⟫_ℂ = ⟪u, v⟫_ℂ := fun g u v ↦ by
    rw [← hA (σ g u) (σ g v)]
    have h1 : A (σ g u) = ρE g (A u) := A.apply_symm_apply _
    have h2 : A (σ g v) = ρE g (A v) := A.apply_symm_apply _
    rw [h1, h2]
    calc ⟪S ((ρE g) (A u)), (ρE g) (A v)⟫_ℂ
        = starRingEnd ℂ ⟪(ρE g) (A v), S ((ρE g) (A u))⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪A v, S (A u)⟫_ℂ := by rw [hS_inv]
      _ = ⟪S (A u), A v⟫_ℂ := inner_conj_symm _ _
      _ = ⟪u, v⟫_ℂ := hA u v
  let b := (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
  let Mfun : G → Matrix (Fin m) (Fin m) ℂ := fun g ↦ LinearMap.toMatrix b b (σ g)
  have hM_mem : ∀ g, Mfun g ∈ Matrix.unitaryGroup (Fin m) ℂ := fun g ↦ by
    let eIso : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) :=
      { toLinearEquiv :=
          { toFun := σ g
            invFun := σ g⁻¹
            left_inv := fun v ↦ by
              change (σ g⁻¹ * σ g) v = v; rw [← map_mul, inv_mul_cancel, map_one]; rfl
            right_inv := fun v ↦ by
              change (σ g * σ g⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
            map_add' := map_add _
            map_smul' := map_smul _ }
        norm_map' := fun v ↦ by
          have hn := hσ_unit g v v
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hn
          have hsq : ‖σ g v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hn
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    exact eIso.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin m) ℂ)
      (EuclideanSpace.basisFun (Fin m) ℂ)
  let Mhom : G →* Matrix.unitaryGroup (Fin m) ℂ :=
    { toFun := fun g ↦ ⟨Mfun g, hM_mem g⟩
      map_one' := by ext i j; simp [Mfun, map_one, LinearMap.toMatrix_one]
      map_mul' := fun g h ↦ by
        ext i j; simp [Mfun, map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b] }
  refine ⟨Mhom, fun g ↦ ?_⟩
  change (LinearMap.toMatrix b b (σ g)).trace = LinearMap.trace ℂ (Fin m → ℂ) (ρ g)
  rw [← LinearMap.trace_eq_matrix_trace ℂ b (σ g)]
  let Q : (Fin m → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) := eL.trans A.symm.toLinearEquiv
  have hσ_conj : σ g = Q.toLinearMap ∘ₗ ρ g ∘ₗ Q.symm.toLinearMap := by ext v; simp [σ, ρE, Q]
  rw [hσ_conj]
  exact LinearMap.trace_conj' (ρ g) Q

/-- Unitary matrix homomorphism $G \to U(d_\pi)$ affording $\pi \in \widehat{G}$. -/
noncomputable def irrepMatrix {G : Type*} [Group G] [Fintype G] (π : UnitaryDual G) :
    G →* Matrix.unitaryGroup (Fin (irrepDeg π)) ℂ :=
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  (unitarizeMatrixRep (TauCeti.irreducibleRepresentation ℂ π)).1

/-- The character of `irrepMatrix π` agrees with `TauCeti.irreducibleCharacter ℂ π`. -/
theorem trace_irrepMatrix {G : Type*} [Group G] [Fintype G] (π : UnitaryDual G) (g : G) :
    (irrepMatrix π g).1.trace =
      let _ : Invertible (Nat.card G : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      TauCeti.irreducibleCharacter ℂ π g := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  change ((unitarizeMatrixRep (TauCeti.irreducibleRepresentation ℂ π)).1 g).1.trace = _
  rw [(unitarizeMatrixRep (TauCeti.irreducibleRepresentation ℂ π)).2 g]
  exact congrFun (TauCeti.character_irreducibleRepresentation ℂ π) g

/-- The linear representation $G \to \mathrm{End}(\mathbb{C}^{d_\pi})$ induced by
`irrepMatrix π`. -/
@[expose] noncomputable def irrepRepresentation {G : Type*} [Group G] [Fintype G]
    (π : UnitaryDual G) :
    Representation ℂ G (Fin (irrepDeg π) → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' (irrepMatrix π g).1
  map_one' := by simp
  map_mul' g h := by simp [map_mul]

theorem irrepRepresentation_apply {G : Type*} [Group G] [Fintype G] (π : UnitaryDual G)
    (g : G) :
    irrepRepresentation π g = Matrix.toLinAlgEquiv' (irrepMatrix π g).1 :=
  rfl

theorem character_irrepRepresentation {G : Type*} [Group G] [Fintype G] (π : UnitaryDual G)
    (g : G) :
    (irrepRepresentation π).character g =
      let _ : Invertible (Nat.card G : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      TauCeti.irreducibleCharacter ℂ π g := by
  rw [Representation.character, irrepRepresentation_apply]
  change LinearMap.trace ℂ _ (Matrix.toLin' (irrepMatrix π g).1) = _
  rw [Matrix.trace_toLin'_eq, trace_irrepMatrix]

theorem isIrreducible_irrepRepresentation {G : Type*} [Group G] [Fintype G] (π : UnitaryDual G) :
    (irrepRepresentation π).IsIrreducible := by
  classical
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let ρ : Representation ℂ G (Fin (irrepDeg π) → ℂ) :=
    TauCeti.irreducibleRepresentation ℂ π
  have hirr_ρ : ρ.IsIrreducible :=
    inferInstanceAs ((TauCeti.irreducibleRepresentation ℂ π).IsIrreducible)
  have hchar : (irrepRepresentation π).character = ρ.character := by
    ext g
    change (irrepRepresentation π).character g =
      (TauCeti.irreducibleRepresentation ℂ π).character g
    rw [character_irrepRepresentation, TauCeti.character_irreducibleRepresentation]
  have hinner : (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, (irrepRepresentation π).character g * ρ.character g⁻¹ = 1 := by
    rw [hchar]
    rw [← TauCeti.ClassFunction.characterPairing_ofCharacter ρ ρ]
    exact TauCeti.ClassFunction.characterPairing_ofCharacter_self ρ
  rw [Representation.card_inv_mul_sum_char_mul_char_eq_finrank] at hinner
  have hpos : 0 < Module.finrank ℂ (Representation.IntertwiningMap ρ (irrepRepresentation π)) := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hinner
    exact zero_ne_one hinner
  have _ : Nontrivial (Representation.IntertwiningMap ρ (irrepRepresentation π)) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf0⟩ := exists_ne (0 : Representation.IntertwiningMap ρ (irrepRepresentation π))
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf0
  have hsurj : Function.Surjective f.toLinearMap := LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective f.toLinearMap ⟨hinj, hsurj⟩
  exact Representation.isIrreducible_of_linearEquiv e
    (fun g v ↦ LinearMap.congr_fun (f.isIntertwining' g) v) hirr_ρ

/-- Row/column Schur orthogonality for `irrepMatrix` entries:
$\mathbb{E}_{g \in G}[\overline{(\pi(g))_{i,j}} (\pi(g))_{k,l}] = d_\pi^{-1} \delta_{ik}\delta_{jl}$
and inequivalent representations are orthogonal. -/
theorem expectation_conj_irrepMatrix_mul_irrepMatrix {G : Type*} [Group G] [Fintype G]
    (π₁ π₂ : UnitaryDual G) (i j : Fin (irrepDeg π₁)) (k l : Fin (irrepDeg π₂)) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G,
        starRingEnd ℂ ((irrepMatrix π₁ g).1 i j) * (irrepMatrix π₂ g).1 k l =
      if h : π₁ = π₂ then
        if i = h ▸ k ∧ j = h ▸ l then (irrepDeg π₁ : ℂ)⁻¹ else 0
      else 0 := by
  classical
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have _ : (irrepRepresentation π₁).IsIrreducible := isIrreducible_irrepRepresentation π₁
  have _ : (irrepRepresentation π₂).IsIrreducible := isIrreducible_irrepRepresentation π₂
  let M : Matrix (Fin (irrepDeg π₁)) (Fin (irrepDeg π₂)) ℂ :=
    (Nat.card G : ℂ)⁻¹ • ∑ g : G,
      (irrepMatrix π₁ g).1ᴴ * Matrix.single i k (1 : ℂ) * (irrepMatrix π₂ g).1
  have hM_inter : ∀ g : G, (irrepMatrix π₁ g).1 * M = M * (irrepMatrix π₂ g).1 := by
    intro g
    have hinv₁ : ∀ y : G, (irrepMatrix π₁ y).1ᴴ = (irrepMatrix π₁ y⁻¹).1 := fun y ↦ by
      rw [map_inv]; rfl
    have hstep : ∀ x : G,
        (irrepMatrix π₁ g).1 * ((irrepMatrix π₁ x).1ᴴ * Matrix.single i k (1 : ℂ) *
          (irrepMatrix π₂ x).1) =
        ((irrepMatrix π₁ (x * g⁻¹)).1ᴴ * Matrix.single i k (1 : ℂ) *
          (irrepMatrix π₂ (x * g⁻¹)).1) * (irrepMatrix π₂ g).1 := by
      intro x
      rw [hinv₁ x, hinv₁ (x * g⁻¹), mul_inv_rev, inv_inv, map_mul, map_mul]
      have hg2 : (irrepMatrix π₂ g⁻¹).1 * (irrepMatrix π₂ g).1 = 1 := by
        rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one]
      simp only [Submonoid.coe_mul, Matrix.mul_assoc, hg2, Matrix.mul_one]
    simp only [M, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    exact (Finset.sum_congr rfl fun x _ ↦ hstep x).trans
      (Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun _ ↦ rfl)
  let Φ : Representation.IntertwiningMap (irrepRepresentation π₂) (irrepRepresentation π₁) :=
    { toLinearMap := Matrix.toLin' M
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
        have hmul := congrArg Matrix.toLin' (hM_inter g)
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul] at hmul
        exact (LinearMap.congr_fun hmul v).symm }
  have hM_entry : M j l = (Nat.card G : ℂ)⁻¹ * ∑ g : G,
      starRingEnd ℂ ((irrepMatrix π₁ g).1 i j) * (irrepMatrix π₂ g).1 k l := by
    simp only [M, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro b _ hb
      have h0 : (∑ a : Fin (irrepDeg π₁),
          if i = a ∧ k = b then starRingEnd ℂ ((irrepMatrix π₁ g).1 a j) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [hb.symm]
      rw [show (∑ x : Fin (irrepDeg π₁),
          if i = x ∧ k = b then star ((irrepMatrix π₁ g).1 x j) else 0) = 0 from h0, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [← hM_entry]
  by_cases hπ : π₁ = π₂
  · subst hπ
    rw [dite_eq_left rfl]
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := irrepRepresentation π₁)).2 Φ
    have hM_diag : M = c • (1 : Matrix (Fin (irrepDeg π₁)) (Fin (irrepDeg π₁)) ℂ) := by
      apply (Matrix.toLinAlgEquiv' : Matrix _ _ ℂ ≃ₐ[ℂ] _).injective
      have h1 : Matrix.toLinAlgEquiv' M = Φ.toLinearMap := rfl
      rw [h1, ← hc, map_smul, map_one]; rfl
    have htr : M.trace = if i = k then (1 : ℂ) else 0 := by
      have hM_tr : M.trace = (Nat.card G : ℂ)⁻¹ * ∑ g : G,
          ((irrepMatrix π₁ g).1ᴴ * Matrix.single i k (1 : ℂ) * (irrepMatrix π₁ g).1).trace := by
        simp only [M, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      rw [hM_tr]
      have hterm : ∀ g : G,
          ((irrepMatrix π₁ g).1ᴴ * Matrix.single i k (1 : ℂ) * (irrepMatrix π₁ g).1).trace =
            if i = k then (1 : ℂ) else 0 := fun g ↦ by
        have hg_unit : (irrepMatrix π₁ g).1 * (irrepMatrix π₁ g).1ᴴ = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (irrepMatrix π₁ g).2
        rw [Matrix.trace_mul_cycle, hg_unit, Matrix.one_mul, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.single_apply]
        by_cases hik : i = k
        · subst hik
          rw [ite_eq_left rfl, Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [ite_eq_right hik]
          exact Finset.sum_eq_zero fun b _ ↦ by
            by_cases hb : i = b
            · subst hb; simp [Ne.symm hik]
            · simp [hb]
      simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    have hc_tr : M.trace = c * (irrepDeg π₁ : ℂ) := by
      rw [hM_diag, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hc_val : c = if i = k then (irrepDeg π₁ : ℂ)⁻¹ else 0 := by
      have hdeg_ne : (irrepDeg π₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDeg_pos π₁).ne'
      rw [hc_tr] at htr
      by_cases hik : i = k
      · rw [ite_eq_left hik] at htr ⊢; exact eq_inv_of_mul_eq_one_left htr
      · rw [ite_eq_right hik] at htr ⊢; exact (mul_eq_zero.mp htr).resolve_right hdeg_ne
    rw [hM_diag, hc_val]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
  · rw [dite_eq_right hπ]
    have _ : IsEmpty ((irrepRepresentation π₂).Equiv (irrepRepresentation π₁)) := by
      refine ⟨fun φ ↦ hπ (TauCeti.irreducibleCharacter_injective ℂ ?_)⟩
      ext g
      rw [← character_irrepRepresentation π₁ g, ← character_irrepRepresentation π₂ g]
      exact congrFun (Representation.char_iso φ.symm) g
    have hΦ0 : Φ = 0 := Subsingleton.elim Φ 0
    have hM0 : M = 0 := Matrix.toLin'.injective <| by
      change Φ.toLinearMap = Matrix.toLin' (0 : Matrix (Fin (irrepDeg π₁)) (Fin (irrepDeg π₂)) ℂ)
      rw [hΦ0, map_zero]; rfl
    rw [hM0, Matrix.zero_apply]

/-- The **regular-character / Peter--Weyl completeness identity** on $G$:
$\sum_{\pi \in \widehat{G}} d_\pi \mathrm{tr}(\pi(x^{-1} y)) = |G| \mathbf{1}_{x = y}$. -/
theorem sum_irrepDeg_mul_trace_irrepMatrix {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (x y : G) :
    ∑ π : UnitaryDual G, (irrepDeg π : ℂ) * (irrepMatrix π (x⁻¹ * y)).1.trace =
      if x = y then (Nat.card G : ℂ) else 0 := by
  classical
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have htr : ∀ π : UnitaryDual G,
      (irrepMatrix π (x⁻¹ * y)).1.trace =
        TauCeti.characterTable ℂ G π (ConjClasses.mk (x⁻¹ * y)) := fun π ↦ by
    rw [trace_irrepMatrix, TauCeti.characterTable_apply]
  have hcol1 := TauCeti.card_conjClass_mul_sum_characterTable_mul_characterTable_inv
    (k := ℂ) (G := G) (x⁻¹ * y) 1
  have hconj_iff : IsConj (x⁻¹ * y) 1 ↔ x = y := by
    rw [isConj_iff]
    refine ⟨?_, fun h ↦ ⟨1, by simp [h]⟩⟩
    rintro ⟨c, hc⟩
    refine inv_mul_eq_one.mp ?_
    calc x⁻¹ * y = c⁻¹ * (c * (x⁻¹ * y) * c⁻¹) * c := by group
      _ = c⁻¹ * 1 * c := by rw [← hc]
      _ = 1 := by group
  have hcarrier1 : (ConjClasses.mk (1 : G)).carrier = {1} := by ext z; simp
  have hone : (Nat.card (ConjClasses.mk (x⁻¹ * y)).carrier : ℂ) *
      ∑ π : UnitaryDual G, (irrepDeg π : ℂ) * (irrepMatrix π (x⁻¹ * y)).1.trace =
      (Nat.card (ConjClasses.mk (x⁻¹ * y)).carrier : ℂ) *
        if x = y then (Nat.card G : ℂ) else 0 := by
    have hsum_eq : ∑ π : UnitaryDual G, (irrepDeg π : ℂ) * (irrepMatrix π (x⁻¹ * y)).1.trace =
        ∑ π : UnitaryDual G,
          TauCeti.characterTable ℂ G π (ConjClasses.mk (x⁻¹ * y)) *
            TauCeti.characterTable ℂ G π (ConjClasses.mk (1 : G)⁻¹) := by
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [htr π, inv_one, TauCeti.characterTable_one, mul_comm]; rfl
    rw [hsum_eq, hcol1]
    by_cases hxy : x = y
    · subst hxy
      rw [inv_mul_cancel, ite_eq_left rfl, ite_eq_left (IsConj.refl _), hcarrier1]
      simp
    · have hnc : ¬ IsConj (x⁻¹ * y) 1 := fun hc ↦ hxy (hconj_iff.mp hc)
      rw [ite_eq_right hxy, ite_eq_right hnc, mul_zero]
  have hne0 : (Nat.card (ConjClasses.mk (x⁻¹ * y)).carrier : ℂ) ≠ 0 := by
    have : Nonempty (ConjClasses.mk (x⁻¹ * y)).carrier := ⟨x⁻¹ * y, ConjClasses.mem_carrier_mk⟩
    let _ : Fintype (ConjClasses.mk (x⁻¹ * y)).carrier := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ hne0 hone

/-- The **matrix Fourier block**
$\widehat{f}(\pi) = \mathbb{E}_{g \in G}[f(g) \otimes \pi(g)] \in M_{d \cdot d_\pi}(\mathbb{C})$
for $f : G \to M_d(\mathbb{C})$ and $\pi \in \widehat{G}$. -/
noncomputable def fourierBlock {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (f : G → Matrix (Fin d) (Fin d) ℂ) (π : UnitaryDual G) :
    Matrix (Fin d × Fin (irrepDeg π)) (Fin d × Fin (irrepDeg π)) ℂ :=
  ((Nat.card G : ℂ)⁻¹) • ∑ g : G, f g ⊗ₖ (irrepMatrix π g).1

theorem fourierBlock_def {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (f : G → Matrix (Fin d) (Fin d) ℂ) (π : UnitaryDual G) :
    fourierBlock f π = ((Nat.card G : ℂ)⁻¹) • ∑ g : G, f g ⊗ₖ (irrepMatrix π g).1 := by
  rfl

/-- Normalized finite-group convolution $(a * b)(x) = \mathbb{E}_{y \in G} a(y) b(y^{-1} x)$. -/
noncomputable def matrixConv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (a b : G → Matrix (Fin d) (Fin d) ℂ) (x : G) : Matrix (Fin d) (Fin d) ℂ :=
  ((Nat.card G : ℂ)⁻¹) • ∑ y : G, a y * b (y⁻¹ * x)

private theorem sum_kronecker_left {ι l m n p α β γ : Type*} [AddCommMonoid α]
    [AddCommMonoid γ] (s : Finset ι) (f : α → β → γ)
    (hf : ∀ b, f 0 b = 0) (hf_add : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (A : ι → Matrix l m α) (B : Matrix n p β) :
    Matrix.kroneckerMap f (∑ i ∈ s, A i) B = ∑ i ∈ s, Matrix.kroneckerMap f (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Matrix.kroneckerMap_zero_left f hf]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Matrix.kroneckerMap_add_left f (fun a₁ a₂ b ↦ hf_add a₁ a₂ b), ih]

/-- Matrix Fourier transform converts convolution to block multiplication:
$\widehat{a * b}(\pi) = \widehat{a}(\pi) \widehat{b}(\pi)$. -/
theorem fourierBlock_matrixConv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (a b : G → Matrix (Fin d) (Fin d) ℂ) (π : UnitaryDual G) :
    fourierBlock (matrixConv a b) π = fourierBlock a π * fourierBlock b π := by
  have hmul : fourierBlock a π * fourierBlock b π =
      (((Nat.card G : ℂ)⁻¹) ^ 2) • ∑ y : G, ∑ z : G,
        (a y * b z) ⊗ₖ (irrepMatrix π (y * z)).1 := by
    rw [fourierBlock_def, fourierBlock_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      sq, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Submonoid.coe_mul, ← map_mul]
  rw [hmul, fourierBlock_def]
  simp only [matrixConv]
  have h1 : (∑ x : G, (((Nat.card G : ℂ)⁻¹) • ∑ y : G, a y * b (y⁻¹ * x)) ⊗ₖ
        (irrepMatrix π x).1) =
      ((Nat.card G : ℂ)⁻¹) • ∑ x : G, ∑ y : G,
        (a y * b (y⁻¹ * x)) ⊗ₖ (irrepMatrix π x).1 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.smul_kronecker]
    congr 1
    exact sum_kronecker_left Finset.univ (· * ·) (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ add_mul _ _ _) _ _
  rw [h1, smul_smul, ← sq]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x ↦ by simp [Equiv.coe_mulLeft]

/-- **Matrix-valued Plancherel inner-product identity**:
$\mathbb{E}_{x \in G} \mathrm{tr}(a(x)^* b(x)) =
 \sum_{\pi \in \widehat{G}} d_\pi \mathrm{tr}(\widehat{a}(\pi)^* \widehat{b}(\pi))$. -/
theorem matrix_plancherel_inner {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (a b : G → Matrix (Fin d) (Fin d) ℂ) :
    ((Nat.card G : ℂ)⁻¹) * ∑ x : G, ((a x)ᴴ * b x).trace =
      ∑ π : UnitaryDual G, (irrepDeg π : ℂ) *
        ((fourierBlock a π)ᴴ * fourierBlock b π).trace := by
  classical
  have hblock (π : UnitaryDual G) :
      ((fourierBlock a π)ᴴ * fourierBlock b π).trace =
        (((Nat.card G : ℂ)⁻¹) ^ 2) * ∑ x : G, ∑ y : G,
          ((a x)ᴴ * b y).trace * (irrepMatrix π (x⁻¹ * y)).1.trace := by
    have ha : (fourierBlock a π)ᴴ = ((Nat.card G : ℂ)⁻¹) • ∑ x : G,
        (a x)ᴴ ⊗ₖ (irrepMatrix π x⁻¹).1 := by
      rw [fourierBlock_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
      have hc : star ((Nat.card G : ℂ)⁻¹) = (Nat.card G : ℂ)⁻¹ := by simp
      rw [hc]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hinv : (irrepMatrix π x).1ᴴ = (irrepMatrix π x⁻¹).1 := by rw [map_inv]; rfl
      rw [Matrix.conjTranspose_kronecker, hinv]
    rw [ha, fourierBlock_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
      Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← Submonoid.coe_mul, ← map_mul]
  symm
  calc ∑ π : UnitaryDual G, (irrepDeg π : ℂ) * ((fourierBlock a π)ᴴ * fourierBlock b π).trace
      = (((Nat.card G : ℂ)⁻¹) ^ 2) * ∑ x : G, ∑ y : G, ((a x)ᴴ * b y).trace *
          ∑ π : UnitaryDual G, (irrepDeg π : ℂ) * (irrepMatrix π (x⁻¹ * y)).1.trace := by
        simp_rw [hblock, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (((Nat.card G : ℂ)⁻¹) ^ 2) * ∑ x : G, ∑ y : G, ((a x)ᴴ * b y).trace *
          (if x = y then (Nat.card G : ℂ) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_irrepDeg_mul_trace_irrepMatrix]
    _ = ((Nat.card G : ℂ)⁻¹) * ∑ x : G, ((a x)ᴴ * b x).trace := by
        have hsum : (∑ x : G, ∑ y : G, ((a x)ᴴ * b y).trace *
              (if x = y then (Nat.card G : ℂ) else 0)) =
            (Nat.card G : ℂ) * ∑ x : G, ((a x)ᴴ * b x).trace := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro y _ hy; simp [Ne.symm hy]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        rw [hsum, sq, mul_assoc, ← mul_assoc ((Nat.card G : ℂ)⁻¹) (Nat.card G : ℂ),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

/-- **Matrix Plancherel identity**:
$\sum_{\pi \in \widehat{G}} d_\pi \|\widehat{f}(\pi)\|_{\mathrm{HS}}^2 =
 \mathbb{E}_{g \in G} \|f(g)\|_{\mathrm{HS}}^2$. -/
theorem matrix_plancherel {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (f : G → Matrix (Fin d) (Fin d) ℂ) :
    ∑ π : UnitaryDual G, (irrepDeg π : ℝ) * matrixHSNorm (fourierBlock f π) ^ 2 =
      ((Nat.card G : ℝ)⁻¹) * ∑ g : G, matrixHSNorm (f g) ^ 2 := by
  have h := congrArg Complex.re (matrix_plancherel_inner f f)
  change ((Nat.card G : ℂ)⁻¹ * ∑ x : G, ((f x)ᴴ * f x).trace).re =
    (∑ π : UnitaryDual G, (irrepDeg π : ℂ) * ((fourierBlock f π)ᴴ * fourierBlock f π).trace).re
    at h
  rw [Complex.re_sum] at h
  have hnorm_lhs : ∀ π : UnitaryDual G,
      Complex.re ((irrepDeg π : ℂ) * ((fourierBlock f π)ᴴ * fourierBlock f π).trace) =
        (irrepDeg π : ℝ) * matrixHSNorm (fourierBlock f π) ^ 2 := fun π ↦ by
    rw [show (irrepDeg π : ℂ) = (((irrepDeg π : ℝ) : ℂ)) from rfl, Complex.re_ofReal_mul,
      matrixHSNorm_sq_eq_re_trace_conjTranspose_mul]; rfl
  have hnorm_rhs : Complex.re (((Nat.card G : ℂ)⁻¹) * ∑ g : G, ((f g)ᴴ * f g).trace) =
      ((Nat.card G : ℝ)⁻¹) * ∑ g : G, matrixHSNorm (f g) ^ 2 := by
    rw [show (Nat.card G : ℂ)⁻¹ = (((Nat.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [matrixHSNorm_sq_eq_re_trace_conjTranspose_mul]; rfl
  rw [← hnorm_rhs]
  exact (Finset.sum_congr rfl fun π _ ↦ (hnorm_lhs π).symm).trans h.symm

/-- **Cubic Fourier identity**:
$\mathbb{E}_{g, h \in G} \mathrm{tr}(f(gh)^* f(g) f(h)) =
 \sum_{\pi \in \widehat{G}} d_\pi \mathrm{tr}(\widehat{f}(\pi) \widehat{f}(\pi)^*
 \widehat{f}(\pi))$. -/
theorem cubic_fourier_identity {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (f : G → Matrix (Fin d) (Fin d) ℂ) :
    ((Nat.card G : ℂ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G, ((f (g * h))ᴴ * f g * f h).trace =
      ∑ π : UnitaryDual G, (irrepDeg π : ℂ) *
        (fourierBlock f π * (fourierBlock f π)ᴴ * fourierBlock f π).trace := by
  have hconv : ((Nat.card G : ℂ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G, ((f (g * h))ᴴ * f g * f h).trace =
      ((Nat.card G : ℂ)⁻¹) * ∑ x : G, ((f x)ᴴ * matrixConv f f x).trace := by
    rw [sq, mul_assoc]
    congr 1
    have hswap : (∑ g : G, ∑ h : G, ((f (g * h))ᴴ * f g * f h).trace) =
        ∑ x : G, ∑ g : G, ((f x)ᴴ * (f g * f (g⁻¹ * x))).trace := by
      have hre : (∑ g : G, ∑ h : G, ((f (g * h))ᴴ * f g * f h).trace) =
          ∑ g : G, ∑ x : G, ((f x)ᴴ * (f g * f (g⁻¹ * x))).trace :=
        Finset.sum_congr rfl fun g _ ↦ Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ by
          simp [Equiv.coe_mulLeft, Matrix.mul_assoc]
      rw [hre, Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [matrixConv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
      Matrix.trace_sum]
  rw [hconv, matrix_plancherel_inner f (matrixConv f f)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [fourierBlock_matrixConv]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem sum_comm_five {α β γ δ ε M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [AddCommMonoid M] (F : α → β → γ → δ → ε → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, F a b c d e :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h2 : (∑ a, ∑ b, ∑ c, ∑ e, ∑ d, F a b c d e) = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, F a b c d e :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h3 : (∑ a, ∑ b, ∑ e, ∑ c, ∑ d, F a b c d e) = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, F a b c d e :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, h2, h3, Finset.sum_comm]

private theorem toEuclideanLin_hermitian_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : n) :
    H.toEuclideanLin (hH.eigenvectorBasis k) =
      (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k := by
  have hsm : (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k =
      (hH.eigenvalues k : ℝ) • hH.eigenvectorBasis k :=
    (RCLike.real_smul_eq_coe_smul (hH.eigenvalues k) (hH.eigenvectorBasis k)).symm
  rw [hsm]
  change (Matrix.toLpLin 2 2 H) (hH.eigenvectorBasis k) = _
  rw [Matrix.toLpLin_apply]
  simp [hH.mulVec_eigenvectorBasis]

private theorem gram_col_orth {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self M
    ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ⟪M.toEuclideanLin (hG.eigenvectorBasis k₁),
        M.toEuclideanLin (hG.eigenvectorBasis k₂)⟫_ℂ = 0 := by
  intro hG k₁ k₂ hne
  have h1 : ⟪M.toEuclideanLin (hG.eigenvectorBasis k₁),
      M.toEuclideanLin (hG.eigenvectorBasis k₂)⟫_ℂ =
      ⟪hG.eigenvectorBasis k₁, (Mᴴ * M).toEuclideanLin (hG.eigenvectorBasis k₂)⟫_ℂ := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [h1, toEuclideanLin_hermitian_eigenvector hG k₂, inner_smul_right,
    orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal k₁ k₂, ite_eq_right hne, mul_zero]

private theorem gram_col_orthonormal {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self M
    let y : Fin m → EuclideanSpace ℂ (Fin d) := fun k ↦ M.toEuclideanLin (hG.eigenvectorBasis k)
    Orthonormal ℂ (fun k : {k : Fin m // y k ≠ 0} ↦ ((‖y k.1‖ : ℂ)⁻¹) • y k.1) := by
  intro hG y
  refine ⟨fun k ↦ ?_, fun {k₁ k₂} hne ↦ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr k.2)]
  · change ⟪((‖y k₁.1‖ : ℂ)⁻¹) • y k₁.1, ((‖y k₂.1‖ : ℂ)⁻¹) • y k₂.1⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right,
      gram_col_orth M k₁.1 k₂.1 (Subtype.coe_ne_coe.mpr hne), mul_zero, mul_zero]

private theorem sum_subtype_dite {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : ∀ a, p a → β) :
    (∑ x : {a : α // p a}, f x.1 x.2) = ∑ a : α, if h : p a then f a h else 0 := by
  classical
  let g : α → β := fun a ↦ if h : p a then f a h else 0
  have h1 : (∑ x : {a : α // p a}, g x.1) = ∑ a ∈ Finset.univ.filter p, g a :=
    (Finset.sum_subtype _
      (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) g).symm
  have h2 : (∑ x : {a : α // p a}, f x.1 x.2) = ∑ x : {a : α // p a}, g x.1 :=
    Finset.sum_congr rfl fun x _ ↦ (dite_eq_left x.2).symm
  rw [h2, h1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a <;> simp [g, ha]

private theorem gram_col_sum_sq {d m : ℕ} (ξ : EuclideanSpace ℂ (Fin d × Fin m)) :
    let M : Matrix (Fin d) (Fin m) ℂ := fun a u ↦ ξ.ofLp (a, u)
    let hG := Matrix.isHermitian_conjTranspose_mul_self M
    let y : Fin m → EuclideanSpace ℂ (Fin d) := fun k ↦ M.toEuclideanLin (hG.eigenvectorBasis k)
    ∑ k : {k : Fin m // y k ≠ 0}, ‖y k.1‖ ^ 2 = ‖ξ‖ ^ 2 := by
  intro M hG y
  have hG_tr : (∑ k : Fin m, ‖y k‖ ^ 2) = ‖ξ‖ ^ 2 := by
    have h2 : (∑ k : Fin m, ((‖y k‖ ^ 2 : ℝ) : ℂ)) = (Mᴴ * M).trace := by
      have h3 : ∀ k : Fin m, ((‖y k‖ ^ 2 : ℝ) : ℂ) = (hG.eigenvalues k : ℂ) := fun k ↦ by
        have hk0 : ((‖y k‖ ^ 2 : ℝ) : ℂ) = ⟪y k, y k⟫_ℂ := by
          simp [inner_self_eq_norm_sq_to_K]
        have hk : ⟪y k, y k⟫_ℂ =
            ⟪hG.eigenvectorBasis k, (Mᴴ * M).toEuclideanLin (hG.eigenvectorBasis k)⟫_ℂ := by
          simp [y, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        rw [hk0, hk, toEuclideanLin_hermitian_eigenvector hG k, inner_smul_right,
          hG.eigenvectorBasis.inner_eq_one, mul_one]
      simp_rw [h3]
      exact hG.trace_eq_sum_eigenvalues.symm
    have htr_re : (Mᴴ * M).trace = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Matrix.diag_apply, M]
      change ∑ a : Fin d, star (ξ.ofLp (a, u)) * ξ.ofLp (a, u) =
        ∑ a : Fin d, (‖ξ.ofLp (a, u)‖ : ℂ) ^ 2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul']
    rw [htr_re] at h2
    exact_mod_cast h2
  rw [← hG_tr, sum_subtype_dite (fun k : Fin m ↦ y k ≠ 0) (fun k _ ↦ ‖y k‖ ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : y k = 0 <;> simp [hk]

private theorem gram_col_repr {d m : ℕ} (ξ : EuclideanSpace ℂ (Fin d × Fin m))
    (a : Fin d) (u : Fin m) :
    let M : Matrix (Fin d) (Fin m) ℂ := fun b v ↦ ξ.ofLp (b, v)
    let hG := Matrix.isHermitian_conjTranspose_mul_self M
    let uB := hG.eigenvectorBasis
    ξ.ofLp (a, u) = ∑ k : Fin m, starRingEnd ℂ ((uB k).ofLp u) *
      (M.toEuclideanLin (uB k)).ofLp a := by
  intro M hG uB
  let eu : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single u 1
  have heu : eu = ∑ k, ⟪uB k, eu⟫_ℂ • uB k := (uB.sum_repr' eu).symm
  have hy_eu : (M.toEuclideanLin eu).ofLp a = ξ.ofLp (a, u) := by
    change (M *ᵥ eu.ofLp) a = ξ.ofLp (a, u)
    rw [Matrix.mulVec]
    simp only [M, eu, dotProduct, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← hy_eu]
  conv_lhs => rw [heu]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ⟪uB k, eu⟫_ℂ = starRingEnd ℂ ((uB k).ofLp u) := by
    rw [PiLp.inner_apply]
    simp [eu, RCLike.inner_apply]
  rw [hinner]

/-- **Operator-norm bound on Fourier blocks**: for any $f : G \to U(d)$ and $\pi \in \widehat{G}$,
$\|\widehat{f}(\pi)\|_{\mathrm{op}} \le \sqrt{d / d_\pi}$. -/
theorem fourierBlock_opNorm_le {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (f : G → Matrix.unitaryGroup (Fin d) ℂ) (π : UnitaryDual G) :
    matrixOpNorm (fourierBlock (fun g ↦ (f g).1) π) ≤ √((d : ℝ) / (irrepDeg π : ℝ)) := by
  let F := fourierBlock (fun g ↦ (f g).1) π
  have hnonneg : 0 ≤ √((d : ℝ) / (irrepDeg π : ℝ)) := Real.sqrt_nonneg _
  rw [matrixOpNorm_le_iff hnonneg]
  intro η
  have hinner_bound : ∀ ξ : EuclideanSpace ℂ (Fin d × Fin (irrepDeg π)),
      ‖⟪ξ, Matrix.toEuclideanLin F η⟫_ℂ‖ ≤
        √((d : ℝ) / (irrepDeg π : ℝ)) * ‖ξ‖ * ‖η‖ := by
    intro ξ
    let Ξmat : Matrix (Fin d) (Fin (irrepDeg π)) ℂ := fun a u ↦ ξ.ofLp (a, u)
    let Hmat : Matrix (Fin d) (Fin (irrepDeg π)) ℂ := fun b v ↦ η.ofLp (b, v)
    let hGξ := Matrix.isHermitian_conjTranspose_mul_self Ξmat
    let hGη := Matrix.isHermitian_conjTranspose_mul_self Hmat
    let uB := hGξ.eigenvectorBasis
    let vB := hGη.eigenvectorBasis
    let y : Fin (irrepDeg π) → EuclideanSpace ℂ (Fin d) := fun k ↦ Ξmat.toEuclideanLin (uB k)
    let z : Fin (irrepDeg π) → EuclideanSpace ℂ (Fin d) := fun l ↦ Hmat.toEuclideanLin (vB l)
    let S := {k : Fin (irrepDeg π) // y k ≠ 0}
    let T := {l : Fin (irrepDeg π) // z l ≠ 0}
    let α : S → ℝ := fun k ↦ ‖y k.1‖
    let β : T → ℝ := fun l ↦ ‖z l.1‖
    let aVec : S → EuclideanSpace ℂ (Fin d) := fun k ↦ ((‖y k.1‖ : ℂ)⁻¹) • y k.1
    let bVec : T → EuclideanSpace ℂ (Fin d) := fun l ↦ ((‖z l.1‖ : ℂ)⁻¹) • z l.1
    have ha_ortho : Orthonormal ℂ aVec := gram_col_orthonormal Ξmat
    have hb_ortho : Orthonormal ℂ bVec := gram_col_orthonormal Hmat
    have hcardT : (Fintype.card T : ℝ) ≤ d := by
      have hle := hb_ortho.linearIndependent.fintype_card_le_finrank
      rw [finrank_euclideanSpace_fin] at hle
      exact_mod_cast hle
    have hα_sum : ∑ k : S, α k ^ 2 = ‖ξ‖ ^ 2 := gram_col_sum_sq ξ
    have hβ_sum : ∑ l : T, β l ^ 2 = ‖η‖ ^ 2 := gram_col_sum_sq η
    let w : Fin (irrepDeg π) → EuclideanSpace ℂ (Fin (irrepDeg π)) :=
      fun k ↦ WithLp.toLp 2 (fun u ↦ starRingEnd ℂ ((uB k).ofLp u))
    let w' : Fin (irrepDeg π) → EuclideanSpace ℂ (Fin (irrepDeg π)) :=
      fun l ↦ WithLp.toLp 2 (fun v ↦ starRingEnd ℂ ((vB l).ofLp v))
    have hschur : ∀ k l, ((Nat.card G : ℝ)⁻¹) *
        ∑ g : G, ‖⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ‖ ^ 2 =
        (irrepDeg π : ℝ)⁻¹ := fun k l ↦ by
      apply Complex.ofReal_injective
      have hterm : ∀ g : G,
          ((‖⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
            ∑ u', ∑ v', ∑ u, ∑ v,
              ((uB k).ofLp u * starRingEnd ℂ ((uB k).ofLp u')) *
                (starRingEnd ℂ ((irrepMatrix π g).1 u' v') * (irrepMatrix π g).1 u v) *
                (starRingEnd ℂ ((vB l).ofLp v) * (vB l).ofLp v') := fun g ↦ by
        rw [Complex.ofReal_pow, ← Complex.conj_mul']
        have hlin : ⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ =
            ∑ u, ∑ v, (uB k).ofLp u * (irrepMatrix π g).1 u v *
              starRingEnd ℂ ((vB l).ofLp v) := by
          rw [PiLp.inner_apply]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            w, w', RCLike.inner_apply, starRingEnd_self_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          change ((irrepMatrix π g).1 u v * starRingEnd ℂ ((vB l).ofLp v)) * (uB k).ofLp u = _
          ring
        rw [hlin]
        simp only [map_sum, map_mul, starRingEnd_self_apply]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        ring
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      simp_rw [hterm]
      rw [← sum_comm_five]
      have hreord : ((Nat.card G : ℂ)⁻¹ *
            ∑ u', ∑ v', ∑ u, ∑ v, ∑ g : G,
              ((uB k).ofLp u * starRingEnd ℂ ((uB k).ofLp u')) *
                (starRingEnd ℂ ((irrepMatrix π g).1 u' v') * (irrepMatrix π g).1 u v) *
                (starRingEnd ℂ ((vB l).ofLp v) * (vB l).ofLp v')) =
          ∑ u', ∑ v', ∑ u, ∑ v,
            ((uB k).ofLp u * starRingEnd ℂ ((uB k).ofLp u')) *
              ((Nat.card G : ℂ)⁻¹ * ∑ g : G,
                starRingEnd ℂ ((irrepMatrix π g).1 u' v') * (irrepMatrix π g).1 u v) *
              (starRingEnd ℂ ((vB l).ofLp v) * (vB l).ofLp v') := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
            Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hreord]
      simp_rw [expectation_conj_irrepMatrix_mul_irrepMatrix]
      simp only [dite_eq_left trivial]
      have hdiag : ∀ u' v', (∑ u, ∑ v, ((uB k).ofLp u * starRingEnd ℂ ((uB k).ofLp u')) *
          (if u' = u ∧ v' = v then (irrepDeg π : ℂ)⁻¹ else 0) *
          (starRingEnd ℂ ((vB l).ofLp v) * (vB l).ofLp v')) =
          (irrepDeg π : ℂ)⁻¹ * ((uB k).ofLp u' * starRingEnd ℂ ((uB k).ofLp u')) *
            (starRingEnd ℂ ((vB l).ofLp v') * (vB l).ofLp v') := fun u' v' ↦ by
        rw [Finset.sum_eq_single u']
        · rw [Finset.sum_eq_single v']
          · simp only [and_self, ↓reduceIte]; ring
          · intro v _ hv; simp [Ne.symm hv]
          · intro hv; exact absurd (Finset.mem_univ v') hv
        · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hu]
        · intro hu; exact absurd (Finset.mem_univ u') hu
      simp_rw [hdiag]
      have hfactor : (∑ u', ∑ v', (irrepDeg π : ℂ)⁻¹ *
            ((uB k).ofLp u' * starRingEnd ℂ ((uB k).ofLp u')) *
            (starRingEnd ℂ ((vB l).ofLp v') * (vB l).ofLp v')) =
          (irrepDeg π : ℂ)⁻¹ *
            (∑ u', (uB k).ofLp u' * starRingEnd ℂ ((uB k).ofLp u')) *
            (∑ v', starRingEnd ℂ ((vB l).ofLp v') * (vB l).ofLp v') := by
        rw [Finset.sum_congr rfl fun u' _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul,
          ← Finset.mul_sum]
      rw [hfactor]
      have hu1 : (∑ u', (uB k).ofLp u' * starRingEnd ℂ ((uB k).ofLp u')) = 1 := by
        have hi := uB.inner_eq_one k
        rw [PiLp.inner_apply] at hi
        simpa only [RCLike.inner_apply] using hi
      have hv1 : (∑ v', starRingEnd ℂ ((vB l).ofLp v') * (vB l).ofLp v') = 1 := by
        have hi := vB.inner_eq_one l
        rw [PiLp.inner_apply] at hi
        simpa only [RCLike.inner_apply, mul_comm] using hi
      rw [hu1, hv1, mul_one, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hξ_exp : ∀ a u, starRingEnd ℂ (ξ.ofLp (a, u)) =
        ∑ k : Fin (irrepDeg π), (uB k).ofLp u * starRingEnd ℂ ((y k).ofLp a) := fun a u ↦ by
      have hr := congrArg (starRingEnd ℂ) (gram_col_repr ξ a u)
      simpa only [map_sum, map_mul, starRingEnd_self_apply] using hr
    have hη_exp : ∀ b v, η.ofLp (b, v) =
        ∑ l : Fin (irrepDeg π), starRingEnd ℂ ((vB l).ofLp v) * (z l).ofLp b :=
      gram_col_repr η
    have hexpand : ⟪ξ, Matrix.toEuclideanLin F η⟫_ℂ =
        ∑ g : G, ∑ k : S, ∑ l : T,
          (((Nat.card G : ℝ)⁻¹ * α k * β l : ℝ) : ℂ) *
            ⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ *
            ⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ := by
      have h1 : ⟪ξ, Matrix.toEuclideanLin F η⟫_ℂ =
          (Nat.card G : ℂ)⁻¹ * ∑ g : G, ∑ a, ∑ u, ∑ b, ∑ v,
            starRingEnd ℂ (ξ.ofLp (a, u)) * (f g).1 a b *
              (irrepMatrix π g).1 u v * η.ofLp (b, v) := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, RCLike.inner_apply, F, fourierBlock_def, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.kronecker_apply, smul_eq_mul]
        have hexp : ∀ a u,
            (∑ b : Fin d, ∑ v : Fin (irrepDeg π),
              ((Nat.card G : ℂ)⁻¹ * ∑ g : G, (f g).1 a b * (irrepMatrix π g).1 u v) *
                η.ofLp (b, v)) * starRingEnd ℂ (ξ.ofLp (a, u)) =
            ∑ b : Fin d, ∑ v : Fin (irrepDeg π), ∑ g : G,
              (Nat.card G : ℂ)⁻¹ * (starRingEnd ℂ (ξ.ofLp (a, u)) * (f g).1 a b *
                (irrepMatrix π g).1 u v * η.ofLp (b, v)) := fun a u ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          ring
        rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ hexp a u]
        rw [sum_comm_five, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp_rw [← Finset.mul_sum]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hterm_g : (∑ a, ∑ u, ∑ b, ∑ v,
            starRingEnd ℂ (ξ.ofLp (a, u)) * (f g).1 a b * (irrepMatrix π g).1 u v *
              η.ofLp (b, v)) =
          ∑ k : Fin (irrepDeg π), ∑ l : Fin (irrepDeg π),
            ⟪y k, Matrix.toEuclideanLin (f g).1 (z l)⟫_ℂ *
              ⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ := by
        have hstep1 : ∀ a u b v,
            starRingEnd ℂ (ξ.ofLp (a, u)) * (f g).1 a b * (irrepMatrix π g).1 u v *
              η.ofLp (b, v) =
            ∑ k : Fin (irrepDeg π), ∑ l : Fin (irrepDeg π),
              (starRingEnd ℂ ((y k).ofLp a) * (f g).1 a b * (z l).ofLp b) *
              ((uB k).ofLp u * (irrepMatrix π g).1 u v * starRingEnd ℂ ((vB l).ofLp v)) :=
          fun a u b v ↦ by
            rw [hξ_exp a u, hη_exp b v, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hstep1]
        have hs1 := sum_comm_five (fun a u b v k ↦ ∑ l : Fin (irrepDeg π),
          (starRingEnd ℂ ((y k).ofLp a) * (f g).1 a b * (z l).ofLp b) *
            ((uB k).ofLp u * (irrepMatrix π g).1 u v * starRingEnd ℂ ((vB l).ofLp v)))
        rw [hs1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_comm_five]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hpair : (∑ a, ∑ u, ∑ b, ∑ v,
              (starRingEnd ℂ ((y k).ofLp a) * (f g).1 a b * (z l).ofLp b) *
              ((uB k).ofLp u * (irrepMatrix π g).1 u v * starRingEnd ℂ ((vB l).ofLp v))) =
            (∑ a, ∑ b, starRingEnd ℂ ((y k).ofLp a) * (f g).1 a b * (z l).ofLp b) *
              (∑ u, ∑ v, (uB k).ofLp u * (irrepMatrix π g).1 u v *
                starRingEnd ℂ ((vB l).ofLp v)) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          calc (∑ b, (starRingEnd ℂ ((y k).ofLp a) * (f g).1 a b * (z l).ofLp b) *
                  ∑ u, ∑ v, (uB k).ofLp u * (irrepMatrix π g).1 u v *
                    starRingEnd ℂ ((vB l).ofLp v))
              = ∑ b, ∑ u, ∑ v, (starRingEnd ℂ ((y k).ofLp a) * (f g).1 a b * (z l).ofLp b) *
                  ((uB k).ofLp u * (irrepMatrix π g).1 u v * starRingEnd ℂ ((vB l).ofLp v)) := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
            _ = _ := Finset.sum_comm
        rw [hpair]
        congr 1
        · rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        · rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, w, w', Finset.sum_mul, starRingEnd_self_apply]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          change _ = ((irrepMatrix π g).1 u v * starRingEnd ℂ ((vB l).ofLp v)) * (uB k).ofLp u
          ring
      rw [hterm_g, Finset.mul_sum]
      have hyz : ∀ k l : Fin (irrepDeg π),
          (Nat.card G : ℂ)⁻¹ *
            (⟪y k, Matrix.toEuclideanLin (f g).1 (z l)⟫_ℂ *
              ⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ) =
          if hk : y k ≠ 0 then if hl : z l ≠ 0 then
            (((Nat.card G : ℝ)⁻¹ * α ⟨k, hk⟩ * β ⟨l, hl⟩ : ℝ) : ℂ) *
              ⟪aVec ⟨k, hk⟩, Matrix.toEuclideanLin (f g).1 (bVec ⟨l, hl⟩)⟫_ℂ *
              ⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ
          else 0 else 0 := fun k l ↦ by
        by_cases hk : y k = 0
        · simp [hk]
        · by_cases hl : z l = 0
          · simp [hk, hl]
          · rw [dite_eq_left hk, dite_eq_left hl]
            have hyk : y k = (‖y k‖ : ℂ) • aVec ⟨k, hk⟩ := by
              simp only [aVec, smul_smul]
              rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)), one_smul]
            have hzl : z l = (‖z l‖ : ℂ) • bVec ⟨l, hl⟩ := by
              simp only [bVec, smul_smul]
              rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hl)), one_smul]
            conv_lhs =>
              rw [hyk, hzl, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast
            simp only [α, β]
            ring
      have hsum_k : (∑ k : Fin (irrepDeg π), (Nat.card G : ℂ)⁻¹ *
            ∑ l : Fin (irrepDeg π), ⟪y k, Matrix.toEuclideanLin (f g).1 (z l)⟫_ℂ *
              ⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ) =
          ∑ k : Fin (irrepDeg π), if hk : y k ≠ 0 then ∑ l : Fin (irrepDeg π),
            if hl : z l ≠ 0 then
              (((Nat.card G : ℝ)⁻¹ * α ⟨k, hk⟩ * β ⟨l, hl⟩ : ℝ) : ℂ) *
                ⟪aVec ⟨k, hk⟩, Matrix.toEuclideanLin (f g).1 (bVec ⟨l, hl⟩)⟫_ℂ *
                ⟪w k, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l)⟫_ℂ
            else 0 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        by_cases hk : y k = 0
        · simp [hk]
        · rw [dite_eq_left hk]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hyz k l, dite_eq_left hk]
      rw [hsum_k, ← sum_subtype_dite (fun k : Fin (irrepDeg π) ↦ y k ≠ 0)]
      exact Finset.sum_congr rfl fun k _ ↦
        (sum_subtype_dite (fun l : Fin (irrepDeg π) ↦ z l ≠ 0) _).symm
    have hcs : ‖⟪ξ, Matrix.toEuclideanLin F η⟫_ℂ‖ ^ 2 ≤
        ((d : ℝ) / (irrepDeg π : ℝ)) * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
      let cG : ℝ := √((Nat.card G : ℝ)⁻¹)
      have hcG_sq : cG ^ 2 = (Nat.card G : ℝ)⁻¹ :=
        Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
      have htri : ‖⟪ξ, Matrix.toEuclideanLin F η⟫_ℂ‖ ≤
          ∑ g : G, ∑ k : S, ∑ l : T,
            (cG * β l * ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖) *
            (cG * α k * ‖⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ‖) := by
        rw [hexpand]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)))
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))
            (norm_nonneg _))]
        refine le_of_eq ?_
        calc (Nat.card G : ℝ)⁻¹ * α k * β l *
                ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ *
                ‖⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ‖
            = (cG * cG) * α k * β l *
                ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ *
                ‖⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ‖ := by
              rw [← sq, hcG_sq]
          _ = _ := by ring
      let idxSet :=
        (Finset.univ : Finset G) ×ˢ ((Finset.univ : Finset S) ×ˢ (Finset.univ : Finset T))
      have htri_prod : ‖⟪ξ, Matrix.toEuclideanLin F η⟫_ℂ‖ ≤
          ∑ p ∈ idxSet,
            (cG * β p.2.2 * ‖⟪aVec p.2.1, Matrix.toEuclideanLin (f p.1).1 (bVec p.2.2)⟫_ℂ‖) *
            (cG * α p.2.1 *
              ‖⟪w p.2.1.1, Matrix.toEuclideanLin (irrepMatrix π p.1).1 (w' p.2.2.1)⟫_ℂ‖) :=
        htri.trans_eq (by simp only [idxSet, Finset.sum_product])
      have hsq1 : ‖⟪ξ, Matrix.toEuclideanLin F η⟫_ℂ‖ ^ 2 ≤
          (∑ p ∈ idxSet,
            (cG * β p.2.2 * ‖⟪aVec p.2.1, Matrix.toEuclideanLin (f p.1).1 (bVec p.2.2)⟫_ℂ‖) ^ 2) *
          (∑ p ∈ idxSet,
            (cG * α p.2.1 *
              ‖⟪w p.2.1.1, Matrix.toEuclideanLin (irrepMatrix π p.1).1 (w' p.2.2.1)⟫_ℂ‖) ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) htri_prod 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq idxSet _ _)
      have hC1 : (∑ p ∈ idxSet,
          (cG * β p.2.2 * ‖⟪aVec p.2.1, Matrix.toEuclideanLin (f p.1).1 (bVec p.2.2)⟫_ℂ‖) ^ 2) ≤
          ‖η‖ ^ 2 := by
        simp only [idxSet, Finset.sum_product]
        have hterm : ∀ g : G, ∀ k : S, ∀ l : T,
            (cG * β l * ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖) ^ 2 =
            (Nat.card G : ℝ)⁻¹ *
              (β l ^ 2 * ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ ^ 2) :=
          fun _ _ _ ↦ by rw [mul_pow, mul_pow, hcG_sq]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hinner_b : ∀ g : G, ∀ l : T,
            ∑ k : S, ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ ^ 2 ≤ 1 := fun g l ↦ by
          have hbessel := ha_ortho.sum_inner_products_le (s := Finset.univ)
            (Matrix.toEuclideanLin (f g).1 (bVec l))
          have hnorm_fg : ‖Matrix.toEuclideanLin (f g).1 (bVec l)‖ ^ 2 = 1 := by
            have hstar : (f g).1ᴴ * (f g).1 = 1 := by
              simpa only [Matrix.star_eq_conjTranspose] using
                Matrix.mem_unitaryGroup_iff'.mp (f g).2
            have hin : ⟪Matrix.toEuclideanLin (f g).1 (bVec l),
                  Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ = ⟪bVec l, bVec l⟫_ℂ := by
              have hl : ⟪Matrix.toEuclideanLin (f g).1 (bVec l),
                    Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ =
                  ⟪bVec l, ((f g).1ᴴ * (f g).1).toEuclideanLin (bVec l)⟫_ℂ := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
                  Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
              rw [hl, hstar]
              change ⟪bVec l, (Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℂ)) (bVec l)⟫_ℂ = _
              simp
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
            have hin_r : ‖Matrix.toEuclideanLin (f g).1 (bVec l)‖ ^ 2 = ‖bVec l‖ ^ 2 := by
              exact_mod_cast hin
            rw [hin_r, hb_ortho.1 l, one_pow]
          exact hbessel.trans hnorm_fg.le
        have hstep_g : ∀ g : G,
            ∑ k : S, ∑ l : T, β l ^ 2 *
              ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ ^ 2 ≤ ‖η‖ ^ 2 := fun g ↦ by
          rw [Finset.sum_comm]
          calc ∑ l : T, ∑ k : S, β l ^ 2 *
                  ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ ^ 2
              = ∑ l : T, β l ^ 2 * ∑ k : S,
                  ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ ^ 2 :=
                Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]
            _ ≤ ∑ l : T, β l ^ 2 * 1 := Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (hinner_b g l) (sq_nonneg _)
            _ = ‖η‖ ^ 2 := by simp [hβ_sum]
        calc (Nat.card G : ℝ)⁻¹ * ∑ g : G, ∑ k : S, ∑ l : T, β l ^ 2 *
                ‖⟪aVec k, Matrix.toEuclideanLin (f g).1 (bVec l)⟫_ℂ‖ ^ 2
            ≤ (Nat.card G : ℝ)⁻¹ * ∑ _g : G, ‖η‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hstep_g g)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = ‖η‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
                ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
      have hC2 : (∑ p ∈ idxSet,
          (cG * α p.2.1 *
            ‖⟪w p.2.1.1, Matrix.toEuclideanLin (irrepMatrix π p.1).1 (w' p.2.2.1)⟫_ℂ‖) ^ 2) ≤
          ((d : ℝ) / (irrepDeg π : ℝ)) * ‖ξ‖ ^ 2 := by
        simp only [idxSet, Finset.sum_product]
        have hterm : ∀ g : G, ∀ k : S, ∀ l : T,
            (cG * α k * ‖⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ‖) ^ 2 =
            α k ^ 2 * ((Nat.card G : ℝ)⁻¹ *
              ‖⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ‖ ^ 2) :=
          fun _ _ _ ↦ by rw [mul_pow, mul_pow, hcG_sq]; ring
        simp_rw [hterm]
        calc ∑ g : G, ∑ k : S, ∑ l : T, α k ^ 2 * ((Nat.card G : ℝ)⁻¹ *
                ‖⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ‖ ^ 2)
            = ∑ k : S, ∑ l : T, α k ^ 2 * ((Nat.card G : ℝ)⁻¹ * ∑ g : G,
                ‖⟪w k.1, Matrix.toEuclideanLin (irrepMatrix π g).1 (w' l.1)⟫_ℂ‖ ^ 2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp_rw [← Finset.mul_sum]
          _ = ∑ k : S, ∑ _l : T, α k ^ 2 * (irrepDeg π : ℝ)⁻¹ :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hschur k.1 l.1]
          _ = (Fintype.card T : ℝ) / (irrepDeg π : ℝ) * ‖ξ‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
              have hswap : (∑ x : S, (Fintype.card T : ℝ) * (α x ^ 2 * (irrepDeg π : ℝ)⁻¹)) =
                  (Fintype.card T : ℝ) * (irrepDeg π : ℝ)⁻¹ * ∑ x : S, α x ^ 2 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hswap, hα_sum]
          _ ≤ ((d : ℝ) / (irrepDeg π : ℝ)) * ‖ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcardT (Nat.cast_nonneg _))
                (sq_nonneg _)
      exact hsq1.trans ((mul_le_mul hC1 hC2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
    have hrhs_sq : ((d : ℝ) / (irrepDeg π : ℝ)) * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 =
        (√((d : ℝ) / (irrepDeg π : ℝ)) * ‖ξ‖ * ‖η‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    rw [hrhs_sq] at hcs
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (mul_nonneg hnonneg (norm_nonneg _)) (norm_nonneg _)) (by simpa [sq] using hcs)
  have hnorm_sq := hinner_bound (Matrix.toEuclideanLin F η)
  rw [inner_self_eq_norm_sq_to_K] at hnorm_sq
  have hnorm_norm : ‖(‖Matrix.toEuclideanLin F η‖ : ℂ) ^ 2‖ =
      ‖Matrix.toEuclideanLin F η‖ ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  change ‖(‖Matrix.toEuclideanLin F η‖ : ℂ) ^ 2‖ ≤ _ at hnorm_sq
  rw [hnorm_norm] at hnorm_sq
  by_cases hzero : ‖Matrix.toEuclideanLin F η‖ = 0
  · change ‖Matrix.toEuclideanLin F η‖ ≤ _
    rw [hzero]
    exact mul_nonneg hnonneg (norm_nonneg _)
  · have hpos_norm : 0 < ‖Matrix.toEuclideanLin F η‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [sq] at hnorm_sq
    exact le_of_mul_le_mul_right (by linarith [hnorm_sq]) hpos_norm

open scoped ComplexOrder in
/-- Trace inequality $\mathrm{Re}\,\mathrm{tr}(F F^* F) \le
\|F\|_{\mathrm{op}} \|F\|_{\mathrm{HS}}^2$ for any square complex matrix $F$. -/
private theorem abs_re_trace_mul_conjTranspose_mul_le_opNorm_mul_hsNorm_sq {n : Type*}
    [Fintype n] [DecidableEq n] (F : Matrix n n ℂ) :
    Complex.re (F * Fᴴ * F).trace ≤ matrixOpNorm F * matrixHSNorm F ^ 2 := by
  let H := Fᴴ * F
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self F
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  let b := hH_herm.eigenvectorBasis
  have htr_re : Complex.re (F * Fᴴ * F).trace =
      ∑ i : n, Complex.re ⟪b i, (F * Fᴴ * F).toEuclideanLin (b i)⟫_ℂ := by
    have htr : (F * Fᴴ * F).trace = ∑ i : n, ⟪b i, (F * Fᴴ * F).toEuclideanLin (b i)⟫_ℂ := by
      rw [← LinearMap.trace_eq_sum_inner _ b, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.trace_toLin_eq]
    rw [htr]
    exact Complex.re_sum _ _
  have hH_eig : ∀ i : n, H.toEuclideanLin (b i) = (hH_herm.eigenvalues i : ℂ) • b i :=
    fun i ↦ toEuclideanLin_hermitian_eigenvector hH_herm i
  have hterm : ∀ i : n,
      Complex.re ⟪b i, (F * Fᴴ * F).toEuclideanLin (b i)⟫_ℂ ≤
        matrixOpNorm F * hH_herm.eigenvalues i := fun i ↦ by
    have h1 : ⟪b i, (F * Fᴴ * F).toEuclideanLin (b i)⟫_ℂ =
        ⟪Fᴴ.toEuclideanLin (b i), H.toEuclideanLin (b i)⟫_ℂ := by
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint F
      rw [show (F * Fᴴ * F).toEuclideanLin (b i) = F.toEuclideanLin (H.toEuclideanLin (b i)) from by
        simp only [H, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          Matrix.mul_assoc]]
      rw [← LinearMap.adjoint_inner_left, ← hadj]
    rw [h1, hH_eig i, inner_smul_right]
    have hle : Complex.re ((hH_herm.eigenvalues i : ℂ) * ⟪Fᴴ.toEuclideanLin (b i), b i⟫_ℂ) ≤
        hH_herm.eigenvalues i * ‖⟪Fᴴ.toEuclideanLin (b i), b i⟫_ℂ‖ := by
      rw [Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hH_psd.eigenvalues_nonneg i)
    have hcs : ‖⟪Fᴴ.toEuclideanLin (b i), b i⟫_ℂ‖ ≤ matrixOpNorm F :=
      (norm_inner_le_norm _ _).trans (by
        rw [b.norm_eq_one, mul_one]
        exact (norm_toEuclideanLin_le_matrixOpNorm Fᴴ (b i)).trans
          (by rw [b.norm_eq_one, mul_one, matrixOpNorm_conjTranspose]))
    exact hle.trans ((mul_le_mul_of_nonneg_left hcs (hH_psd.eigenvalues_nonneg i)).trans_eq
      (mul_comm _ _))
  have hsum_eig : ∑ i : n, hH_herm.eigenvalues i = matrixHSNorm F ^ 2 := by
    have h1 := hH_herm.trace_eq_sum_eigenvalues
    have htr : H.trace = ((matrixHSNorm F ^ 2 : ℝ) : ℂ) := by
      have hre := matrixHSNorm_sq_eq_re_trace_conjTranspose_mul F
      have him : H.trace.im = 0 := by
        have hh := congrArg Matrix.trace hH_herm.eq
        rw [Matrix.trace_conjTranspose] at hh
        exact Complex.conj_eq_iff_im.mp hh
      apply Complex.ext
      · change H.trace.re = (matrixHSNorm F ^ 2 : ℝ)
        simpa [H] using hre.symm
      · change H.trace.im = 0
        exact him
    rw [htr] at h1
    have h2 : ∑ i : n, ((hH_herm.eigenvalues i : ℝ) : ℂ) = ((matrixHSNorm F ^ 2 : ℝ) : ℂ) := h1.symm
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h2)
  rw [htr_re]
  calc ∑ i : n, Complex.re ⟪b i, (F * Fᴴ * F).toEuclideanLin (b i)⟫_ℂ
      ≤ ∑ i : n, matrixOpNorm F * hH_herm.eigenvalues i := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = matrixOpNorm F * ∑ i : n, hH_herm.eigenvalues i := by rw [← Finset.mul_sum]
    _ = matrixOpNorm F * matrixHSNorm F ^ 2 := by rw [hsum_eig]

/-- **Cubic Fourier support bound**: if $f : G \to U(d)$ has all nonzero Fourier blocks
supported in $\Omega \subseteq \widehat{G}$ with $\min_{\pi \in \Omega} d_\pi \ge D$, then
$\mathrm{Re}\,\mathbb{E}_{g,h} \mathrm{tr}(f(gh)^* f(g) f(h)) \le d \sqrt{d / D}$. -/
theorem cubic_fourier_support_le {G : Type*} [Group G] [Fintype G] {d D : ℕ} (hD : 0 < D)
    (f : G → Matrix.unitaryGroup (Fin d) ℂ) (Ω : Finset (UnitaryDual G))
    (hΩ : ∀ π : UnitaryDual G, π ∉ Ω → fourierBlock (fun g ↦ (f g).1) π = 0)
    (hmin : ∀ π ∈ Ω, D ≤ irrepDeg π) :
    Complex.re (((Nat.card G : ℂ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
        ((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace) ≤
      (d : ℝ) * √((d : ℝ) / (D : ℝ)) := by
  let fMat : G → Matrix (Fin d) (Fin d) ℂ := fun g ↦ (f g).1
  rw [cubic_fourier_identity fMat]
  change (∑ π : UnitaryDual G, (irrepDeg π : ℂ) *
      (fourierBlock fMat π * (fourierBlock fMat π)ᴴ * fourierBlock fMat π).trace).re ≤ _
  rw [Complex.re_sum]
  have hterm : ∀ π : UnitaryDual G,
      Complex.re ((irrepDeg π : ℂ) *
        (fourierBlock fMat π * (fourierBlock fMat π)ᴴ * fourierBlock fMat π).trace) ≤
        √((d : ℝ) / (D : ℝ)) * ((irrepDeg π : ℝ) * matrixHSNorm (fourierBlock fMat π) ^ 2) := by
    intro π
    by_cases hπ : π ∈ Ω
    · rw [show (irrepDeg π : ℂ) = (((irrepDeg π : ℝ) : ℂ)) from rfl, Complex.re_ofReal_mul]
      have htr := abs_re_trace_mul_conjTranspose_mul_le_opNorm_mul_hsNorm_sq (fourierBlock fMat π)
      have hop := (fourierBlock_opNorm_le f π).trans (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (Nat.cast_pos.mpr hD)
          (Nat.cast_le.mpr (hmin π hπ))))
      calc (irrepDeg π : ℝ) *
            Complex.re (fourierBlock fMat π * (fourierBlock fMat π)ᴴ * fourierBlock fMat π).trace
          ≤ (irrepDeg π : ℝ) *
              (matrixOpNorm (fourierBlock fMat π) * matrixHSNorm (fourierBlock fMat π) ^ 2) :=
            mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)
        _ ≤ (irrepDeg π : ℝ) *
              (√((d : ℝ) / (D : ℝ)) * matrixHSNorm (fourierBlock fMat π) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hop (sq_nonneg _))
              (Nat.cast_nonneg _)
        _ = _ := by ring
    · rw [hΩ π hπ]
      simp [matrixHSNorm_zero]
  refine (Finset.sum_le_sum fun π _ ↦ hterm π).trans ?_
  rw [← Finset.mul_sum, matrix_plancherel fMat]
  have hnorm_f : ∀ g : G, matrixHSNorm (fMat g) ^ 2 = (d : ℝ) := fun g ↦ by
    rw [matrixHSNorm_sq_eq_re_trace_conjTranspose_mul]
    have hunit : (fMat g)ᴴ * fMat g = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, fMat] using Matrix.mem_unitaryGroup_iff'.mp (f g).2
    rw [hunit, Matrix.trace_one, Fintype.card_fin]
    simp
  have havg : ((Nat.card G : ℝ)⁻¹) * ∑ g : G, matrixHSNorm (fMat g) ^ 2 = (d : ℝ) := by
    simp only [hnorm_f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  rw [havg, mul_comm]

private theorem fourierBlock_eq_zero_of_ne_neg_id {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (z : G) (hz_center : z ∈ Subgroup.center G) (hz_sq : z * z = 1)
    (f : G → Matrix.unitaryGroup (Fin d) ℂ)
    (hf_neg : ∀ g : G, (f (z * g)).1 = -(f g).1)
    {π : UnitaryDual G} (hne : irrepRepresentation π z ≠ -LinearMap.id) :
    fourierBlock (fun g ↦ (f g).1) π = 0 := by
  let hz_inter :
      Representation.IntertwiningMap (irrepRepresentation π) (irrepRepresentation π) :=
    { toLinearMap := irrepRepresentation π z
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
        have hcomm := Subgroup.mem_center_iff.mp hz_center g
        change (irrepRepresentation π z * irrepRepresentation π g) v =
          (irrepRepresentation π g * irrepRepresentation π z) v
        rw [← map_mul, ← map_mul, hcomm] }
  have _ : (irrepRepresentation π).IsIrreducible := isIrreducible_irrepRepresentation π
  obtain ⟨ω, hω⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := irrepRepresentation π)).2 hz_inter
  have hmat_z : (irrepMatrix π z).1 = ω • (1 : Matrix (Fin (irrepDeg π)) (Fin (irrepDeg π)) ℂ) := by
    apply (Matrix.toLinAlgEquiv' : Matrix _ _ ℂ ≃ₐ[ℂ] _).injective
    change irrepRepresentation π z = Matrix.toLinAlgEquiv' (ω • 1)
    have h1 : irrepRepresentation π z = hz_inter.toLinearMap := rfl
    rw [h1, ← hω, map_smul, map_one]; rfl
  have hω_sq : ω * ω = 1 := by
    have h1 : (irrepMatrix π (z * z)).1 = 1 := by rw [hz_sq, map_one, OneMemClass.coe_one]
    rw [map_mul, Submonoid.coe_mul, hmat_z, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul] at h1
    have h00 := congrFun (congrFun h1 ⟨0, irrepDeg_pos π⟩) ⟨0, irrepDeg_pos π⟩
    simpa [Matrix.one_apply] using h00
  have hω_one : ω = 1 := (mul_self_eq_one_iff.mp hω_sq).resolve_right fun hneg ↦ hne <| by
    rw [irrepRepresentation_apply, hmat_z, hneg, neg_one_smul, map_neg, map_one]
    rfl
  have hF_neg : fourierBlock (fun g ↦ (f g).1) π = -fourierBlock (fun g ↦ (f g).1) π := by
    have hshift : fourierBlock (fun g ↦ (f g).1) π =
        ((Nat.card G : ℂ)⁻¹) • ∑ g : G, (f (z * g)).1 ⊗ₖ (irrepMatrix π (z * g)).1 := by
      rw [fourierBlock_def]
      congr 1
      exact (Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun _ ↦ rfl).symm
    conv_lhs => rw [hshift]
    have hterm : ∀ g : G, (f (z * g)).1 ⊗ₖ (irrepMatrix π (z * g)).1 =
        -((f g).1 ⊗ₖ (irrepMatrix π g).1) := fun g ↦ by
      have hzg : (irrepMatrix π (z * g)).1 = (irrepMatrix π g).1 := by
        rw [map_mul, Submonoid.coe_mul, hmat_z, hω_one, one_smul, Matrix.one_mul]
      rw [hf_neg g, hzg, ← neg_one_smul ℂ (f g).1,
        ← neg_one_smul ℂ ((f g).1 ⊗ₖ (irrepMatrix π g).1), Matrix.smul_kronecker]
    simp_rw [hterm, Finset.sum_neg_distrib, smul_neg]
    rw [← fourierBlock_def]
  ext p q
  have hpq := congrFun (congrFun hF_neg p) q
  exact CharZero.eq_neg_self_iff.mp hpq

/-- If $d > 0$, $z \in Z(G)$ is a central involution, and $f : G \to U(d)$ satisfies
$f(z g) = -f(g)$, then there exists $\pi \in \widehat{G}$ with $\pi(z) = -I$. -/
theorem exists_irrepRepresentation_eq_neg_id {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (hd : 0 < d) (z : G) (hz_center : z ∈ Subgroup.center G) (hz_sq : z * z = 1)
    (f : G → Matrix.unitaryGroup (Fin d) ℂ)
    (hf_neg : ∀ g : G, (f (z * g)).1 = -(f g).1) :
    ∃ π : UnitaryDual G, irrepRepresentation π z = -LinearMap.id := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ π : UnitaryDual G, fourierBlock (fun g ↦ (f g).1) π = 0 :=
    fun π ↦ fourierBlock_eq_zero_of_ne_neg_id z hz_center hz_sq f hf_neg (hnone π)
  have hplan := matrix_plancherel (fun g ↦ (f g).1)
  simp only [hzero, matrixHSNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero] at hplan
  have hnorm_f : ∀ g : G, matrixHSNorm (f g).1 ^ 2 = (d : ℝ) := fun g ↦ by
    rw [matrixHSNorm_sq_eq_re_trace_conjTranspose_mul]
    have hunit : (f g).1ᴴ * (f g).1 = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (f g).2
    rw [hunit, Matrix.trace_one, Fintype.card_fin]; simp
  simp only [hnorm_f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at hplan
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul] at hplan
  linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)]

/-- **Central-character obstruction / Fourier lower bound**: if $z \in Z(G)$ is a central
involution ($z^2 = 1$), $f : G \to U(d)$ satisfies $f(z g) = -f(g)$ for all $g \in G$, and
every irreducible complex representation $\pi$ of $G$ with $\pi(z) = -I$ has dimension at least
$D_- \ge 1$, then
$\mathbb{E}_{g,h \in G} \|f(gh) - f(g)f(h)\|_{2,d}^2 \ge 2 (1 - \sqrt{d / D_-})$. -/
theorem central_character_obstruction {G : Type*} [Group G] [Fintype G] {d D_minus : ℕ}
    (hd : 0 < d) (hD : 0 < D_minus) (z : G) (hz_center : z ∈ Subgroup.center G)
    (hz_sq : z * z = 1) (f : G → Matrix.unitaryGroup (Fin d) ℂ)
    (hf_neg : ∀ g : G, (f (z * g)).1 = -(f g).1)
    (hD_bound : ∀ (π : UnitaryDual G),
      irrepRepresentation π z = -LinearMap.id → D_minus ≤ irrepDeg π) :
    ((Nat.card G : ℝ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
        matrixNorm2 ((f (g * h)).1 - (f g).1 * (f h).1) ^ 2 ≥
      2 * (1 - √((d : ℝ) / (D_minus : ℝ))) := by
  classical
  let Ω := Finset.univ.filter fun π : UnitaryDual G ↦ irrepRepresentation π z = -LinearMap.id
  have hΩ_support : ∀ π : UnitaryDual G, π ∉ Ω → fourierBlock (fun g ↦ (f g).1) π = 0 :=
    fun π hπ ↦ fourierBlock_eq_zero_of_ne_neg_id z hz_center hz_sq f hf_neg (by simpa [Ω] using hπ)
  have hcubic := cubic_fourier_support_le hD f Ω hΩ_support
    (fun π hπ ↦ hD_bound π ((Finset.mem_filter.mp hπ).2))
  have hdiff_id : ∀ g h : G,
      matrixNorm2 ((f (g * h)).1 - (f g).1 * (f h).1) ^ 2 =
        2 - 2 / (d : ℝ) * Complex.re (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace) := by
    intro g h
    rw [matrixNorm2_sq, Fintype.card_fin, matrixHSNorm_sq_eq_re_trace_conjTranspose_mul]
    let A := (f (g * h)).1
    let B := (f g).1 * (f h).1
    have hA : Aᴴ * A = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, A] using
        Matrix.mem_unitaryGroup_iff'.mp (f (g * h)).2
    have hB : Bᴴ * B = 1 := by
      have hm := Matrix.mem_unitaryGroup_iff'.mp (f g * f h).2
      simpa only [Matrix.star_eq_conjTranspose, Submonoid.coe_mul, B] using hm
    have hexp : (A - B)ᴴ * (A - B) = 2 • (1 : Matrix (Fin d) (Fin d) ℂ) - Aᴴ * B - Bᴴ * A := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA, hB,
        two_smul]; abel
    have htr_BA : RCLike.re (Bᴴ * A).trace = RCLike.re (Aᴴ * B).trace := by
      have hc : (Bᴴ * A).trace = star ((Aᴴ * B).trace) := by
        rw [← Matrix.trace_conjTranspose]
        congr 1
        simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [hc]; simp
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, map_sub, map_sub, htr_BA]
    have h2d : RCLike.re (2 • (d : ℂ)) = 2 * (d : ℝ) := by
      change Complex.re (2 • (d : ℂ)) = 2 * (d : ℝ)
      rw [two_smul, Complex.add_re, Complex.natCast_re, two_mul]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hAB : RCLike.re (Aᴴ * B).trace =
        Complex.re (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace) := by
      simp only [A, B, Matrix.mul_assoc]; rfl
    rw [h2d, hAB]
    field_simp
    ring
  simp_rw [hdiff_id]
  have hsum_const : ((Nat.card G : ℝ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
      (2 - 2 / (d : ℝ) * Complex.re (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace)) =
      2 - 2 / (d : ℝ) * Complex.re (((Nat.card G : ℂ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
        (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ← Finset.mul_sum]
    have hinv_sq : ((Nat.card G : ℝ)⁻¹) ^ 2 * ((Nat.card G : ℝ) * ((Nat.card G : ℝ) * 2)) = 2 := by
      have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      field_simp
    have hre : Complex.re (((Nat.card G : ℂ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
          (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace)) =
        ((Nat.card G : ℝ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
          Complex.re (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace) := by
      rw [show (((Nat.card G : ℂ)⁻¹) ^ 2) = ((((Nat.card G : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) by
        push_cast; rfl, Complex.re_ofReal_mul]
      congr 1
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Complex.re_sum _ _
    rw [mul_sub, hinv_sq, hre]
    ring
  rw [hsum_const]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmul : (2 / (d : ℝ)) * Complex.re (((Nat.card G : ℂ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
      (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace)) ≤ 2 * √((d : ℝ) / (D_minus : ℝ)) := by
    calc (2 / (d : ℝ)) * Complex.re (((Nat.card G : ℂ)⁻¹) ^ 2 * ∑ g : G, ∑ h : G,
            (((f (g * h)).1ᴴ * (f g).1 * (f h).1).trace))
        ≤ (2 / (d : ℝ)) * ((d : ℝ) * √((d : ℝ) / (D_minus : ℝ))) :=
          mul_le_mul_of_nonneg_left hcubic (div_nonneg zero_le_two hd_pos.le)
      _ = 2 * √((d : ℝ) / (D_minus : ℝ)) := by field_simp
  linarith

end MatrixFourier

end Papers.arxiv_2608_08246
