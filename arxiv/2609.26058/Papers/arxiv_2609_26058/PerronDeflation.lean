module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rank-One Perron Deflation for Row-Stochastic Matrices

Formalization of Lemma `lem:perron-deflation` from Section 2.1 ("Perron deflation forces boundary
contact") of *A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* `perron_deflation`: rank-one deflation `B = A - u *ᵥ πᵀ` of an irreducible row-stochastic
  matrix with stationary distribution `π` preserves all non-Perron eigenvalues and algebraic
  multiplicities while scaling the deflated Perron root `1 - π ⬝ᵥ u` to `1` via diagonal
  similarity `C = r⁻¹ • (D⁻¹ * B * D)`.
* `exists_pos_vec_perron_deflation`: whenever `A` has a strictly positive row, there exists a
  nonnegative vector `u` realizing the deflation hypotheses.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2609_26058

private lemma charpoly_smul_comp_C_mul_X {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (M : Matrix ι ι R) (c : R) :
    ((c • M).charpoly).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C c ^ Fintype.card ι * M.charpoly := by
  let φ : Polynomial R →+* Polynomial R := Polynomial.compRingHom (Polynomial.C c * Polynomial.X)
  have hφ_eq : ∀ p : Polynomial R, φ p = p.comp (Polynomial.C c * Polynomial.X) := fun _ ↦ rfl
  have hmat : φ.mapMatrix (Matrix.charmatrix (c • M)) = Polynomial.C c • Matrix.charmatrix M := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, hφ_eq]
    by_cases hij : i = j
    · subst hij; simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub]
    · simp [hij, Polynomial.C_comp]
  rw [← hφ_eq, Matrix.charpoly, RingHom.map_det, hmat, Matrix.det_smul]; rfl

private lemma rootMultiplicity_map_ofReal {p : Polynomial ℝ} (hp : p ≠ 0) (x : ℝ) :
    (p.map Complex.ofRealHom).rootMultiplicity (x : ℂ) = p.rootMultiplicity x := by
  obtain ⟨q, hq_eq, hq_ndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have hq_eval : q.eval x ≠ 0 := fun h ↦ hq_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hmap : p.map Complex.ofRealHom =
      (Polynomial.X - Polynomial.C (x : ℂ)) ^ p.rootMultiplicity x *
        (q.map Complex.ofRealHom) := by
    conv_lhs => rw [hq_eq]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  have hmap_ne : p.map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hq_map_eval : (q.map Complex.ofRealHom).eval (x : ℂ) ≠ 0 := by
    rw [show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply]
    exact Complex.ofReal_ne_zero.mpr hq_eval
  rw [hmap, Polynomial.rootMultiplicity_mul (hmap ▸ hmap_ne),
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hq_map_eval,
    add_zero]

private lemma isIrreducible_of_pos_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsIrreducible) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible :=
  (Matrix.isIrreducible_iff_forall_transGen hB_nn).mpr fun i j ↦ by
    induction (Matrix.isIrreducible_iff_forall_transGen hA.nonneg).mp hA i j with
    | single h => exact Relation.TransGen.single (hpos _ _ h)
    | tail _ h ih => exact ih.tail (hpos _ _ h)

private lemma charpoly_block_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) {π : Fin n → ℝ}
    (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π) (u : Fin n → ℝ) :
    let B : Matrix (Fin n) (Fin n) ℝ := A - Matrix.vecMulVec u π
    let r : ℝ := 1 - π ⬝ᵥ u
    A.charpoly * (Polynomial.X - Polynomial.C r) = B.charpoly * (Polynomial.X - 1) := by
  intro B r
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ π ⬝ᵥ v
      map_add' := fun x y ↦ dotProduct_add π x y
      map_smul' := fun c x ↦ dotProduct_smul c π x }
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker φ
  let ones : Fin n → ℝ := fun _ ↦ 1
  have hπ1 : π ⬝ᵥ ones = 1 := by simpa [dotProduct, ones] using hπ_sum
  have hK_mem : ∀ v : Fin n → ℝ, v - (π ⬝ᵥ v) • ones ∈ K := fun v ↦ by
    change φ (v - (π ⬝ᵥ v) • ones) = 0; simp [φ, dotProduct_sub, dotProduct_smul, hπ1]
  let eK : (K × ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p ↦ p.1.1 + p.2 • ones
      invFun := fun v ↦ (⟨v - (π ⬝ᵥ v) • ones, hK_mem v⟩, π ⬝ᵥ v)
      map_add' := fun _ _ ↦ by ext i; simp; ring
      map_smul' := fun _ _ ↦ by ext i; simp; ring
      left_inv := fun ⟨⟨h, hh⟩, c⟩ ↦ by
        have hdot : π ⬝ᵥ (h + c • ones) = c := by
          rw [dotProduct_add, show π ⬝ᵥ h = 0 from hh, zero_add, dotProduct_smul,
            smul_eq_mul, hπ1, mul_one]
        ext <;> simp [hdot]
      right_inv := fun _ ↦ by simp }
  have hA1 : A *ᵥ ones = ones := by
    ext i; simpa [Matrix.mulVec, dotProduct, ones] using sum_row_of_mem_rowStochastic hA i
  have hA_K : ∀ h : K, A *ᵥ h.1 ∈ K := fun h ↦ by
    change π ⬝ᵥ (A *ᵥ h.1) = 0; rw [dotProduct_mulVec, hπA]; exact h.2
  let fH : K →ₗ[ℝ] K :=
    { toFun := fun h ↦ ⟨A *ᵥ h.1, hA_K h⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul A c x.1) }
  let bK := Module.Free.chooseBasis ℝ K
  let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let b := bK.prod b1
  let P_K := (LinearMap.toMatrix bK bK fH).charpoly
  have hA_conj : eK.symm.conj (Matrix.toLin' A) = fH.prodMap LinearMap.id := by
    refine LinearMap.ext fun ⟨⟨h, hh⟩, c⟩ ↦ Prod.ext (Subtype.ext ?_) ?_ <;>
      simp [LinearEquiv.conj_apply, eK, fH, Matrix.mulVec_add, Matrix.mulVec_smul, hA1,
        dotProduct_add, dotProduct_smul, hπ1, show π ⬝ᵥ (A *ᵥ h) = 0 from hA_K ⟨h, hh⟩]
  have hA_poly : A.charpoly = P_K * (Polynomial.X - 1) := by
    rw [← Matrix.charpoly_toLin' A, ← LinearEquiv.charpoly_conj eK.symm (Matrix.toLin' A),
      hA_conj, LinearMap.charpoly_prodMap, ← LinearMap.charpoly_toMatrix fH bK,
      ← LinearMap.charpoly_toMatrix LinearMap.id b1]
    have hid : LinearMap.toMatrix b1 b1 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = 1 := by
      ext ⟨⟩ ⟨⟩; simp [LinearMap.toMatrix_apply, b1]
    rw [hid, Matrix.charpoly_one, Fintype.card_unit, pow_one]
  have hB_h : ∀ h : K, B *ᵥ h.1 = A *ᵥ h.1 := fun h ↦ by
    ext i
    have hh : ∑ j : Fin n, π j * h.1 j = 0 := h.2
    have hsub : ∀ j : Fin n, B i j * h.1 j = A i j * h.1 j - u i * (π j * h.1 j) := fun j ↦ by
      simp only [B, Matrix.sub_apply, Matrix.vecMulVec_apply, sub_mul, mul_assoc]
    calc (B *ᵥ h.1) i = ∑ j : Fin n, B i j * h.1 j := rfl
      _ = ∑ j : Fin n, (A i j * h.1 j - u i * (π j * h.1 j)) :=
          Finset.sum_congr rfl fun j _ ↦ hsub j
      _ = ∑ j : Fin n, A i j * h.1 j - u i * ∑ j : Fin n, π j * h.1 j := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (A *ᵥ h.1) i := by rw [hh, mul_zero, sub_zero]; rfl
  have hπB : π ᵥ* B = r • π := by
    ext j; simp only [B, Matrix.vecMul_sub, Pi.sub_apply, Matrix.vecMul_vecMulVec, hπA,
      Pi.smul_apply, smul_eq_mul, r]; ring
  have hB1_dot : π ⬝ᵥ (B *ᵥ ones) = r := by
    rw [dotProduct_mulVec, hπB, smul_dotProduct, hπ1, smul_eq_mul, mul_one]
  let M_B := LinearMap.toMatrix b b (eK.symm.conj (Matrix.toLin' B))
  let M₁₁ := LinearMap.toMatrix bK bK fH
  let M₁₂ : Matrix (Module.Free.ChooseBasisIndex ℝ K) Unit ℝ :=
    Matrix.of fun i _ ↦ bK.repr (eK.symm (B *ᵥ ones)).1 i
  let M₂₂ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ r
  have hMB_eq : M_B = Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂ := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · simp only [M_B, M₁₁, LinearMap.toMatrix_apply, LinearEquiv.conj_apply,
        Matrix.fromBlocks_apply₁₁, b, Module.Basis.prod_repr_inl, Module.Basis.prod_apply,
        Sum.elim_inl]
      have hdot : π ⬝ᵥ (A *ᵥ (bK j).1) = 0 := hA_K (bK j)
      congr 1; ext k; simp [eK, fH, hB_h (bK j), hdot]
    · simp [M_B, M₁₂, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, b, b1, eK]
    · simp [M_B, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, b, b1, hB_h (bK j), eK,
        show π ⬝ᵥ (A *ᵥ (bK j).1) = 0 from hA_K (bK j)]
    · simp [M_B, M₂₂, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, b, b1, eK, hB1_dot]
  have hM₂₂_poly : M₂₂.charpoly = Polynomial.X - Polynomial.C r := by
    rw [show M₂₂ = Matrix.diagonal (fun _ : Unit ↦ r) from by ext ⟨⟩ ⟨⟩; simp [M₂₂],
      Matrix.charpoly_diagonal, Fintype.prod_unique]
  have hB_poly : B.charpoly = P_K * (Polynomial.X - Polynomial.C r) := by
    rw [← Matrix.charpoly_toLin' B, ← LinearEquiv.charpoly_conj eK.symm (Matrix.toLin' B),
      ← LinearMap.charpoly_toMatrix _ b]
    change M_B.charpoly = P_K * (Polynomial.X - Polynomial.C r)
    rw [hMB_eq, Matrix.charpoly_fromBlocks_zero₂₁, hM₂₂_poly]
  rw [hA_poly, hB_poly]; ring

/-- **Perron deflation** (`lem:perron-deflation`, part 1): subtracting a nonnegative rank-one
matrix `u * πᵀ` from an irreducible row-stochastic matrix `A` with stationary vector `π`
produces a matrix `B` with Perron root `r = 1 - π ⬝ᵥ u`, diagonally similar up to scaling by
`r⁻¹` to an irreducible row-stochastic matrix `C`, preserving all non-Perron eigenvalues and
their algebraic multiplicities. -/
theorem perron_deflation {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) (_hIrr : A.IsIrreducible)
    {π : Fin n → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π)
    {u : Fin n → ℝ} (_hu : ∀ i, 0 ≤ u i)
    (hB_irr : (A - Matrix.vecMulVec u π).IsIrreducible)
    (hr0 : 0 < 1 - π ⬝ᵥ u) (hr1 : 1 - π ⬝ᵥ u < 1) :
    let B : Matrix (Fin n) (Fin n) ℝ := A - Matrix.vecMulVec u π
    let r : ℝ := 1 - π ⬝ᵥ u
    Matrix.perronRoot B = r ∧
    (A.charpoly * (Polynomial.X - Polynomial.C r) = B.charpoly * (Polynomial.X - 1)) ∧
    ∃ h : Fin n → ℝ, (∀ i, 0 < h i) ∧
      let D := Matrix.diagonal h
      let C := r⁻¹ • (D⁻¹ * B * D)
      B *ᵥ h = r • h ∧
      C ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      C.IsIrreducible ∧
      C *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      (D⁻¹ * B * D).charpoly = B.charpoly ∧
      (C.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
      ¬ (A.map Complex.ofReal).charpoly.IsRoot (r : ℂ) ∧
      (∀ μ : ℂ, μ ≠ 1 → μ ≠ (r : ℂ) →
        (C.map Complex.ofReal).charpoly.rootMultiplicity (μ / (r : ℂ)) =
          (A.map Complex.ofReal).charpoly.rootMultiplicity μ) ∧
      (∀ (μ : ℂ) (v : Fin n → ℂ),
        μ ≠ 1 → (A.map Complex.ofReal) *ᵥ v = μ • v → (Complex.ofReal ∘ π) ⬝ᵥ v = 0) ∧
      (∀ (μ : ℂ) (v : Fin n → ℂ),
        (A.map Complex.ofReal) *ᵥ v = μ • v → (Complex.ofReal ∘ π) ⬝ᵥ v = 0 →
        (C.map Complex.ofReal) *ᵥ ((D⁻¹).map Complex.ofReal *ᵥ v) =
          (μ / (r : ℂ)) • ((D⁻¹).map Complex.ofReal *ᵥ v)) := by
  intro B r
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hπB : π ᵥ* B = r • π := by
    ext j; simp only [B, Matrix.vecMul_sub, Pi.sub_apply, Matrix.vecMul_vecMulVec, hπA,
      Pi.smul_apply, smul_eq_mul, r]; ring
  obtain ⟨r', _, h, hh_pos, hBh'⟩ := hB_irr.exists_mulVec_eq_smul
  have hπh_pos : 0 < π ⬝ᵥ h :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hπ_pos i) (hh_pos i)) Finset.univ_nonempty
  have hr_eq : r' = r := mul_right_cancel₀ hπh_pos.ne' (by
    calc r' * (π ⬝ᵥ h) = π ⬝ᵥ (B *ᵥ h) := by rw [hBh', dotProduct_smul, smul_eq_mul]
      _ = r * (π ⬝ᵥ h) := by rw [dotProduct_mulVec, hπB, smul_dotProduct, smul_eq_mul])
  have hBh : B *ᵥ h = r • h := hr_eq ▸ hBh'
  have hperron : Matrix.perronRoot B = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hB_irr hr0.le hh_pos hBh
  have hpoly_rel := charpoly_block_decomp hA hπ_sum hπA u
  refine ⟨hperron, hpoly_rel, h, hh_pos, ?_⟩
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal h
  let C : Matrix (Fin n) (Fin n) ℝ := r⁻¹ • (D⁻¹ * B * D)
  have hh_ne : ∀ i, h i ≠ 0 := fun i ↦ (hh_pos i).ne'
  have hD_unit : IsUnit D :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hh_ne i).isUnit)
  have hD_inv : D⁻¹ = Matrix.diagonal (fun i ↦ (h i)⁻¹) :=
    Matrix.inv_eq_left_inv (by
      ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hh_ne i)]
      · simp [hij])
  have hC_entry : ∀ i j, C i j = r⁻¹ * (h i)⁻¹ * B i j * h j := fun i j ↦ by
    have h1 : (D⁻¹ * B * D) i j = (h i)⁻¹ * B i j * h j := by
      simp [D, hD_inv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [C, Matrix.smul_apply, smul_eq_mul, h1]; ring
  have hC_one : C *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    ext i; have hrow := congrFun hBh i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    calc ∑ j : Fin n, C i j * 1
        = r⁻¹ * (h i)⁻¹ * ∑ j : Fin n, B i j * h j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hC_entry i j]; ring
      _ = (r⁻¹ * r) * ((h i)⁻¹ * h i) := by rw [hrow]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hr0.ne', inv_mul_cancel₀ (hh_ne i), mul_one]
  have hC_nn : ∀ i j, 0 ≤ C i j := fun i j ↦ by
    rw [hC_entry i j]
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hr0.le)
      (inv_nonneg.mpr (hh_pos i).le)) (hB_irr.nonneg i j)) (hh_pos j).le
  have hC_stoch : C ∈ Matrix.rowStochastic ℝ (Fin n) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨hC_nn, fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun hC_one i⟩
  have hC_irr : C.IsIrreducible := isIrreducible_of_pos_le hB_irr hC_nn fun i j hij ↦ by
    rw [hC_entry i j]
    exact mul_pos (mul_pos (mul_pos (inv_pos.mpr hr0) (inv_pos.mpr (hh_pos i))) hij) (hh_pos j)
  have hDBD_poly : (D⁻¹ * B * D).charpoly = B.charpoly := by
    let uD : (Matrix (Fin n) (Fin n) ℝ)ˣ := hD_unit.unit
    have huD : (uD : Matrix (Fin n) (Fin n) ℝ) = D := IsUnit.unit_spec hD_unit
    have huD_inv : (↑uD⁻¹ : Matrix (Fin n) (Fin n) ℝ) = D⁻¹ :=
      (Matrix.inv_eq_left_inv (by simpa [huD] using uD.inv_mul)).symm
    simpa [huD, huD_inv, Matrix.mul_assoc] using Matrix.charpoly_units_conj' uD B
  have hC_mult1 : (C.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
    have hC1 := hC_irr.rootMultiplicity_charpoly_eq_one (r := 1) (fun _ ↦ one_pos)
      (by simpa only [one_smul] using hC_one)
    change (C.map ⇑Complex.ofRealHom).charpoly.rootMultiplicity ((1 : ℝ) : ℂ) = 1
    rwa [Matrix.charpoly_map, rootMultiplicity_map_ofReal (Matrix.charpoly_monic C).ne_zero]
  have hscale_poly : (B.map Complex.ofReal).charpoly.comp (Polynomial.C (r : ℂ) * Polynomial.X) =
      Polynomial.C (r : ℂ) ^ n * (C.map Complex.ofReal).charpoly := by
    have hrC : (r : ℂ) • (C.map Complex.ofReal) = (D⁻¹ * B * D).map Complex.ofReal := by
      ext i j; simp only [C, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne', Complex.ofReal_one, one_mul]
    have hDBDC : ((D⁻¹ * B * D).map Complex.ofReal).charpoly =
        (B.map Complex.ofReal).charpoly := by
      change ((D⁻¹ * B * D).map ⇑Complex.ofRealHom).charpoly =
        (B.map ⇑Complex.ofRealHom).charpoly
      rw [Matrix.charpoly_map, hDBD_poly, ← Matrix.charpoly_map]
    have hsm := charpoly_smul_comp_C_mul_X (C.map Complex.ofReal) (r : ℂ)
    rwa [hrC, hDBDC, Fintype.card_fin] at hsm
  have hmult_BC : ∀ μ : ℂ,
      (C.map Complex.ofReal).charpoly.rootMultiplicity (μ / (r : ℂ)) =
        (B.map Complex.ofReal).charpoly.rootMultiplicity μ := fun μ ↦ by
    have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hcomp := congrArg (fun p : Polynomial ℂ ↦ p.rootMultiplicity (μ / (r : ℂ))) hscale_poly
    rw [show (Polynomial.C (r : ℂ) * Polynomial.X) =
        Polynomial.C (r : ℂ) * Polynomial.X + Polynomial.C 0 from by simp,
      Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ (r : ℂ) 0 (μ / (r : ℂ)) hrC_ne.isUnit,
      mul_div_cancel₀ _ hrC_ne, add_zero, ← map_pow Polynomial.C (r : ℂ) n,
      Polynomial.rootMultiplicity_C_mul (pow_ne_zero n hrC_ne)] at hcomp
    exact hcomp.symm
  have hrm_prod : ∀ μ : ℂ,
      (A.map Complex.ofReal).charpoly.rootMultiplicity μ +
          (Polynomial.X - Polynomial.C (r : ℂ)).rootMultiplicity μ =
        (B.map Complex.ofReal).charpoly.rootMultiplicity μ +
          (Polynomial.X - Polynomial.C (1 : ℂ)).rootMultiplicity μ := fun μ ↦ by
    have hmap := congrArg (Polynomial.map Complex.ofRealHom) hpoly_rel
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_one] at hmap
    have hrel : (A.map Complex.ofReal).charpoly * (Polynomial.X - Polynomial.C (r : ℂ)) =
        (B.map Complex.ofReal).charpoly * (Polynomial.X - 1) := by
      change (A.map ⇑Complex.ofRealHom).charpoly * _ = (B.map ⇑Complex.ofRealHom).charpoly * _
      rw [Matrix.charpoly_map, Matrix.charpoly_map]; exact hmap
    have hm := congrArg (fun p : Polynomial ℂ ↦ p.rootMultiplicity μ) hrel
    have hl : (A.map Complex.ofReal).charpoly * (Polynomial.X - Polynomial.C (r : ℂ)) ≠ 0 :=
      mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Polynomial.X_sub_C_ne_zero _)
    have hr' : (B.map Complex.ofReal).charpoly * (Polynomial.X - Polynomial.C (1 : ℂ)) ≠ 0 :=
      mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Polynomial.X_sub_C_ne_zero _)
    rw [show (1 : Polynomial ℂ) = Polynomial.C (1 : ℂ) from Polynomial.C_1.symm] at hm
    rw [Polynomial.rootMultiplicity_mul hl, Polynomial.rootMultiplicity_mul hr'] at hm
    exact hm
  have hr_ne_one : (r : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re, Complex.one_re] at this; linarith
  have hA_not_root : ¬ (A.map Complex.ofReal).charpoly.IsRoot (r : ℂ) := by
    have hBr : (B.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 := by
      have hc := hmult_BC (r : ℂ)
      rwa [div_self (Complex.ofReal_ne_zero.mpr hr0.ne'), hC_mult1, eq_comm] at hc
    have hm := hrm_prod (r : ℂ)
    rw [Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_X_sub_C,
      ite_eq_right_iff.mpr (fun h ↦ (hr_ne_one h).elim), add_zero, hBr] at hm
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero]; omega
  have hmult_CA : ∀ μ : ℂ, μ ≠ 1 → μ ≠ (r : ℂ) →
      (C.map Complex.ofReal).charpoly.rootMultiplicity (μ / (r : ℂ)) =
        (A.map Complex.ofReal).charpoly.rootMultiplicity μ := fun μ hμ1 hμr ↦ by
    have hm := hrm_prod μ
    rw [Polynomial.rootMultiplicity_X_sub_C, ite_eq_right_iff.mpr (fun h ↦ (hμr h).elim),
      Polynomial.rootMultiplicity_X_sub_C, ite_eq_right_iff.mpr (fun h ↦ (hμ1 h).elim),
      add_zero, add_zero] at hm
    exact (hmult_BC μ).trans hm.symm
  have hdot_zero : ∀ (μ : ℂ) (v : Fin n → ℂ),
      μ ≠ 1 → (A.map Complex.ofReal) *ᵥ v = μ • v → (Complex.ofReal ∘ π) ⬝ᵥ v = 0 := by
    intro μ v hμ1 hAv
    have hπA_C : (Complex.ofReal ∘ π) ᵥ* (A.map Complex.ofReal) = Complex.ofReal ∘ π := by
      ext j; have hj := congrFun hπA j
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply] at hj ⊢
      exact_mod_cast hj
    have heq : (Complex.ofReal ∘ π) ⬝ᵥ v = μ * ((Complex.ofReal ∘ π) ⬝ᵥ v) := by
      calc (Complex.ofReal ∘ π) ⬝ᵥ v
          = ((Complex.ofReal ∘ π) ᵥ* (A.map Complex.ofReal)) ⬝ᵥ v := by rw [hπA_C]
        _ = (Complex.ofReal ∘ π) ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v) := by rw [dotProduct_mulVec]
        _ = μ * ((Complex.ofReal ∘ π) ⬝ᵥ v) := by rw [hAv, dotProduct_smul, smul_eq_mul]
    exact (mul_eq_zero.mp (by linear_combination -heq :
      (μ - 1) * ((Complex.ofReal ∘ π) ⬝ᵥ v) = 0)).resolve_left (sub_ne_zero.mpr hμ1)
  have heig_C : ∀ (μ : ℂ) (v : Fin n → ℂ),
      (A.map Complex.ofReal) *ᵥ v = μ • v → (Complex.ofReal ∘ π) ⬝ᵥ v = 0 →
      (C.map Complex.ofReal) *ᵥ ((D⁻¹).map Complex.ofReal *ᵥ v) =
        (μ / (r : ℂ)) • ((D⁻¹).map Complex.ofReal *ᵥ v) := by
    intro μ v hAv hπv
    have hBv : (B.map Complex.ofReal) *ᵥ v = μ • v := by
      ext i; have hrow := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul] at hrow ⊢
      have hsub : ∑ j : Fin n, ((B i j : ℝ) : ℂ) * v j =
          ∑ j : Fin n, ((A i j : ℝ) : ℂ) * v j - (u i : ℂ) * ((Complex.ofReal ∘ π) ⬝ᵥ v) := by
        simp only [B, Matrix.sub_apply, Matrix.vecMulVec_apply, Complex.ofReal_sub,
          Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib, dotProduct, Function.comp_apply,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub, hπv, mul_zero, sub_zero, hrow]
    have hDD : D.map Complex.ofReal * (D⁻¹).map Complex.ofReal = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, D, hD_inv, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm]) (by simp)]
        simp [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hh_ne i))]
      · rw [Finset.sum_eq_zero fun k _ ↦ if hki : i = k then (by subst hki; simp [hij])
          else (by simp [hki])]
        simp [hij]
    have hC_map : C.map Complex.ofReal =
        (r : ℂ)⁻¹ • ((D⁻¹).map Complex.ofReal * (B.map Complex.ofReal) * D.map Complex.ofReal) := by
      ext i j; simp only [C, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      push_cast; simp only [Finset.mul_sum]
    rw [hC_map, Matrix.smul_mulVec]
    have hmv : ((D⁻¹).map Complex.ofReal * (B.map Complex.ofReal) * D.map Complex.ofReal) *ᵥ
        ((D⁻¹).map Complex.ofReal *ᵥ v) = (D⁻¹).map Complex.ofReal *ᵥ (μ • v) := by
      calc ((D⁻¹).map Complex.ofReal * B.map Complex.ofReal * D.map Complex.ofReal) *ᵥ
            ((D⁻¹).map Complex.ofReal *ᵥ v)
          = ((D⁻¹).map Complex.ofReal * B.map Complex.ofReal) *ᵥ
              (D.map Complex.ofReal *ᵥ ((D⁻¹).map Complex.ofReal *ᵥ v)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = ((D⁻¹).map Complex.ofReal * B.map Complex.ofReal) *ᵥ v := by
            rw [Matrix.mulVec_mulVec v (D.map Complex.ofReal) ((D⁻¹).map Complex.ofReal),
              hDD, Matrix.one_mulVec]
        _ = (D⁻¹).map Complex.ofReal *ᵥ (B.map Complex.ofReal *ᵥ v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = (D⁻¹).map Complex.ofReal *ᵥ (μ • v) := by rw [hBv]
    rw [hmv, Matrix.mulVec_smul, smul_smul, div_eq_inv_mul, mul_comm]
  exact ⟨hBh, hC_stoch, hC_irr, hC_one, hDBD_poly, hC_mult1, hA_not_root, hmult_CA,
    hdot_zero, heig_C⟩

/-- **Perron deflation** (`lem:perron-deflation`, part 2): if an irreducible row-stochastic matrix
`A` has a strictly positive row, then there exists a nonnegative vector `u` satisfying the Perron
deflation hypotheses for `A - u * πᵀ`. -/
theorem exists_pos_vec_perron_deflation {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (_hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) (hIrr : A.IsIrreducible)
    {π : Fin n → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (_hπA : π ᵥ* A = π)
    (hpos_row : ∃ i : Fin n, ∀ j : Fin n, 0 < A i j) :
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧
      (A - Matrix.vecMulVec u π).IsIrreducible ∧
      0 < 1 - π ⬝ᵥ u ∧ 1 - π ⬝ᵥ u < 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpos_row
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ A i₀ j / π j
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
    div_pos (hi₀ j) (hπ_pos j)
  let ε : ℝ := (1 / 2 : ℝ) * min 1 m
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    have hle : ε ≤ (1 / 2 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left 1 m) (by norm_num)
    linarith
  have hε_lt_div : ∀ j : Fin n, ε < A i₀ j / π j := fun j ↦ by
    have hdiv_pos : 0 < A i₀ j / π j := div_pos (hi₀ j) (hπ_pos j)
    have hε_le : ε ≤ (1 / 2 : ℝ) * (A i₀ j / π j) :=
      mul_le_mul_of_nonneg_left ((min_le_right 1 m).trans (Finset.inf'_le _ (Finset.mem_univ j)))
        (by norm_num)
    linarith
  let u : Fin n → ℝ := Pi.single i₀ ε
  have hdot_u : π ⬝ᵥ u = π i₀ * ε := by simp [dotProduct, u, Pi.single_apply]
  have hπi₀_le : π i₀ ≤ 1 :=
    hπ_sum ▸ Finset.single_le_sum (fun k _ ↦ (hπ_pos k).le) (Finset.mem_univ i₀)
  refine ⟨u, fun i ↦ by dsimp [u]; by_cases hi : i = i₀ <;> simp [hi, hε_pos.le],
    isIrreducible_of_pos_le hIrr (fun k j ↦ ?_) (fun k j hAkj ↦ ?_),
    by rw [hdot_u]; nlinarith [hπ_pos i₀, hπi₀_le, hε_pos, hε_lt1],
    by rw [hdot_u]; nlinarith [hπ_pos i₀, hε_pos]⟩
  · by_cases hk : k = i₀
    · subst hk; have hlt := (lt_div_iff₀ (hπ_pos j)).mp (hε_lt_div j)
      simpa [Matrix.vecMulVec_apply, u, Pi.single_apply, sub_nonneg] using hlt.le
    · simpa [Matrix.vecMulVec_apply, u, Pi.single_apply, hk] using hIrr.nonneg k j
  · by_cases hk : k = i₀
    · subst hk; have hlt := (lt_div_iff₀ (hπ_pos j)).mp (hε_lt_div j)
      simpa [Matrix.vecMulVec_apply, u, Pi.single_apply, sub_pos] using hlt
    · simpa [Matrix.vecMulVec_apply, u, Pi.single_apply, hk] using hAkj

end Papers.arxiv_2609_26058
