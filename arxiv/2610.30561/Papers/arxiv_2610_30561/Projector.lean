module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "Classification of binary,
   ternary and quaternary Hermitian LCD codes", arXiv:2610.30561 (v1),
   https://arxiv.org/abs/2610.30561. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30561.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection

/-!
# Orthogonal Projector and Coloured Projector Digraph of an LCD Code

This file formalizes the orthogonal projector `Π_C = Ḡᵀ (G Ḡᵀ)⁻¹ G` of an LCD code `C` and the
reduction of permutation equivalence to isomorphism of the coloured projector digraph from
Section 3.1 of Ishizuka (arXiv:2610.30561v1), covering both the Euclidean inner product
(Bardet–Otmani–Saeed-Taha 2019, Theorem 5) and the Hermitian inner product simultaneously via an
involutive automorphism `σ : F ≃+* F`.

## Main definitions

* `Papers.«arxiv-2610.30561».projector`: the canonical orthogonal projector `Π_C : Matrix ι ι F`
  onto `C` along `σ.galoisDual C` (acting on row vectors by `v ↦ v ᵥ* Π_C`).
* `Papers.«arxiv-2610.30561».ColouredDigraph`: a complete vertex- and arc-coloured digraph on a
  finite vertex set `V` with colour type `α`.
* `Papers.«arxiv-2610.30561».projectorDigraph`: the coloured projector digraph `Γ_C` with vertex
  colours `(Π_C)_{ii}` and arc colours `(Π_C)_{ij}`.
* `Papers.«arxiv-2610.30561».ColouredDigraph.IsIso`,
  `Papers.«arxiv-2610.30561».ColouredDigraph.autGroup`: isomorphisms and automorphism groups of
  coloured digraphs.

## Main results

* `Papers.«arxiv-2610.30561».projector_eq_conjTranspose_mul_gram_inv_mul`: for any full-row-rank
  generator matrix `G` of a `σ`-LCD code `C`, `Π_C = (G.map σ)ᵀ * (G * (G.map σ)ᵀ)⁻¹ * G`, showing
  in particular that the formula is independent of the choice of generator matrix.
* `Papers.«arxiv-2610.30561».generatedBy_projector`: `C` is the row space of `Π_C`.
* `Papers.«arxiv-2610.30561».projector_mul_projector`,
  `Papers.«arxiv-2610.30561».projector_transpose`,
  `Papers.«arxiv-2610.30561».projector_galoisDual`: idempotence `Π_C² = Π_C`, Hermitian symmetry
  `Π_Cᵀ = Π_C.map σ`, and dual projector `Π_{C^⊥} = 1 - Π_C`.
* `Papers.«arxiv-2610.30561».projector_map_monomialEquiv_of_unitary` and
  `Papers.«arxiv-2610.30561».projector_map_funCongrLeft`: transformation law under unitary
  monomial maps and coordinate permutations (`Π_{CP} = Pᵀ Π_C P`).
* `Papers.«arxiv-2610.30561».isPermutationEquivalent_iff_projectorDigraph_areIso` and
  `Papers.«arxiv-2610.30561».permutationAutEquivProjectorDigraphAut`: Bardet–Otmani–Saeed-Taha
  Theorem 5 extended to general involutive `σ` (Euclidean and Hermitian).
-/

public section

noncomputable section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Basis-free orthogonal projector of an LCD code -/

section Projector

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- The linear orthogonal projection `(ι → F) →ₗ[F] (ι → F)` onto `C` along `σ.galoisDual C` when
`C` is `σ`-LCD, and `0` otherwise. -/
def projectorLin (σ : F ≃+* F) (C : LinearCode F ι) : (ι → F) →ₗ[F] (ι → F) :=
  let _ := Classical.dec (IsGaloisLCD σ C)
  if h : IsGaloisLCD σ C then
    C.subtype.comp (Submodule.projectionOnto C (σ.galoisDual C) (isGaloisLCD_iff_isCompl.mp h))
  else
    0

/-- The orthogonal projector matrix `Π_C : Matrix ι ι F` of a `σ`-LCD code `C` acting on row
vectors: `v ᵥ* Π_C = projectorLin σ C v`. -/
def projector (σ : F ≃+* F) (C : LinearCode F ι) : Matrix ι ι F :=
  Matrix.of fun i j ↦ projectorLin σ C (Pi.single i 1) j

theorem projector_apply (σ : F ≃+* F) (C : LinearCode F ι) (i j : ι) :
    projector σ C i j = projectorLin σ C (Pi.single i 1) j := by rfl

/-- Row-vector multiplication by `projector σ C` evaluates `projectorLin σ C`. -/
@[simp]
theorem vecMul_projector (σ : F ≃+* F) (C : LinearCode F ι) (v : ι → F) :
    v ᵥ* projector σ C = projectorLin σ C v := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  ext j
  simp [vecMul, dotProduct, projector_apply, Finset.sum_apply, smul_eq_mul]

/-- The orthogonal projection fixes every codeword of `C`. -/
theorem vecMul_projector_of_mem {σ : F ≃+* F} {C : LinearCode F ι} (hC : IsGaloisLCD σ C)
    {v : ι → F} (hv : v ∈ C) :
    v ᵥ* projector σ C = v := by
  simp only [vecMul_projector, projectorLin, hC, ↓reduceDIte]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_left (isGaloisLCD_iff_isCompl.mp hC) ⟨v, hv⟩)

/-- The orthogonal projection annihilates every vector in `σ.galoisDual C`. -/
theorem vecMul_projector_of_mem_galoisDual {σ : F ≃+* F} {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) {v : ι → F} (hv : v ∈ σ.galoisDual C) :
    v ᵥ* projector σ C = 0 := by
  simp only [vecMul_projector, projectorLin, hC, ↓reduceDIte]
  change ((Submodule.projectionOnto C (σ.galoisDual C)
      (isGaloisLCD_iff_isCompl.mp hC) v : C) : ι → F) = 0
  rw [Submodule.projectionOnto_apply_right (isGaloisLCD_iff_isCompl.mp hC) ⟨v, hv⟩]
  rfl

/-- Every image `v ᵥ* projector σ C` belongs to `C`. -/
theorem vecMul_projector_mem {σ : F ≃+* F} {C : LinearCode F ι} (hC : IsGaloisLCD σ C)
    (v : ι → F) :
    v ᵥ* projector σ C ∈ C := by
  simp only [vecMul_projector, projectorLin, hC, ↓reduceDIte]
  exact (Submodule.projectionOnto C (σ.galoisDual C) (isGaloisLCD_iff_isCompl.mp hC) v).2

/-- The residual `v - v ᵥ* projector σ C` belongs to `σ.galoisDual C`. -/
theorem sub_vecMul_projector_mem_galoisDual {σ : F ≃+* F} {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) (v : ι → F) :
    v - v ᵥ* projector σ C ∈ σ.galoisDual C := by
  have hcompl := isGaloisLCD_iff_isCompl.mp hC
  have htop : v ∈ C ⊔ σ.galoisDual C := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp htop
  rw [Matrix.add_vecMul, vecMul_projector_of_mem hC hc, vecMul_projector_of_mem_galoisDual hC hd,
    add_zero, add_sub_cancel_left]
  exact hd

/-- Characterization of `projector σ C`: a matrix `A` equals `projector σ C` if and only if
`v ᵥ* A = v` for all `v ∈ C` and `v ᵥ* A = 0` for all `v ∈ σ.galoisDual C`. -/
theorem eq_projector_iff {σ : F ≃+* F} {C : LinearCode F ι} (hC : IsGaloisLCD σ C)
    (A : Matrix ι ι F) :
    A = projector σ C ↔ (∀ v ∈ C, v ᵥ* A = v) ∧ (∀ v ∈ σ.galoisDual C, v ᵥ* A = 0) := by
  constructor
  · rintro rfl
    exact ⟨fun v hv ↦ vecMul_projector_of_mem hC hv,
      fun v hv ↦ vecMul_projector_of_mem_galoisDual hC hv⟩
  · rintro ⟨h1, h0⟩
    have hvec : ∀ v : ι → F, v ᵥ* A = v ᵥ* projector σ C := by
      intro v
      have htop : v ∈ C ⊔ σ.galoisDual C := by
        rw [(isGaloisLCD_iff_isCompl.mp hC).sup_eq_top]; trivial
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp htop
      rw [Matrix.add_vecMul, Matrix.add_vecMul, h1 c hc, h0 d hd,
        vecMul_projector_of_mem hC hc, vecMul_projector_of_mem_galoisDual hC hd]
    ext i j
    have hi := congrFun (hvec (Pi.single i 1)) j
    simpa [Matrix.single_vecMul, projector_apply] using hi

/-- **Row space of the projector**: for a `σ`-LCD code `C`, `C` is the row space of `Π_C`. -/
@[simp]
theorem generatedBy_projector {σ : F ≃+* F} {C : LinearCode F ι} (hC : IsGaloisLCD σ C) :
    (projector σ C).generatedBy = C := by
  ext x
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact vecMul_projector_mem hC v
  · intro hx
    exact ⟨x, vecMul_projector_of_mem hC hx⟩

/-- Two `σ`-LCD codes with the same projector are equal. -/
theorem eq_of_projector_eq {σ : F ≃+* F} {C D : LinearCode F ι}
    (hC : IsGaloisLCD σ C) (hD : IsGaloisLCD σ D)
    (h : projector σ C = projector σ D) : C = D := by
  rw [← generatedBy_projector hC, ← generatedBy_projector hD, h]

/-- **Idempotence**: `Π_C * Π_C = Π_C`. -/
@[simp]
theorem projector_mul_projector {σ : F ≃+* F} {C : LinearCode F ι} (hC : IsGaloisLCD σ C) :
    projector σ C * projector σ C = projector σ C := by
  rw [eq_projector_iff hC]
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← Matrix.vecMul_vecMul, vecMul_projector_of_mem hC hv, vecMul_projector_of_mem hC hv]
  · rw [← Matrix.vecMul_vecMul, vecMul_projector_of_mem_galoisDual hC hv, Matrix.zero_vecMul]

/-- **Dual projector**: for an involutive automorphism `σ` and a `σ`-LCD code `C`, the projector of
`σ.galoisDual C` is `1 - Π_C`. -/
@[simp]
theorem projector_galoisDual {σ : F ≃+* F} (hσ : Function.Involutive σ) {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) :
    projector σ (σ.galoisDual C) = 1 - projector σ C := by
  have hCd : IsGaloisLCD σ (σ.galoisDual C) := (isGaloisLCD_galoisDual_iff hσ C).mpr hC
  refine ((eq_projector_iff hCd (1 - projector σ C)).mpr ⟨?_, ?_⟩).symm
  · intro v hv
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_projector_of_mem_galoisDual hC hv, sub_zero]
  · intro v hv
    rw [RingEquiv.galoisDual_galoisDual σ hσ] at hv
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_projector_of_mem hC hv, sub_self]

/-- **Self-adjointness (Hermitian symmetry)**: `Π_Cᵀ = Π_C.map σ` for any involutive `σ`. In
particular, `Π_C` is symmetric for the Euclidean inner product (`σ = id`). -/
theorem projector_transpose {σ : F ≃+* F} (hσ : Function.Involutive σ) {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) :
    (projector σ C)ᵀ = (projector σ C).map σ := by
  have hsymm : ∀ x y : ι → F,
      (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C) y =
        (σ : F →+* F).sesquilinearForm x (y ᵥ* projector σ C) := by
    intro x y
    have hy1 : y = y ᵥ* projector σ C + (y - y ᵥ* projector σ C) := by abel
    have hx1 : x = x ᵥ* projector σ C + (x - x ᵥ* projector σ C) := by abel
    have h01 :
        (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C) (y - y ᵥ* projector σ C) = 0 := by
      have hmem := sub_vecMul_projector_mem_galoisDual hC y
      rw [RingEquiv.mem_galoisDual] at hmem
      simpa [RingHom.sesquilinearForm_apply] using
        hmem (x ᵥ* projector σ C) (vecMul_projector_mem hC x)
    have h02 :
        (σ : F →+* F).sesquilinearForm (x - x ᵥ* projector σ C) (y ᵥ* projector σ C) = 0 := by
      rw [RingHom.sesquilinearForm_swap (σ : F →+* F) hσ]
      have hmem := sub_vecMul_projector_mem_galoisDual hC x
      rw [RingEquiv.mem_galoisDual] at hmem
      have h0 := hmem (y ᵥ* projector σ C) (vecMul_projector_mem hC y)
      simpa [RingHom.sesquilinearForm_apply] using congrArg σ h0
    calc
      (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C) y
          = (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C)
              (y ᵥ* projector σ C + (y - y ᵥ* projector σ C)) := by rw [← hy1]
      _ = (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C) (y ᵥ* projector σ C) +
            (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C) (y - y ᵥ* projector σ C) := by
          rw [map_add]
      _ = (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C) (y ᵥ* projector σ C) := by
          rw [h01, add_zero]
      _ = (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C) (y ᵥ* projector σ C) +
            (σ : F →+* F).sesquilinearForm (x - x ᵥ* projector σ C) (y ᵥ* projector σ C) := by
          rw [h02, add_zero]
      _ = (σ : F →+* F).sesquilinearForm (x ᵥ* projector σ C + (x - x ᵥ* projector σ C))
            (y ᵥ* projector σ C) := by
          rw [map_add, LinearMap.add_apply]
      _ = (σ : F →+* F).sesquilinearForm x (y ᵥ* projector σ C) := by rw [← hx1]
  ext i j
  have hij := hsymm (Pi.single j 1) (Pi.single i 1)
  simp only [RingHom.sesquilinearForm_apply, Matrix.single_vecMul, one_smul, Matrix.row_apply,
    Pi.single_apply, Matrix.transpose_apply, Matrix.map_apply] at hij ⊢
  have hL : ∑ k : ι, projector σ C j k * σ (if k = i then 1 else 0) = projector σ C j i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hR : ∑ k : ι, (if k = j then 1 else 0) * σ (projector σ C i k) = σ (projector σ C i j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  change ∑ k : ι, projector σ C j k * σ (if k = i then 1 else 0) =
      ∑ k : ι, (if k = j then 1 else 0) * σ (projector σ C i k) at hij
  rw [hL, hR] at hij
  exact hij

/-- Every diagonal entry of `projector σ C` is fixed by `σ`. -/
theorem map_projector_diag {σ : F ≃+* F} (hσ : Function.Involutive σ) {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) (i : ι) :
    σ (projector σ C i i) = projector σ C i i := by
  have h := congrFun (congrFun (projector_transpose hσ hC) i) i
  simpa using h.symm

/-- **Explicit generator-matrix formula** (Section 3.1): for any full-row-rank generator matrix `G`
of a `σ`-LCD code `C`, `Π_C = (G.map σ)ᵀ * (G * (G.map σ)ᵀ)⁻¹ * G`. In particular, the right-hand
side is independent of the choice of generator matrix `G`. -/
theorem projector_eq_conjTranspose_mul_gram_inv_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {σ : F ≃+* F} (hσ : Function.Involutive σ) {C : LinearCode F ι} {G : Matrix κ ι F}
    (hC : IsGaloisLCD σ C) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    projector σ C = (G.map σ)ᵀ * (gramMatrix σ G)⁻¹ * G := by
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  have hdet : IsUnit (gramMatrix σ G).det :=
    isUnit_iff_ne_zero.mpr ((isGaloisLCD_iff_det_gramMatrix_ne_zero hσ hG hli).mp hC)
  refine ((eq_projector_iff hC _).mpr ⟨?_, ?_⟩).symm
  · intro v hv
    rw [← hgen, Matrix.mem_generatedBy_iff] at hv
    obtain ⟨a, rfl⟩ := hv
    calc
      (a ᵥ* G) ᵥ* ((G.map σ)ᵀ * (gramMatrix σ G)⁻¹ * G)
          = a ᵥ* (G * ((G.map σ)ᵀ * (gramMatrix σ G)⁻¹ * G)) := by rw [Matrix.vecMul_vecMul]
      _ = a ᵥ* ((gramMatrix σ G * (gramMatrix σ G)⁻¹) * G) := by
          simp only [gramMatrix_def, Matrix.mul_assoc]
      _ = a ᵥ* G := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  · intro v hv
    have hvker : v ᵥ* (G.map σ)ᵀ = 0 := by
      have hdual : σ.galoisDual C = LinearMap.ker (G.map σ).mulVecLin := by
        rw [← hgen, Matrix.generatedBy_def]
        exact RingEquiv.galoisDual_range_vecMulLinear_of_involutive σ hσ G
      rw [hdual, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      simpa [Matrix.vecMul_transpose] using hv
    rw [Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hvker, Matrix.zero_vecMul]

/-! ### 2. Transformation of the projector under unitary monomial and permutation maps -/

/-- Under a unitary monomial transformation `g = monomialEquiv u e` (`∀ i, u i * σ(u i) = 1`),
the projector transforms as `(Π_{Cg})_{e i, e j} = σ(u i) * (Π_C)_{i, j} * u j`. -/
theorem projector_map_monomialEquiv_of_unitary {σ : F ≃+* F} {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) {u : ι → Fˣ} (hu : ∀ i, (u i : F) * σ (u i : F) = 1)
    (e : Equiv.Perm ι) (i j : ι) :
    projector σ (C.map (monomialEquiv u e : (ι → F) →ₗ[F] (ι → F))) (e i) (e j) =
      σ (u i : F) * projector σ C i j * (u j : F) := by
  let g := monomialEquiv u e
  have hsesq : ∀ x y : ι → F,
      (σ : F →+* F).sesquilinearForm (g x) (g y) = (σ : F →+* F).sesquilinearForm x y := by
    intro x y
    simp only [RingHom.sesquilinearForm_apply, g, monomialEquiv_apply, map_mul]
    refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
    calc
      (u (e.symm k) : F) * x (e.symm k) * (σ (u (e.symm k) : F) * σ (y (e.symm k)))
          = ((u (e.symm k) : F) * σ (u (e.symm k) : F)) *
              (x (e.symm k) * σ (y (e.symm k))) := by ring
      _ = x (e.symm k) * σ (y (e.symm k)) := by rw [hu (e.symm k), one_mul]
  have hdual : σ.galoisDual (C.map (g : (ι → F) →ₗ[F] (ι → F))) =
      (σ.galoisDual C).map (g : (ι → F) →ₗ[F] (ι → F)) := by
    ext y
    obtain ⟨z, rfl⟩ := g.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
      RingEquiv.mem_galoisDual, RingEquiv.mem_galoisDual]
    constructor
    · intro h x hx
      have h1 : ∑ k, g x k * σ (g z k) = 0 := h (g x) (Submodule.mem_map_of_mem hx)
      have h2 := hsesq x z
      simp only [RingHom.sesquilinearForm_apply] at h2
      exact h2.symm.trans h1
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 : ∑ k, x k * σ (z k) = 0 := h x hx
      have h2 := hsesq x z
      simp only [RingHom.sesquilinearForm_apply] at h2
      exact h2.trans h1
  have hCg : IsGaloisLCD σ (C.map (g : (ι → F) →ₗ[F] (ι → F))) := by
    rw [isGaloisLCD_iff_galoisHull_eq_bot, galoisHull_def, hdual,
      ← Submodule.map_inf _ g.injective, ← galoisHull_def,
      isGaloisLCD_iff_galoisHull_eq_bot.mp hC, Submodule.map_bot]
  let A : Matrix ι ι F :=
    Matrix.of fun a b ↦
      σ (u (e.symm a) : F) * projector σ C (e.symm a) (e.symm b) * (u (e.symm b) : F)
  have hvec : ∀ v : ι → F, (g v) ᵥ* A = g (v ᵥ* projector σ C) := by
    intro v
    ext b
    simp only [vecMul, dotProduct, A, Matrix.of_apply, g, monomialEquiv_apply]
    rw [Fintype.sum_equiv e.symm (fun a ↦ (u (e.symm a) : F) * v (e.symm a) *
        (σ (u (e.symm a) : F) * projector σ C (e.symm a) (e.symm b) * (u (e.symm b) : F)))
      (fun a' ↦ (u (e.symm b) : F) * (v a' * projector σ C a' (e.symm b)))]
    · rw [← Finset.mul_sum]
    · intro a
      calc
        (u (e.symm a) : F) * v (e.symm a) *
            (σ (u (e.symm a) : F) * projector σ C (e.symm a) (e.symm b) * (u (e.symm b) : F))
            = ((u (e.symm a) : F) * σ (u (e.symm a) : F)) *
                ((u (e.symm b) : F) * (v (e.symm a) * projector σ C (e.symm a) (e.symm b))) := by
          ring
        _ = (u (e.symm b) : F) * (v (e.symm a) * projector σ C (e.symm a) (e.symm b)) := by
          rw [hu (e.symm a), one_mul]
  have hA : A = projector σ (C.map (g : (ι → F) →ₗ[F] (ι → F))) := by
    rw [eq_projector_iff hCg]
    constructor
    · rintro _ ⟨v, hv, rfl⟩
      rw [LinearEquiv.coe_coe, hvec, vecMul_projector_of_mem hC hv]
    · intro w hw
      rw [hdual] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [LinearEquiv.coe_coe, hvec, vecMul_projector_of_mem_galoisDual hC hv, map_zero]
  have hij := congrFun (congrFun hA (e i)) (e j)
  simpa [A] using hij.symm

/-- Diagonal entries of the projector are invariant under unitary monomial maps
(Lemma 3.5, first assertion). -/
theorem projector_map_monomialEquiv_diag {σ : F ≃+* F} {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) {u : ι → Fˣ} (hu : ∀ i, (u i : F) * σ (u i : F) = 1)
    (e : Equiv.Perm ι) (i : ι) :
    projector σ (C.map (monomialEquiv u e : (ι → F) →ₗ[F] (ι → F))) (e i) (e i) =
      projector σ C i i := by
  rw [projector_map_monomialEquiv_of_unitary hC hu e i i]
  calc
    σ (u i : F) * projector σ C i i * (u i : F)
        = ((u i : F) * σ (u i : F)) * projector σ C i i := by ring
    _ = projector σ C i i := by rw [hu i, one_mul]

/-- Under a coordinate permutation `e : Equiv.Perm ι`, the projector transforms by conjugation:
`(Π_{CP})_{e i, e j} = (Π_C)_{i, j}`. -/
@[simp]
theorem projector_map_funCongrLeft {σ : F ≃+* F} {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) (e : Equiv.Perm ι) (i j : ι) :
    projector σ (C.map (LinearEquiv.funCongrLeft F F e.symm : (ι → F) →ₗ[F] (ι → F))) (e i) (e j) =
      projector σ C i j := by
  have h := projector_map_monomialEquiv_of_unitary (u := (1 : ι → Fˣ)) hC
    (fun _ ↦ by simp) e i j
  simpa [monomialEquiv_one] using h

/-- Matrix form `Π_{CP} = Pᵀ Π_C P` for a coordinate permutation `e : Equiv.Perm ι`
(Section 3.1). -/
theorem projector_map_funCongrLeft_eq_submatrix {σ : F ≃+* F} {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) (e : Equiv.Perm ι) :
    projector σ (C.map (LinearEquiv.funCongrLeft F F e.symm : (ι → F) →ₗ[F] (ι → F))) =
      (projector σ C).submatrix e.symm e.symm := by
  ext i j
  have h := projector_map_funCongrLeft hC e (e.symm i) (e.symm j)
  simpa using h

end Projector

/-! ### 3. Coloured projector digraph and Bardet–Otmani–Saeed-Taha Theorem 5 -/

section ProjectorDigraph

/-- A complete vertex- and arc-coloured digraph on vertex set `V` with colour type `α`, encoded by
its colouring matrix `color : V → V → α` (vertex colour `color i i`, arc colour `color i j`). -/
@[ext]
structure ColouredDigraph (V α : Type*) where
  /-- Colour of the vertex `i` (when `i = j`) or the directed arc `(i, j)` (when `i ≠ j`). -/
  color : V → V → α

namespace ColouredDigraph

variable {V W α : Type*}

/-- A bijection `e : V ≃ W` is an isomorphism of coloured digraphs `Γ₁ → Γ₂` if it preserves all
vertex and arc colours. -/
def IsIso (Γ₁ : ColouredDigraph V α) (Γ₂ : ColouredDigraph W α) (e : V ≃ W) : Prop :=
  ∀ i j : V, Γ₂.color (e i) (e j) = Γ₁.color i j

/-- Two coloured digraphs are isomorphic if there exists a colour-preserving vertex bijection. -/
def AreIso (Γ₁ : ColouredDigraph V α) (Γ₂ : ColouredDigraph W α) : Prop :=
  ∃ e : V ≃ W, IsIso Γ₁ Γ₂ e

theorem isIso_iff (Γ₁ : ColouredDigraph V α) (Γ₂ : ColouredDigraph W α) (e : V ≃ W) :
    IsIso Γ₁ Γ₂ e ↔ ∀ i j : V, Γ₂.color (e i) (e j) = Γ₁.color i j :=
  Iff.rfl

theorem areIso_iff (Γ₁ : ColouredDigraph V α) (Γ₂ : ColouredDigraph W α) :
    AreIso Γ₁ Γ₂ ↔ ∃ e : V ≃ W, IsIso Γ₁ Γ₂ e :=
  Iff.rfl

/-- Relabelling a coloured digraph `Γ` along a bijection `e : V ≃ W`. -/
def relabel (Γ : ColouredDigraph V α) (e : V ≃ W) : ColouredDigraph W α where
  color i j := Γ.color (e.symm i) (e.symm j)

@[simp]
theorem relabel_color (Γ : ColouredDigraph V α) (e : V ≃ W) (i j : W) :
    (Γ.relabel e).color i j = Γ.color (e.symm i) (e.symm j) := by rfl

theorem isIso_iff_relabel_eq (Γ₁ : ColouredDigraph V α) (Γ₂ : ColouredDigraph W α) (e : V ≃ W) :
    IsIso Γ₁ Γ₂ e ↔ Γ₁.relabel e = Γ₂ := by
  constructor
  · intro h
    ext i j
    have hij := h (e.symm i) (e.symm j)
    simpa using hij.symm
  · rintro rfl i j
    simp

theorem isIso_refl (Γ : ColouredDigraph V α) : IsIso Γ Γ (Equiv.refl V) :=
  fun _ _ ↦ rfl

theorem isIso_symm {Γ₁ : ColouredDigraph V α} {Γ₂ : ColouredDigraph W α} {e : V ≃ W}
    (h : IsIso Γ₁ Γ₂ e) : IsIso Γ₂ Γ₁ e.symm := fun i j ↦ by
  simpa using (h (e.symm i) (e.symm j)).symm

theorem isIso_trans {U : Type*} {Γ₁ : ColouredDigraph V α} {Γ₂ : ColouredDigraph W α}
    {Γ₃ : ColouredDigraph U α} {e₁ : V ≃ W} {e₂ : W ≃ U}
    (h₁ : IsIso Γ₁ Γ₂ e₁) (h₂ : IsIso Γ₂ Γ₃ e₂) : IsIso Γ₁ Γ₃ (e₁.trans e₂) :=
  fun i j ↦ (h₂ (e₁ i) (e₁ j)).trans (h₁ i j)

/-- The automorphism group `Aut(Γ)` of a coloured digraph `Γ` as a subgroup of `Equiv.Perm V`. -/
def autGroup (Γ : ColouredDigraph V α) : Subgroup (Equiv.Perm V) where
  carrier := {e | IsIso Γ Γ e}
  one_mem' := isIso_refl Γ
  mul_mem' := fun h₁ h₂ i j ↦ (h₁ _ _).trans (h₂ i j)
  inv_mem' := fun h ↦ isIso_symm h

@[simp]
theorem mem_autGroup {Γ : ColouredDigraph V α} {e : Equiv.Perm V} :
    e ∈ Γ.autGroup ↔ ∀ i j : V, Γ.color (e i) (e j) = Γ.color i j := Iff.rfl

end ColouredDigraph

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- The coloured projector digraph `Γ_C` of a `σ`-LCD code `C` (Section 3.1): vertex `i` has colour
`(Π_C)_{ii}` and arc `(i, j)` has colour `(Π_C)_{ij}`. -/
def projectorDigraph (σ : F ≃+* F) (C : LinearCode F ι) : ColouredDigraph ι F where
  color := projector σ C

@[simp]
theorem projectorDigraph_color (σ : F ≃+* F) (C : LinearCode F ι) (i j : ι) :
    (projectorDigraph σ C).color i j = projector σ C i j := by rfl

/-- **Bardet–Otmani–Saeed-Taha (2019, Theorem 5), extended to general involutive `σ`**
(Euclidean and Hermitian inner products): a permutation `e` maps `C` to `D` if and only if `e` is
an isomorphism from `projectorDigraph σ C` to `projectorDigraph σ D`. -/
theorem map_funCongrLeft_eq_iff_projectorDigraph_isIso {σ : F ≃+* F}
    {C D : LinearCode F ι} (hC : IsGaloisLCD σ C) (hD : IsGaloisLCD σ D) (e : Equiv.Perm ι) :
    C.map (LinearEquiv.funCongrLeft F F e.symm : (ι → F) →ₗ[F] (ι → F)) = D ↔
      (projectorDigraph σ C).IsIso (projectorDigraph σ D) e := by
  constructor
  · rintro rfl i j
    exact projector_map_funCongrLeft hC e i j
  · intro hiso
    have hmem := permutationGroup_le_codeEquivGroup σ ι (funCongrLeft_mem_permutationGroup e)
    have hCe :
        IsGaloisLCD σ (C.map (LinearEquiv.funCongrLeft F F e.symm : (ι → F) →ₗ[F] (ι → F))) :=
      (isGaloisLCD_map_iff_of_mem_codeEquivGroup hmem C).mpr hC
    apply eq_of_projector_eq hCe hD
    ext i j
    have h1 := projector_map_funCongrLeft hC e (e.symm i) (e.symm j)
    have h2 := hiso (e.symm i) (e.symm j)
    simp only [Equiv.apply_symm_apply, projectorDigraph_color] at h1 h2
    exact h1.trans h2.symm

/-- **Permutation equivalence via projector digraph isomorphism** (Section 3.1): two `σ`-LCD codes
`C` and `D` are permutation equivalent if and only if their coloured projector digraphs are
isomorphic. -/
theorem isPermutationEquivalent_iff_projectorDigraph_areIso {σ : F ≃+* F}
    {C D : LinearCode F ι} (hC : IsGaloisLCD σ C) (hD : IsGaloisLCD σ D) :
    IsPermutationEquivalent C D ↔ (projectorDigraph σ C).AreIso (projectorDigraph σ D) := by
  simp only [isPermutationEquivalent_iff, ColouredDigraph.AreIso]
  exact exists_congr fun e ↦ map_funCongrLeft_eq_iff_projectorDigraph_isIso hC hD e

omit [Fintype ι] [DecidableEq ι] in
private theorem funCongrLeft_symm_injective {e₁ e₂ : Equiv.Perm ι}
    (h : LinearEquiv.funCongrLeft F F e₁.symm = LinearEquiv.funCongrLeft F F e₂.symm) :
    e₁ = e₂ := by
  classical
  ext i
  have h1 := congrFun (congrArg (fun f : (ι → F) ≃ₗ[F] (ι → F) ↦ f (Pi.single i 1)) h) (e₂ i)
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.symm_apply_apply, Pi.single_eq_same] at h1
  by_contra hne
  have hne' : e₁.symm (e₂ i) ≠ i := fun heq ↦ hne (by simpa using congrArg e₁ heq.symm)
  rw [Pi.single_eq_of_ne hne'] at h1
  exact zero_ne_one h1

/-- The permutation automorphism group `TauCeti.permutationAut C` of a `σ`-LCD code `C` is
canonically isomorphic to the automorphism group of `projectorDigraph σ C`. -/
def permutationAutEquivProjectorDigraphAut {σ : F ≃+* F} {C : LinearCode F ι}
    (hC : IsGaloisLCD σ C) :
    (projectorDigraph σ C).autGroup ≃* permutationAut C where
  toFun e :=
    ⟨LinearEquiv.funCongrLeft F F e.1.symm,
      mem_permutationAut.mpr
        ⟨funCongrLeft_mem_permutationGroup e.1,
          (map_funCongrLeft_eq_iff_projectorDigraph_isIso hC hC e.1).mpr e.2⟩⟩
  invFun f :=
    let e := Classical.choose (mem_permutationGroup.mp (mem_permutationAut.mp f.2).1)
    ⟨e, (map_funCongrLeft_eq_iff_projectorDigraph_isIso hC hC e).mp
      ((Classical.choose_spec (mem_permutationGroup.mp (mem_permutationAut.mp f.2).1)).symm ▸
        (mem_permutationAut.mp f.2).2)⟩
  left_inv e := by
    apply Subtype.ext
    exact funCongrLeft_symm_injective (F := F)
      (Classical.choose_spec (mem_permutationGroup.mp (funCongrLeft_mem_permutationGroup e.1)))
  right_inv f := by
    apply Subtype.ext
    exact Classical.choose_spec (mem_permutationGroup.mp (mem_permutationAut.mp f.2).1)
  map_mul' e₁ e₂ := by
    apply Subtype.ext
    change LinearEquiv.funCongrLeft F F (e₁.1 * e₂.1).symm =
      LinearEquiv.funCongrLeft F F e₁.1.symm * LinearEquiv.funCongrLeft F F e₂.1.symm
    ext x j
    rfl

end ProjectorDigraph

end Papers.arxiv_2610_30561
