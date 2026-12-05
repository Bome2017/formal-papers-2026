module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshab Chandra Bakshi, Indrajit Ghosh,
   Sumit Kumar, "A Complete Characterization of Regular Inclusions of Finite Dimensional
   $C^*$-algebras", arXiv:2608.04572, https://arxiv.org/abs/2608.04572. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2608_04572.Preliminaries

import PaperLib.Analysis.CStarAlgebra.PureState

/-!
# Classification of Irreducible Representations of Finite-Dimensional $C^*$-Algebras

Formalizes Section 2.3 (Proposition 2.7) of Bakshi, Ghosh, and
Kumar (`arXiv:2608.04572`) under standard Lean axioms: unitary equivalence of $*$-representations,
coordinate irreducible representations `coordIrredRep d j`, irreducibility and pairwise unitary
inequivalence, and classification of every topologically irreducible representation of
$\bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C})$ up to unitary equivalence.

## Main declarations

- `IsUnitarilyEquivalent`, `isUnitarilyEquivalent_def`, `isUnitarilyEquivalent_iff`,
  `isUnitarilyEquivalent_symm`, `isUnitarilyEquivalent_trans`.
- `coordIrredRep`, `coordIrredRep_apply`, `isIrreducible_coordIrredRep`,
  `not_isUnitarilyEquivalent_coordIrredRep_of_ne`, `existsUnique_coordIrredRep_of_isIrreducible`.

## Source correspondence

- `sections/prelims.tex`:
  - `\label{prop:rep_of_fin_alg}`: `IsUnitarilyEquivalent`, `coordIrredRep`,
    `isIrreducible_coordIrredRep`, `not_isUnitarilyEquivalent_coordIrredRep_of_ne`,
    `existsUnique_coordIrredRep_of_isIrreducible`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2608_04572

/-! ### Section 2.3: Classification of Irreducible Representations
-/

section IrreducibleReps

universe u v w

/-- Two non-unital $*$-representations $\pi_1 : B \to \mathcal{B}(H_1)$ and
$\pi_2 : B \to \mathcal{B}(H_2)$ of a $C^*$-algebra $B$ are **unitarily equivalent** if there is a
unitary (surjective linear isometry) $U : H_1 \simeq_{\ell_2} H_2$ intertwining $\pi_1$ and
$\pi_2$: $U \circ \pi_1(b) = \pi_2(b) \circ U$ for all $b \in B$. -/
def IsUnitarilyEquivalent {B : Type u} {H₁ : Type v} {H₂ : Type w}
    [NonUnitalCStarAlgebra B] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ b : B,
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L π₁ b =
      π₂ b ∘L U.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `IsUnitarilyEquivalent`. -/
theorem isUnitarilyEquivalent_def {B : Type u} {H₁ : Type v} {H₂ : Type w}
    [NonUnitalCStarAlgebra B] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsUnitarilyEquivalent π₁ π₂ =
      (∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ b : B,
        U.toContinuousLinearEquiv.toContinuousLinearMap ∘L π₁ b =
          π₂ b ∘L U.toContinuousLinearEquiv.toContinuousLinearMap) := rfl

/-- Logical characterization of `IsUnitarilyEquivalent`. -/
@[simp, grind =] theorem isUnitarilyEquivalent_iff {B : Type u} {H₁ : Type v} {H₂ : Type w}
    [NonUnitalCStarAlgebra B] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    IsUnitarilyEquivalent π₁ π₂ ↔
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ b : B,
        U.toContinuousLinearEquiv.toContinuousLinearMap ∘L π₁ b =
          π₂ b ∘L U.toContinuousLinearEquiv.toContinuousLinearMap := Iff.rfl

/-- Symmetry of unitary equivalence of $*$-representations. -/
theorem isUnitarilyEquivalent_symm {B : Type u} {H₁ : Type v} {H₂ : Type w}
    [NonUnitalCStarAlgebra B] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : IsUnitarilyEquivalent π₁ π₂) : IsUnitarilyEquivalent π₂ π₁ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun b ↦ ?_⟩
  ext x
  have h1 := congrArg (fun v ↦ U.symm v) (DFunLike.congr_fun (hU b) (U.symm x))
  simpa using h1.symm

/-- Transitivity of unitary equivalence of $*$-representations. -/
theorem isUnitarilyEquivalent_trans {B : Type u} {H₁ : Type v} {H₂ : Type w} {H₃ : Type*}
    [NonUnitalCStarAlgebra B] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {π₁ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : B →⋆ₙₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (h₁₂ : IsUnitarilyEquivalent π₁ π₂) (h₂₃ : IsUnitarilyEquivalent π₂ π₃) :
    IsUnitarilyEquivalent π₁ π₃ := by
  obtain ⟨U₁, hU₁⟩ := h₁₂
  obtain ⟨U₂, hU₂⟩ := h₂₃
  refine ⟨U₁.trans U₂, fun b ↦ ?_⟩
  ext x
  have h1 := DFunLike.congr_fun (hU₂ b) (U₁ x)
  have h2 := DFunLike.congr_fun (hU₁ b) x
  simpa [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_trans] using
    (congrArg (U₂ : H₂ → H₃) h2).trans h1

/-- Canonical normed ring / $C^*$-algebra wrapper on `CStarMatrix.MultiMatrixCStar d`. -/
noncomputable scoped instance instNonUnitalCStarAlgebraMultiMatrixCStar {k : ℕ} (d : Fin k → ℕ) :
    NonUnitalCStarAlgebra (CStarMatrix.MultiMatrixCStar d) :=
  inferInstance

/-- Unital $C^*$-algebra instance on `CStarMatrix.MultiMatrixCStar d`. -/
noncomputable scoped instance instCStarAlgebraMultiMatrixCStar {k : ℕ} (d : Fin k → ℕ) :
    CStarAlgebra (CStarMatrix.MultiMatrixCStar d) :=
  inferInstance

/-- The $j$-th canonical coordinate irreducible representation
$\pi_j : \bigoplus_{i=1}^k \mathrm{M}_{d_i}(\mathbb{C}) \to
\mathcal{B}(\mathbb{C}^{d_j})$ projecting onto the $j$-th summand. -/
noncomputable def coordIrredRep {k : ℕ} (d : Fin k → ℕ) (j : Fin k) :
    CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin (d j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j))) :=
  { toFun := fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (x j))
    map_one' := by
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) = 1
      exact map_one _
    map_mul' := fun x y ↦ by
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (x j) *
        CStarMatrix.ofMatrix.symm (y j)) = _
      rw [map_mul]
    map_zero' := by
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (0 : Matrix (Fin (d j)) (Fin (d j)) ℂ) = 0
      exact map_zero _
    map_add' := fun x y ↦ by
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (x j) +
        CStarMatrix.ofMatrix.symm (y j)) = _
      rw [map_add]
    commutes' := fun r ↦ by
      change Matrix.toEuclideanCLM (𝕜 := ℂ)
        (CStarMatrix.ofMatrix.symm (algebraMap ℂ (CStarMatrix.MultiMatrixCStar d) r j)) =
        algebraMap ℂ (EuclideanSpace ℂ (Fin (d j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j))) r
      simp only [Algebra.algebraMap_eq_smul_one]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (r • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ)) = _
      rw [map_smul, map_one]
    map_star' := fun x ↦ by
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (star (x j))) = _
      rw [← map_star]; rfl }

/-- Evaluation of `coordIrredRep`. -/
@[simp, grind =] theorem coordIrredRep_apply {k : ℕ} (d : Fin k → ℕ) (j : Fin k)
    (x : CStarMatrix.MultiMatrixCStar d) :
    coordIrredRep d j x = Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (x j)) := rfl

private lemma center_cstarMatrix_iff {m : ℕ} {M : CStarMatrix (Fin m) (Fin m) ℂ} :
    (∀ A : CStarMatrix (Fin m) (Fin m) ℂ, M * A = A * M) ↔ ∃ c : ℂ, M = c • 1 := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨c, hc⟩ A ↦ by simp [hc]⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by ext i; exact i.elim0⟩
  · let a₀ : Fin m := ⟨0, hm⟩
    refine ⟨M a₀ a₀, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab
      have h1 := congrFun (congrFun (hcomm (CStarMatrix.stdBasis a a₀)) a) a₀
      simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply] at h1
      rw [Finset.sum_eq_single a
          (fun c _ hca ↦ by
            split_ifs with h
            · exact absurd h.1.symm hca
            · simp)
          (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single a₀
          (fun c _ hc0 ↦ by
            split_ifs with h
            · exact absurd h.2.symm hc0
            · simp)
          (fun h ↦ absurd (Finset.mem_univ a₀) h)] at h1
      simp only [and_self, ↓reduceIte, mul_one, one_mul] at h1
      simp [CStarMatrix.one_apply_eq, h1]
    · have h1 := congrFun (congrFun (hcomm (CStarMatrix.stdBasis b b)) a) b
      simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply] at h1
      rw [Finset.sum_eq_single b
          (fun c _ hcb ↦ by
            split_ifs with h
            · exact absurd h.1.symm hcb
            · simp)
          (fun h ↦ absurd (Finset.mem_univ b) h),
        Finset.sum_eq_zero
          (fun c _ ↦ by
            split_ifs with h
            · exact absurd h.1.symm hab
            · simp)] at h1
      simp only [and_self, ↓reduceIte, mul_one] at h1
      simp [CStarMatrix.one_apply_ne hab, h1]

/-- When $d_j > 0$, `coordIrredRep d j` is topologically irreducible. -/
theorem isIrreducible_coordIrredRep {k : ℕ} (d : Fin k → ℕ) {j : Fin k} (hd : 0 < d j) :
    (coordIrredRep d j).IsIrreducible := by
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  have : Nonempty (Fin (d j)) := ⟨⟨0, hd⟩⟩
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h1 := DFunLike.congr_fun h0 1
    change (coordIrredRep d j) 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  · refine eq_bot_iff.mpr fun T hT ↦ ?_
    rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
    let M : Matrix (Fin (d j)) (Fin (d j)) ℂ := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T
    have hTM : T = Matrix.toEuclideanCLM (𝕜 := ℂ) M :=
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply T).symm
    have hM_comm : ∀ A : Matrix (Fin (d j)) (Fin (d j)) ℂ, M * A = A * M := fun A ↦ by
      have h1 := hT (CStarMatrix.piSingleNonUnitalStarAlgHom d j (CStarMatrix.ofMatrix A))
      have hLHS : T * (coordIrredRep d j)
          (CStarMatrix.piSingleNonUnitalStarAlgHom d j (CStarMatrix.ofMatrix A)) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (M * A) := by
        have harg : (coordIrredRep d j)
            (CStarMatrix.piSingleNonUnitalStarAlgHom d j (CStarMatrix.ofMatrix A)) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) A := by
          simp [coordIrredRep_apply]
        rw [hTM, harg, ← map_mul]
      have hRHS : (coordIrredRep d j)
          (CStarMatrix.piSingleNonUnitalStarAlgHom d j (CStarMatrix.ofMatrix A)) * T =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (A * M) := by
        have harg : (coordIrredRep d j)
            (CStarMatrix.piSingleNonUnitalStarAlgHom d j (CStarMatrix.ofMatrix A)) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) A := by
          simp [coordIrredRep_apply]
        rw [hTM, harg, ← map_mul]
      exact (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective (hLHS.symm.trans (h1.trans hRHS))
    have hMc_comm : ∀ A : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ,
        CStarMatrix.ofMatrix M * A = A * CStarMatrix.ofMatrix M := fun A ↦
      congrArg CStarMatrix.ofMatrix (hM_comm (CStarMatrix.ofMatrix.symm A))
    obtain ⟨c, hM_eq⟩ := center_cstarMatrix_iff.mp hMc_comm
    have hM_mat : M = c • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) :=
      congrArg CStarMatrix.ofMatrix.symm hM_eq
    rw [VonNeumannAlgebra.mem_bot]
    refine ⟨c, ?_⟩
    rw [hTM, hM_mat, map_smul, map_one, Algebra.algebraMap_eq_smul_one]

/-- Distinct coordinate irreducible representations `coordIrredRep d i` and `coordIrredRep d j`
($i \neq j$) are not unitarily equivalent when all $d_m > 0$. -/
theorem not_isUnitarilyEquivalent_coordIrredRep_of_ne {k : ℕ} (d : Fin k → ℕ)
    (hd : ∀ m, 0 < d m) {i j : Fin k} (hij : i ≠ j) :
    ¬ IsUnitarilyEquivalent (coordIrredRep d i).toNonUnitalStarAlgHom
      (coordIrredRep d j).toNonUnitalStarAlgHom := by
  rintro ⟨U, hU⟩
  let e₀ : CStarMatrix.MultiMatrixCStar d := Pi.single i 1
  have h1 := hU e₀
  have hi_eq : e₀ i = 1 := Pi.single_eq_same i 1
  have hj_eq : e₀ j = 0 := Pi.single_eq_of_ne hij.symm 1
  have hLHS : (coordIrredRep d i).toNonUnitalStarAlgHom e₀ = 1 := by
    rw [StarAlgHom.coe_toNonUnitalStarAlgHom, coordIrredRep_apply, hi_eq]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) = 1
    exact map_one _
  have hRHS : (coordIrredRep d j).toNonUnitalStarAlgHom e₀ = 0 := by
    rw [StarAlgHom.coe_toNonUnitalStarAlgHom, coordIrredRep_apply, hj_eq]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (0 : Matrix (Fin (d j)) (Fin (d j)) ℂ) = 0
    exact map_zero _
  let v₀ : EuclideanSpace ℂ (Fin (d i)) := EuclideanSpace.single ⟨0, hd i⟩ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun w : EuclideanSpace ℂ (Fin (d i)) ↦ w ⟨0, hd i⟩) h0
    simp [v₀] at hv
  have hv1 := DFunLike.congr_fun h1 v₀
  simp only [ContinuousLinearMap.comp_apply] at hv1
  change U (((coordIrredRep d i).toNonUnitalStarAlgHom e₀) v₀) =
    ((coordIrredRep d j).toNonUnitalStarAlgHom e₀) (U v₀) at hv1
  rw [hLHS, hRHS, one_apply_eq_self, zero_apply] at hv1
  exact hv₀ (U.injective (hv1.trans (map_zero U).symm))

/-- **Classification of irreducible representations of finite-dimensional multi-matrix algebras**.
Every topologically irreducible $*$-representation
$\pi : \bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C}) \to \mathcal{B}(H)$ ($d_j > 0$) on a
complex Hilbert space $H$ is unitarily equivalent to `coordIrredRep d j` for a unique $j \in
\mathrm{Fin}\,k$, and in particular $\dim_{\mathbb{C}}(H) = d_j < \infty$. -/
theorem existsUnique_coordIrredRep_of_isIrreducible {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : CStarMatrix.MultiMatrixCStar d →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hπ : π.IsIrreducible) :
    ∃! j : Fin k,
      IsUnitarilyEquivalent π (coordIrredRep d j).toNonUnitalStarAlgHom := by
  have hcomm := (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp hπ).2
  have hπ_ne : π ≠ 0 := hπ.1
  have hnt : Nontrivial H :=
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot.mp
      hπ).1
  have h1_comm : π 1 ∈ π.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro a; rw [← map_mul, ← map_mul, one_mul, mul_one]
  rw [hcomm, VonNeumannAlgebra.mem_bot] at h1_comm
  obtain ⟨c1, hc1⟩ := h1_comm
  have hc1_idem : c1 * c1 = c1 := by
    have h11 : π 1 * π 1 = π 1 := by rw [← map_mul, one_mul]
    rw [← hc1, Algebra.algebraMap_eq_smul_one] at h11
    obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
    exact smul_left_injective ℂ hξ₀ (by
      simpa [mul_apply_eq_comp, smul_smul] using DFunLike.congr_fun h11 ξ₀)
  have hc1_eq1 : c1 = 1 := by
    rcases mul_eq_zero.mp (by linear_combination hc1_idem : c1 * (c1 - 1) = 0) with rfl | hc1_1
    · exfalso; apply hπ_ne; ext a
      have ha : π a = π (1 * a) := by rw [one_mul]
      rw [ha, map_mul, ← hc1]; simp
    · exact sub_eq_zero.mp hc1_1
  have hπ1 : π 1 = 1 := by
    rw [← hc1, hc1_eq1, map_one]
  have hz_proj01 : ∀ j : Fin k, π (Pi.single j 1) = 0 ∨ π (Pi.single j 1) = 1 := fun j ↦ by
    have hj_comm : π (Pi.single j 1) ∈ π.commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
      rw [← map_mul, ← map_mul]; congr 1
      ext l; by_cases hl : l = j
      · subst hl; simp [Pi.mul_apply]
      · simp [Pi.mul_apply, Pi.single_eq_of_ne hl]
    rw [hcomm, VonNeumannAlgebra.mem_bot] at hj_comm
    obtain ⟨c, hc⟩ := hj_comm
    have hidem : π (Pi.single j 1) * π (Pi.single j 1) = π (Pi.single j 1) := by
      rw [← map_mul]; congr 1
      ext l; by_cases hl : l = j
      · subst hl; simp [Pi.mul_apply]
      · simp [Pi.mul_apply, Pi.single_eq_of_ne hl]
    rw [← hc, Algebra.algebraMap_eq_smul_one] at hidem
    obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
    have hc_idem := smul_left_injective ℂ hξ₀ (by
      simpa [mul_apply_eq_comp, smul_smul] using DFunLike.congr_fun hidem ξ₀)
    rcases mul_eq_zero.mp (by linear_combination hc_idem : c * (c - 1) = 0) with rfl | hc_1
    · left; rw [← hc, map_zero]
    · right; rw [← hc, sub_eq_zero.mp hc_1, map_one]
  have hsum_z : ∑ j : Fin k, π (Pi.single j 1) = 1 := by
    rw [← map_sum]
    have hs : (∑ j : Fin k, (Pi.single j 1 : CStarMatrix.MultiMatrixCStar d)) = 1 :=
      funext fun i ↦ by
        rw [Finset.sum_apply, Finset.sum_eq_single i
          (fun l _ hli ↦ Pi.single_eq_of_ne (Ne.symm hli) 1)
          (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]; rfl
    rw [hs, hπ1]
  have hex_j : ∃ j : Fin k, π (Pi.single j 1) = 1 := by
    by_contra hall; push Not at hall
    have h0 : (1 : H →L[ℂ] H) = 0 := by
      rw [← hsum_z]
      exact Finset.sum_eq_zero fun j _ ↦ (hz_proj01 j).resolve_right (hall j)
    exact one_ne_zero h0
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hj_ne_0 : ∀ j : Fin k, j ≠ j₀ → π (Pi.single j 1) = 0 := fun j hne ↦ by
    have hmul : π (Pi.single j 1) * π (Pi.single j₀ 1) = 0 := by
      rw [← map_mul]
      have h0 : (Pi.single j 1 : CStarMatrix.MultiMatrixCStar d) * Pi.single j₀ 1 = 0 :=
        funext fun l ↦ by
          by_cases hlj : l = j
          · subst hlj; simp [Pi.mul_apply, Pi.single_eq_of_ne hne]
          · simp [Pi.mul_apply, Pi.single_eq_of_ne hlj]
      rw [h0, map_zero]
    rwa [hj₀, mul_one] at hmul
  have hπ_coord : ∀ x : CStarMatrix.MultiMatrixCStar d,
      π x = π (CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ (x j₀)) := fun x ↦ by
    have hx_sum : x = ∑ j : Fin k, CStarMatrix.piSingleNonUnitalStarAlgHom d j (x j) := by
      ext l; rw [Finset.sum_apply, Finset.sum_eq_single l
        (fun r _ hrl ↦ by
          simp [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d (Ne.symm hrl)])
        (fun h ↦ absurd (Finset.mem_univ l) h)]; simp
    conv_lhs => rw [hx_sum, map_sum]
    rw [Finset.sum_eq_single j₀]
    · intro j _ hne
      have hmul : CStarMatrix.piSingleNonUnitalStarAlgHom d j (x j) =
          Pi.single j 1 * CStarMatrix.piSingleNonUnitalStarAlgHom d j (x j) := by
        ext l; by_cases hl : l = j
        · subst hl; simp [Pi.mul_apply]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hl,
            CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d hl]
      rw [hmul, map_mul, hj_ne_0 j hne, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  let π₀ : CStarMatrix (Fin (d j₀)) (Fin (d j₀)) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun A ↦ π (CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ A)
      map_one' := hj₀
      map_mul' := fun A B ↦ by
        change π (CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ (A * B)) =
          π (CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ A) *
            π (CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ B)
        rw [map_mul (CStarMatrix.piSingleNonUnitalStarAlgHom d j₀), map_mul]
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [map_add]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
        have h1 : CStarMatrix.piSingleNonUnitalStarAlgHom d j₀ 1 = Pi.single j₀ 1 := rfl
        rw [h1]
        change π (r • Pi.single j₀ 1) = r • 1
        rw [map_smul, hj₀]
      map_star' := fun A ↦ by
        rw [map_star (CStarMatrix.piSingleNonUnitalStarAlgHom d j₀), map_star] }
  let i₀ : Fin (d j₀) := ⟨0, hd j₀⟩
  let e₀₀ : CStarMatrix (Fin (d j₀)) (Fin (d j₀)) ℂ := CStarMatrix.stdBasis i₀ i₀
  have hpe₀₀_ne : π₀ e₀₀ ≠ 0 := fun h0 ↦ by
    have h1 : π₀ 1 = 0 := by
      rw [CStarMatrix.one_eq_sum_stdBasis, map_sum]
      exact Finset.sum_eq_zero fun a _ ↦ by
        have hfact : CStarMatrix.stdBasis a a =
            CStarMatrix.stdBasis a i₀ * e₀₀ * CStarMatrix.stdBasis i₀ a := by
          simp [e₀₀]
        rw [hfact, map_mul, map_mul, h0, mul_zero, zero_mul]
    rw [map_one] at h1
    exact one_ne_zero h1
  have hex_ξ : ∃ ξ : H, π₀ e₀₀ ξ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpe₀₀_ne (ContinuousLinearMap.ext hall)
  obtain ⟨ξ', hξ'⟩ := hex_ξ
  let ξ₀ : H := (‖π₀ e₀₀ ξ'‖⁻¹ : ℂ) • (π₀ e₀₀ ξ')
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    have hpos : 0 < ‖π₀ e₀₀ ξ'‖ := norm_pos_iff.mpr hξ'
    dsimp [ξ₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hξ₀_fixed : π₀ e₀₀ ξ₀ = ξ₀ := by
    have he₀₀_idem : e₀₀ * e₀₀ = e₀₀ := by simp [e₀₀]
    have hidem : π₀ e₀₀ (π₀ e₀₀ ξ') = π₀ e₀₀ ξ' := by
      rw [← mul_apply_eq_comp, ← map_mul, he₀₀_idem]
    simp [ξ₀, map_smul, hidem]
  let b_vec : Fin (d j₀) → H := fun a ↦ π₀ (CStarMatrix.stdBasis a i₀) ξ₀
  have hb_inner : ∀ a b : Fin (d j₀), ⟪b_vec a, b_vec b⟫_ℂ = if a = b then 1 else 0 := fun a b ↦ by
    dsimp [b_vec]
    have hadj : (π₀ (CStarMatrix.stdBasis a i₀)).adjoint = π₀ (CStarMatrix.stdBasis i₀ a) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, CStarMatrix.star_stdBasis]
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← mul_apply_eq_comp,
      ← map_mul, CStarMatrix.stdBasis_mul]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, e₀₀, hξ₀_fixed]
      rw [inner_self_eq_norm_sq_to_K, hξ₀_norm]; norm_num
    · simp [hab]
  have hb_ortho : Orthonormal ℂ b_vec := orthonormal_iff_ite.mpr hb_inner
  let K : Submodule ℂ H := Submodule.span ℂ (Set.range b_vec)
  have hK_fd : FiniteDimensional ℂ K :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range b_vec)
  have hK_closed : IsClosed (K : Set H) := K.isClosed_of_finiteDimensional
  have hK_inv : π.IsInvariantSubspace K := fun x v hv ↦ by
    rw [hπ_coord x]
    change π₀ (x j₀) v ∈ K
    have hK_eq : ∀ a : Fin (d j₀), π₀ (x j₀) (b_vec a) ∈ K := fun a ↦ by
      have hexp : x j₀ = ∑ r, ∑ s, (x j₀ r s) • CStarMatrix.stdBasis r s :=
        CStarMatrix.matrix_eq_sum_stdBasis (x j₀)
      rw [hexp, map_sum, sum_apply]
      refine Submodule.sum_mem K fun r _ ↦ ?_
      rw [map_sum, sum_apply]
      refine Submodule.sum_mem K fun s _ ↦ ?_
      rw [map_smul, smul_apply]
      refine Submodule.smul_mem K _ ?_
      dsimp [b_vec]
      rw [← mul_apply_eq_comp, ← map_mul, CStarMatrix.stdBasis_mul]
      by_cases hsa : s = a
      · subst hsa; simp only [↓reduceIte]; exact Submodule.subset_span ⟨r, rfl⟩
      · simp [hsa]
    have hsub : K ≤ K.comap (π₀ (x j₀) : H →ₗ[ℂ] H) :=
      Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hK_eq a)
    exact hsub hv
  have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
    have hb0 : b_vec i₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span ⟨i₀, rfl⟩)
    have hnorm : ‖b_vec i₀‖ = 1 := hb_ortho.norm_eq_one i₀
    rw [hb0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hK_top : K = ⊤ := (hπ.2 K hK_closed hK_inv).resolve_left hK_ne_bot
  let bBasis : Module.Basis (Fin (d j₀)) ℂ H :=
    Module.Basis.mk hb_ortho.linearIndependent (by change ⊤ ≤ K; rw [hK_top])
  have hbBasis_coe : ⇑bBasis = b_vec := Module.Basis.coe_mk _ _
  let bONB : OrthonormalBasis (Fin (d j₀)) ℂ H :=
    bBasis.toOrthonormalBasis (by rw [hbBasis_coe]; exact hb_ortho)
  have hbONB_apply : ∀ a : Fin (d j₀), bONB a = b_vec a := fun a ↦ by
    have hcoe : bONB a = bBasis a := by simp [bONB]
    rw [hcoe, hbBasis_coe]
  let U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d j₀)) := bONB.repr
  have hU_eq : IsUnitarilyEquivalent π (coordIrredRep d j₀).toNonUnitalStarAlgHom := by
    refine ⟨U, fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hbasis_eq : ∀ a : Fin (d j₀),
        U (π x (b_vec a)) = (coordIrredRep d j₀).toNonUnitalStarAlgHom x (U (b_vec a)) := fun a ↦ by
      rw [hπ_coord x]
      change U (π₀ (x j₀) (b_vec a)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (x j₀)) (U (b_vec a))
      have hU_vec : U (b_vec a) = EuclideanSpace.single a (1 : ℂ) := by
        rw [← hbONB_apply a]; exact bONB.repr_self a
      rw [hU_vec]
      have hexp : x j₀ = ∑ r, ∑ s, (x j₀ r s) • CStarMatrix.stdBasis r s :=
        CStarMatrix.matrix_eq_sum_stdBasis (x j₀)
      have hLHS : U (π₀ (x j₀) (b_vec a)) =
          ∑ r : Fin (d j₀), (x j₀ r a) • EuclideanSpace.single r (1 : ℂ) := by
        conv_lhs => rw [hexp, map_sum, sum_apply, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_sum, sum_apply, map_sum, Finset.sum_eq_single a]
        · rw [map_smul, smul_apply, map_smul]
          dsimp [b_vec]
          rw [← mul_apply_eq_comp, ← map_mul, CStarMatrix.stdBasis_mul]
          simp only [↓reduceIte]
          congr 1
          change U (b_vec r) = EuclideanSpace.single r (1 : ℂ)
          rw [← hbONB_apply r]; exact bONB.repr_self r
        · intro s _ hsa
          rw [map_smul, smul_apply, map_smul]
          dsimp [b_vec]
          rw [← mul_apply_eq_comp, ← map_mul, CStarMatrix.stdBasis_mul]
          simp [hsa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hLHS]
      ext r
      have hlhs_r : (∑ q : Fin (d j₀), x j₀ q a • EuclideanSpace.single q (1 : ℂ)).ofLp r =
          x j₀ r a := by
        have hsum_apply : ∀ (s : Finset (Fin (d j₀)))
            (f : Fin (d j₀) → EuclideanSpace ℂ (Fin (d j₀))),
            (∑ q ∈ s, f q).ofLp r = ∑ q ∈ s, (f q).ofLp r := fun s f ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert q s hq ih => simp [Finset.sum_insert hq, ih]
        rw [hsum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · have hsingle : (EuclideanSpace.single r (1 : ℂ)).ofLp r = 1 := by simp
          rw [hsingle, mul_one]
        · intro q _ hqr
          have hsingle : (EuclideanSpace.single q (1 : ℂ)).ofLp r = 0 := by simp [Ne.symm hqr]
          rw [hsingle, mul_zero]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hrhs_r : (Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (x j₀))
          (EuclideanSpace.single a (1 : ℂ))).ofLp r = x j₀ r a := by
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
        · have hsingle : (EuclideanSpace.single a (1 : ℂ)).ofLp a = 1 := by simp
          rw [hsingle, mul_one, CStarMatrix.ofMatrix_symm_apply]
        · intro s _ hsa
          have hsingle : (EuclideanSpace.single a (1 : ℂ)).ofLp s = 0 := by simp [hsa]
          rw [hsingle, mul_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      exact hlhs_r.trans hrhs_r.symm
    have hv_exp : v = ∑ a : Fin (d j₀), ⟪b_vec a, v⟫_ℂ • b_vec a := by
      simpa [hbONB_apply] using (bONB.sum_repr' v).symm
    change U (π x v) = (coordIrredRep d j₀).toNonUnitalStarAlgHom x (U v)
    conv_lhs => rw [hv_exp, map_sum]
    conv_rhs => rw [hv_exp, map_sum]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hbasis_eq a]
  refine ⟨j₀, hU_eq, fun j hj ↦ ?_⟩
  by_contra hne
  exact not_isUnitarilyEquivalent_coordIrredRep_of_ne d hd hne
    (isUnitarilyEquivalent_trans (isUnitarilyEquivalent_symm hj) hU_eq)

end IrreducibleReps

end Papers.arxiv_2608_04572
