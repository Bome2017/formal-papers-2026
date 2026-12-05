module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elia Saini, "On the Euler-Poincaré
   characteristic of parallel toric arrangements", arXiv:2606.24299 (v5),
   https://arxiv.org/abs/2606.24299. Original paper copyright (c) 2026 Elia Saini, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24299.PuncturedPlane
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euler–Poincaré Characteristic of Parallel Toric Arrangements

This module formalizes the main theorem of Elia Saini, *"On the Euler-Poincaré characteristic of
parallel toric arrangements"*, `arXiv:2606.24299v5` (Section 2, Theorem `\ref{main}`), under
standard Lean axioms:

1. **Finite-dimensionality of complement cohomology**
   (`ToricArrangement.IsParallel.finiteDimensional_deRhamCohomology_complementOpens`): for any
   parallel toric arrangement `A` in `(ℂˣ)^n` (`1 ≤ n`), every de Rham cohomology group
   `H^k_dR(M(A))` is finite-dimensional over `ℝ`.
2. **Main additivity theorem**
   (`ToricArrangement.IsParallel.deRhamEulerChar_complementOpens_eq_sum_singleton` and
   `ToricArrangement.IsParallel.deRhamEulerChar_complementOpens_eq_sum`): for `1 ≤ m`, `1 ≤ n`,
   and a parallel toric arrangement `A = {T_1, ..., T_m}` in `(ℂˣ)^n`,
   `χ_dR(M(A)) = ∑ i : Fin m, χ_dR(M(A_i))`, proved by induction on `m` via the open cover
   `M(A_{m+1}) ∪ M(Ã) = (ℂˣ)^n`, Mayer–Vietoris exactness, and vanishing `χ_dR((ℂˣ)^n) = 0`.
3. **Concrete non-degenerate intended-domain witnesses**:
   - `twoPointArrangement1D`: `{z = 1, z = 2}` in `ℂˣ` (`n = 1, m = 2`), verifying `IsParallel`,
     `rank = 1`, `RowsPrimitive`, single-subtorus Euler characteristics `-1`, and total Euler
     characteristic `-2`.
   - `diagonalParallelArrangement2D`: `{z₁ z₂ = 1, z₁ z₂ = 2}` in `(ℂˣ)^2` (`n = 2, m = 2`),
     verifying `IsParallel`, `rank = 1`, `RowsPrimitive`, and Euler characteristic `0`.

## Main declarations

- `Papers.«arxiv-2606.24299».ToricArrangement.IsParallel`
  `finiteDimensional_deRhamCohomology_complementOpens`
- `Papers.«arxiv-2606.24299».ToricArrangement.IsParallel`
  `deRhamEulerChar_complementOpens_eq_sum_singleton`
- `Papers.«arxiv-2606.24299».ToricArrangement.IsParallel.deRhamEulerChar_complementOpens_eq_sum`
- `Papers.«arxiv-2606.24299».ToricArrangement.IsParallel`
  `deRhamEulerChar_complementOpens_eq_zero_of_two_le`
- `Papers.«arxiv-2606.24299».twoPointArrangement1D`
- `Papers.«arxiv-2606.24299».deRhamEulerChar_twoPointArrangement1D`
- `Papers.«arxiv-2606.24299».diagonalParallelArrangement2D`
- `Papers.«arxiv-2606.24299».deRhamEulerChar_diagonalParallelArrangement2D`

## Source correspondence

- `Parallel_Toric_Arrangements.tex`:
  Section 2 (`\label{Section2}`), Theorem `\ref{main}` (lines 323–390 of `arXiv:2606.24299v5`).
-/

public section
noncomputable section

open Set TopologicalSpace Module
open scoped ContDiff Manifold

namespace Papers.arxiv_2606_24299

/-! ### 1. Finite-Dimensionality and Main Euler–Poincaré Characteristic Theorem -/

section MainTheorem

private lemma complementOpens_zero_eq_top {n : ℕ} (A : ToricArrangement 0 n) :
    A.complementOpens = ⊤ := by
  apply Opens.ext
  ext z
  simp

private lemma deRhamEulerChar_torus_of_opens_eq {n : ℕ} {U V : Opens (ComplexTorus n)} (h : U = V) :
    TauCeti.deRhamEulerChar (torusModel n) U = TauCeti.deRhamEulerChar (torusModel n) V := by
  subst h
  rfl

private lemma finiteDimensional_deRhamCohomology_torus_of_opens_eq {n : ℕ}
    {U V : Opens (ComplexTorus n)} (h : U = V) (k : ℕ)
    [FiniteDimensional ℝ (TauCeti.deRhamCohomology (torusModel n) V k)] :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology (torusModel n) U k) := by
  subst h
  infer_instance

private lemma singletonArrangement_initArrangement {m n : ℕ} (A : ToricArrangement (m + 1) n)
    (i : Fin m) :
    A.initArrangement.singletonArrangement i = A.singletonArrangement i.castSucc := by
  ext j k
  · fin_cases j; simp
  · fin_cases j; simp

namespace ToricArrangement

/-- For any parallel toric arrangement `A` in `(ℂˣ)^n` (`1 ≤ n`), every de Rham cohomology group
`H^k_dR(M(A))` of the complement manifold is finite-dimensional over `ℝ`. -/
theorem IsParallel.finiteDimensional_deRhamCohomology_complementOpens {m n : ℕ} (hn : 1 ≤ n)
    {A : ToricArrangement m n} (hpar : A.IsParallel) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology (torusModel n) A.complementOpens k) := by
  induction m generalizing k with
  | zero =>
    let _ := finiteDimensional_deRhamCohomology_complexTorus n k
    exact Module.Finite.equiv
      (TauCeti.deRhamCohomology.equivOfDiffeomorph
        (Diffeomorph.ofTop (I := torusModel n) A.complementOpens
          (complementOpens_zero_eq_top A)) k)
  | succ m ih =>
    let _ : SigmaCompactSpace (ComplexTorus n) := sigmaCompactSpace_complexTorus n
    let U := A.subtorusComplementOpens (Fin.last m)
    let V := A.initArrangement.complementOpens
    have hUV : U ⊔ V = ⊤ := hpar.sup_subtorusComplementOpens_initArrangement
    have hinf : A.complementOpens = U ⊓ V := A.complementOpens_succ_eq_inf
    let _ := finiteDimensional_inf_of_sup_eq_top (I := torusModel n) hUV
      (finiteDimensional_deRhamCohomology_complexTorus n)
      (finiteDimensional_deRhamCohomology_subtorusComplementOpens hn A (Fin.last m))
      (fun j ↦ ih hpar.initArrangement j) k
    exact finiteDimensional_deRhamCohomology_torus_of_opens_eq hinf k

/-- **Euler–Poincaré characteristic additivity for parallel toric arrangements**:
Let `m, n ≥ 1` and let `A = {T_1, ..., T_m}` be a parallel toric arrangement in `(ℂˣ)^n` with
complement manifold `M(A)`, and let `M(A_i)` be the complement of the single subtorus `T_i` in
`(ℂˣ)^n` (`A.singletonArrangement i`). Then
`χ_dR(M(A)) = ∑ i : Fin m, χ_dR(M(A_i))`. -/
theorem IsParallel.deRhamEulerChar_complementOpens_eq_sum_singleton {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) {A : ToricArrangement m n} (hpar : A.IsParallel) :
    TauCeti.deRhamEulerChar (torusModel n) A.complementOpens =
      ∑ i : Fin m,
        TauCeti.deRhamEulerChar (torusModel n) (A.singletonArrangement i).complementOpens := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction m' with
  | zero =>
    rw [Fin.sum_univ_one]
    have h1 : A.complementOpens = (A.singletonArrangement 0).complementOpens := by
      apply Opens.ext
      ext z
      simp [Fin.forall_fin_one]
    exact deRhamEulerChar_torus_of_opens_eq h1
  | succ m' ih =>
    let _ : SigmaCompactSpace (ComplexTorus n) := sigmaCompactSpace_complexTorus n
    let U := A.subtorusComplementOpens (Fin.last (m' + 1))
    let V := A.initArrangement.complementOpens
    have hUV : U ⊔ V = ⊤ := hpar.sup_subtorusComplementOpens_initArrangement
    have hinf : A.complementOpens = U ⊓ V := A.complementOpens_succ_eq_inf
    have hmv := deRhamEulerChar_top_add_inf_of_sup_eq_top (I := torusModel n) hUV
      (finiteDimensional_deRhamCohomology_complexTorus n)
      (finiteDimensional_deRhamCohomology_subtorusComplementOpens hn A (Fin.last (m' + 1)))
      (fun k ↦ hpar.initArrangement.finiteDimensional_deRhamCohomology_complementOpens hn k)
    rw [deRhamEulerChar_complexTorus_eq_zero hn, zero_add,
      ← deRhamEulerChar_torus_of_opens_eq hinf] at hmv
    have hU : TauCeti.deRhamEulerChar (torusModel n) U =
        TauCeti.deRhamEulerChar (torusModel n)
          (A.singletonArrangement (Fin.last (m' + 1))).complementOpens := by
      rw [A.complementOpens_singletonArrangement (Fin.last (m' + 1))]
    have hV : TauCeti.deRhamEulerChar (torusModel n) V =
        ∑ j : Fin (m' + 1),
          TauCeti.deRhamEulerChar (torusModel n)
            (A.singletonArrangement j.castSucc).complementOpens := by
      rw [ih (Nat.succ_pos m') hpar.initArrangement]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [singletonArrangement_initArrangement]
    rw [hmv, hU, hV, add_comm]
    exact (Fin.sum_univ_castSucc fun i : Fin (m' + 2) ↦
      TauCeti.deRhamEulerChar (torusModel n) (A.singletonArrangement i).complementOpens).symm

/-- Direct single-subtorus complement form of the main theorem: for `1 ≤ m`, `1 ≤ n`, and a
parallel toric arrangement `A`,
`χ_dR(A.complementOpens) = ∑ i : Fin m, χ_dR(A.subtorusComplementOpens i)`. -/
theorem IsParallel.deRhamEulerChar_complementOpens_eq_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : ToricArrangement m n} (hpar : A.IsParallel) :
    TauCeti.deRhamEulerChar (torusModel n) A.complementOpens =
      ∑ i : Fin m, TauCeti.deRhamEulerChar (torusModel n) (A.subtorusComplementOpens i) := by
  rw [hpar.deRhamEulerChar_complementOpens_eq_sum_singleton hm hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.complementOpens_singletonArrangement i]

/-- In ambient dimension `2 ≤ n`, the complement manifold of every nonempty parallel toric
arrangement has vanishing de Rham Euler–Poincaré characteristic. -/
theorem IsParallel.deRhamEulerChar_complementOpens_eq_zero_of_two_le {m n : ℕ} (hm : 1 ≤ m)
    (hn : 2 ≤ n) {A : ToricArrangement m n} (hpar : A.IsParallel) :
    TauCeti.deRhamEulerChar (torusModel n) A.complementOpens = 0 := by
  rw [hpar.deRhamEulerChar_complementOpens_eq_sum hm (by omega)]
  exact Finset.sum_eq_zero fun i _ ↦ deRhamEulerChar_subtorusComplementOpens_of_two_le hn A i

end ToricArrangement

end MainTheorem

/-! ### 2. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteExamples

private def coordinateComplOneDimDiffeomorph {m : ℕ} (α : Fin m → ℂˣ) (i : Fin m) :
    (ToricArrangement.coordinateArrangement (n := 1) 0 α).subtorusComplementOpens i
      ≃ₘ⟮torusModel 1, 𝓘(ℝ, ℂ)⟯ powNeComplOpens 1 (α i) where
  toFun z := ⟨z.1 0, by
    have hz := z.2
    rw [ToricArrangement.mem_subtorusComplementOpens_iff,
      ToricArrangement.mem_subtorus_coordinateArrangement, ← pow_one (z.1 0)] at hz
    exact (mem_powNeComplOpens_iff 1 (α i) (z.1 0)).mpr hz⟩
  invFun u := ⟨fun _ ↦ u.1, by
    have hu : u.1 ^ 1 ≠ α i := (mem_powNeComplOpens_iff 1 (α i) u.1).mp u.2
    rw [pow_one] at hu
    rw [ToricArrangement.mem_subtorusComplementOpens_iff,
      ToricArrangement.mem_subtorus_coordinateArrangement]
    exact hu⟩
  left_inv z := Subtype.ext (funext fun j ↦ by rw [Subsingleton.elim j 0])
  right_inv _ := Subtype.ext rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (contMDiff_apply.comp contMDiff_subtype_val)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (contMDiff_pi_iff.2 fun _ ↦ contMDiff_subtype_val)

private theorem deRhamEulerChar_singleton_coordinateArrangement_oneDim {m : ℕ}
    (α : Fin m → ℂˣ) (i : Fin m) :
    TauCeti.deRhamEulerChar (torusModel 1)
      ((ToricArrangement.coordinateArrangement (n := 1) 0 α).singletonArrangement
        i).complementOpens = -1 := by
  rw [ToricArrangement.complementOpens_singletonArrangement,
    TauCeti.deRhamEulerChar_eq_of_diffeomorph (torusModel 1)
      ((ToricArrangement.coordinateArrangement (n := 1) 0 α).subtorusComplementOpens i)
      (coordinateComplOneDimDiffeomorph α i),
    deRhamEulerChar_powNeComplOpens (d := 1) le_rfl (α i)]
  norm_num

/-- Concrete `2 × 1` parallel toric arrangement `{z = 1, z = 2}` in `ℂˣ`. -/
def twoPointArrangement1D : ToricArrangement 2 1 :=
  ToricArrangement.coordinateArrangement 0 ![1, Units.mk0 2 (by norm_num)]

/-- `twoPointArrangement1D` is parallel. -/
theorem isParallel_twoPointArrangement1D : twoPointArrangement1D.IsParallel := by
  rw [twoPointArrangement1D, ToricArrangement.isParallel_coordinateArrangement_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have hval := congrArg Units.val hij
    norm_num at hval
  · exfalso
    have hval := congrArg Units.val hij
    norm_num at hval
  · rfl

/-- `twoPointArrangement1D` has rank `1`. -/
theorem rank_twoPointArrangement1D : twoPointArrangement1D.rank = 1 :=
  ToricArrangement.rank_coordinateArrangement (by decide) 0 _

/-- `twoPointArrangement1D` has primitive rows. -/
theorem rowsPrimitive_twoPointArrangement1D : twoPointArrangement1D.RowsPrimitive :=
  ToricArrangement.rowsPrimitive_coordinateArrangement 0 _

/-- Each single-subtorus complement of `twoPointArrangement1D` has Euler characteristic `-1`. -/
theorem deRhamEulerChar_singleton_twoPointArrangement1D (i : Fin 2) :
    TauCeti.deRhamEulerChar (torusModel 1)
      (twoPointArrangement1D.singletonArrangement i).complementOpens = -1 :=
  deRhamEulerChar_singleton_coordinateArrangement_oneDim _ i

/-- The complement `ℂˣ \ {1, 2}` of `twoPointArrangement1D` has de Rham Euler
characteristic `-2`. -/
theorem deRhamEulerChar_twoPointArrangement1D :
    TauCeti.deRhamEulerChar (torusModel 1) twoPointArrangement1D.complementOpens = -2 := by
  rw [isParallel_twoPointArrangement1D.deRhamEulerChar_complementOpens_eq_sum_singleton
    (by decide) le_rfl]
  simp [deRhamEulerChar_singleton_twoPointArrangement1D]

/-- Concrete non-coordinate `2 × 2` parallel toric arrangement `{z₁ z₂ = 1, z₁ z₂ = 2}` in
`(ℂˣ)^2`. -/
def diagonalParallelArrangement2D : ToricArrangement 2 2 where
  associatedMatrix := Matrix.of ![ ![1, 1], ![1, 1] ]
  rhs := ![1, Units.mk0 2 (by norm_num)]
  row_ne_zero i := by
    intro h
    have h0 := congrFun h 0
    fin_cases i <;> simp at h0

/-- Row `0` of `diagonalParallelArrangement2D.associatedMatrix` is `![1, 1]`. -/
@[simp]
theorem diagonalParallelArrangement2D_associatedMatrix_zero :
    diagonalParallelArrangement2D.associatedMatrix 0 = ![1, 1] := by
  ext j; fin_cases j <;> rfl

/-- Row `1` of `diagonalParallelArrangement2D.associatedMatrix` is `![1, 1]`. -/
@[simp]
theorem diagonalParallelArrangement2D_associatedMatrix_one :
    diagonalParallelArrangement2D.associatedMatrix 1 = ![1, 1] := by
  ext j; fin_cases j <;> rfl

/-- `diagonalParallelArrangement2D` is parallel. -/
theorem isParallel_diagonalParallelArrangement2D : diagonalParallelArrangement2D.IsParallel := by
  rw [diagonalParallelArrangement2D.isParallel_def]
  intro i j hij
  refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
  rw [ToricArrangement.mem_subtorus_iff] at hzi hzj
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h12 : (1 : ℂˣ) = Units.mk0 2 (by norm_num) := hzi.symm.trans hzj
    have hval := congrArg Units.val h12
    norm_num at hval
  · have h21 : Units.mk0 2 (by norm_num) = (1 : ℂˣ) := hzi.symm.trans hzj
    have hval := congrArg Units.val h21
    norm_num at hval
  · exact hij rfl

/-- `diagonalParallelArrangement2D` has rank `1`. -/
theorem rank_diagonalParallelArrangement2D : diagonalParallelArrangement2D.rank = 1 := by
  refine le_antisymm ?_ (ToricArrangement.rank_pos (by decide) diagonalParallelArrangement2D)
  rw [ToricArrangement.rank_eq_rat_rank, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro r c
  rw [Matrix.det_fin_two]
  dsimp [diagonalParallelArrangement2D]
  obtain ⟨r₀, hr₀⟩ : ∃ x : Fin 2, r 0 = x := ⟨r 0, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ x : Fin 2, r 1 = x := ⟨r 1, rfl⟩
  rw [hr₀, hr₁]
  fin_cases r₀ <;> fin_cases r₁ <;> (simp; ring)

/-- `diagonalParallelArrangement2D` has primitive rows. -/
theorem rowsPrimitive_diagonalParallelArrangement2D :
    diagonalParallelArrangement2D.RowsPrimitive :=
  diagonalParallelArrangement2D.rowsPrimitive_def.mpr fun i ↦
    TauCeti.isPrimitive_def.mpr ⟨LinearMap.proj 0, by fin_cases i <;> rfl⟩

/-- The complement of `diagonalParallelArrangement2D` in `(ℂˣ)^2` has de Rham Euler
characteristic `0`. -/
theorem deRhamEulerChar_diagonalParallelArrangement2D :
    TauCeti.deRhamEulerChar (torusModel 2) diagonalParallelArrangement2D.complementOpens = 0 :=
  isParallel_diagonalParallelArrangement2D.deRhamEulerChar_complementOpens_eq_zero_of_two_le
    (by decide) le_rfl

end ConcreteExamples

end Papers.arxiv_2606_24299
