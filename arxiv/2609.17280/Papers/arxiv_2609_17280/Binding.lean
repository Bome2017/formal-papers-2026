module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.SliceDefs
import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Topology.Sets.Closeds
import Papers.arxiv_2609_17280.AlgebraicGroup
import Papers.arxiv_2609_17280.BoundedRank
import Papers.arxiv_2609_17280.Profiles
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic

/-!
# Binding tensors, degeneration to the null algebra, and the CGLV theorem

Formalization of Section 1.2 of `arXiv:2609.17280v1` under standard Lean axioms: binding tensors
are concise, every binding tensor is isomorphic (up to mode permutation) to a perturbation
`N_n + U` of the null algebra tensor supported on `[n] × {2, …, n} × {2, …, n}`, every such
perturbation degenerates to `N_n`, non-isomorphic Zariski degenerations strictly decrease orbit
dimension and strictly increase stabilizer dimension, and consequently every binding tensor has
stabilizer dimension at most `stabDim (nullAlgebraTensor n)` with equality if and only if it is
isomorphic to a mode permutation of `nullAlgebraTensor n`.

## Main declarations

* `isConcise_of_isBinding`: every binding cubic 3-tensor is concise.
* `exists_iso_nullAlgebra_add_of_binding`: Bläser–Lysikov / Albert isotope normal form for binding
  tensors.
* `degeneratesTo_nullAlgebra_of_add`: Zariski degeneration `N_n ⊴ N_n + U` for perturbations `U`
  vanishing on `j = 0 ∨ k = 0`.
* `orbitDim_lt_of_degeneratesTo_not_iso`, `stabDim_lt_of_degeneratesTo_not_iso`: strict dimension
  inequalities for non-isomorphic Zariski degenerations via Chevalley's theorem and the
  Nullstellensatz.
* `stabDim_le_stabDim_nullAlgebra_of_isBinding`,
  `stabDim_eq_stabDim_nullAlgebra_iff_of_isBinding`: Conner–Gesmundo–Landsberg–Ventura theorem
  (Proposition 3.2).

## Source correspondence

Formalizes Section 1.2 (`th:CGLV` and its proof outline via Bläser–Lysikov normal form and
degeneration to `N_n`) of `arXiv:2609.17280v1`.

-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2609_17280

/-! ### Binding tensors are concise -/

section BindingConcise

private lemma exists_perm_apply_eq_two_one {i j : Fin 3} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ.symm 2 = i ∧ σ.symm 1 = j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hij
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact absurd rfl hij

private lemma exists_perm_maxRank_one_two_of_isBinding {n : ℕ} {T : CubeTensor n}
    (hT : IsBinding T) :
    ∃ σ : Equiv.Perm (Fin 3),
      maxRank 1 (permuteTensor σ T) = n ∧ maxRank 2 (permuteTensor σ T) = n := by
  rcases isBinding_iff.mp hT with ⟨i, j, hij, hi, hj⟩
  obtain ⟨σ, hσ2, hσ1⟩ := exists_perm_apply_eq_two_one hij
  exact ⟨σ, by rw [maxRank_permuteTensor, hσ1, hj], by rw [maxRank_permuteTensor, hσ2, hi]⟩

private lemma mulVec_eq_zero_imp_eq_zero_of_rank_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.rank = n) {v : Fin n → ℂ} (hv : M *ᵥ v = 0) :
    v = 0 := by
  have hker : Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin M)) = 0 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
    rw [← Matrix.rank, hM, Module.finrank_pi, Fintype.card_fin] at hr
    omega
  have hvker : v ∈ LinearMap.ker (Matrix.mulVecLin M) := hv
  exact (Submodule.finrank_eq_zero.mp hker).le hvker

private lemma finrank_sliceSpan_eq_of_linearIndependent {n : ℕ} (m : Fin 3) (T : CubeTensor n)
    (hli : LinearIndependent ℂ (slice m T)) :
    Module.finrank ℂ (sliceSpan m T) = n := by
  rw [sliceSpan_def, finrank_span_eq_card hli, Fintype.card_fin]

private lemma linearIndependent_slice_zero_of_maxRank_two {n : ℕ} {T : CubeTensor n}
    (h2 : maxRank 2 T = n) : LinearIndependent ℂ (slice 0 T) := by
  obtain ⟨M, hM_mem, hM_rk⟩ := exists_mem_sliceSpan_rank_eq_maxRank 2 T
  rw [h2] at hM_rk
  rw [sliceSpan_def, Submodule.mem_span_range_iff_exists_fun] at hM_mem
  rcases hM_mem with ⟨c, hc⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hMt : Mᵀ *ᵥ a = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    calc
      ∑ i : Fin n, M i j * a i
          = ∑ i : Fin n, (∑ k : Fin n, c k * slice 2 T k i j) * a i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hc]; simp [Matrix.sum_apply, Matrix.smul_apply]
      _ = ∑ k : Fin n, c k * ∑ i : Fin n, a i * slice 0 T i j k := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              simp only [slice_two_apply, slice_zero_apply]; ring
      _ = ∑ k : Fin n, c k * 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h0 := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A j k) ha
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
            rw [h0]
      _ = 0 := by simp
  have ha0 : a = 0 :=
    mulVec_eq_zero_imp_eq_zero_of_rank_eq (by rw [Matrix.rank_transpose, hM_rk]) hMt
  intro i; exact congrFun ha0 i

private lemma linearIndependent_slice_one_of_maxRank_two {n : ℕ} {T : CubeTensor n}
    (h2 : maxRank 2 T = n) : LinearIndependent ℂ (slice 1 T) := by
  obtain ⟨M, hM_mem, hM_rk⟩ := exists_mem_sliceSpan_rank_eq_maxRank 2 T
  rw [h2] at hM_rk
  rw [sliceSpan_def, Submodule.mem_span_range_iff_exists_fun] at hM_mem
  rcases hM_mem with ⟨c, hc⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hMa : M *ᵥ a = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc
      ∑ j : Fin n, M i j * a j
          = ∑ j : Fin n, (∑ k : Fin n, c k * slice 2 T k i j) * a j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hc]; simp [Matrix.sum_apply, Matrix.smul_apply]
      _ = ∑ k : Fin n, c k * ∑ j : Fin n, a j * slice 1 T j i k := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              simp only [slice_two_apply, slice_one_apply]; ring
      _ = ∑ k : Fin n, c k * 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h0 := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i k) ha
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
            rw [h0]
      _ = 0 := by simp
  have ha0 : a = 0 := mulVec_eq_zero_imp_eq_zero_of_rank_eq hM_rk hMa
  intro j; exact congrFun ha0 j

private lemma linearIndependent_slice_two_of_maxRank_one {n : ℕ} {T : CubeTensor n}
    (h1 : maxRank 1 T = n) : LinearIndependent ℂ (slice 2 T) := by
  obtain ⟨M, hM_mem, hM_rk⟩ := exists_mem_sliceSpan_rank_eq_maxRank 1 T
  rw [h1] at hM_rk
  rw [sliceSpan_def, Submodule.mem_span_range_iff_exists_fun] at hM_mem
  rcases hM_mem with ⟨c, hc⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hMa : M *ᵥ a = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc
      ∑ k : Fin n, M i k * a k
          = ∑ k : Fin n, (∑ j : Fin n, c j * slice 1 T j i k) * a k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← hc]; simp [Matrix.sum_apply, Matrix.smul_apply]
      _ = ∑ j : Fin n, c j * ∑ k : Fin n, a k * slice 2 T k i j := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              simp only [slice_one_apply, slice_two_apply]; ring
      _ = ∑ j : Fin n, c j * 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h0 := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j) ha
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
            rw [h0]
      _ = 0 := by simp
  have ha0 : a = 0 := mulVec_eq_zero_imp_eq_zero_of_rank_eq hM_rk hMa
  intro k; exact congrFun ha0 k

/-- Every binding cubic 3-tensor is concise. -/
theorem isConcise_of_isBinding {n : ℕ} {T : CubeTensor n} (hT : IsBinding T) :
    IsConcise T := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_maxRank_one_two_of_isBinding hT
  rw [← isConcise_permuteTensor_iff σ T, isConcise_iff_finrank_sliceSpan]
  intro m
  fin_cases m
  · exact finrank_sliceSpan_eq_of_linearIndependent 0 _
      (linearIndependent_slice_zero_of_maxRank_two h2)
  · exact finrank_sliceSpan_eq_of_linearIndependent 1 _
      (linearIndependent_slice_one_of_maxRank_two h2)
  · exact finrank_sliceSpan_eq_of_linearIndependent 2 _
      (linearIndependent_slice_two_of_maxRank_one h1)

end BindingConcise

/-! ### Bläser–Lysikov / Albert isotope normal form -/

section NormalForm

private lemma isUnit_of_rank_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.rank = n) :
    IsUnit M := by
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact mulVec_eq_zero_imp_eq_zero_of_rank_eq hM hv
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
  let Minv : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : M * Minv = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
      Minv, Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hmul' : Minv * M = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
      Minv, Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v
  exact ⟨⟨M, Minv, hmul, hmul'⟩, rfl⟩

private lemma exists_gl_row_zero_eq {n : ℕ} (hn : 0 < n) {c : Fin n → ℂ} (hc : c ≠ 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ,
      ∀ j : Fin n, (P : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn⟩ j = c j := by
  have hex : ∃ k₀ : Fin n, c k₀ ≠ 0 := Function.ne_iff.mp hc
  rcases hex with ⟨k₀, hk₀⟩
  set z : Fin n := ⟨0, hn⟩
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if i = z then c j
    else if i = k₀ then (if j = z then 1 else 0)
    else (if i = j then 1 else 0)
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_row : ∀ i : Fin n, ∑ j : Fin n, M i j * v j = 0 := fun i ↦ by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congrFun hv i
    have hother : ∀ i : Fin n, i ≠ z → i ≠ k₀ → v i = 0 := fun i hiz hik ↦ by
      have hi := hv_row i
      simp only [M, Matrix.of_apply, hiz, hik, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ] at hi
      exact hi
    have hvz_if : k₀ ≠ z → v z = 0 := fun hkz ↦ by
      have hk := hv_row k₀
      simp only [M, Matrix.of_apply, hkz, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ] at hk
      exact hk
    have hvk₀ : v k₀ = 0 := by
      have hz := hv_row z
      simp only [M, Matrix.of_apply, ↓reduceIte] at hz
      have hsum : ∑ j : Fin n, c j * v j = c k₀ * v k₀ := by
        refine Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ k₀) fun j _ hjk ↦ ?_
        by_cases hjz : j = z
        · subst hjz; rw [hvz_if (Ne.symm hjk), mul_zero]
        · rw [hother j hjz hjk, mul_zero]
      rw [hsum] at hz
      exact (mul_eq_zero.mp hz).resolve_left hk₀
    ext i
    by_cases hiz : i = z
    · subst hiz
      by_cases hkz : k₀ = z
      · subst hkz; exact hvk₀
      · exact hvz_if hkz
    · by_cases hik : i = k₀
      · subst hik; exact hvk₀
      · exact hother i hiz hik
  have hMrk : M.rank = n := by
    have hr := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, ← Matrix.rank,
      Module.finrank_pi, Fintype.card_fin] at hr
    exact hr
  obtain ⟨P, hP⟩ := isUnit_of_rank_eq hMrk
  refine ⟨P, fun j ↦ ?_⟩
  rw [hP]
  simp [M]

private lemma gl_inv_mul_val' {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Bläser–Lysikov / Albert isotope normal form: every binding tensor `T : CubeTensor n` (`0 < n`)
is isomorphic, after a mode permutation `σ ∈ S_3`, to `nullAlgebraTensor n + U` for some tensor `U`
supported on `{i, j, k | 0 < j.1 ∧ 0 < k.1}`. -/
theorem exists_iso_nullAlgebra_add_of_binding {n : ℕ} (hn : 0 < n) {T : CubeTensor n}
    (hT : IsBinding T) :
    ∃ (σ : Equiv.Perm (Fin 3)) (U : CubeTensor n),
      (∀ i j k : Fin n, j.1 = 0 ∨ k.1 = 0 → tensorCoord U i j k = 0) ∧
      AreTensorIso (permuteTensor σ T) (nullAlgebraTensor n + U) := by
  set z : Fin n := ⟨0, hn⟩
  obtain ⟨σ, h1, h2⟩ := exists_perm_maxRank_one_two_of_isBinding hT
  set T' : CubeTensor n := permuteTensor σ T
  -- Step 1: Move a rank-`n` direction-2 slice into position `z` and normalize it to `1`.
  obtain ⟨A, hA_mem, hA_rk⟩ := exists_mem_sliceSpan_rank_eq_maxRank 2 T'
  rw [h2] at hA_rk
  rw [sliceSpan_def, Submodule.mem_span_range_iff_exists_fun] at hA_mem
  rcases hA_mem with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hA0 : A = 0 := by rw [← hc, hc0]; simp
    rw [hA0, Matrix.rank_zero] at hA_rk
    omega
  obtain ⟨P₂, hP₂⟩ := exists_gl_row_zero_eq hn hc_ne
  obtain ⟨Agl, hAgl⟩ := isUnit_of_rank_eq hA_rk
  let g₁ : TensorGroup n := ![Agl⁻¹, 1, P₂]
  set T₁ : CubeTensor n := tensorAction g₁ T'
  have hT₁_slice2 : slice 2 T₁ z = 1 := by
    rw [slice_two_tensorAction]
    simp only [g₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Units.val_one, Matrix.transpose_one, Matrix.mul_one, z,
      hP₂, ← Matrix.mul_smul, ← Matrix.mul_sum, hc, ← hAgl, gl_inv_mul_val']
  -- Step 2: Pick a rank-`n` direction-1 slice `B = ∑ d_j • slice 1 T₁ j` of `T₁`.
  have hT₁_max1 : maxRank 1 T₁ = n := by rw [maxRank_tensorAction, h1]
  obtain ⟨B, hB_mem, hB_rk⟩ := exists_mem_sliceSpan_rank_eq_maxRank 1 T₁
  rw [hT₁_max1] at hB_rk
  rw [sliceSpan_def, Submodule.mem_span_range_iff_exists_fun] at hB_mem
  rcases hB_mem with ⟨d, hd⟩
  obtain ⟨Bgl, hBgl⟩ := isUnit_of_rank_eq hB_rk
  -- Key Albert isotope identity: the `z`-th column of `B` equals `d`.
  have hB_col_z : ∀ a : Fin n, B a z = d a := fun a ↦ by
    rw [← hd]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slice_one_apply]
    have hcoord : ∀ b : Fin n, tensorCoord T₁ a b z = if a = b then 1 else 0 := fun b ↦ by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) hT₁_slice2
      simpa [slice_two_apply, Matrix.one_apply] using this
    simp [hcoord]
  -- Step 3: Apply `g₂ = ![Bgl⁻¹, glTranspose Bgl, 1]` to make both `z`-slices equal to `1`.
  let g₂ : TensorGroup n := ![Bgl⁻¹, glTranspose Bgl, 1]
  set S : CubeTensor n := tensorAction g₂ T₁
  have hS_slice2 : ∀ i j : Fin n, tensorCoord S i j z = if i = j then 1 else 0 := fun i j ↦ by
    have hslice : slice 2 S z = 1 := by
      rw [slice_two_tensorAction]
      simp only [g₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Units.val_one, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hT₁_slice2, Matrix.mul_one,
        coe_glTranspose, Matrix.transpose_transpose, gl_inv_mul_val']
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hslice
    simpa [slice_two_apply, Matrix.one_apply] using this
  have hS_slice1 : ∀ i k : Fin n, tensorCoord S i z k = if i = k then 1 else 0 := fun i k ↦ by
    rw [tensorCoord_tensorAction]
    simp only [g₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Units.val_one, coe_glTranspose, Matrix.transpose_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hBgl, hB_col_z]
    calc
      ∑ a : Fin n, ∑ b : Fin n,
          ((Bgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i a *
            d b * tensorCoord T₁ a b k
          = ∑ a : Fin n,
              ((Bgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i a *
                ∑ b : Fin n, d b * slice 1 T₁ b a k := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by simp only [slice_one_apply]; ring
      _ = ∑ a : Fin n,
              ((Bgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i a *
                (Bgl : Matrix (Fin n) (Fin n) ℂ) a k := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hBgl, ← hd]; simp [Matrix.sum_apply, Matrix.smul_apply]
      _ = (1 : Matrix (Fin n) (Fin n) ℂ) i k := by
            rw [← Matrix.mul_apply, gl_inv_mul_val']
      _ = if i = k then 1 else 0 := Matrix.one_apply
  -- Step 4: Write `S = nullAlgebraTensor n + U` with `U = S - nullAlgebraTensor n`.
  refine ⟨σ, S - nullAlgebraTensor n, ?_, ?_⟩
  · intro i j k hjk
    rw [tensorCoord_sub, tensorCoord_nullAlgebraTensor]
    rcases hjk with hj | hk
    · have hjz : j = z := Fin.ext hj
      subst hjz
      rw [hS_slice1 i k]
      by_cases hik : i = k
      · simp [hik, z]
      · have hne : ¬(i = z ∧ k.1 = 0) := fun ⟨hi, hk0⟩ ↦ hik (hi.trans (Fin.ext hk0).symm)
        simp [hik, hne]
    · have hkz : k = z := Fin.ext hk
      subst hkz
      rw [hS_slice2 i j]
      by_cases hij : i = j
      · simp [hij, z]
      · have hne : ¬(i = z ∧ j.1 = 0) := fun ⟨hi, hj0⟩ ↦ hij (hi.trans (Fin.ext hj0).symm)
        simp [hij, hne]
  · rw [add_sub_cancel]
    exact AreTensorIso.symm (areTensorIso_iff.mpr ⟨g₂ * g₁, by rw [tensorAction_mul]⟩)

end NormalForm

/-! ### Zariski degeneration to the null algebra tensor -/

section NullAlgebraDegeneration

private noncomputable def diagGL {n : ℕ} (v : Fin n → ℂ) (hv : ∀ i, v i ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := Matrix.diagonal v
  inv := Matrix.diagonal fun i ↦ (v i)⁻¹
  val_inv := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hv i)
    · rfl
  inv_val := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hv i)
    · rfl

private lemma tensorCoord_tensorAction_diagGL {n : ℕ} (v : Fin 3 → Fin n → ℂ)
    (hv : ∀ m i, v m i ≠ 0) (T : CubeTensor n) (i j k : Fin n) :
    tensorCoord (tensorAction (fun m ↦ diagGL (v m) (hv m)) T) i j k =
      v 0 i * v 1 j * v 2 k * tensorCoord T i j k := by
  rw [tensorCoord_tensorAction]
  simp only [diagGL, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Degeneration to the null algebra tensor: for any tensor `U : CubeTensor n` vanishing whenever
`j.1 = 0 ∨ k.1 = 0`, `nullAlgebraTensor n` lies in the Zariski orbit closure of
`nullAlgebraTensor n + U`. -/
theorem degeneratesTo_nullAlgebra_of_add {n : ℕ} {U : CubeTensor n}
    (hU : ∀ i j k : Fin n, j.1 = 0 ∨ k.1 = 0 → tensorCoord U i j k = 0) :
    DegeneratesTo (nullAlgebraTensor n) (nullAlgebraTensor n + U) := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  let _ : TopologicalSpace ((Fin 3 → Fin n) → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n)
  let e : CubeTensor n ≃ₗ[ℂ] ((Fin 3 → Fin n) → ℂ) :=
    PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n)
  have he_apply : ∀ (X : CubeTensor n) (p : Fin 3 → Fin n),
      e X p = tensorCoord X (p 0) (p 1) (p 2) := fun X p ↦ by
    have hp : ![p 0, p 1, p 2] = p := by ext m; fin_cases m <;> rfl
    simp [e, tensorCoord_def, hp]
  -- Define the polynomial curve `γ : ℂ → ((Fin 3 → Fin n) → ℂ)` with `γ(0) = N_n` and
  -- `γ(t) = g(t) · (N_n + U)` for `t ≠ 0`.
  let γ : (Fin 3 → Fin n) → Polynomial ℂ := fun p ↦
    Polynomial.C (tensorCoord (nullAlgebraTensor n) (p 0) (p 1) (p 2)) +
      (if (p 0).1 = 0 then Polynomial.X ^ 2 else Polynomial.X) *
        Polynomial.C (tensorCoord U (p 0) (p 1) (p 2))
  have hγ_zero : (fun p ↦ Polynomial.eval 0 (γ p)) = e (nullAlgebraTensor n) := by
    ext p
    rw [he_apply]
    by_cases h0 : (p 0).1 = 0
    · simp only [γ, h0, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, zero_pow two_ne_zero, zero_mul, add_zero]
    · simp only [γ, h0, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, zero_mul, add_zero]
  have hγ_ne : ∀ t : ℂ, t ≠ 0 →
      (fun p ↦ Polynomial.eval t (γ p)) ∈ e '' tensorOrbit (nullAlgebraTensor n + U) := by
    intro t ht
    let v : Fin 3 → Fin n → ℂ :=
      ![fun i ↦ if i.1 = 0 then t ^ 2 else t,
        fun j ↦ if j.1 = 0 then t⁻¹ else 1,
        fun k ↦ if k.1 = 0 then t⁻¹ else 1]
    have hv : ∀ m i, v m i ≠ 0 := fun m i ↦ by
      fin_cases m
      · dsimp [v]; split_ifs <;> [exact pow_ne_zero 2 ht; exact ht]
      · dsimp [v]; split_ifs <;> [exact inv_ne_zero ht; exact one_ne_zero]
      · dsimp [v]; split_ifs <;> [exact inv_ne_zero ht; exact one_ne_zero]
    let g : TensorGroup n := fun m ↦ diagGL (v m) (hv m)
    refine ⟨tensorAction g (nullAlgebraTensor n + U), mem_tensorOrbit_iff.mpr ⟨g, rfl⟩, ?_⟩
    ext p
    rw [he_apply, tensorCoord_tensorAction_diagGL, tensorCoord_add, tensorCoord_nullAlgebraTensor]
    simp only [γ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      apply_ite (Polynomial.eval t), Polynomial.eval_pow, Polynomial.eval_X, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_add]
    have hN :
        ((if (p 0).1 = 0 then t ^ 2 else t) * (if (p 1).1 = 0 then t⁻¹ else 1) *
            (if (p 2).1 = 0 then t⁻¹ else 1)) *
          (if (p 0 = p 1 ∧ (p 2).1 = 0) ∨ (p 0 = p 2 ∧ (p 1).1 = 0) then (1 : ℂ) else 0) =
        if (p 0 = p 1 ∧ (p 2).1 = 0) ∨ (p 0 = p 2 ∧ (p 1).1 = 0) then 1 else 0 := by
      by_cases h : (p 0 = p 1 ∧ (p 2).1 = 0) ∨ (p 0 = p 2 ∧ (p 1).1 = 0)
      · simp only [h, ↓reduceIte]
        rcases h with ⟨h01, h20⟩ | ⟨h02, h10⟩
        · by_cases h0 : (p 0).1 = 0
          · have h1 : (p 1).1 = 0 := by rw [← h01]; exact h0
            simp [h0, h1, h20]; field_simp
          · have h1 : (p 1).1 ≠ 0 := by rw [← h01]; exact h0
            simp [h0, h1, h20]; field_simp
        · by_cases h0 : (p 0).1 = 0
          · have h2 : (p 2).1 = 0 := by rw [← h02]; exact h0
            simp [h0, h10, h2]; field_simp
          · have h2 : (p 2).1 ≠ 0 := by rw [← h02]; exact h0
            simp [h0, h10, h2]; field_simp
      · simp only [h, ↓reduceIte, mul_zero]
    have hUterm :
        ((if (p 0).1 = 0 then t ^ 2 else t) * (if (p 1).1 = 0 then t⁻¹ else 1) *
            (if (p 2).1 = 0 then t⁻¹ else 1)) * tensorCoord U (p 0) (p 1) (p 2) =
        (if (p 0).1 = 0 then t ^ 2 else t) * tensorCoord U (p 0) (p 1) (p 2) := by
      by_cases h12 : (p 1).1 = 0 ∨ (p 2).1 = 0
      · rw [hU (p 0) (p 1) (p 2) h12, mul_zero, mul_zero]
      · push Not at h12
        simp [h12.1, h12.2]
    rw [hN, hUterm, tensorCoord_nullAlgebraTensor]
  -- Transfer Zariski closure through the homeomorphism `e` and evaluate vanishing polynomials.
  have hhomeo := Module.isHomeomorph_zariski_of_linearEquiv e
  rw [degeneratesTo_iff]
  have himg : e (nullAlgebraTensor n) ∈
      closure (e '' tensorOrbit (nullAlgebraTensor n + U)) := by
    rw [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure,
      MvPolynomial.mem_zariskiClosure_iff]
    intro q hq
    let Q : Polynomial ℂ := MvPolynomial.aeval γ q
    have hQ_eval : ∀ t : ℂ, Polynomial.eval t Q =
        MvPolynomial.aeval (fun p ↦ Polynomial.eval t (γ p)) q := fun t ↦ by
      have hcomp := DFunLike.congr_fun
        (MvPolynomial.comp_aeval γ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] ℂ)) q
      simpa [Q] using hcomp
    have hQ_zero : Q = 0 := by
      by_contra hQne
      have hinf : ({t : ℂ | t ≠ 0} : Set ℂ).Infinite := by
        have h : ((Set.univ : Set ℂ) \ {0}).Infinite :=
          Set.infinite_univ.sdiff (Set.finite_singleton 0)
        refine h.mono ?_
        intro t ht
        exact ht.2
      have hsub : {t : ℂ | t ≠ 0} ⊆ (Q.roots.toFinset : Set ℂ) := by
        intro t ht
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne,
          Polynomial.IsRoot, hQ_eval t]
        exact MvPolynomial.mem_vanishingIdeal_iff.mp hq _ (hγ_ne t ht)
      exact hinf ((Q.roots.toFinset.finite_toSet).subset hsub)
    rw [← hγ_zero, ← hQ_eval 0, hQ_zero, Polynomial.eval_zero]
  rw [hhomeo.isInducing.closure_eq_preimage_closure_image]
  exact himg

end NullAlgebraDegeneration

/-! ### Strict upper semi-continuity for non-isomorphic degenerations -/

section StrictSemiContinuity

private noncomputable def coordEquiv (n : ℕ) : CubeTensor n ≃ₗ[ℂ] ((Fin 3 → Fin n) → ℂ) :=
  PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin 3 ↦ Fin n)

private lemma coordEquiv_apply {n : ℕ} (T : CubeTensor n) (p : Fin 3 → Fin n) :
    coordEquiv n T p = tensorCoord T (p 0) (p 1) (p 2) := by
  have hp : ![p 0, p 1, p 2] = p := by ext m; fin_cases m <;> rfl
  simp [coordEquiv, tensorCoord_def, hp]

private noncomputable def orbitPoly' {n : ℕ} (T : CubeTensor n) (p : Fin 3 → Fin n) :
    MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
  ∑ q : Fin 3 → Fin n,
    (∏ m : Fin 3, MvPolynomial.X (m, p m, q m)) * MvPolynomial.C (coordEquiv n T q)

private noncomputable def detProdPoly' (n : ℕ) : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
  ∏ m : Fin 3, (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (m, i, j)).det

private def groupToCoord' {n : ℕ} (g : TensorGroup n) : Fin 3 × Fin n × Fin n → ℂ :=
  fun c ↦ (g c.1 : Matrix (Fin n) (Fin n) ℂ) c.2.1 c.2.2

private lemma aeval_detProdPoly' {n : ℕ} (x : Fin 3 × Fin n × Fin n → ℂ) :
    MvPolynomial.aeval x (detProdPoly' n) =
      ∏ m : Fin 3, (Matrix.of fun i j : Fin n ↦ x (m, i, j)).det := by
  simp only [detProdPoly', map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [AlgHom.map_det]
  congr 1; ext i j; simp

private lemma aeval_detProdPoly'_groupToCoord' {n : ℕ} (g : TensorGroup n) :
    MvPolynomial.aeval (groupToCoord' g) (detProdPoly' n) ≠ 0 := by
  rw [aeval_detProdPoly']
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (g m).isUnit).ne_zero

private lemma exists_groupToCoord'_of_detProd_ne_zero {n : ℕ} {x : Fin 3 × Fin n × Fin n → ℂ}
    (hx : MvPolynomial.aeval x (detProdPoly' n) ≠ 0) :
    ∃ g : TensorGroup n, groupToCoord' g = x := by
  rw [aeval_detProdPoly', Finset.prod_ne_zero_iff] at hx
  refine ⟨fun m ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun i j : Fin n ↦ x (m, i, j)) (hx m (Finset.mem_univ m)), ?_⟩
  ext ⟨m, i, j⟩; rfl

private lemma aeval_orbitPoly'_groupToCoord' {n : ℕ} (T : CubeTensor n) (g : TensorGroup n)
    (p : Fin 3 → Fin n) :
    MvPolynomial.aeval (groupToCoord' g) (orbitPoly' T p) =
      coordEquiv n (tensorAction g T) p := by
  rw [orbitPoly', map_sum, coordEquiv_apply, tensorCoord_tensorAction]
  let e : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) :=
    { toFun := fun q ↦ (q 0, q 1, q 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun q ↦ by ext m; fin_cases m <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Fin.prod_univ_three, groupToCoord', coordEquiv_apply, Algebra.algebraMap_self,
    RingHom.id_apply, e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma image_orbitPoly'_basicOpen {n : ℕ} (T : CubeTensor n) :
    (fun x p ↦ MvPolynomial.aeval x (orbitPoly' T p)) ''
        {x : Fin 3 × Fin n × Fin n → ℂ | MvPolynomial.aeval x (detProdPoly' n) ≠ 0} =
      coordEquiv n '' tensorOrbit T := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_tensorOrbit_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := exists_groupToCoord'_of_detProd_ne_zero hx
    refine ⟨tensorAction g T, ⟨g, rfl⟩, ?_⟩
    ext p; exact (aeval_orbitPoly'_groupToCoord' T g p).symm
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨groupToCoord' g, aeval_detProdPoly'_groupToCoord' g, ?_⟩
    ext p; exact aeval_orbitPoly'_groupToCoord' T g p

private lemma vanishingIdeal_orbit_eq_ker {n : ℕ} (T : CubeTensor n) :
    MvPolynomial.vanishingIdeal ℂ (coordEquiv n '' tensorOrbit T) =
      RingHom.ker (MvPolynomial.aeval (orbitPoly' T)).toRingHom := by
  have hdet_ne : detProdPoly' n ≠ 0 := fun h0 ↦
    aeval_detProdPoly'_groupToCoord' (1 : TensorGroup n) (by rw [h0, map_zero])
  ext q
  rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker, ← image_orbitPoly'_basicOpen T]
  constructor
  · intro hq
    have hmul : detProdPoly' n * MvPolynomial.aeval (orbitPoly' T) q = 0 := by
      apply MvPolynomial.funext; intro x
      rw [map_zero, map_mul]
      by_cases hx : MvPolynomial.aeval x (detProdPoly' n) = 0
      · rw [MvPolynomial.aeval_eq_eval] at hx; rw [hx, zero_mul]
      · have h0 := hq _ ⟨x, hx, rfl⟩
        have hcomp : MvPolynomial.eval x (MvPolynomial.aeval (orbitPoly' T) q) =
            MvPolynomial.aeval (fun p ↦ MvPolynomial.aeval x (orbitPoly' T p)) q := by
          rw [← MvPolynomial.aeval_eq_eval]
          exact DFunLike.congr_fun
            (MvPolynomial.comp_aeval (orbitPoly' T) (MvPolynomial.aeval x)) q
        rw [hcomp, h0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
  · rintro hq _ ⟨x, _, rfl⟩
    change MvPolynomial.aeval (orbitPoly' T) q = 0 at hq
    have hcomp : MvPolynomial.aeval (fun p ↦ MvPolynomial.aeval x (orbitPoly' T p)) q =
        MvPolynomial.aeval x (MvPolynomial.aeval (orbitPoly' T) q) :=
      (DFunLike.congr_fun
        (MvPolynomial.comp_aeval (orbitPoly' T) (MvPolynomial.aeval x)) q).symm
    rw [hcomp, hq, map_zero]

private lemma exists_notMem_vanishingIdeal_basicOpen_subset_orbit {n : ℕ} (T : CubeTensor n) :
    ∃ g : MvPolynomial (Fin 3 → Fin n) ℂ,
      g ∉ MvPolynomial.vanishingIdeal ℂ (coordEquiv n '' tensorOrbit T) ∧
      {y : (Fin 3 → Fin n) → ℂ |
        y ∈ MvPolynomial.zeroLocus ℂ
          (MvPolynomial.vanishingIdeal ℂ (coordEquiv n '' tensorOrbit T)) ∧
        MvPolynomial.aeval y g ≠ 0} ⊆ coordEquiv n '' tensorOrbit T := by
  let P := MvPolynomial (Fin 3 → Fin n) ℂ
  let R := MvPolynomial (Fin 3 × Fin n × Fin n) ℂ
  let I : Ideal P := MvPolynomial.vanishingIdeal ℂ (coordEquiv n '' tensorOrbit T)
  have hI_ker : I = RingHom.ker (MvPolynomial.aeval (orbitPoly' T)).toRingHom :=
    vanishingIdeal_orbit_eq_ker T
  have _ : I.IsPrime := hI_ker ▸ RingHom.ker_isPrime _
  let A := P ⧸ I
  have _ : IsDomain A := Ideal.Quotient.isDomain I
  let B := Localization.Away (detProdPoly' n)
  let loc : R →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ R B
  have hdet_ne : detProdPoly' n ≠ 0 := fun h0 ↦
    aeval_detProdPoly'_groupToCoord' (1 : TensorGroup n) (by rw [h0, map_zero])
  have hloc_inj : Function.Injective loc :=
    IsLocalization.injective B (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero hdet_ne))
  let f₀ : P →ₐ[ℂ] B := loc.comp (MvPolynomial.aeval (orbitPoly' T))
  let f : A →ₐ[ℂ] B := Ideal.Quotient.liftₐ I f₀ fun a ha ↦ by
    rw [hI_ker, RingHom.mem_ker] at ha
    change MvPolynomial.aeval (orbitPoly' T) a = 0 at ha
    change loc (MvPolynomial.aeval (orbitPoly' T) a) = 0
    rw [ha, map_zero]
  have hf_inj : Function.Injective f.toRingHom := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change loc (MvPolynomial.aeval (orbitPoly' T) a) = 0 at hx
    have ha0 : MvPolynomial.aeval (orbitPoly' T) a = 0 := hloc_inj (by simpa using hx)
    rw [Ideal.Quotient.eq_zero_iff_mem, hI_ker, RingHom.mem_ker]
    exact ha0
  have : Algebra.FinitePresentation R B := IsLocalization.Away.finitePresentation (detProdPoly' n)
  have : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.trans (R := ℂ) (S := R) (A := B) inferInstance inferInstance
  have hft : f.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ A) (g := f.toRingHom)
      (f.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance)
  have hU := (PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp hft)).dense_interior
      (RingHom.denseRange_comap_of_injective f.toRingHom hf_inj)
  obtain ⟨P₀, hP₀⟩ := hU.nonempty
  obtain ⟨_, ⟨a, rfl⟩, hP₀a, ha⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP₀ isOpen_interior
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨g, fun hgI ↦ ?_, ?_⟩
  · dsimp only at hP₀a
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hgI, PrimeSpectrum.basicOpen_zero] at hP₀a
    exact hP₀a
  rintro y ⟨hyV, hyg⟩
  let p : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) fun q hq ↦
    MvPolynomial.mem_zeroLocus_iff.mp hyV q hq
  have hpg : (⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk I g) := by
    change Ideal.Quotient.mk I g ∉ RingHom.ker p.toRingHom
    rw [RingHom.mem_ker]
    exact hyg
  obtain ⟨Q, hQ⟩ := interior_subset (ha hpg)
  obtain ⟨q, hq⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker f hft p Q hQ
  let x : Fin 3 × Fin n × Fin n → ℂ := fun c ↦ q (loc (MvPolynomial.X c))
  have hqloc : q.comp loc = MvPolynomial.aeval x := by
    ext c; simp [x]
  have hx_det : MvPolynomial.aeval x (detProdPoly' n) ≠ 0 := by
    have hunit : IsUnit (loc (detProdPoly' n)) :=
      IsLocalization.Away.algebraMap_isUnit (detProdPoly' n)
    have hqunit : IsUnit (q (loc (detProdPoly' n))) := hunit.map q
    have hx_eval : MvPolynomial.aeval x (detProdPoly' n) = q (loc (detProdPoly' n)) := by
      rw [← hqloc, AlgHom.comp_apply]
    rw [hx_eval]
    exact hqunit.ne_zero
  rw [← image_orbitPoly'_basicOpen T]
  refine ⟨x, hx_det, funext fun idx ↦ ?_⟩
  have hqi := DFunLike.congr_fun hq (Ideal.Quotient.mk I (MvPolynomial.X idx))
  change q (loc (MvPolynomial.aeval (orbitPoly' T) (MvPolynomial.X idx))) =
    MvPolynomial.aeval y (MvPolynomial.X idx) at hqi
  rw [← AlgHom.comp_apply q loc, hqloc, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hqi
  exact hqi

private lemma ringKrullDim_quotient_vanishingIdeal_orbit_eq {n : ℕ} (T : CubeTensor n) :
    ringKrullDim (MvPolynomial (Fin 3 → Fin n) ℂ ⧸
        MvPolynomial.vanishingIdeal ℂ (coordEquiv n '' tensorOrbit T)) =
      (orbitDim T : WithBot ℕ∞) := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  let _ : TopologicalSpace ((Fin 3 → Fin n) → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n)
  let P := MvPolynomial (Fin 3 → Fin n) ℂ
  let Z : Set ((Fin 3 → Fin n) → ℂ) := coordEquiv n '' tensorOrbit T
  let I : Ideal P := MvPolynomial.vanishingIdeal ℂ Z
  have _ : I.IsPrime := by
    rw [show I = RingHom.ker (MvPolynomial.aeval (orbitPoly' T)).toRingHom from
      vanishingIdeal_orbit_eq_ker T]
    exact RingHom.ker_isPrime _
  have hhomeo :
      @topologicalKrullDim {S // S ∈ tensorOrbit T}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (CubeTensor n))) =
      @topologicalKrullDim {y // y ∈ Z}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n))) := by
    have he := Module.isHomeomorph_zariski_of_linearEquiv (coordEquiv n)
    let ψ : {S // S ∈ tensorOrbit T} → {y // y ∈ Z} :=
      fun S ↦ ⟨coordEquiv n S.1, ⟨S.1, S.2, rfl⟩⟩
    have hψ : @IsHomeomorph {S // S ∈ tensorOrbit T} {y // y ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology ℂ (CubeTensor n)))
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n))) ψ := by
      rw [isHomeomorph_iff_isEmbedding_surjective]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (Topology.IsInducing.of_comp_iff
          (f := ψ) (g := Subtype.val) Topology.IsInducing.subtypeVal).mp
          (he.isInducing.comp Topology.IsInducing.subtypeVal)
      · intro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ hEq
        exact Subtype.ext ((coordEquiv n).injective (congrArg Subtype.val hEq))
      · rintro ⟨_, ⟨S, hS, rfl⟩⟩; exact ⟨⟨S, hS⟩, rfl⟩
    exact hψ.topologicalKrullDim_eq
  rw [← topologicalKrullDim_tensorOrbit_eq T, hhomeo]
  apply le_antisymm
  · obtain ⟨g, hgI, hD⟩ := exists_notMem_vanishingIdeal_basicOpen_subset_orbit T
    let A := P ⧸ I
    have _ : IsDomain A := Ideal.Quotient.isDomain I
    let a : A := Ideal.Quotient.mk I g
    have ha : a ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hloc_dim : ringKrullDim (Localization.Away a) = ringKrullDim A :=
      TauCeti.ringKrullDim_localization_away ℂ ha (Localization.Away a)
    rw [← hloc_dim]
    refine iSup_le fun l ↦ ?_
    let f₁ : PrimeSpectrum (Localization.Away a) → PrimeSpectrum A :=
      PrimeSpectrum.comap (algebraMap A (Localization.Away a))
    let f₂ : PrimeSpectrum A → PrimeSpectrum P := PrimeSpectrum.comap (Ideal.Quotient.mk I)
    have hf₁_inj : Function.Injective f₁ := by
      intro x y hxy
      apply PrimeSpectrum.ext
      have hcomap : x.asIdeal.under A = y.asIdeal.under A :=
        congrArg PrimeSpectrum.asIdeal hxy
      have hx := IsLocalization.map_under (Submonoid.powers a) (Localization.Away a) x.asIdeal
      have hy := IsLocalization.map_under (Submonoid.powers a) (Localization.Away a) y.asIdeal
      rw [← hx, ← hy, hcomap]
    have hf₂_inj : Function.Injective f₂ := fun x y hxy ↦
      PrimeSpectrum.ext <| Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
        (congrArg PrimeSpectrum.asIdeal hxy)
    have hf_strict : StrictMono (f₂ ∘ f₁) := by
      intro x y hxy
      have hle : f₂ (f₁ x) ≤ f₂ (f₁ y) := Ideal.comap_mono (Ideal.comap_mono hxy.le)
      exact lt_of_le_of_ne hle fun hEq ↦ hxy.ne (hf₁_inj (hf₂_inj hEq))
    let q : Fin (l.length + 1) → Ideal P := fun i ↦ (f₂ (f₁ (l i))).asIdeal
    have hq_prime : ∀ i, (q i).IsPrime := fun i ↦ (f₂ (f₁ (l i))).isPrime
    have hq_ge : ∀ i, I ≤ q i := fun i x hx ↦ by
      change (algebraMap A (Localization.Away a)) (Ideal.Quotient.mk I x) ∈ (l i).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      exact zero_mem _
    have hq_g : ∀ i, g ∉ q i := fun i hgq ↦ by
      have hmem : (algebraMap A (Localization.Away a)) a ∈ (l i).asIdeal := hgq
      exact (l i).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.Away.algebraMap_isUnit a))
    let C : Fin (l.length + 1) → Set {y // y ∈ Z} :=
      fun i ↦ {y | y.1 ∈ MvPolynomial.zeroLocus ℂ (q i)}
    have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
      (AlgebraicGeometry.isClosed_affineZariski_zeroLocus (q i)).preimage continuous_subtype_val
    have hC_van : ∀ i, MvPolynomial.vanishingIdeal ℂ (Subtype.val '' C i) = q i := fun i ↦ by
      have _ : (q i).IsPrime := hq_prime i
      apply le_antisymm
      · intro h hh
        have hhg : h * g ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ (q i)) := by
          rw [MvPolynomial.mem_vanishingIdeal_iff]
          intro y hy
          rw [map_mul]
          by_cases hyg : MvPolynomial.aeval y g = 0
          · rw [hyg, mul_zero]
          · have hyI : y ∈ MvPolynomial.zeroLocus ℂ I :=
              MvPolynomial.zeroLocus_anti_mono (hq_ge i) hy
            have hyZ : y ∈ Z := hD ⟨hyI, hyg⟩
            have hyC : y ∈ Subtype.val '' C i := ⟨⟨y, hyZ⟩, hy, rfl⟩
            rw [MvPolynomial.mem_vanishingIdeal_iff.mp hh y hyC, zero_mul]
        rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
          @Ideal.IsPrime.radical _ _ (q i) (hq_prime i)] at hhg
        exact ((hq_prime i).mem_or_mem hhg).resolve_right (hq_g i)
      · intro h hh
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        rintro _ ⟨⟨y, _⟩, hy, rfl⟩
        exact MvPolynomial.mem_zeroLocus_iff.mp hy h hh
    have hC_irred : ∀ i, IsIrreducible (C i) := fun i ↦ by
      have himg : IsIrreducible (Subtype.val '' C i) := by
        rw [AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, hC_van i]
        exact hq_prime i
      refine ⟨himg.nonempty.of_image, fun U V hU hV hCU hCV ↦ ?_⟩
      rw [isOpen_induced_iff] at hU hV
      rcases hU with ⟨U', hU', rfl⟩
      rcases hV with ⟨V', hV', rfl⟩
      rcases hCU with ⟨x, hxC, hxU⟩
      rcases hCV with ⟨y, hyC, hyV⟩
      obtain ⟨_, ⟨⟨z, hzZ⟩, hzC, rfl⟩, hzU, hzV⟩ := himg.isPreirreducible U' V' hU' hV'
        ⟨x.1, ⟨x, hxC, rfl⟩, hxU⟩ ⟨y.1, ⟨y, hyC, rfl⟩, hyV⟩
      exact ⟨⟨z, hzZ⟩, hzC, hzU, hzV⟩
    let s : LTSeries (TopologicalSpace.IrreducibleCloseds {y // y ∈ Z}) :=
      { length := l.length
        toFun := fun i ↦ ⟨C (Fin.rev i), hC_irred (Fin.rev i), hC_closed (Fin.rev i)⟩
        step := fun i ↦ by
          have hlt_idx : Fin.rev i.succ < Fin.rev i.castSucc :=
            Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ
          have hq_lt : q (Fin.rev i.succ) < q (Fin.rev i.castSucc) :=
            (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (hf_strict (l.strictMono hlt_idx))
          have hsub :
              (⟨C (Fin.rev i.castSucc), hC_irred _, hC_closed _⟩ :
                TopologicalSpace.IrreducibleCloseds {y // y ∈ Z}) ≤
              ⟨C (Fin.rev i.succ), hC_irred _, hC_closed _⟩ := fun y hy ↦
            MvPolynomial.zeroLocus_anti_mono hq_lt.le hy
          refine lt_of_le_of_ne hsub fun hEq ↦ ?_
          have hCeq : C (Fin.rev i.castSucc) = C (Fin.rev i.succ) :=
            congrArg TopologicalSpace.IrreducibleCloseds.carrier hEq
          have hvan_eq : q (Fin.rev i.castSucc) = q (Fin.rev i.succ) := by
            rw [← hC_van (Fin.rev i.castSucc), ← hC_van (Fin.rev i.succ), hCeq]
          exact hq_lt.ne hvan_eq.symm }
    exact Order.LTSeries.length_le_krullDim s
  · exact AlgebraicGeometry.topologicalKrullDim_subspace_le_ringKrullDim_quotient Z

private lemma tensorOrbit_subset_closure_of_degeneratesTo {n : ℕ} {S T : CubeTensor n}
    (hdeg : DegeneratesTo S T) :
    tensorOrbit S ⊆
      @closure (CubeTensor n) (Module.zariskiTopology ℂ (CubeTensor n)) (tensorOrbit T) := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  intro x hx
  rcases mem_tensorOrbit_iff.mp hx with ⟨g, rfl⟩
  have hcont : Continuous (tensorAction g) :=
    LinearMap.continuous_zariski (tensorAction g).toLinearMap
  have hmem : tensorAction g S ∈ tensorAction g '' closure (tensorOrbit T) :=
    ⟨S, degeneratesTo_iff.mp hdeg, rfl⟩
  have hsub : tensorAction g '' closure (tensorOrbit T) ⊆
      closure (tensorAction g '' tensorOrbit T) := image_closure_subset_closure_image hcont
  have horb : tensorAction g '' tensorOrbit T ⊆ tensorOrbit T := by
    rintro _ ⟨_, hy, rfl⟩
    rcases mem_tensorOrbit_iff.mp hy with ⟨h, rfl⟩
    exact mem_tensorOrbit_iff.mpr ⟨g * h, tensorAction_mul g h T⟩
  exact closure_mono horb (hsub hmem)

/-- Strict orbit-dimension drop under non-isomorphic Zariski degeneration:
if `S ⊴ T` and `¬ AreTensorIso S T`, then `orbitDim S < orbitDim T`. -/
theorem orbitDim_lt_of_degeneratesTo_not_iso {n : ℕ} {S T : CubeTensor n}
    (hdeg : DegeneratesTo S T) (hiso : ¬ AreTensorIso S T) :
    orbitDim S < orbitDim T := by
  let _ : TopologicalSpace (CubeTensor n) := Module.zariskiTopology ℂ (CubeTensor n)
  let _ : TopologicalSpace ((Fin 3 → Fin n) → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3 → Fin n)
  let P := MvPolynomial (Fin 3 → Fin n) ℂ
  let Z_T : Set ((Fin 3 → Fin n) → ℂ) := coordEquiv n '' tensorOrbit T
  let Z_S : Set ((Fin 3 → Fin n) → ℂ) := coordEquiv n '' tensorOrbit S
  let I_T : Ideal P := MvPolynomial.vanishingIdeal ℂ Z_T
  let I_S : Ideal P := MvPolynomial.vanishingIdeal ℂ Z_S
  have _ : I_T.IsPrime := by
    rw [show I_T = RingHom.ker (MvPolynomial.aeval (orbitPoly' T)).toRingHom from
      vanishingIdeal_orbit_eq_ker T]
    exact RingHom.ker_isPrime _
  have hhomeo : IsHomeomorph (coordEquiv n) :=
    Module.isHomeomorph_zariski_of_linearEquiv (coordEquiv n)
  have hZS_sub : Z_S ⊆ MvPolynomial.zeroLocus ℂ I_T := by
    have hcl : Z_S ⊆ closure Z_T := by
      have h1 := Set.image_mono (f := coordEquiv n)
        (tensorOrbit_subset_closure_of_degeneratesTo hdeg)
      rwa [hhomeo.image_closure] at h1
    rwa [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure,
      MvPolynomial.zariskiClosure_apply] at hcl
  have hle : I_T ≤ I_S := fun q hq ↦ by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    exact MvPolynomial.mem_zeroLocus_iff.mp (hZS_sub hy) q hq
  obtain ⟨g, hgIT, hD⟩ := exists_notMem_vanishingIdeal_basicOpen_subset_orbit T
  have hgIS : g ∈ I_S := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hyS
    by_contra hyg
    have hyT : y ∈ Z_T := by
      dsimp only [Z_T]
      exact hD ⟨hZS_sub hyS, hyg⟩
    rcases hyS with ⟨_, hyS', hy1⟩
    rcases mem_tensorOrbit_iff.mp hyS' with ⟨g₁, rfl⟩
    rcases hyT with ⟨_, hyT', hy2⟩
    rcases mem_tensorOrbit_iff.mp hyT' with ⟨g₂, rfl⟩
    have heq : tensorAction g₁ S = tensorAction g₂ T :=
      (coordEquiv n).injective (hy1.trans hy2.symm)
    exact hiso (areTensorIso_iff.mpr ⟨g₁⁻¹ * g₂, by
      rw [tensorAction_mul, ← heq, ← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl⟩)
  have hlt : I_T < I_S := lt_of_le_of_ne hle fun hEq ↦ by
    change g ∉ I_T at hgIT
    exact hgIT (hEq ▸ hgIS)
  have hkrull := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
  rw [ringKrullDim_quotient_vanishingIdeal_orbit_eq S,
    ringKrullDim_quotient_vanishingIdeal_orbit_eq T] at hkrull
  have hnat : orbitDim S + 1 ≤ orbitDim T := by exact_mod_cast hkrull
  omega

/-- Strict stabilizer-dimension increase under non-isomorphic Zariski degeneration:
if `S ⊴ T` and `¬ AreTensorIso S T`, then `stabDim T < stabDim S`. -/
theorem stabDim_lt_of_degeneratesTo_not_iso {n : ℕ} {S T : CubeTensor n}
    (hdeg : DegeneratesTo S T) (hiso : ¬ AreTensorIso S T) :
    stabDim T < stabDim S := by
  have horb := orbitDim_lt_of_degeneratesTo_not_iso hdeg hiso
  have hS := stabDim_add_orbitDim S
  have hT := stabDim_add_orbitDim T
  omega

end StrictSemiContinuity

/-! ### Conner–Gesmundo–Landsberg–Ventura theorem for binding tensors -/

section CGLV

/-- Every binding cubic 3-tensor has stabilizer dimension at most that of the null algebra tensor
`nullAlgebraTensor n`. -/
theorem stabDim_le_stabDim_nullAlgebra_of_isBinding {n : ℕ} {T : CubeTensor n}
    (hT : IsBinding T) :
    stabDim T ≤ stabDim (nullAlgebraTensor n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hT0 := stabDim_add_orbitDim T
    omega
  · obtain ⟨σ, U, hU, hIso⟩ := exists_iso_nullAlgebra_add_of_binding hn hT
    have hdeg := degeneratesTo_nullAlgebra_of_add hU
    rw [← stabDim_permuteTensor σ T, stabDim_eq_of_areTensorIso hIso]
    exact stabDim_le_of_degeneratesTo hdeg

/-- Equality characterization for binding cubic 3-tensors: a binding tensor achieves the maximal
stabilizer dimension `stabDim (nullAlgebraTensor n)` if and only if it is isomorphic to a mode
permutation of `nullAlgebraTensor n`. -/
theorem stabDim_eq_stabDim_nullAlgebra_iff_of_isBinding {n : ℕ} {T : CubeTensor n}
    (hT : IsBinding T) :
    stabDim T = stabDim (nullAlgebraTensor n) ↔
      ∃ σ : Equiv.Perm (Fin 3), AreTensorIso T (permuteTensor σ (nullAlgebraTensor n)) := by
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, ?_⟩
      have h0 : T = nullAlgebraTensor 0 := tensorCoord_ext fun i ↦ i.elim0
      rw [h0, permuteTensor_one]
      exact AreTensorIso.refl _
    · obtain ⟨σ, U, hU, hIso⟩ := exists_iso_nullAlgebra_add_of_binding hn hT
      have hdeg := degeneratesTo_nullAlgebra_of_add hU
      have hIsoNU : AreTensorIso (nullAlgebraTensor n) (nullAlgebraTensor n + U) := by
        by_contra hnot
        have hlt := stabDim_lt_of_degeneratesTo_not_iso hdeg hnot
        rw [← stabDim_eq_of_areTensorIso hIso, stabDim_permuteTensor, heq] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨g, hg⟩ := areTensorIso_iff.mp (hIso.trans hIsoNU.symm)
      refine ⟨σ⁻¹, areTensorIso_iff.mpr ⟨fun m ↦ g ((σ⁻¹).symm m), ?_⟩⟩
      have h1 := congrArg (permuteTensor σ⁻¹) hg
      rw [permuteTensor_tensorAction, ← permuteTensor_mul, inv_mul_cancel, permuteTensor_one] at h1
      simpa using h1
  · rintro ⟨σ, hIso⟩
    rw [stabDim_eq_of_areTensorIso hIso, stabDim_permuteTensor]

end CGLV

end Papers.arxiv_2609_17280
