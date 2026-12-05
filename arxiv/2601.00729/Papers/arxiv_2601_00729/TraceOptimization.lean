module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import Papers.arxiv_2601_00729.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Trace Optimization Problems (`arXiv:2601.00729`, Section 3.1–3.3)

Formalization of frontal trace identities (`defTTrace`, `pro1`, `\eqref{tr1}`, `\eqref{nm2}`) and
standard tensor Ky Fan trace maximization and minimization (`theotrace`, `\eqref{maxtrace1}`,
`\eqref{etube}`, `theotracemin`, `\eqref{mintrace1}`) from Section 3 (`\label{sec:tensor-trace}`,
lines 296–405 and 475–496) of Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar Reichel,
and Hessah Alqahtani, *A Unified Trace-Optimization Framework for Multidimensionality Reduction*
(`arXiv:2601.00729v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Frontal tensor trace and Frobenius identities** (`defTTrace`, `pro1`, `\eqref{tr1}`,
   `\eqref{nm2}`): `tFTrace_tTranspose_tMul_self_eq_inv_sum`, `tFTrace_tTranspose_tMul_eq_inv_sum`,
   building on `Matrix.tFTrace`, `Matrix.tFTrace_tMul_comm`,
   `Matrix.tFTrace_tTranspose_tMul_eq_tFrobInner`, and
   `Matrix.tFTrace_tTranspose_tMul_self_eq_tFrobNormSq` from `TProduct.FrontalTrace`.
2. **Fourier Stiefel bridges and real slice conjugation helpers**: `eq_iff_forall_tFftReal`,
   `tMul_tTranspose_eq_tIdentity_iff`, `tMul_tTranspose_tMul_eq_tIdentity_iff`,
   `isUnitaryCols_map_star`, `conjTranspose_mul_mul_map_star`, `re_trace_map_star`,
   `isUnitaryCols_map_ofReal`, `conjTranspose_mul_mul_map_ofReal`, `re_trace_map_ofReal`.
3. **Ky Fan trace maximization over the tensor Stiefel manifold** (`theotrace`,
   `\eqref{maxtrace1}`, `\eqref{etube}`): `tubeL1Norm`,
   `inv_mul_sum_eigenvalues₀_eq_inv_mul_sum_tubeL1Norm`,
   `max_tFTrace_stiefel_le_of_isTSymmetric`, `max_tFTrace_stiefel_le`,
   `exists_max_tFTrace_stiefel_of_isTSymmetric`, `exists_max_tFTrace_stiefel`.
4. **Ky Fan trace minimization** (`theotracemin`, `\eqref{mintrace1}`):
   `min_tFTrace_stiefel_le_of_isTSymmetric`, `min_tFTrace_stiefel_le`,
   `exists_min_tFTrace_stiefel_of_isTSymmetric`, `exists_min_tFTrace_stiefel`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. Frontal Tensor Trace and Frobenius Identities (`defTTrace`, `pro1`) -/

open scoped Matrix.Norms.Frobenius in
/-- Proposition `pro1` (`\eqref{nm2}`):
`tFTrace (tMul (tTranspose A) A) = p⁻¹ * ∑ ξ, ‖tFftReal A ξ‖ ^ 2 = tFrobNormSq A`. -/
theorem tFTrace_tTranspose_tMul_self_eq_inv_sum {m n p : ℕ} [NeZero p]
    (A : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tFTrace (tMul (tTranspose A) A) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖tFftReal A ξ‖ ^ 2 ∧
      tFTrace (tMul (tTranspose A) A) = tFrobNormSq A := by
  have h1 := tFTrace_tTranspose_tMul_self_eq_tFrobNormSq A
  exact ⟨h1.trans (tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal A), h1⟩

/-- Proposition `pro1`:
`tFTrace (tMul (tTranspose A) B) = p⁻¹ * ∑ ξ, Re (tr ((tFftReal A ξ)ᴴ * tFftReal B ξ))` and
equals `tFrobInner A B`. -/
theorem tFTrace_tTranspose_tMul_eq_inv_sum {m n p : ℕ} [NeZero p]
    (A B : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tFTrace (tMul (tTranspose A) B) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p, RCLike.re (((tFftReal A ξ)ᴴ * tFftReal B ξ).trace) ∧
      tFTrace (tMul (tTranspose A) B) = tFrobInner A B := by
  have h1 := tFTrace_tTranspose_tMul_eq_tFrobInner A B
  exact ⟨h1.trans (tFrobInner_eq_tFftReal A B), h1⟩

/-! ### 2. Fourier Stiefel Bridges and Slice Spectral Conjugation Helpers -/

/-- Two real third-order tensors (`[NeZero p]`) are equal iff all their Fourier frontal slices
coincide. -/
theorem eq_iff_forall_tFftReal {m n : Type*} {p : ℕ} [NeZero p]
    (X Y : Fin p → Matrix m n ℝ) :
    X = Y ↔ ∀ ξ : Fin p, tFftReal X ξ = tFftReal Y ξ :=
  ⟨fun h ξ ↦ by rw [h], fun h ↦ tFftReal_injective (funext h)⟩

/-- Equivalence of `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ` with slicewise column
unitarity `(tFftReal V ξ).IsUnitaryCols` (`[NeZero p]`). -/
theorem tMul_tTranspose_eq_tIdentity_iff {m d p : ℕ} [NeZero p]
    (V : Fin p → Matrix (Fin m) (Fin d) ℝ) :
    tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ↔
      ∀ ξ : Fin p, (tFftReal V ξ).IsUnitaryCols := by
  rw [← isTOrthonormalCols_iff, isTOrthonormalCols_iff_tFftReal]
  simp_rw [isUnitaryCols_iff]

/-- Equivalence of `tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ` with slicewise
`V̂_ξᴴ * B̂_ξ * V̂_ξ = 1` (`[NeZero p]`). -/
theorem tMul_tTranspose_tMul_eq_tIdentity_iff {m d p : ℕ} [NeZero p]
    (B : Fin p → Matrix (Fin m) (Fin m) ℝ) (V : Fin p → Matrix (Fin m) (Fin d) ℝ) :
    tMul (tMul (tTranspose V) B) V = tIdentity (Fin d) p ℝ ↔
      ∀ ξ : Fin p, (tFftReal V ξ)ᴴ * tFftReal B ξ * tFftReal V ξ = 1 := by
  rw [eq_iff_forall_tFftReal]
  simp only [tFftReal_tMul, tFftReal_tTranspose, tFftReal_tIdentity]

theorem isUnitaryCols_map_star {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℂ}
    (hM : M.IsUnitaryCols) :
    (M.map star).IsUnitaryCols := by
  rw [isUnitaryCols_iff] at hM ⊢
  ext i j
  have hij := congrFun (congrFun hM i) j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, star_star,
    Matrix.one_apply] at hij ⊢
  have hconj : ∑ k : Fin m, M k i * star (M k j) =
      star (∑ k : Fin m, star (M k i) * M k j) := by
    simp only [star_sum, star_mul', star_star]
  rw [hconj, hij]
  split_ifs <;> simp

theorem conjTranspose_mul_mul_map_star {m d : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (M : Matrix (Fin m) (Fin d) ℂ) :
    (M.map star)ᴴ * (A.map star) * (M.map star) = (Mᴴ * A * M).map star := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, star_star,
    star_sum, star_mul']

theorem re_trace_map_star {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    RCLike.re ((X.map star).trace) = RCLike.re X.trace := by
  simp [Matrix.trace, RCLike.star_def]

theorem isUnitaryCols_map_ofReal {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : M.IsOrthonormalCols) :
    (M.map Complex.ofReal).IsUnitaryCols := by
  rw [isUnitaryCols_iff]
  rw [isOrthonormalCols_iff] at hM
  ext i j
  have hij := congrFun (congrFun hM i) j
  simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.map_apply,
    RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Matrix.one_apply] at hij ⊢
  rw [hij]
  split_ifs <;> simp

theorem conjTranspose_mul_mul_map_ofReal {m d : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin m) (Fin d) ℝ) :
    (M.map Complex.ofReal)ᴴ * (A.map Complex.ofReal) * (M.map Complex.ofReal) =
      (Mᵀ * A * M).map Complex.ofReal := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.map_apply,
    RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]

theorem re_trace_map_ofReal {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    RCLike.re ((X.map Complex.ofReal).trace) = X.trace := by
  simp [Matrix.trace]

private lemma exists_slice_kyFan_max {m d p : ℕ} [NeZero p]
    (Ahat : Fin p → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ ξ : Fin p, (Ahat ξ).IsHermitian)
    (hA_conj : ∀ ξ : Fin p, (Ahat ξ).map star = Ahat (-ξ))
    (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      (∀ ξ : Fin p, (tFftReal V ξ).IsUnitaryCols) ∧
      ∀ ξ : Fin p,
        RCLike.re (((tFftReal V ξ)ᴴ * Ahat ξ * tFftReal V ξ).trace) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (hA ξ).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  let P : Fin p → Matrix (Fin m) (Fin d) ℂ → Prop := fun ξ M ↦
    M.IsUnitaryCols ∧
      RCLike.re ((Mᴴ * Ahat ξ * M).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (hA ξ).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
  obtain ⟨V, hV⟩ := exists_tTensor_of_tFftReal_prop P
    (fun ξ M ⟨hMu, hMtr⟩ ↦ by
      refine ⟨isUnitaryCols_map_star hMu, ?_⟩
      conv_lhs => rw [← hA_conj ξ]
      rw [conjTranspose_mul_mul_map_star, re_trace_map_star, hMtr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAc : ((Ahat ξ).map star).IsHermitian := isHermitian_of_eq (hA (-ξ)) (hA_conj ξ)
      have hev := eigenvalues₀_map_star (hA ξ) hAc
      have hev2 := eigenvalues₀_congr hAc (hA (-ξ)) (hA_conj ξ)
      exact (congrFun (hev2.symm.trans hev) (Fin.cast (Fintype.card_fin m).symm j)).symm)
    (fun ξ hξ ↦ by
      have hself : (Ahat ξ).map star = Ahat ξ := by rw [hA_conj ξ, hξ]
      obtain ⟨A_real, hA_real_eq⟩ := exists_real_slice_of_map_star_eq hself
      have hA_symm : A_real.IsSymm :=
        isSymm_of_map_ofReal_isHermitian (isHermitian_of_eq (hA ξ) hA_real_eq)
      obtain ⟨M, hMu, hMtr⟩ := hA_symm.exists_isOrthonormalCols_trace_eq_sum_eigenvalues₀ hd
      refine ⟨M.map Complex.ofReal, by ext i j; simp, isUnitaryCols_map_ofReal hMu, ?_⟩
      conv_lhs => rw [← hA_real_eq]
      rw [conjTranspose_mul_mul_map_ofReal, re_trace_map_ofReal, hMtr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAc : (A_real.map Complex.ofReal).IsHermitian := isHermitian_of_eq (hA ξ) hA_real_eq
      have hev := eigenvalues₀_map_ofReal hA_symm.isHermitian_of_real hAc
      have hev2 := eigenvalues₀_congr hAc (hA ξ) hA_real_eq
      exact (congrFun (hev2.symm.trans hev) (Fin.cast (Fintype.card_fin m).symm j)).symm)
    (fun ξ _ ↦ (hA ξ).exists_isUnitaryCols_re_trace_eq_sum_eigenvalues₀ hd)
  exact ⟨V, fun ξ ↦ (hV ξ).1, fun ξ ↦ (hV ξ).2⟩

private lemma exists_slice_kyFan_min {m d p : ℕ} [NeZero p]
    (Ahat : Fin p → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ ξ : Fin p, (Ahat ξ).IsHermitian)
    (hA_conj : ∀ ξ : Fin p, (Ahat ξ).map star = Ahat (-ξ))
    (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      (∀ ξ : Fin p, (tFftReal V ξ).IsUnitaryCols) ∧
      ∀ ξ : Fin p,
        RCLike.re (((tFftReal V ξ)ᴴ * Ahat ξ * tFftReal V ξ).trace) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
            (hA ξ).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := by
  let P : Fin p → Matrix (Fin m) (Fin d) ℂ → Prop := fun ξ M ↦
    M.IsUnitaryCols ∧
      RCLike.re ((Mᴴ * Ahat ξ * M).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          (hA ξ).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
  obtain ⟨V, hV⟩ := exists_tTensor_of_tFftReal_prop P
    (fun ξ M ⟨hMu, hMtr⟩ ↦ by
      refine ⟨isUnitaryCols_map_star hMu, ?_⟩
      conv_lhs => rw [← hA_conj ξ]
      rw [conjTranspose_mul_mul_map_star, re_trace_map_star, hMtr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAc : ((Ahat ξ).map star).IsHermitian := isHermitian_of_eq (hA (-ξ)) (hA_conj ξ)
      have hev := eigenvalues₀_map_star (hA ξ) hAc
      have hev2 := eigenvalues₀_congr hAc (hA (-ξ)) (hA_conj ξ)
      exact (congrFun (hev2.symm.trans hev) (Fin.cast (Fintype.card_fin m).symm j)).symm)
    (fun ξ hξ ↦ by
      have hself : (Ahat ξ).map star = Ahat ξ := by rw [hA_conj ξ, hξ]
      obtain ⟨A_real, hA_real_eq⟩ := exists_real_slice_of_map_star_eq hself
      have hA_symm : A_real.IsSymm :=
        isSymm_of_map_ofReal_isHermitian (isHermitian_of_eq (hA ξ) hA_real_eq)
      obtain ⟨M, hMu, hMtr⟩ :=
        hA_symm.exists_isOrthonormalCols_trace_eq_sum_smallest_eigenvalues₀ hd
      refine ⟨M.map Complex.ofReal, by ext i j; simp, isUnitaryCols_map_ofReal hMu, ?_⟩
      conv_lhs => rw [← hA_real_eq]
      rw [conjTranspose_mul_mul_map_ofReal, re_trace_map_ofReal, hMtr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAc : (A_real.map Complex.ofReal).IsHermitian := isHermitian_of_eq (hA ξ) hA_real_eq
      have hev := eigenvalues₀_map_ofReal hA_symm.isHermitian_of_real hAc
      have hev2 := eigenvalues₀_congr hAc (hA ξ) hA_real_eq
      exact (congrFun (hev2.symm.trans hev) (Fin.cast (Fintype.card_fin m).symm j)).symm)
    (fun ξ _ ↦ (hA ξ).exists_isUnitaryCols_re_trace_eq_sum_smallest_eigenvalues₀ hd)
  exact ⟨V, fun ξ ↦ (hV ξ).1, fun ξ ↦ (hV ξ).2⟩

/-! ### 3. Tensor Ky Fan Trace Maximization (`theotrace`, `\eqref{maxtrace1}`, `\eqref{etube}`) -/

/-- The tube `ℓ₁`-norm `∑ k : Fin p, |t k 0 0|` of a tube tensor
`t : Fin p → Matrix (Fin 1) (Fin 1) ℝ`. -/
def tubeL1Norm {p : ℕ} (t : Fin p → Matrix (Fin 1) (Fin 1) ℝ) : ℝ :=
  ∑ k : Fin p, |t k 0 0|

theorem tubeL1Norm_def {p : ℕ} (t : Fin p → Matrix (Fin 1) (Fin 1) ℝ) :
    tubeL1Norm t = ∑ k : Fin p, |t k 0 0| := by
  rfl

@[simp, grind =]
theorem tubeL1Norm_apply {p : ℕ} (t : Fin p → Matrix (Fin 1) (Fin 1) ℝ) :
    tubeL1Norm t = ∑ k : Fin p, |t k 0 0| := by
  rfl

/-- When `A` is T-PD (`IsTPD A`), the slicewise sum of the `d` largest eigenvalues equals the
sum of the tube `ℓ₁`-norms of the first `d` ordered eigentubes (`\eqref{maxtrace1}`). -/
theorem inv_mul_sum_eigenvalues₀_eq_inv_mul_sum_tubeL1Norm {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) =
      (p : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
        tubeL1Norm (eigentube hA.isTSymmetric j) := by
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tubeL1Norm_apply, eigentube_apply]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hpos := eigentube_pos_of_isTPD hA j ξ
  rw [eigentube_apply] at hpos
  exact (abs_of_pos hpos).symm

/-- **Upper bound in tensor Ky Fan trace maximization** (t-symmetric case): for any `IsTSymmetric A`
and `V` satisfying `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`,
`tFTrace (tMul (tMul (tTranspose V) A) V)` is bounded above by the average over slices of the sum
of the `d` largest eigenvalues of each Fourier frontal slice. -/
theorem max_tFTrace_stiefel_le_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    tFTrace (tMul (tMul (tTranspose V) A) V) ≤
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) := by
  rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
  have hV_unit := (tMul_tTranspose_eq_tIdentity_iff V).mp hV
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_) hp_nonneg
  exact (isTSymmetric_iff_tFftReal_isHermitian.mp
    hA ξ).re_trace_conjTranspose_mul_mul_le_sum_eigenvalues₀ (hV_unit ξ)

/-- **Upper bound in tensor Ky Fan trace maximization** (`\label{theotrace}`, `\eqref{maxtrace1}`):
for a T-PD tensor `A` and `V` satisfying `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`,
`tFTrace (tMul (tMul (tTranspose V) A) V)` is bounded above by the average over slices of the sum
of the `d` largest eigenvalues of each Fourier frontal slice. -/
theorem max_tFTrace_stiefel_le {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    tFTrace (tMul (tMul (tTranspose V) A) V) ≤
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) :=
  max_tFTrace_stiefel_le_of_isTSymmetric hA.isTSymmetric hV

/-- **Attainment in tensor Ky Fan trace maximization** (t-symmetric case): when `d ≤ m`, there
exists a real tensor `V : Fin p → Matrix (Fin m) (Fin d) ℝ` with
`tMul (tTranspose V) V = tIdentity (Fin d) p ℝ` attaining the Ky Fan upper bound. -/
theorem exists_max_tFTrace_stiefel_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hV_unit, hV_tr⟩ := exists_slice_kyFan_max
    (tFftReal A)
    (isTSymmetric_iff_tFftReal_isHermitian.mp hA)
    (fun ξ ↦ (isConjSymmFreq_tFftReal A ξ).symm) hd
  refine ⟨V, (tMul_tTranspose_eq_tIdentity_iff V).mpr hV_unit, ?_⟩
  rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
  congr 1
  exact Finset.sum_congr rfl fun ξ _ ↦ hV_tr ξ

/-- **Attainment in tensor Ky Fan trace maximization** (`\label{theotrace}`, `\eqref{maxtrace1}`):
for a T-PD tensor `A` and `d ≤ m`, there exists a real tensor `V : Fin p → Matrix (Fin m) (Fin d) ℝ`
with `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ` attaining the Ky Fan upper bound. -/
theorem exists_max_tFTrace_stiefel {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < d),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) :=
  exists_max_tFTrace_stiefel_of_isTSymmetric hA.isTSymmetric hd

/-! ### 4. Standard Tensor Ky Fan Trace Minimization (`theotracemin`, `\eqref{mintrace1}`) -/

/-- **Lower bound in tensor Ky Fan trace minimization** (t-symmetric case): for any
`IsTSymmetric A` and `V` satisfying `tMul (tTranspose V) V = tIdentity (Fin d) p ℝ`,
`tFTrace (tMul (tMul (tTranspose V) A) V)` is bounded below by the average over slices of the sum
of the `d` smallest eigenvalues of each Fourier frontal slice. -/
theorem min_tFTrace_stiefel_le_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) ≤
      tFTrace (tMul (tMul (tTranspose V) A) V) := by
  rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
  have hV_unit := (tMul_tTranspose_eq_tIdentity_iff V).mp hV
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_) hp_nonneg
  exact (isTSymmetric_iff_tFftReal_isHermitian.mp
    hA ξ).sum_smallest_eigenvalues₀_le_re_trace_conjTranspose_mul_mul (hV_unit ξ)

/-- **Lower bound in tensor Ky Fan trace minimization** (`\label{theotracemin}`,
`\eqref{mintrace1}`). -/
theorem min_tFTrace_stiefel_le {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A)
    {V : Fin p → Matrix (Fin m) (Fin d) ℝ}
    (hV : tMul (tTranspose V) V = tIdentity (Fin d) p ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) ≤
      tFTrace (tMul (tMul (tTranspose V) A) V) :=
  min_tFTrace_stiefel_le_of_isTSymmetric hA.isTSymmetric hV

/-- **Attainment in tensor Ky Fan trace minimization** (t-symmetric case). -/
theorem exists_min_tFTrace_stiefel_of_isTSymmetric {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTSymmetric A) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) := by
  obtain ⟨V, hV_unit, hV_tr⟩ := exists_slice_kyFan_min
    (tFftReal A)
    (isTSymmetric_iff_tFftReal_isHermitian.mp hA)
    (fun ξ ↦ (isConjSymmFreq_tFftReal A ξ).symm) hd
  refine ⟨V, (tMul_tTranspose_eq_tIdentity_iff V).mpr hV_unit, ?_⟩
  rw [tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace]
  congr 1
  exact Finset.sum_congr rfl fun ξ _ ↦ hV_tr ξ

/-- **Attainment in tensor Ky Fan trace minimization** (`\label{theotracemin}`,
`\eqref{mintrace1}`). -/
theorem exists_min_tFTrace_stiefel {m d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin m) (Fin m) ℝ} (hA : IsTPD A) (hd : d ≤ m) :
    ∃ V : Fin p → Matrix (Fin m) (Fin d) ℝ,
      tMul (tTranspose V) V = tIdentity (Fin d) p ℝ ∧
      tFTrace (tMul (tMul (tTranspose V) A) V) =
        (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
            (isTSymmetric_iff_tFftReal_isHermitian.mp hA.isTSymmetric ξ).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) :=
  exists_min_tFTrace_stiefel_of_isTSymmetric hA.isTSymmetric hd

end Papers.arxiv_2601_00729
