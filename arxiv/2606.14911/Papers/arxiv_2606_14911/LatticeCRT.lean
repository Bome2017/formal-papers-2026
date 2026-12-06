module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangpu Guo, Xiang-Gen Xia, "Moving Target
   SAR Imaging Using Planar Arrays And Multidimensional Chinese Remainder Theorem (MD-CRT)--Part
   II: Two Subarray Designs", arXiv:2606.14911 (v1), https://arxiv.org/abs/2606.14911v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14911.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Lattice Foundations and Two-Modulus Multidimensional Chinese Remainder Theorem

This module formalizes the lattice-theoretic and multidimensional Chinese remainder theorem
(MD-CRT) foundations used in Sections II and III of Guo and Xia (`arXiv:2606.14911v1`):
uniqueness of fundamental parallelepiped (FPD) representatives modulo a nonsingular integer matrix,
explicit FPD remainder reduction via componentwise floor, lattice characterizations and
existence of least common right multiples ($\mathrm{lcrm}$) and greatest common left divisors
($\mathrm{gcld}$) over $\mathbb{Z}$, determinant invariance of $\mathrm{lcrm}$, Bézout matrix
identities for $\mathrm{gcld}$, minimum nonzero lattice $\ell_\infty$-distance bounds, and both
exact and robust two-modulus MD-CRT reconstruction algorithms.

## Main declarations

- `Papers.arxiv_2606_14911.fpdIntSet_eq_of_matrixCongruent`,
  `Papers.arxiv_2606_14911.fpdRemainder`, `Papers.arxiv_2606_14911.fpdRemainder_mem`,
  `Papers.arxiv_2606_14911.fpdRemainder_congruent`,
  `Papers.arxiv_2606_14911.fpdRemainder_unique`,
  `Papers.arxiv_2606_14911.fpdRemainder_eq_of_mem`: FPD uniqueness and remainder map.
- `Papers.arxiv_2606_14911.leftMatrixDvd_iff_intLatticeSet_subset`,
  `Papers.arxiv_2606_14911.isLcrm_iff_intLatticeSet_eq`,
  `Papers.arxiv_2606_14911.exists_isLcrm`,
  `Papers.arxiv_2606_14911.det_abs_eq_of_isLcrm`: $\mathrm{lcrm}$ characterization, existence,
  and determinant invariance.
- `Papers.arxiv_2606_14911.isGcld_iff_intLatticeSet_eq`,
  `Papers.arxiv_2606_14911.exists_bezout_of_isGcld`,
  `Papers.arxiv_2606_14911.exists_isGcld`,
  `Papers.arxiv_2606_14911.one_le_minLatticeLinfDist`,
  `Papers.arxiv_2606_14911.dist_ge_minLatticeLinfDist_of_ne`: $\mathrm{gcld}$ characterization,
  Bézout identity, and minimum nonzero lattice $\ell_\infty$-distance bounds.
- `Papers.arxiv_2606_14911.exact_mdcrt_unique`,
  `Papers.arxiv_2606_14911.exactMdcrtDecode`,
  `Papers.arxiv_2606_14911.exactMdcrtDecode_eq`: exact two-modulus MD-CRT uniqueness and
  decoder.
- `Papers.arxiv_2606_14911.robustMdcrtDecode`,
  `Papers.arxiv_2606_14911.robust_mdcrt_recovery`: constructive robust two-modulus MD-CRT
  decoder and $\ell_\infty$ error bound under bounded remainder perturbations.

## Source correspondence

- `part2.tex`: Section II (`part2.tex:210–435`, Eq. (7)–(30)) and Section III
  (`part2.tex:436–636`, Theorem 1 and Theorem 2).

## Formalization Notes

- `robust_mdcrt_recovery` retains $\mathbf{f}^{\mathrm{int}} \in \mathcal{N}(\mathbf{R}_f)$ and
  additionally requires the sharp non-wraparound guard $\mathbf{f}^{\mathrm{int}} +
  \Delta\mathbf{r}_1 \in \mathcal{N}(\mathbf{R}_f)$ to prevent modular wrap-around at the boundary
  of $\mathcal{N}(\mathbf{R}_f)$; see `README.md#formalization-notes` and
  `ex5_boundary_wraparound_counterexample`.
-/

public section

namespace Papers.arxiv_2606_14911

open Matrix
open scoped Pointwise

section FpdUniquenessAndRemainder

variable {n : ℕ}

private theorem realMatrix_det_ne_zero {N : Matrix (Fin n) (Fin n) ℤ} (hN : N.det ≠ 0) :
    (N.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  have hdet : (N.map (Int.cast : ℤ → ℝ)).det = (N.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det N).symm
  rw [hdet]
  exact Int.cast_ne_zero.mpr hN

/-- Two vectors in the fundamental parallelepiped $\mathcal{N}(\mathbf{N})$ that are congruent
modulo a nonsingular integer matrix $\mathbf{N}$ must be equal. -/
theorem fpdIntSet_eq_of_matrixCongruent {N : Matrix (Fin n) (Fin n) ℤ}
    (hN : N.det ≠ 0) {k₁ k₂ : Fin n → ℤ}
    (hk₁ : k₁ ∈ fpdIntSet N) (hk₂ : k₂ ∈ fpdIntSet N)
    (hcong : MatrixCongruent N k₁ k₂) : k₁ = k₂ := by
  rw [mem_fpdIntSet_iff] at hk₁ hk₂
  rw [matrixCongruent_def] at hcong
  rcases hk₁ with ⟨x₁, hx₁, hkx₁⟩
  rcases hk₂ with ⟨x₂, hx₂, hkx₂⟩
  rcases hcong with ⟨m, hm⟩
  have hreal₁ : intVecToReal k₁ - intVecToReal k₂ = (N.map Int.cast) *ᵥ (x₁ - x₂) := by
    rw [hkx₁, hkx₂, mulVec_sub]
  have hreal₂ : intVecToReal k₁ - intVecToReal k₂ = (N.map Int.cast) *ᵥ intVecToReal m := by
    rw [← intVecToReal_sub, hm, intVecToReal_mulVec]
  have hinj := Matrix.mulVec_injective_of_det_ne_zero (realMatrix_det_ne_zero hN)
  have hxm : x₁ - x₂ = intVecToReal m := hinj (hreal₁.symm.trans hreal₂)
  have hm0 : m = 0 := by
    ext i
    have hi : x₁ i - x₂ i = (m i : ℝ) := by
      simpa [intVecToReal_apply] using congr_fun hxm i
    have hlt1 : (m i : ℝ) < ((1 : ℤ) : ℝ) := by
      have h1 : x₁ i < 1 := (hx₁ i).2; have h2 : 0 ≤ x₂ i := (hx₂ i).1; push_cast; linarith
    have hgt1 : ((-1 : ℤ) : ℝ) < (m i : ℝ) := by
      have h1 : 0 ≤ x₁ i := (hx₁ i).1; have h2 : x₂ i < 1 := (hx₂ i).2; push_cast; linarith
    have hlt1' : m i < 1 := Int.cast_lt.mp hlt1
    have hgt1' : -1 < m i := Int.cast_lt.mp hgt1
    simp only [Pi.zero_apply]; omega
  rw [hm0, mulVec_zero] at hm
  exact sub_eq_zero.mp hm

/-- Remainder of $\mathbf{k} \in \mathbb{Z}^n$ modulo $\mathbf{N} \in \mathbb{Z}^{n \times n}$
in $\mathcal{N}(\mathbf{N})$, defined by $\mathbf{k} - \mathbf{N} \lfloor \mathbf{N}^{-1}
\mathbf{k} \rfloor$. -/
@[nolint defsWithUnderscore]
noncomputable def fpdRemainder (N : Matrix (Fin n) (Fin n) ℤ) (k : Fin n → ℤ) : Fin n → ℤ :=
  k - N *ᵥ fun i ↦ ⌊((N.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ intVecToReal k) i⌋

/-- Definitional unfolding of `fpdRemainder`. -/
theorem fpdRemainder_def (N : Matrix (Fin n) (Fin n) ℤ) (k : Fin n → ℤ) :
    fpdRemainder N k =
      k - N *ᵥ fun i ↦ ⌊((N.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ intVecToReal k) i⌋ := by
  rfl

/-- `fpdRemainder N k` is congruent to `k` modulo `N`. -/
theorem fpdRemainder_congruent (N : Matrix (Fin n) (Fin n) ℤ) (k : Fin n → ℤ) :
    MatrixCongruent N k (fpdRemainder N k) := by
  rw [matrixCongruent_def, fpdRemainder_def]
  exact ⟨fun i ↦ ⌊((N.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ intVecToReal k) i⌋, by abel⟩

/-- For nonsingular $\mathbf{N}$, `fpdRemainder N k` lies in $\mathcal{N}(\mathbf{N})$. -/
theorem fpdRemainder_mem {N : Matrix (Fin n) (Fin n) ℤ} (hN : N.det ≠ 0) (k : Fin n → ℤ) :
    fpdRemainder N k ∈ fpdIntSet N := by
  rw [mem_fpdIntSet_iff, fpdRemainder_def]
  set A : Matrix (Fin n) (Fin n) ℝ := N.map Int.cast
  set y : Fin n → ℝ := A⁻¹ *ᵥ intVecToReal k
  set q : Fin n → ℤ := fun i ↦ ⌊y i⌋
  refine ⟨y - intVecToReal q, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.sub_apply, intVecToReal_apply, q]; exact sub_nonneg.mpr (Int.floor_le (y i))
  · simp only [Pi.sub_apply, intVecToReal_apply, q]; linarith [Int.lt_floor_add_one (y i)]
  · have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (realMatrix_det_ne_zero hN)
    rw [mulVec_sub, intVecToReal_sub, intVecToReal_mulVec]
    congr 1
    simp only [y, mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, one_mulVec]

/-- Uniqueness of the FPD representative congruent to `k` modulo `N`. -/
theorem fpdRemainder_unique {N : Matrix (Fin n) (Fin n) ℤ} (hN : N.det ≠ 0)
    {k r : Fin n → ℤ} (hr : r ∈ fpdIntSet N) (hcong : MatrixCongruent N k r) :
    r = fpdRemainder N k :=
  fpdIntSet_eq_of_matrixCongruent hN hr (fpdRemainder_mem hN k)
    (matrixCongruent_trans (matrixCongruent_symm hcong) (fpdRemainder_congruent N k))

/-- If `k` already lies in $\mathcal{N}(\mathbf{N})$, then `fpdRemainder N k = k`. -/
theorem fpdRemainder_eq_of_mem {N : Matrix (Fin n) (Fin n) ℤ} (hN : N.det ≠ 0)
    {k : Fin n → ℤ} (hk : k ∈ fpdIntSet N) :
    fpdRemainder N k = k :=
  (fpdRemainder_unique hN hk (matrixCongruent_refl N k)).symm

end FpdUniquenessAndRemainder

section LatticeDivisibility

variable {n : ℕ}

private theorem leftMatrixDvd_iff_subset {A B : Matrix (Fin n) (Fin n) ℤ} :
    LeftMatrixDvd A B ↔ intLatticeSet B ⊆ intLatticeSet A := by
  classical
  constructor
  · intro hAB v hv
    rw [leftMatrixDvd_def] at hAB; rw [mem_intLatticeSet_iff] at hv ⊢
    rcases hAB with ⟨Q, rfl⟩; rcases hv with ⟨m, rfl⟩
    exact ⟨Q *ᵥ m, by rw [mulVec_mulVec]⟩
  · intro hsub
    rw [leftMatrixDvd_def]
    have hcols : ∀ j : Fin n, ∃ q : Fin n → ℤ, B *ᵥ Pi.single j 1 = A *ᵥ q := fun j ↦
      (mem_intLatticeSet_iff).mp (hsub ((mem_intLatticeSet_iff).mpr ⟨Pi.single j 1, rfl⟩))
    let Q : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ Classical.choose (hcols j) i
    refine ⟨Q, funext fun i ↦ funext fun j ↦ ?_⟩
    have hj : B i j = (A *ᵥ Classical.choose (hcols j)) i := by
      simpa [mulVec_single] using congr_fun (Classical.choose_spec (hcols j)) i
    rw [hj]; simp [Q, Matrix.mul_apply, mulVec, dotProduct]

/-- Left matrix divisibility $\mathbf{A} \mid_L \mathbf{B}$ is equivalent to lattice inclusion
$\mathcal{L}(\mathbf{B}) \subseteq \mathcal{L}(\mathbf{A})$. -/
theorem leftMatrixDvd_iff_intLatticeSet_subset {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) :
    LeftMatrixDvd A B ↔ intLatticeSet B ⊆ intLatticeSet A := by
  let _ := hA; exact leftMatrixDvd_iff_subset

/-- $\mathbf{R}$ is an $\mathrm{lcrm}$ of $\mathbf{N}_1$ and $\mathbf{N}_2$ if and only if
$\det(\mathbf{R}) \ne 0$ and $\mathcal{L}(\mathbf{R}) = \mathcal{L}(\mathbf{N}_1) \cap
\mathcal{L}(\mathbf{N}_2)$. -/
theorem isLcrm_iff_intLatticeSet_eq (N₁ N₂ R : Matrix (Fin n) (Fin n) ℤ) :
    IsLcrm N₁ N₂ R ↔ R.det ≠ 0 ∧ intLatticeSet R = intLatticeSet N₁ ∩ intLatticeSet N₂ := by
  rw [isLcrm_def, leftMatrixDvd_iff_subset, leftMatrixDvd_iff_subset]
  simp only [leftMatrixDvd_iff_subset]
  constructor
  · rintro ⟨hR, h1, h2, hmin⟩
    refine ⟨hR, Set.Subset.antisymm (Set.subset_inter h1 h2) fun v ⟨hv₁, hv₂⟩ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Subsingleton.elim v 0]; exact zero_mem_intLatticeSet R
    · let i₀ : Fin n := ⟨0, hn⟩
      let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ if j = i₀ then v i else 0
      have hM_col : ∀ j : Fin n, M *ᵥ Pi.single j 1 = if j = i₀ then v else 0 := fun j ↦
        funext fun i ↦ by by_cases hj : j = i₀ <;> simp [M, mulVec, dotProduct, hj]
      have hsub : ∀ {N : Matrix (Fin n) (Fin n) ℤ}, v ∈ intLatticeSet N →
          intLatticeSet M ⊆ intLatticeSet N := by
        intro N hvN w hw
        have hcolN : ∀ j : Fin n, M *ᵥ Pi.single j 1 ∈ intLatticeSet N := fun j ↦ by
          rw [hM_col j]; split_ifs; exacts [hvN, zero_mem_intLatticeSet N]
        rcases (mem_intLatticeSet_iff).mp hw with ⟨c, rfl⟩
        have hc : M *ᵥ c = ∑ j : Fin n, c j • (M *ᵥ Pi.single j 1) :=
          funext fun i ↦ by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
        rw [hc]
        exact Finset.sum_induction _ (· ∈ intLatticeSet N) (fun _ _ ↦ add_mem_intLatticeSet)
          (zero_mem_intLatticeSet N) fun j _ ↦ by
            rcases (mem_intLatticeSet_iff).mp (hcolN j) with ⟨q, hq⟩
            exact (mem_intLatticeSet_iff).mpr ⟨c j • q, by
              rw [hq]; ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]⟩
      exact hmin M (hsub hv₁) (hsub hv₂) ((mem_intLatticeSet_iff).mpr ⟨Pi.single i₀ 1, by
        rw [hM_col i₀, ite_eq_left rfl]⟩)
  · rintro ⟨hR, heq⟩
    exact ⟨hR, heq ▸ Set.inter_subset_left, heq ▸ Set.inter_subset_right,
      fun M h1 h2 ↦ heq ▸ Set.subset_inter h1 h2⟩

private theorem smul_mem_intLatticeSet {G : Matrix (Fin n) (Fin n) ℤ} (c : ℤ)
    {v : Fin n → ℤ} (hv : v ∈ intLatticeSet G) :
    c • v ∈ intLatticeSet G := by
  rw [mem_intLatticeSet_iff] at hv ⊢
  rcases hv with ⟨m, rfl⟩
  exact ⟨c • m, funext fun i ↦ by simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]⟩

private theorem finrank_eq_of_smul_mem (S : Submodule ℤ (Fin n → ℤ))
    (hfull : ∃ d : ℤ, d ≠ 0 ∧ ∀ v : Fin n → ℤ, d • v ∈ S) :
    Module.finrank ℤ S = n := by
  have hfg : Module.Finite ℤ S :=
    Module.Finite.iff_fg.mpr (Submodule.FG.of_le Module.Finite.fg_top le_top)
  have hfree : Module.Free ℤ S := Module.free_of_finite_type_torsion_free'
  rcases hfull with ⟨d, hd, hmem⟩
  let φ : (Fin n → ℤ) →ₗ[ℤ] S :=
    { toFun := fun v ↦ ⟨d • v, hmem v⟩
      map_add' := fun u v ↦ Subtype.ext (smul_add d u v)
      map_smul' := fun c v ↦ Subtype.ext (smul_comm d c v) }
  have hinj : Function.Injective φ := fun u v huv ↦ funext fun i ↦
    mul_left_cancel₀ hd (congr_fun (congr_arg Subtype.val huv) i)
  have hle₁ := LinearMap.finrank_le_finrank_of_injective hinj
  have hle₂ := Submodule.finrank_le S
  have hfn : Module.finrank ℤ (Fin n → ℤ) = n := Module.finrank_fin_fun ℤ
  omega

private theorem exists_generating_matrix (S : Submodule ℤ (Fin n → ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ,
      (Module.finrank ℤ S = n → M.det ≠ 0) ∧ intLatticeSet M = (S : Set (Fin n → ℤ)) := by
  classical
  have hfg : Module.Finite ℤ S :=
    Module.Finite.iff_fg.mpr (Submodule.FG.of_le Module.Finite.fg_top le_top)
  have hfree : Module.Free ℤ S := Module.free_of_finite_type_torsion_free'
  have hle : Module.finrank ℤ S ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le S
  let r := Module.finrank ℤ S
  let e : Module.Free.ChooseBasisIndex ℤ S ≃ Fin r :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ S).symm
  let b' : Module.Basis (Fin r) ℤ S := (Module.Free.chooseBasis ℤ S).reindex e
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if h : j.1 < r then (b' ⟨j.1, h⟩ : Fin n → ℤ) i else 0
  have hbij : ∀ (f : Fin n → ℤ) (i : Fin n),
      (∑ j : Fin n, (if h : j.1 < r then (b' ⟨j.1, h⟩ : Fin n → ℤ) i else 0) * f j) =
        ((∑ k : Fin r, f ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩ • b' k : S) : Fin n → ℤ) i := by
    intro f i
    let emb : Fin r ↪ Fin n :=
      ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
    · simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (if h : k.1 < r then (b' ⟨k.1, h⟩ : Fin n → ℤ) i else 0) *
        f ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩ = _
      rw [dite_eq_left k.2]; exact mul_comm _ _
    · intro j _ hj
      simp [show ¬ j.1 < r from fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]
  refine ⟨M, ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro hr hdet0
    have hdetQ : (M.map (Int.cast : ℤ → ℚ)).det = 0 := by
      have hmap : (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) :=
        ((Int.castRingHom ℚ).map_det M).symm
      rw [hmap, hdet0, Int.cast_zero]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ with ⟨w, hw0, hMw⟩
    let D : ℤ := ∏ j : Fin n, ((w j).den : ℤ)
    have hDpos : 0 < D := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w j).pos
    let c : Fin n → ℤ := fun j ↦ D * (w j).num / ((w j).den : ℤ)
    have hc_cast : ∀ j : Fin n, (c j : ℚ) = (D : ℚ) * w j := fun j ↦ by
      have hdvd : ((w j).den : ℤ) ∣ D :=
        Finset.dvd_prod_of_mem (fun k ↦ ((w k).den : ℤ)) (Finset.mem_univ j)
      have hdivQ : ((w j).den : ℚ) * (c j : ℚ) = (D : ℚ) * ((w j).num : ℚ) := by
        exact_mod_cast Int.mul_ediv_cancel' (dvd_mul_of_dvd_left hdvd _)
      rw [← mul_left_cancel_iff_of_pos (Nat.cast_pos.mpr (w j).pos), hdivQ,
        ← mul_assoc, mul_comm ((w j).den : ℚ) (D : ℚ), mul_assoc, Rat.den_mul_eq_num]
    have hc0 : c ≠ 0 := fun hc ↦ hw0 (funext fun j ↦ by
      have hcj : (c j : ℚ) = 0 := by simp [hc]
      rw [hc_cast] at hcj
      exact (mul_eq_zero.mp hcj).resolve_left (Int.cast_ne_zero.mpr hDpos.ne'))
    have hMc : M *ᵥ c = 0 := funext fun i ↦ (Int.cast_eq_zero (α := ℚ)).mp (by
      have h1 : ((M.map (Int.cast : ℤ → ℚ)) *ᵥ fun j ↦ (c j : ℚ)) i = 0 := by
        have : (fun j ↦ (c j : ℚ)) = (D : ℚ) • w := funext hc_cast
        rw [this, mulVec_smul, hMw, smul_zero, Pi.zero_apply]
      simpa [mulVec, dotProduct] using h1)
    have hsum0 : ∑ k : Fin r, c ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩ • b' k = 0 := by
      apply Subtype.ext; ext i
      have hi := congr_fun hMc i; rw [mulVec, dotProduct] at hi
      simp only [M, Matrix.of_apply] at hi; rw [hbij] at hi; exact hi
    have hlin := Fintype.linearIndependent_iff.mp b'.linearIndependent _ hsum0
    exact hc0 (funext fun j ↦ hlin ⟨j.1, by omega⟩)
  · intro v hv
    rcases (mem_intLatticeSet_iff).mp hv with ⟨m, rfl⟩
    have hvec : M *ᵥ m =
        ((∑ k : Fin r, m ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩ • b' k : S) : Fin n → ℤ) :=
      funext fun i ↦ by simpa [M, mulVec, dotProduct] using hbij m i
    rw [hvec]; exact (∑ k : Fin r, m ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩ • b' k).2
  · intro v hv
    rw [mem_intLatticeSet_iff]
    let x : S := ⟨v, hv⟩
    let m : Fin n → ℤ := fun j ↦ if h : j.1 < r then b'.repr x ⟨j.1, h⟩ else 0
    refine ⟨m, funext fun i ↦ ?_⟩
    have hbi := hbij m i
    simp only [M, m, mulVec, dotProduct, Matrix.of_apply] at hbi ⊢
    have hsum : (∑ k : Fin r, (if h : k.1 < r then b'.repr x ⟨k.1, h⟩ else 0) • b' k) =
        ∑ k : Fin r, b'.repr x k • b' k := Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    rw [hbi, hsum, b'.sum_repr x]

private def latticeSumSubmodule (N₁ N₂ : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) where
  carrier := intLatticeSet N₁ + intLatticeSet N₂
  add_mem' := by
    intro a b ha hb; rw [Set.mem_add] at ha hb ⊢
    rcases ha with ⟨u₁, hu₁, v₁, hv₁, rfl⟩; rcases hb with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ + u₂, add_mem_intLatticeSet hu₁ hu₂, v₁ + v₂, add_mem_intLatticeSet hv₁ hv₂,
      (add_add_add_comm u₁ v₁ u₂ v₂).symm⟩
  zero_mem' := ⟨0, zero_mem_intLatticeSet N₁, 0, zero_mem_intLatticeSet N₂, add_zero 0⟩
  smul_mem' := by
    intro c a ha; rw [Set.mem_add] at ha ⊢
    rcases ha with ⟨u, hu, v, hv, rfl⟩
    exact ⟨c • u, smul_mem_intLatticeSet c hu, c • v, smul_mem_intLatticeSet c hv,
      (smul_add c u v).symm⟩

/-- Every pair of nonsingular integer square matrices admits an $\mathrm{lcrm}$. -/
theorem exists_isLcrm {N₁ N₂ : Matrix (Fin n) (Fin n) ℤ}
    (hN₁ : N₁.det ≠ 0) (hN₂ : N₂.det ≠ 0) :
    ∃ R : Matrix (Fin n) (Fin n) ℤ, IsLcrm N₁ N₂ R := by
  let L : Submodule ℤ (Fin n → ℤ) :=
    { carrier := intLatticeSet N₁ ∩ intLatticeSet N₂
      add_mem' := fun ha hb ↦ ⟨add_mem_intLatticeSet ha.1 hb.1, add_mem_intLatticeSet ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem_intLatticeSet N₁, zero_mem_intLatticeSet N₂⟩
      smul_mem' := fun c {_} hx ↦ ⟨smul_mem_intLatticeSet c hx.1, smul_mem_intLatticeSet c hx.2⟩ }
  have hrank : Module.finrank ℤ L = n := by
    refine finrank_eq_of_smul_mem L ⟨N₁.det * N₂.det, mul_ne_zero hN₁ hN₂, fun v ↦ ?_⟩
    change (N₁.det * N₂.det) • v ∈ intLatticeSet N₁ ∩ intLatticeSet N₂
    rw [Set.mem_inter_iff, mem_intLatticeSet_iff, mem_intLatticeSet_iff]
    exact ⟨⟨N₁.adjugate *ᵥ (N₂.det • v), by
        rw [mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec, mul_smul]⟩,
      ⟨N₂.adjugate *ᵥ (N₁.det • v), by
        rw [mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec, mul_comm, mul_smul]⟩⟩
  rcases exists_generating_matrix L with ⟨R, hRdet, hRlat⟩
  exact ⟨R, (isLcrm_iff_intLatticeSet_eq N₁ N₂ R).mpr ⟨hRdet hrank, hRlat⟩⟩

/-- Any two $\mathrm{lcrm}$s of the same pair of matrices have equal $|\det(\cdot)|$. -/
theorem det_abs_eq_of_isLcrm {N₁ N₂ R₁ R₂ : Matrix (Fin n) (Fin n) ℤ}
    (hR₁ : IsLcrm N₁ N₂ R₁) (hR₂ : IsLcrm N₁ N₂ R₂) :
    |R₁.det| = |R₂.det| := by
  rw [isLcrm_def] at hR₁ hR₂
  have h12 := hR₁.2.2.2 R₂ hR₂.2.1 hR₂.2.2.1
  have h21 := hR₂.2.2.2 R₁ hR₁.2.1 hR₁.2.2.1
  rw [leftMatrixDvd_def] at h12 h21
  rcases h12 with ⟨Q₁, hQ₁⟩; rcases h21 with ⟨Q₂, hQ₂⟩
  have hprod : R₁ * (Q₁ * Q₂) = R₁ * 1 := by
    rw [← Matrix.mul_assoc, ← hQ₁, ← hQ₂, Matrix.mul_one]
  have hdet : R₁.det * (Q₁.det * Q₂.det) = R₁.det * 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congr_arg Matrix.det hprod
  have hunit : Q₁.det * Q₂.det = 1 := mul_left_cancel₀ hR₁.1 hdet
  have habs1 : |Q₁.det| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  rw [hQ₁, Matrix.det_mul, abs_mul, habs1, mul_one]

/-- $\mathbf{G}$ is a $\mathrm{gcld}$ of $\mathbf{N}_1$ and $\mathbf{N}_2$ if and only if
$\det(\mathbf{G}) \ne 0$ and $\mathcal{L}(\mathbf{G}) = \mathcal{L}(\mathbf{N}_1) +
\mathcal{L}(\mathbf{N}_2)$. -/
theorem isGcld_iff_intLatticeSet_eq (N₁ N₂ G : Matrix (Fin n) (Fin n) ℤ) :
    IsGcld N₁ N₂ G ↔ G.det ≠ 0 ∧ intLatticeSet G = intLatticeSet N₁ + intLatticeSet N₂ := by
  rw [isGcld_def, leftMatrixDvd_iff_subset, leftMatrixDvd_iff_subset]
  simp only [leftMatrixDvd_iff_subset]
  constructor
  · rintro ⟨hG, h1, h2, hmax⟩
    rcases exists_generating_matrix (latticeSumSubmodule N₁ N₂) with ⟨D, _, hDlat⟩
    have hDlat' : intLatticeSet D = intLatticeSet N₁ + intLatticeSet N₂ := hDlat
    have hD1 : intLatticeSet N₁ ⊆ intLatticeSet D := fun u hu ↦
      hDlat' ▸ Set.mem_add.mpr ⟨u, hu, 0, zero_mem_intLatticeSet N₂, add_zero u⟩
    have hD2 : intLatticeSet N₂ ⊆ intLatticeSet D := fun v hv ↦
      hDlat' ▸ Set.mem_add.mpr ⟨0, zero_mem_intLatticeSet N₁, v, hv, zero_add v⟩
    refine ⟨hG, Set.Subset.antisymm ((hmax D hD1 hD2).trans hDlat'.subset) ?_⟩
    rintro _ ⟨u, hu, v, hv, rfl⟩; exact add_mem_intLatticeSet (h1 hu) (h2 hv)
  · rintro ⟨hG, heq⟩
    refine ⟨hG, fun u hu ↦ heq ▸ Set.mem_add.mpr ⟨u, hu, 0, zero_mem_intLatticeSet N₂, add_zero u⟩,
      fun v hv ↦ heq ▸ Set.mem_add.mpr ⟨0, zero_mem_intLatticeSet N₁, v, hv, zero_add v⟩,
      fun D h1 h2 x hx ↦ ?_⟩
    rw [heq, Set.mem_add] at hx; rcases hx with ⟨u, hu, v, hv, rfl⟩
    exact add_mem_intLatticeSet (h1 hu) (h2 hv)

/-- Every $\mathrm{gcld}$ $\mathbf{G}$ of $\mathbf{N}_1$ and $\mathbf{N}_2$ satisfies a matrix
Bézout identity $\mathbf{G} = \mathbf{N}_1 \mathbf{P}_1 + \mathbf{N}_2 \mathbf{P}_2$. -/
theorem exists_bezout_of_isGcld {N₁ N₂ G : Matrix (Fin n) (Fin n) ℤ}
    (hG : IsGcld N₁ N₂ G) :
    ∃ P₁ P₂ : Matrix (Fin n) (Fin n) ℤ, G = N₁ * P₁ + N₂ * P₂ := by
  classical
  have hlat : intLatticeSet G = intLatticeSet N₁ + intLatticeSet N₂ :=
    ((isGcld_iff_intLatticeSet_eq N₁ N₂ G).mp hG).2
  have hcol : ∀ j : Fin n, ∃ p₁ p₂ : Fin n → ℤ,
      G *ᵥ Pi.single j 1 = N₁ *ᵥ p₁ + N₂ *ᵥ p₂ := fun j ↦ by
    have hj : G *ᵥ Pi.single j 1 ∈ intLatticeSet G :=
      (mem_intLatticeSet_iff).mpr ⟨Pi.single j 1, rfl⟩
    rw [hlat, Set.mem_add] at hj
    rcases hj with ⟨u, hu, v, hv, huv⟩
    rcases (mem_intLatticeSet_iff).mp hu with ⟨p₁, rfl⟩
    rcases (mem_intLatticeSet_iff).mp hv with ⟨p₂, rfl⟩
    exact ⟨p₁, p₂, huv.symm⟩
  let P₁ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ Classical.choose (hcol j) i
  let P₂ : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ Classical.choose (Classical.choose_spec (hcol j)) i
  refine ⟨P₁, P₂, funext fun i ↦ funext fun j ↦ ?_⟩
  have hj : G i j = (N₁ *ᵥ Classical.choose (hcol j) +
      N₂ *ᵥ Classical.choose (Classical.choose_spec (hcol j))) i := by
    simpa [mulVec_single] using congr_fun (Classical.choose_spec (Classical.choose_spec (hcol j))) i
  rw [hj]
  simp only [P₁, P₂, Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply]

/-- Existence of a $\mathrm{gcld}$ for any pair of nonsingular integer square matrices. -/
theorem exists_isGcld {N₁ N₂ : Matrix (Fin n) (Fin n) ℤ} (hN₁ : N₁.det ≠ 0) :
    ∃ G : Matrix (Fin n) (Fin n) ℤ, IsGcld N₁ N₂ G := by
  have hrank : Module.finrank ℤ (latticeSumSubmodule N₁ N₂) = n := by
    refine finrank_eq_of_smul_mem (latticeSumSubmodule N₁ N₂) ⟨N₁.det, hN₁, fun v ↦ ?_⟩
    change N₁.det • v ∈ intLatticeSet N₁ + intLatticeSet N₂
    rw [Set.mem_add]
    exact ⟨N₁ *ᵥ (N₁.adjugate *ᵥ v), (mem_intLatticeSet_iff).mpr ⟨N₁.adjugate *ᵥ v, rfl⟩,
      0, zero_mem_intLatticeSet N₂, by
      rw [mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec, add_zero]⟩
  rcases exists_generating_matrix (latticeSumSubmodule N₁ N₂) with ⟨G, hGdet, hGlat⟩
  exact ⟨G, (isGcld_iff_intLatticeSet_eq N₁ N₂ G).mpr ⟨hGdet hrank, hGlat⟩⟩

/-- For $n > 0$ and nonsingular $\mathbf{G}$, the minimum nonzero lattice $\ell_\infty$-distance
satisfies $\lambda_{\mathcal{L}(\mathbf{G})} \ge 1$. -/
theorem one_le_minLatticeLinfDist (hn : 0 < n) {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.det ≠ 0) :
    1 ≤ minLatticeLinfDist G := by
  rw [minLatticeLinfDist_def]
  let S : Set ℝ := {r : ℝ | ∃ v ∈ intLatticeSet G, v ≠ 0 ∧ r = ‖intVecToReal v‖}
  have hne : S.Nonempty := by
    let e₀ : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
    refine ⟨‖intVecToReal (G *ᵥ e₀)‖, G *ᵥ e₀, (mem_intLatticeSet_iff).mpr ⟨e₀, rfl⟩, ?_, rfl⟩
    intro h0
    have he0 : e₀ = 0 :=
      Matrix.mulVec_injective_of_det_ne_zero hG (h0.trans (mulVec_zero G).symm)
    have h1 : e₀ ⟨0, hn⟩ = 1 := Pi.single_eq_same _ _
    rw [he0, Pi.zero_apply] at h1; exact zero_ne_one h1
  refine le_csInf hne ?_
  rintro r ⟨v, _, hv0, rfl⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have h1R : (1 : ℝ) ≤ ‖intVecToReal v i‖ := by
    rw [intVecToReal_apply, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  exact h1R.trans (norm_le_pi_norm (intVecToReal v) i)

/-- Distinct lattice vectors in $\mathcal{L}(\mathbf{G})$ are separated in $\ell_\infty$-norm
by at least $\lambda_{\mathcal{L}(\mathbf{G})}$. -/
theorem dist_ge_minLatticeLinfDist_of_ne {G : Matrix (Fin n) (Fin n) ℤ}
    {u v : Fin n → ℤ} (hu : u ∈ intLatticeSet G) (hv : v ∈ intLatticeSet G) (huv : u ≠ v) :
    minLatticeLinfDist G ≤ ‖intVecToReal u - intVecToReal v‖ := by
  rw [minLatticeLinfDist_def, ← intVecToReal_sub]
  refine csInf_le ⟨0, ?_⟩ ⟨u - v, sub_mem_intLatticeSet hu hv, sub_ne_zero.mpr huv, rfl⟩
  rintro r ⟨w, _, _, rfl⟩; exact norm_nonneg _

end LatticeDivisibility

section TwoModulusMDCRT

variable {n : ℕ}

private theorem exact_mdcrt_unique_pair {N₁ N₂ Rf : Matrix (Fin n) (Fin n) ℤ}
    (hRf : IsLcrm N₁ N₂ Rf) {f₁ f₂ r₁ r₂ : Fin n → ℤ}
    (hf₁ : f₁ ∈ fpdIntSet Rf) (hf₂ : f₂ ∈ fpdIntSet Rf)
    (h11 : MatrixCongruent N₁ f₁ r₁) (h21 : MatrixCongruent N₂ f₁ r₂)
    (h12 : MatrixCongruent N₁ f₂ r₁) (h22 : MatrixCongruent N₂ f₂ r₂) :
    f₁ = f₂ := by
  have hc1 := matrixCongruent_trans h11 (matrixCongruent_symm h12)
  have hc2 := matrixCongruent_trans h21 (matrixCongruent_symm h22)
  rw [matrixCongruent_def] at hc1 hc2
  have hmem : f₁ - f₂ ∈ intLatticeSet Rf := by
    rw [((isLcrm_iff_intLatticeSet_eq N₁ N₂ Rf).mp hRf).2, Set.mem_inter_iff,
      mem_intLatticeSet_iff, mem_intLatticeSet_iff]
    exact ⟨hc1, hc2⟩
  rw [isLcrm_def] at hRf
  exact fpdIntSet_eq_of_matrixCongruent hRf.1 hf₁ hf₂
    ((matrixCongruent_def Rf f₁ f₂).mpr ((mem_intLatticeSet_iff).mp hmem))

/-- Exact two-modulus MD-CRT uniqueness: if $\mathbf{f}_1, \mathbf{f}_2 \in
\mathcal{N}(\mathbf{R}_f)$ have the same remainders $\mathbf{r}_1 \pmod{\mathbf{N}_1}$ and
$\mathbf{r}_2 \pmod{\mathbf{N}_2}$, then $\mathbf{f}_1 = \mathbf{f}_2$. -/
theorem exact_mdcrt_unique {N₁ N₂ Rf : Matrix (Fin n) (Fin n) ℤ}
    (hRf : IsLcrm N₁ N₂ Rf) {f₁ f₂ r₁ r₂ : Fin n → ℤ}
    (hf₁ : f₁ ∈ fpdIntSet Rf) (hf₂ : f₂ ∈ fpdIntSet Rf)
    (h11 : MatrixCongruent N₁ f₁ r₁) (h21 : MatrixCongruent N₂ f₁ r₂)
    (h12 : MatrixCongruent N₁ f₂ r₁) (h22 : MatrixCongruent N₂ f₂ r₂) :
    f₁ = f₂ :=
  exact_mdcrt_unique_pair hRf hf₁ hf₂ h11 h21 h12 h22

private theorem diff_mem_gcld_lattice {N₁ N₂ Gf : Matrix (Fin n) (Fin n) ℤ}
    (hG : IsGcld N₁ N₂ Gf) {f r₁ r₂ : Fin n → ℤ}
    (h1 : MatrixCongruent N₁ f r₁) (h2 : MatrixCongruent N₂ f r₂) :
    r₂ - r₁ ∈ intLatticeSet Gf := by
  rw [((isGcld_iff_intLatticeSet_eq N₁ N₂ Gf).mp hG).2, Set.mem_add]
  have h2' := matrixCongruent_symm h2
  rw [matrixCongruent_def] at h1 h2'
  rcases h1 with ⟨m₁, hm₁⟩; rcases h2' with ⟨m₂, hm₂⟩
  exact ⟨f - r₁, (mem_intLatticeSet_iff).mpr ⟨m₁, hm₁⟩,
    r₂ - f, (mem_intLatticeSet_iff).mpr ⟨m₂, hm₂⟩, by abel⟩

private theorem bezout_decode_spec {N₁ N₂ Rf Gf : Matrix (Fin n) (Fin n) ℤ}
    (hRf : IsLcrm N₁ N₂ Rf) (hG : IsGcld N₁ N₂ Gf) (r₁ u : Fin n → ℤ)
    (hu : u ∈ intLatticeSet Gf) :
    let P₁ := Classical.choose (exists_bezout_of_isGcld hG)
    let c := Classical.choose ((mem_intLatticeSet_iff).mp hu)
    let f' := fpdRemainder Rf (r₁ + N₁ *ᵥ (P₁ *ᵥ c))
    f' ∈ fpdIntSet Rf ∧ MatrixCongruent N₁ f' r₁ ∧ MatrixCongruent N₂ f' (r₁ + u) := by
  dsimp only
  set P₁ := Classical.choose (exists_bezout_of_isGcld hG)
  set P₂ := Classical.choose (Classical.choose_spec (exists_bezout_of_isGcld hG))
  have hbez := Classical.choose_spec (Classical.choose_spec (exists_bezout_of_isGcld hG))
  set c := Classical.choose ((mem_intLatticeSet_iff).mp hu)
  have hc := Classical.choose_spec ((mem_intLatticeSet_iff).mp hu)
  rw [isLcrm_def] at hRf
  rcases hRf with ⟨hRdet, hRN₁, hRN₂, _⟩
  rw [leftMatrixDvd_def] at hRN₁ hRN₂
  rcases hRN₁ with ⟨Q₁, hRQ₁⟩; rcases hRN₂ with ⟨Q₂, hRQ₂⟩
  set f₀ := r₁ + N₁ *ᵥ (P₁ *ᵥ c)
  have hrem_cong := matrixCongruent_symm (fpdRemainder_congruent Rf f₀)
  rw [matrixCongruent_def] at hrem_cong
  rcases hrem_cong with ⟨m, hm⟩
  have hrem1 : MatrixCongruent N₁ (fpdRemainder Rf f₀) f₀ :=
    (matrixCongruent_def _ _ _).mpr ⟨Q₁ *ᵥ m, by rw [hm, hRQ₁, mulVec_mulVec]⟩
  have hrem2 : MatrixCongruent N₂ (fpdRemainder Rf f₀) f₀ :=
    (matrixCongruent_def _ _ _).mpr ⟨Q₂ *ᵥ m, by rw [hm, hRQ₂, mulVec_mulVec]⟩
  have hf0_1 : MatrixCongruent N₁ f₀ r₁ :=
    (matrixCongruent_def _ _ _).mpr ⟨P₁ *ᵥ c, by simp only [f₀, add_sub_cancel_left]⟩
  have hf0_2 : MatrixCongruent N₂ f₀ (r₁ + u) :=
    (matrixCongruent_def _ _ _).mpr ⟨-(P₂ *ᵥ c), by
      have hu_eq : u = N₁ *ᵥ (P₁ *ᵥ c) + N₂ *ᵥ (P₂ *ᵥ c) := by
        change u = Gf *ᵥ c at hc
        rw [hc, hbez, add_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [f₀, hu_eq, mulVec_neg]; abel⟩
  exact ⟨fpdRemainder_mem hRdet f₀, matrixCongruent_trans hrem1 hf0_1,
    matrixCongruent_trans hrem2 hf0_2⟩

/-- Constructive exact two-modulus MD-CRT decoder reconstructing $\mathbf{f} \in
\mathcal{N}(\mathbf{R}_f)$ from its remainders $\mathbf{r}_1 \pmod{\mathbf{N}_1}$ and
$\mathbf{r}_2 \pmod{\mathbf{N}_2}$. -/
@[nolint defsWithUnderscore]
noncomputable def exactMdcrtDecode (N₁ N₂ Rf : Matrix (Fin n) (Fin n) ℤ)
    (r₁ r₂ : Fin n → ℤ) : Fin n → ℤ := by
  classical
  exact if hG : ∃ Gf, IsGcld N₁ N₂ Gf then
    if hu : r₂ - r₁ ∈ intLatticeSet (Classical.choose hG) then
      let P₁ := Classical.choose (exists_bezout_of_isGcld (Classical.choose_spec hG))
      let c := Classical.choose ((mem_intLatticeSet_iff).mp hu)
      fpdRemainder Rf (r₁ + N₁ *ᵥ (P₁ *ᵥ c))
    else 0
  else 0

/-- Definitional unfolding of `exactMdcrtDecode`. -/
theorem exactMdcrtDecode_def (N₁ N₂ Rf : Matrix (Fin n) (Fin n) ℤ)
    (r₁ r₂ : Fin n → ℤ) :
    exactMdcrtDecode N₁ N₂ Rf r₁ r₂ =
      @dite _ (∃ Gf, IsGcld N₁ N₂ Gf) (Classical.propDecidable _)
        (fun hG ↦ @dite _ (r₂ - r₁ ∈ intLatticeSet (Classical.choose hG))
          (Classical.propDecidable _)
          (fun hu ↦ fpdRemainder Rf (r₁ + N₁ *ᵥ
            (Classical.choose (exists_bezout_of_isGcld (Classical.choose_spec hG)) *ᵥ
              Classical.choose ((mem_intLatticeSet_iff).mp hu))))
          (fun _ ↦ 0))
        (fun _ ↦ 0) := by
  rfl

/-- Exact recovery guarantee for `exactMdcrtDecode` on $\mathcal{N}(\mathbf{R}_f)$. -/
theorem exactMdcrtDecode_eq {N₁ N₂ Rf : Matrix (Fin n) (Fin n) ℤ}
    (hRf : IsLcrm N₁ N₂ Rf) {f r₁ r₂ : Fin n → ℤ}
    (hf : f ∈ fpdIntSet Rf)
    (h1 : MatrixCongruent N₁ f r₁) (h2 : MatrixCongruent N₂ f r₂) :
    exactMdcrtDecode N₁ N₂ Rf r₁ r₂ = f := by
  have hN₁ : N₁.det ≠ 0 := by
    rw [isLcrm_def] at hRf; rcases hRf with ⟨hRdet, hRN₁, _⟩
    rw [leftMatrixDvd_def] at hRN₁; rcases hRN₁ with ⟨Q₁, hRQ₁⟩
    exact fun h0 ↦ hRdet (by rw [hRQ₁, Matrix.det_mul, h0, zero_mul])
  have hexG : ∃ Gf, IsGcld N₁ N₂ Gf := exists_isGcld hN₁
  set Gf := Classical.choose hexG
  have hG : IsGcld N₁ N₂ Gf := Classical.choose_spec hexG
  have hu : r₂ - r₁ ∈ intLatticeSet Gf := diff_mem_gcld_lattice hG h1 h2
  have hdec : exactMdcrtDecode N₁ N₂ Rf r₁ r₂ = fpdRemainder Rf (r₁ + N₁ *ᵥ
      (Classical.choose (exists_bezout_of_isGcld hG) *ᵥ
        Classical.choose ((mem_intLatticeSet_iff).mp hu))) := by
    unfold exactMdcrtDecode; rw [dite_eq_left hexG]; dsimp only; rw [dite_eq_left hu]
  rw [hdec]
  rcases bezout_decode_spec hRf hG r₁ (r₂ - r₁) hu with ⟨hmem', hc1', hc2'⟩
  rw [add_sub_cancel r₁ r₂] at hc2'
  exact exact_mdcrt_unique_pair hRf hmem' hf hc1' hc2' h1 h2

/-- Constructive robust two-modulus MD-CRT decoder recovering $\mathbf{f}^{\mathrm{int}}$ from
perturbed remainders $\tilde{\mathbf{r}}_1, \tilde{\mathbf{r}}_2$ by nearest-lattice-point
disambiguation in $\mathcal{L}(\mathbf{G}_f)$. -/
@[nolint defsWithUnderscore]
noncomputable def robustMdcrtDecode (N₁ N₂ Rf Gf : Matrix (Fin n) (Fin n) ℤ)
    (r₁ r₂ : Fin n → ℤ) : Fin n → ℤ := by
  classical
  exact if hG : IsGcld N₁ N₂ Gf then
    if hnear : ∃ u ∈ intLatticeSet Gf,
        ‖intVecToReal (r₂ - r₁) - intVecToReal u‖ < minLatticeLinfDist Gf / 2 then
      let P₁ := Classical.choose (exists_bezout_of_isGcld hG)
      let c := Classical.choose ((mem_intLatticeSet_iff).mp (Classical.choose_spec hnear).1)
      fpdRemainder Rf (r₁ + N₁ *ᵥ (P₁ *ᵥ c))
    else 0
  else 0

/-- Definitional unfolding of `robustMdcrtDecode`. -/
theorem robustMdcrtDecode_def (N₁ N₂ Rf Gf : Matrix (Fin n) (Fin n) ℤ)
    (r₁ r₂ : Fin n → ℤ) :
    robustMdcrtDecode N₁ N₂ Rf Gf r₁ r₂ =
      @dite _ (IsGcld N₁ N₂ Gf) (Classical.propDecidable _)
        (fun hG ↦ @dite _ (∃ u ∈ intLatticeSet Gf,
            ‖intVecToReal (r₂ - r₁) - intVecToReal u‖ < minLatticeLinfDist Gf / 2)
          (Classical.propDecidable _)
          (fun hnear ↦ fpdRemainder Rf (r₁ + N₁ *ᵥ
            (Classical.choose (exists_bezout_of_isGcld hG) *ᵥ
              Classical.choose ((mem_intLatticeSet_iff).mp (Classical.choose_spec hnear).1))))
          (fun _ ↦ 0))
        (fun _ ↦ 0) := by
  rfl

/-- Robust two-modulus MD-CRT recovery theorem: when $\mathbf{f}^{\mathrm{int}} \in
\mathcal{N}(\mathbf{R}_f)$, $\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty <
\lambda_{\mathcal{L}(\mathbf{G}_f)}/4$, and $\mathbf{f}^{\mathrm{int}} + \Delta\mathbf{r}_1 \in
\mathcal{N}(\mathbf{R}_f)$, the decoded estimate satisfies
$\|\hat{\mathbf{f}}^{\mathrm{int}} - \mathbf{f}^{\mathrm{int}}\|_\infty \le
\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty$. -/
theorem robust_mdcrt_recovery {N₁ N₂ Rf Gf : Matrix (Fin n) (Fin n) ℤ}
    (hRf : IsLcrm N₁ N₂ Rf) (hGf : IsGcld N₁ N₂ Gf)
    {fInt r₁ r₂ dr₁ dr₂ : Fin n → ℤ}
    (hfInt : fInt ∈ fpdIntSet Rf)
    (h1 : MatrixCongruent N₁ fInt r₁) (h2 : MatrixCongruent N₂ fInt r₂)
    (hnoise : max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ < minLatticeLinfDist Gf / 4)
    (hnowrap : fInt + dr₁ ∈ fpdIntSet Rf) :
    ‖intVecToReal (robustMdcrtDecode N₁ N₂ Rf Gf (r₁ + dr₁) (r₂ + dr₂)) -
        intVecToReal fInt‖ ≤
      max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ := by
  let _ := hfInt
  have hu_mem : r₂ - r₁ ∈ intLatticeSet Gf := diff_mem_gcld_lattice hGf h1 h2
  set w : Fin n → ℤ := (r₂ + dr₂) - (r₁ + dr₁)
  have hw_dist : ‖intVecToReal w - intVecToReal (r₂ - r₁)‖ < minLatticeLinfDist Gf / 2 := by
    have hw_diff : w - (r₂ - r₁) = dr₂ - dr₁ := by simp only [w]; abel
    rw [← intVecToReal_sub, hw_diff, intVecToReal_sub]
    have hle1 : ‖intVecToReal dr₁‖ ≤ max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ := le_max_left _ _
    have hle2 : ‖intVecToReal dr₂‖ ≤ max ‖intVecToReal dr₁‖ ‖intVecToReal dr₂‖ := le_max_right _ _
    have htri := norm_sub_le (intVecToReal dr₂) (intVecToReal dr₁)
    linarith
  have hex : ∃ u ∈ intLatticeSet Gf,
      ‖intVecToReal w - intVecToReal u‖ < minLatticeLinfDist Gf / 2 := ⟨r₂ - r₁, hu_mem, hw_dist⟩
  have hspec := Classical.choose_spec hex
  have hu_near : Classical.choose hex = r₂ - r₁ := by
    by_contra hne
    have hge := dist_ge_minLatticeLinfDist_of_ne hspec.1 hu_mem hne
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (intVecToReal (Classical.choose hex)) (intVecToReal w) (intVecToReal (r₂ - r₁))
    rw [norm_sub_rev (intVecToReal (Classical.choose hex)) (intVecToReal w)] at htri
    linarith [hspec.2]
  have hdec : robustMdcrtDecode N₁ N₂ Rf Gf (r₁ + dr₁) (r₂ + dr₂) =
      fpdRemainder Rf ((r₁ + dr₁) + N₁ *ᵥ
        (Classical.choose (exists_bezout_of_isGcld hGf) *ᵥ
          Classical.choose ((mem_intLatticeSet_iff).mp hspec.1))) := by
    unfold robustMdcrtDecode; rw [dite_eq_left hGf]; dsimp only; rw [dite_eq_left hex]
  rw [hdec]
  rcases bezout_decode_spec hRf hGf (r₁ + dr₁) (Classical.choose hex) hspec.1 with
    ⟨hmem', hc1', hc2'⟩
  have hr_eq : (r₁ + dr₁) + Classical.choose hex = r₂ + dr₁ := by rw [hu_near]; abel
  rw [hr_eq] at hc2'
  have hc1_shift : MatrixCongruent N₁ (fInt + dr₁) (r₁ + dr₁) := by
    rw [matrixCongruent_def] at h1 ⊢; rcases h1 with ⟨m₁, hm₁⟩
    exact ⟨m₁, by convert hm₁ using 1; abel⟩
  have hc2_shift : MatrixCongruent N₂ (fInt + dr₁) (r₂ + dr₁) := by
    rw [matrixCongruent_def] at h2 ⊢; rcases h2 with ⟨m₂, hm₂⟩
    exact ⟨m₂, by convert hm₂ using 1; abel⟩
  have hrec : fpdRemainder Rf ((r₁ + dr₁) + N₁ *ᵥ
      (Classical.choose (exists_bezout_of_isGcld hGf) *ᵥ
        Classical.choose ((mem_intLatticeSet_iff).mp hspec.1))) = fInt + dr₁ :=
    exact_mdcrt_unique_pair hRf hmem' hnowrap hc1' hc2' hc1_shift hc2_shift
  rw [hrec, intVecToReal_add, add_sub_cancel_left]
  exact le_max_left _ _

end TwoModulusMDCRT

end Papers.arxiv_2606_14911
