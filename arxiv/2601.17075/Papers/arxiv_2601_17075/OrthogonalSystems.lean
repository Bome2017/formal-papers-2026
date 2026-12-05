module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17075.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur Orthogonality and Parameterized Orthogonal Systems

Proves Observation 3 (every system of imprimitivity of an irreducible unitary subgroup of
$\mathrm{GL}_2(K)$ for $K \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$ is an orthogonal system),
constructs the parameterized orthogonal systems $\{(1, q), (-\overline{q}, 1)\}$ and their
self-adjoint unitary change-of-basis matrices $U_q$ (Eq. `Uqdefn`), and characterizes matrices
preserving the standard orthogonal system $(1, 0)$ as monomial matrices.

## Main declarations

* `quatInner_self_eq_zero_iff_real`, `quatInner_self_eq_zero_iff_complex`,
  `quatInner_self_eq_zero_iff_quat`: positive-definiteness of `quatInner`.
* `isOrthogonalSystem_of_isIrreducible_unitary_quat`,
  `isOrthogonalSystem_of_isIrreducible_unitary_complex`,
  `isOrthogonalSystem_of_isIrreducible_unitary_real`: Observation 3 (Schur orthogonality).
* `orthSystem`, `isOrthogonalSystem_orthSystem`, `isOrthogonalSystem_orthSystem_quat`,
  `isOrthogonalSystem_orthSystem_complex`, `isOrthogonalSystem_orthSystem_real`: parameterized
  orthogonal systems `(1, q)`.
* `orthBasisMat`, `orthBasisUnit`, `image_orthBasisUnit_orthSystem_zero`: self-adjoint unitary
  change-of-basis matrix $U_q$ mapping `(1, 0)` onto `orthSystem q`.
* `IsMonomialMatrix`, `preserves_orthSystem_zero_iff_isMonomialMatrix`,
  `isMonomialMatrix_of_unitary_iff`: monomial matrix characterization.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 1 (Observation 3): orthogonality of systems of imprimitivity for irreducible unitary
    subgroups.
  - Section 2: parameterized orthogonal systems $(1, q)$, unitary matrix $U_q$,
    and monomial matrices.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2601_17075

/-! ### 1. Positive-Definiteness and Schur's Orthogonality Theorem (Observation 3) -/

section SchurOrthogonality

/-- Positive-definiteness of `quatInner` on `ℝ^2`. -/
theorem quatInner_self_eq_zero_iff_real {v : Fin 2 → ℝ} : quatInner v v = 0 ↔ v = 0 := by
  simp only [quatInner_apply, star_trivial]
  constructor
  · intro h
    have h0 : v 0 = 0 := by nlinarith
    have h1 : v 1 = 0 := by nlinarith
    exact vec2_ext h0 h1
  · rintro rfl; simp

/-- Positive-definiteness of `quatInner` on `ℂ^2`. -/
theorem quatInner_self_eq_zero_iff_complex {v : Fin 2 → ℂ} : quatInner v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hmul (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [quatInner_apply, hmul, hmul] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have h0 : Complex.normSq (v 0) = 0 := by
      linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)]
    have h1 : Complex.normSq (v 1) = 0 := by linarith
    exact vec2_ext (Complex.normSq_eq_zero.mp h0) (Complex.normSq_eq_zero.mp h1)
  · rintro rfl; simp

/-- Positive-definiteness of `quatInner` on `ℍ[ℝ]^2`. -/
theorem quatInner_self_eq_zero_iff_quat {v : Fin 2 → ℍ[ℝ]} : quatInner v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [quatInner_apply, Quaternion.star_mul_self, Quaternion.star_mul_self] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_zero] at hre
    have h0 : Quaternion.normSq (v 0) = 0 := by
      linarith [Quaternion.normSq_nonneg (a := v 0), Quaternion.normSq_nonneg (a := v 1)]
    have h1 : Quaternion.normSq (v 1) = 0 := by linarith
    exact vec2_ext (Quaternion.normSq_eq_zero.mp h0) (Quaternion.normSq_eq_zero.mp h1)
  · rintro rfl; simp

/-- Generic $2 \times 2$ Schur orthogonality lemma for any real star division algebra `K`
(`ℝ`, `ℂ`, or `ℍ[ℝ]`) where self-adjoint elements are central real scalars and `star x * x` is a
nonnegative real scalar vanishing only at `0`. -/
private lemma isOrthogonalSystem_of_isIrreducible_unitary_aux
    {K : Type*} [DivisionRing K] [StarRing K] [Algebra ℝ K]
    (hself_adj : ∀ x : K, star x = x → ∃ r : ℝ, x = algebraMap ℝ K r)
    (hnorm : ∀ x : K, ∃ r : ℝ, 0 ≤ r ∧ star x * x = algebraMap ℝ K r ∧ (r = 0 ↔ x = 0))
    {G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ}
    (hunit : IsUnitarySubgroup G) (hirred : IsIrreducible G)
    {S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))} (hS : IsImprimitivitySystem G S) :
    IsOrthogonalSystem K S := by
  rcases hS.1 with ⟨V₁, V₂, hV₁, hV₂, hcompl, rfl⟩
  let e := Submodule.prodEquivOfIsCompl V₁ V₂ hcompl
  let pLin : (Fin 2 → K) →ₗ[Kᵐᵒᵖ] (Fin 2 → K) :=
    V₁.subtype.comp ((LinearMap.fst Kᵐᵒᵖ V₁ V₂).comp e.symm.toLinearMap)
  let qLin : (Fin 2 → K) →ₗ[Kᵐᵒᵖ] (Fin 2 → K) := LinearMap.id - pLin
  have hp_v1 : ∀ v ∈ V₁, pLin v = v := fun v hv ↦ by
    have he : e (⟨v, hv⟩, 0) = v := by simp [e]
    have hsym : e.symm v = (⟨v, hv⟩, 0) := e.injective (by simp [he])
    simp [pLin, hsym]
  have hp_v2 : ∀ v ∈ V₂, pLin v = 0 := fun v hv ↦ by
    have he : e (0, ⟨v, hv⟩) = v := by simp [e]
    have hsym : e.symm v = (0, ⟨v, hv⟩) := e.injective (by simp [he])
    simp [pLin, hsym]
  have hq_v1 : ∀ v ∈ V₁, qLin v = 0 := fun v hv ↦ by simp [qLin, hp_v1 v hv]
  have hq_v2 : ∀ v ∈ V₂, qLin v = v := fun v hv ↦ by simp [qLin, hp_v2 v hv]
  have toMat (L : (Fin 2 → K) →ₗ[Kᵐᵒᵖ] (Fin 2 → K)) :
      ∃ M : Matrix (Fin 2) (Fin 2) K, ∀ v, L v = M *ᵥ v := by
    refine ⟨mat2 (L ![1, 0] 0) (L ![0, 1] 0) (L ![1, 0] 1) (L ![0, 1] 1), fun v ↦ ?_⟩
    have hv : v = MulOpposite.op (v 0) • (![1, 0] : Fin 2 → K) +
        MulOpposite.op (v 1) • (![0, 1] : Fin 2 → K) :=
      vec2_ext (by simp) (by simp)
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    exact vec2_ext (by simp) (by simp)
  obtain ⟨P, hP⟩ := toMat pLin
  obtain ⟨Q, hQ⟩ := toMat qLin
  let M : Matrix (Fin 2) (Fin 2) K := Pᴴ * P + Qᴴ * Q
  have hcomm : ∀ g ∈ G, M * g.1 = g.1 * M := by
    intro g hg
    have hgU := hunit g hg
    have hfold (A B : Matrix (Fin 2) (Fin 2) K) (U : Submodule Kᵐᵒᵖ (Fin 2 → K)) :
        (U.map (mulVecRightLinear K B)).map (mulVecRightLinear K A) =
          U.map (mulVecRightLinear K (A * B)) := by
      rw [← Submodule.map_comp, mulVecRightLinear_mul]
    have hperm : (∀ v ∈ V₁, g.1 *ᵥ v ∈ V₁) ∧ (∀ v ∈ V₂, g.1 *ᵥ v ∈ V₂) ∨
        (∀ v ∈ V₁, g.1 *ᵥ v ∈ V₂) ∧ (∀ v ∈ V₂, g.1 *ᵥ v ∈ V₁) := by
      have hm1 := hS.2 g hg V₁ (Set.mem_insert _ _)
      have hm2 := hS.2 g hg V₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hne : V₁ ≠ V₂ := fun heq ↦ by subst heq; exact hV₁ (disjoint_self.mp hcompl.disjoint)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
      have hinj : ∀ U₁ U₂ : Submodule Kᵐᵒᵖ (Fin 2 → K),
          U₁.map (mulVecRightLinear K g.1) = U₂.map (mulVecRightLinear K g.1) → U₁ = U₂ := by
        intro U₁ U₂ h
        have h' := congrArg (Submodule.map (mulVecRightLinear K g⁻¹.1)) h
        simpa only [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using h'
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exact absurd (hinj V₁ V₂ (h11.trans h21.symm)) hne
      · left; exact ⟨fun v hv ↦ h11 ▸ ⟨v, hv, rfl⟩, fun v hv ↦ h22 ▸ ⟨v, hv, rfl⟩⟩
      · right; exact ⟨fun v hv ↦ h12 ▸ ⟨v, hv, rfl⟩, fun v hv ↦ h21 ▸ ⟨v, hv, rfl⟩⟩
      · exact absurd (hinj V₁ V₂ (h12.trans h22.symm)) hne
    have hMatEq (A B : Matrix (Fin 2) (Fin 2) K)
        (h1 : ∀ v ∈ V₁, A *ᵥ v = B *ᵥ v) (h2 : ∀ v ∈ V₂, A *ᵥ v = B *ᵥ v) : A = B := by
      have hall : ∀ v : Fin 2 → K, A *ᵥ v = B *ᵥ v := fun v ↦ by
        rcases heq : e.symm v with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
        have hv : v₁ + v₂ = v := by
          have h := e.apply_symm_apply v
          rw [heq] at h
          exact h
        rw [← hv, Matrix.mulVec_add, Matrix.mulVec_add, h1 v₁ hv₁, h2 v₂ hv₂]
      refine mat2_ext ?_ ?_ ?_ ?_
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hall ![1, 0]) 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hall ![0, 1]) 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hall ![1, 0]) 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hall ![0, 1]) 1
    have hPQ : (P * g.1 = g.1 * P ∧ Q * g.1 = g.1 * Q) ∨
        (P * g.1 = g.1 * Q ∧ Q * g.1 = g.1 * P) := by
      rcases hperm with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · left; refine ⟨hMatEq _ _ (fun v hv ↦ ?_) (fun v hv ↦ ?_),
            hMatEq _ _ (fun v hv ↦ ?_) (fun v hv ↦ ?_)⟩
        · simp only [← Matrix.mulVec_mulVec, ← hP, hp_v1 _ (h11 v hv), hp_v1 v hv]
        · simp only [← Matrix.mulVec_mulVec, ← hP, hp_v2 _ (h22 v hv), hp_v2 v hv,
            Matrix.mulVec_zero]
        · simp only [← Matrix.mulVec_mulVec, ← hQ, hq_v1 _ (h11 v hv), hq_v1 v hv,
            Matrix.mulVec_zero]
        · simp only [← Matrix.mulVec_mulVec, ← hQ, hq_v2 _ (h22 v hv), hq_v2 v hv]
      · right; refine ⟨hMatEq _ _ (fun v hv ↦ ?_) (fun v hv ↦ ?_),
            hMatEq _ _ (fun v hv ↦ ?_) (fun v hv ↦ ?_)⟩
        · simp only [← Matrix.mulVec_mulVec, ← hP, ← hQ, hp_v2 _ (h12 v hv), hq_v1 v hv,
            Matrix.mulVec_zero]
        · simp only [← Matrix.mulVec_mulVec, ← hP, ← hQ, hp_v1 _ (h21 v hv), hq_v2 v hv]
        · simp only [← Matrix.mulVec_mulVec, ← hQ, ← hP, hq_v2 _ (h12 v hv), hp_v1 v hv]
        · simp only [← Matrix.mulVec_mulVec, ← hQ, ← hP, hq_v1 _ (h21 v hv), hp_v2 v hv,
            Matrix.mulVec_zero]
    have hconj_eq (X Y : Matrix (Fin 2) (Fin 2) K) (hXY : X * g.1 = g.1 * Y) :
        Xᴴ * X * g.1 = g.1 * (Yᴴ * Y) := by
      have hX : X = g.1 * Y * g.1ᴴ := by
        calc X = X * (g.1 * g.1ᴴ) := by rw [unitary_mul_conjTranspose hgU, Matrix.mul_one]
          _ = (X * g.1) * g.1ᴴ := by rw [Matrix.mul_assoc]
          _ = g.1 * Y * g.1ᴴ := by rw [hXY]
      calc Xᴴ * X * g.1 = (g.1 * Y * g.1ᴴ)ᴴ * (g.1 * Y * g.1ᴴ) * g.1 := by rw [hX]
        _ = (g.1 * Yᴴ * g.1ᴴ) * (g.1 * Y * g.1ᴴ) * g.1 := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = g.1 * Yᴴ * (g.1ᴴ * g.1) * Y * (g.1ᴴ * g.1) := by simp [Matrix.mul_assoc]
        _ = g.1 * (Yᴴ * Y) := by rw [unitary_conjTranspose_mul hgU]; simp [Matrix.mul_assoc]
    rcases hPQ with ⟨hPP, hQQ⟩ | ⟨hPQ', hQP'⟩
    · simp only [M, Matrix.add_mul, Matrix.mul_add, hconj_eq P P hPP, hconj_eq Q Q hQQ]
    · simp only [M, Matrix.add_mul, Matrix.mul_add, hconj_eq P Q hPQ', hconj_eq Q P hQP', add_comm]
  have hM_herm : Mᴴ = M := by
    simp [M, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
  have h00_sa : star (M 0 0) = M 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM_herm 0) 0
  have h11_sa : star (M 1 1) = M 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM_herm 1) 1
  have h10_eq : M 1 0 = star (M 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hM_herm 1) 0).symm
  obtain ⟨a, ha⟩ := hself_adj (M 0 0) h00_sa
  obtain ⟨d, hd⟩ := hself_adj (M 1 1) h11_sa
  obtain ⟨bn, hbn_nonneg, hbn_eq, hbn_zero⟩ := hnorm (M 0 1)
  let lam : ℝ := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * bn)) / 2
  have hdisc : 0 ≤ (a - d) ^ 2 + 4 * bn := by nlinarith
  have hquad : (lam - a) * (lam - d) = bn := by
    have hsq := Real.sq_sqrt hdisc
    have : 4 * ((lam - a) * (lam - d)) = (Real.sqrt ((a - d) ^ 2 + 4 * bn)) ^ 2 - (a - d) ^ 2 := by
      dsimp only [lam]; ring
    linarith
  have hex_eig : ∃ v : Fin 2 → K, v ≠ 0 ∧ M *ᵥ v = algebraMap ℝ K lam • v := by
    by_cases hb : M 0 1 = 0
    · have hbn0 : bn = 0 := hbn_zero.mpr hb
      have hlam_cases : lam = a ∨ lam = d := by
        have hmul : (lam - a) * (lam - d) = 0 := by rw [hquad, hbn0]
        rcases mul_eq_zero.mp hmul with h1 | h2
        · left; linarith
        · right; linarith
      rcases hlam_cases with hlam | hlam
      · refine ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), vec2_ext ?_ ?_⟩
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hlam]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10_eq, hb]
      · refine ⟨![0, 1], fun h ↦ one_ne_zero (congr_fun h 1), vec2_ext ?_ ?_⟩
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd, hlam]
    · refine ⟨![M 0 1, algebraMap ℝ K (lam - a)], fun h ↦ hb (congr_fun h 0), vec2_ext ?_ ?_⟩
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, ha]
        rw [← Algebra.commutes (lam - a) (M 0 1), map_sub, sub_mul, add_sub_cancel]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, h10_eq, hd, hbn_eq]
        rw [← hquad, ← map_mul, ← map_mul, ← map_add]
        congr 1; ring
  let L : (Fin 2 → K) →ₗ[Kᵐᵒᵖ] (Fin 2 → K) :=
    mulVecRightLinear K (M - algebraMap ℝ K lam • (1 : Matrix (Fin 2) (Fin 2) K))
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    rcases hex_eig with ⟨v, hv0, hve⟩
    intro hbot
    have hvmem : v ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]; simp only [L, mulVecRightLinear_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hve, sub_self]
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hv0 hvmem
  have hker_inv : ∀ g ∈ G, (LinearMap.ker L).map (mulVecRightLinear K g.1) ≤ LinearMap.ker L := by
    rintro g hg _ ⟨v, hv, rfl⟩
    change L v = 0 at hv
    change L (mulVecRightLinear K g.1 v) = 0
    simp only [L, mulVecRightLinear_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv ⊢
    calc M *ᵥ (g.1 *ᵥ v) = (M * g.1) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (g.1 * M) *ᵥ v := by rw [hcomm g hg]
      _ = g.1 *ᵥ (M *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = g.1 *ᵥ (algebraMap ℝ K lam • v) := by rw [hv]
      _ = algebraMap ℝ K lam • (g.1 *ᵥ v) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          mul_add]
        congr 1 <;> rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
  have hker_top : LinearMap.ker L = ⊤ := (hirred _ hker_inv).resolve_left hker_ne
  have hM_eq : ∀ v : Fin 2 → K, M *ᵥ v = algebraMap ℝ K lam • v := fun v ↦ by
    have hv : v ∈ LinearMap.ker L := hker_top ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hv
    simp only [L, mulVecRightLinear_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  have hlam_ne : algebraMap ℝ K lam ≠ 0 := by
    obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₁
    have hinner : quatInner v₁ (M *ᵥ v₁) = quatInner v₁ v₁ := by
      have h1 : Pᴴ *ᵥ (P *ᵥ v₁) = Pᴴ *ᵥ v₁ := by rw [← hP, hp_v1 v₁ hv₁]
      have h2 : Qᴴ *ᵥ (Q *ᵥ v₁) = 0 := by rw [← hQ, hq_v1 v₁ hv₁, Matrix.mulVec_zero]
      calc quatInner v₁ (M *ᵥ v₁)
          = quatInner v₁ ((Pᴴ * P) *ᵥ v₁ + (Qᴴ * Q) *ᵥ v₁) := by
            simp only [M, Matrix.add_mulVec]
        _ = quatInner v₁ (Pᴴ *ᵥ (P *ᵥ v₁)) + quatInner v₁ (Qᴴ *ᵥ (Q *ᵥ v₁)) := by
            rw [quatInner_add_right, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = quatInner (P *ᵥ v₁) (P *ᵥ v₁) + quatInner (Q *ᵥ v₁) (Q *ᵥ v₁) := by
            rw [← quatInner_mulVec_left, ← quatInner_mulVec_left]
        _ = quatInner v₁ v₁ := by
            rw [← hP, ← hQ, hp_v1 v₁ hv₁, hq_v1 v₁ hv₁, quatInner_zero_left, add_zero]
    rw [hM_eq v₁] at hinner
    have hsc : quatInner v₁ (algebraMap ℝ K lam • v₁) = algebraMap ℝ K lam * quatInner v₁ v₁ := by
      simp only [quatInner_apply, Pi.smul_apply, smul_eq_mul, mul_add]
      congr 1 <;> (rw [← mul_assoc, ← Algebra.commutes lam, mul_assoc])
    rw [hsc] at hinner
    intro h0; rw [h0, zero_mul] at hinner
    obtain ⟨r0, hr0, heq0, hz0⟩ := hnorm (v₁ 0)
    obtain ⟨r1, hr1, heq1, hz1⟩ := hnorm (v₁ 1)
    have hsum0 : algebraMap ℝ K (r0 + r1) = 0 := by
      rw [map_add, ← heq0, ← heq1]; exact hinner.symm
    have hr01 : r0 + r1 = 0 := (algebraMap ℝ K).injective (by rw [hsum0, map_zero])
    exact hv₁0 (vec2_ext (hz0.mp (by linarith)) (hz1.mp (by linarith)))
  refine ⟨V₁, V₂, hV₁, hV₂, hcompl, fun v₁ hv₁ v₂ hv₂ ↦ ?_, rfl⟩
  have h0 : quatInner v₁ (M *ᵥ v₂) = 0 := by
    calc quatInner v₁ (M *ᵥ v₂)
        = quatInner v₁ ((Pᴴ * P) *ᵥ v₂ + (Qᴴ * Q) *ᵥ v₂) := by
          simp only [M, Matrix.add_mulVec]
      _ = quatInner v₁ (Pᴴ *ᵥ (P *ᵥ v₂)) + quatInner v₁ (Qᴴ *ᵥ (Q *ᵥ v₂)) := by
          rw [quatInner_add_right, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = quatInner (P *ᵥ v₁) (P *ᵥ v₂) + quatInner (Q *ᵥ v₁) (Q *ᵥ v₂) := by
          rw [← quatInner_mulVec_left, ← quatInner_mulVec_left]
      _ = 0 := by
          simp_rw [← hP, ← hQ]
          rw [hp_v1 v₁ hv₁, hp_v2 v₂ hv₂, hq_v1 v₁ hv₁, hq_v2 v₂ hv₂,
            quatInner_zero_right, quatInner_zero_left, add_zero]
  rw [hM_eq v₂] at h0
  have hsc : quatInner v₁ (algebraMap ℝ K lam • v₂) = algebraMap ℝ K lam * quatInner v₁ v₂ := by
    simp only [quatInner_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    congr 1 <;> (rw [← mul_assoc, ← Algebra.commutes lam, mul_assoc])
  rw [hsc] at h0
  exact (mul_eq_zero.mp h0).resolve_left hlam_ne

/-- **Observation 3 ($\mathbb{H}$)**: Every system of imprimitivity of an irreducible unitary
subgroup of $\mathrm{GL}_2(\mathbb{H})$ is an orthogonal system. -/
theorem isOrthogonalSystem_of_isIrreducible_unitary_quat
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ}
    (hunit : IsUnitarySubgroup G) (hirred : IsIrreducible G)
    {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))} (hS : IsImprimitivitySystem G S) :
    IsOrthogonalSystem ℍ[ℝ] S :=
  isOrthogonalSystem_of_isIrreducible_unitary_aux
    (fun x hx ↦ ⟨x.re, by
      ext
      · simp
      · have h := congrArg QuaternionAlgebra.imI hx; simp at h; simp; linarith
      · have h := congrArg QuaternionAlgebra.imJ hx; simp at h; simp; linarith
      · have h := congrArg QuaternionAlgebra.imK hx; simp at h; simp; linarith⟩)
    (fun x ↦ ⟨Quaternion.normSq x, Quaternion.normSq_nonneg,
      by rw [Quaternion.star_mul_self]; rfl,
      ⟨fun h ↦ Quaternion.normSq_eq_zero.mp h, fun h ↦ by simp [h]⟩⟩)
    hunit hirred hS

/-- **Observation 3 ($\mathbb{C}$)**: Every system of imprimitivity of an irreducible unitary
subgroup of $\mathrm{GL}_2(\mathbb{C})$ is an orthogonal system. -/
theorem isOrthogonalSystem_of_isIrreducible_unitary_complex
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    (hunit : IsUnitarySubgroup G) (hirred : IsIrreducible G)
    {S : Set (Submodule ℂᵐᵒᵖ (Fin 2 → ℂ))} (hS : IsImprimitivitySystem G S) :
    IsOrthogonalSystem ℂ S :=
  isOrthogonalSystem_of_isIrreducible_unitary_aux
    (fun x hx ↦ ⟨x.re, by
      apply Complex.ext
      · simp
      · have h := congrArg Complex.im hx; simp at h; simp; linarith⟩)
    (fun x ↦ ⟨Complex.normSq x, Complex.normSq_nonneg x,
      by rw [mul_comm, Complex.star_def, Complex.mul_conj]; rfl,
      Complex.normSq_eq_zero⟩)
    hunit hirred hS

/-- **Observation 3 ($\mathbb{R}$)**: Every system of imprimitivity of an irreducible orthogonal
subgroup of $\mathrm{GL}_2(\mathbb{R})$ is an orthogonal system. -/
theorem isOrthogonalSystem_of_isIrreducible_unitary_real
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℝ)ˣ}
    (hunit : IsUnitarySubgroup G) (hirred : IsIrreducible G)
    {S : Set (Submodule ℝᵐᵒᵖ (Fin 2 → ℝ))} (hS : IsImprimitivitySystem G S) :
    IsOrthogonalSystem ℝ S :=
  isOrthogonalSystem_of_isIrreducible_unitary_aux
    (fun x _ ↦ ⟨x, rfl⟩)
    (fun x ↦ ⟨x * x, mul_self_nonneg x, by simp, mul_self_eq_zero⟩)
    hunit hirred hS

end SchurOrthogonality

/-! ### 2. Parameterized Orthogonal Systems $(1, q)$, Change of Basis $U_q$, and Monomial Matrices
-/

section OrthSystem

/-- The orthogonal system in $K^2$ determined by $(1, q)$ and $(-\overline{q}, 1)$. -/
def orthSystem {K : Type*} [DivisionRing K] [StarRing K] (q : K) :
    Set (Submodule Kᵐᵒᵖ (Fin 2 → K)) :=
  {Kᵐᵒᵖ ∙ (![1, q] : Fin 2 → K), Kᵐᵒᵖ ∙ (![-star q, 1] : Fin 2 → K)}

theorem orthSystem_def {K : Type*} [DivisionRing K] [StarRing K] (q : K) :
    orthSystem q = {Kᵐᵒᵖ ∙ (![1, q] : Fin 2 → K), Kᵐᵒᵖ ∙ (![-star q, 1] : Fin 2 → K)} := by rfl

/-- The standard orthogonal system `(1, 0)` is `{span e₀, span e₁}`. -/
theorem orthSystem_zero {K : Type*} [DivisionRing K] [StarRing K] :
    orthSystem (0 : K) =
      {Kᵐᵒᵖ ∙ (![1, 0] : Fin 2 → K), Kᵐᵒᵖ ∙ (![0, 1] : Fin 2 → K)} := by
  simp [orthSystem_def]

/-- `orthSystem q` is an orthogonal system whenever `1 + star q * q ≠ 0` and
`1 + q * star q ≠ 0`. -/
theorem isOrthogonalSystem_orthSystem {K : Type*} [DivisionRing K] [StarRing K] (q : K)
    (h1 : 1 + star q * q ≠ 0) (h2 : 1 + q * star q ≠ 0) :
    IsOrthogonalSystem K (orthSystem q) := by
  refine ⟨Kᵐᵒᵖ ∙ (![1, q] : Fin 2 → K), Kᵐᵒᵖ ∙ (![-star q, 1] : Fin 2 → K), ?_, ?_, ?_, ?_, rfl⟩
  · intro hbot
    have hmem : (![1, q] : Fin 2 → K) ∈ (⊥ : Submodule Kᵐᵒᵖ (Fin 2 → K)) :=
      hbot ▸ Submodule.mem_span_singleton_self _
    exact one_ne_zero (congr_fun ((Submodule.mem_bot _).mp hmem) 0)
  · intro hbot
    have hmem : (![-star q, 1] : Fin 2 → K) ∈ (⊥ : Submodule Kᵐᵒᵖ (Fin 2 → K)) :=
      hbot ▸ Submodule.mem_span_singleton_self _
    exact one_ne_zero (congr_fun ((Submodule.mem_bot _).mp hmem) 1)
  · refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨c₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx2 with ⟨c₂, hEq⟩
      have h0 : -star q * MulOpposite.unop c₂ = MulOpposite.unop c₁ := by
        simpa using congr_fun hEq 0
      have h1' : MulOpposite.unop c₂ = q * MulOpposite.unop c₁ := by
        simpa using congr_fun hEq 1
      have hc : (1 + q * star q) * MulOpposite.unop c₂ = 0 := by
        calc (1 + q * star q) * MulOpposite.unop c₂
            = MulOpposite.unop c₂ - q * (-star q * MulOpposite.unop c₂) := by
              rw [add_mul, one_mul, mul_assoc, neg_mul, mul_neg, sub_neg_eq_add]
          _ = MulOpposite.unop c₂ - q * MulOpposite.unop c₁ := by rw [h0]
          _ = 0 := by rw [h1', sub_self]
      have hc2 : MulOpposite.unop c₂ = 0 := (mul_eq_zero.mp hc).resolve_left h2
      have hc1 : MulOpposite.unop c₁ = 0 := by rw [← h0, hc2, mul_zero]
      have : c₁ = 0 := MulOpposite.unop_injective hc1
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      let α : K := (1 + star q * q)⁻¹ * (v 0 + star q * v 1)
      let β : K := (1 + q * star q)⁻¹ * (-q * v 0 + v 1)
      have hdecomp : MulOpposite.op α • (![1, q] : Fin 2 → K) +
          MulOpposite.op β • (![-star q, 1] : Fin 2 → K) = v := by
        have hcomm_inv : star q * (1 + q * star q)⁻¹ = (1 + star q * q)⁻¹ * star q := by
          apply mul_left_cancel₀ h1
          apply mul_right_cancel₀ h2
          calc (1 + star q * q) * (star q * (1 + q * star q)⁻¹) * (1 + q * star q)
              = (1 + star q * q) * star q * ((1 + q * star q)⁻¹ * (1 + q * star q)) := by
                simp [mul_assoc]
            _ = (star q + star q * q * star q) := by
                rw [inv_mul_cancel₀ h2, mul_one, add_mul, one_mul]
            _ = star q * (1 + q * star q) := by rw [mul_add, mul_one, mul_assoc]
            _ = ((1 + star q * q) * (1 + star q * q)⁻¹) * star q * (1 + q * star q) := by
                rw [mul_inv_cancel₀ h1, one_mul]
            _ = (1 + star q * q) * ((1 + star q * q)⁻¹ * star q) * (1 + q * star q) := by
                simp [mul_assoc]
        have hcomm_inv' : q * (1 + star q * q)⁻¹ = (1 + q * star q)⁻¹ * q := by
          apply mul_left_cancel₀ h2
          apply mul_right_cancel₀ h1
          calc (1 + q * star q) * (q * (1 + star q * q)⁻¹) * (1 + star q * q)
              = (1 + q * star q) * q * ((1 + star q * q)⁻¹ * (1 + star q * q)) := by
                simp [mul_assoc]
            _ = q + q * star q * q := by
                rw [inv_mul_cancel₀ h1, mul_one, add_mul, one_mul]
            _ = q * (1 + star q * q) := by rw [mul_add, mul_one, mul_assoc]
            _ = ((1 + q * star q) * (1 + q * star q)⁻¹) * q * (1 + star q * q) := by
                rw [mul_inv_cancel₀ h2, one_mul]
            _ = (1 + q * star q) * ((1 + q * star q)⁻¹ * q) * (1 + star q * q) := by
                simp [mul_assoc]
        refine vec2_ext ?_ ?_
        · simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, α, β]
          calc (1 + star q * q)⁻¹ * (v 0 + star q * v 1) +
                -star q * ((1 + q * star q)⁻¹ * (-q * v 0 + v 1))
              = (1 + star q * q)⁻¹ * (v 0 + star q * v 1) -
                  (star q * (1 + q * star q)⁻¹) * (-q * v 0 + v 1) := by
                rw [neg_mul, ← mul_assoc, sub_eq_add_neg]
            _ = (1 + star q * q)⁻¹ * (v 0 + star q * v 1) -
                  (1 + star q * q)⁻¹ * (star q * (-q * v 0 + v 1)) := by
                rw [hcomm_inv, mul_assoc]
            _ = (1 + star q * q)⁻¹ * ((1 + star q * q) * v 0) := by
                rw [← mul_sub]; congr 1
                simp only [mul_add, add_mul, one_mul, mul_assoc, neg_mul, mul_neg, sub_eq_add_neg]
                abel
            _ = v 0 := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
        · simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, α, β]
          calc q * ((1 + star q * q)⁻¹ * (v 0 + star q * v 1)) +
                1 * ((1 + q * star q)⁻¹ * (-q * v 0 + v 1))
              = (q * (1 + star q * q)⁻¹) * (v 0 + star q * v 1) +
                  (1 + q * star q)⁻¹ * (-q * v 0 + v 1) := by rw [one_mul, mul_assoc]
            _ = (1 + q * star q)⁻¹ * (q * (v 0 + star q * v 1) + (-q * v 0 + v 1)) := by
                rw [hcomm_inv', mul_assoc, ← mul_add]
            _ = (1 + q * star q)⁻¹ * ((1 + q * star q) * v 1) := by
                congr 1; simp only [mul_add, neg_mul, add_mul, one_mul, mul_assoc]; abel
            _ = v 1 := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      rw [← hdecomp]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · intro v hv w hw
    rcases Submodule.mem_span_singleton.mp hv with ⟨c₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c₂, rfl⟩
    rw [quatInner_smul_left, quatInner_smul_right]
    have h0 : quatInner (![1, q] : Fin 2 → K) ![-star q, 1] = 0 := by
      simp [quatInner_apply]
    rw [h0, zero_mul, mul_zero]

/-- `orthSystem q` is always an orthogonal system in `ℍ[ℝ]^2`. -/
theorem isOrthogonalSystem_orthSystem_quat (q : ℍ[ℝ]) :
    IsOrthogonalSystem ℍ[ℝ] (orthSystem q) := by
  have hpos : (1 : ℝ) + Quaternion.normSq q ≠ 0 := by linarith [Quaternion.normSq_nonneg (a := q)]
  refine isOrthogonalSystem_orthSystem q ?_ ?_
  · rw [Quaternion.star_mul_self]
    intro h; exact hpos (by simpa using congrArg QuaternionAlgebra.re h)
  · rw [Quaternion.self_mul_star]
    intro h; exact hpos (by simpa using congrArg QuaternionAlgebra.re h)

/-- `orthSystem z` is always an orthogonal system in `ℂ^2`. -/
theorem isOrthogonalSystem_orthSystem_complex (z : ℂ) :
    IsOrthogonalSystem ℂ (orthSystem z) := by
  have hpos : (1 : ℝ) + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  refine isOrthogonalSystem_orthSystem z ?_ ?_
  · rw [mul_comm, Complex.star_def, Complex.mul_conj]
    intro h; exact hpos (by simpa using congrArg Complex.re h)
  · rw [Complex.star_def, Complex.mul_conj]
    intro h; exact hpos (by simpa using congrArg Complex.re h)

/-- `orthSystem r` is always an orthogonal system in `ℝ^2`. -/
theorem isOrthogonalSystem_orthSystem_real (r : ℝ) :
    IsOrthogonalSystem ℝ (orthSystem r) :=
  isOrthogonalSystem_orthSystem r (by simp; nlinarith) (by simp; nlinarith)

/-- The self-adjoint unitary change-of-basis matrix
$U_q = \frac{1}{\sqrt{1 + |q|^2}} \begin{pmatrix} 1 & \overline{q} \\ q & -1 \end{pmatrix}$
from Eq. `Uqdefn`. -/
noncomputable def orthBasisMat (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  (Real.sqrt (1 + Quaternion.normSq q))⁻¹ • mat2 1 (star q) q (-1)

theorem orthBasisMat_def (q : ℍ[ℝ]) :
    orthBasisMat q =
      (Real.sqrt (1 + Quaternion.normSq q))⁻¹ • mat2 1 (star q) q (-1) := by rfl

@[simp] theorem orthBasisMat_conjTranspose (q : ℍ[ℝ]) : (orthBasisMat q)ᴴ = orthBasisMat q := by
  rw [orthBasisMat_def, mat2_smul, mat2_conjTranspose]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp)

@[simp] theorem orthBasisMat_mul_self (q : ℍ[ℝ]) : orthBasisMat q * orthBasisMat q = 1 := by
  have hpos : (0 : ℝ) < 1 + Quaternion.normSq q := by linarith [Quaternion.normSq_nonneg (a := q)]
  have hsq : ((Real.sqrt (1 + Quaternion.normSq q))⁻¹ : ℝ) *
      (Real.sqrt (1 + Quaternion.normSq q))⁻¹ = (1 + Quaternion.normSq q)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  rw [orthBasisMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, mat2_mul, mat2_one]
  have hmul : (1 + Quaternion.normSq q)⁻¹ * (1 + Quaternion.normSq q) = 1 :=
    inv_mul_cancel₀ hpos.ne'
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [mat2_00, Matrix.smul_apply, mul_one, Quaternion.star_mul_self]
    ext <;> simp; linarith
  · simp
  · simp
  · simp only [mat2_11, Matrix.smul_apply, mul_neg, mul_one, neg_neg, Quaternion.self_mul_star]
    ext <;> simp; linarith

/-- `orthBasisMat q` is a unitary matrix in `unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])`. -/
theorem orthBasisMat_mem_unitary (q : ℍ[ℝ]) :
    orthBasisMat q ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, orthBasisMat_conjTranspose,
    orthBasisMat_mul_self]
  exact ⟨rfl, rfl⟩

/-- `orthBasisMat q` packaged as a unit in `GL₂(ℍ)`. -/
noncomputable def orthBasisUnit (q : ℍ[ℝ]) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary (orthBasisMat q) (orthBasisMat_mem_unitary q)

@[simp] theorem val_orthBasisUnit (q : ℍ[ℝ]) :
    (orthBasisUnit q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = orthBasisMat q := by rfl

@[simp] theorem orthBasisUnit_inv (q : ℍ[ℝ]) : (orthBasisUnit q)⁻¹ = orthBasisUnit q :=
  Units.ext (by simp [orthBasisUnit])

/-- `orthBasisUnit q` maps the standard orthogonal system `(1, 0)` onto `orthSystem q`. -/
theorem image_orthBasisUnit_orthSystem_zero (q : ℍ[ℝ]) :
    (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] (orthBasisUnit q).1)) '' orthSystem (0 : ℍ[ℝ]) =
      orthSystem q := by
  let c : ℝ := (Real.sqrt (1 + Quaternion.normSq q))⁻¹
  have hc_ne : c ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith [Quaternion.normSq_nonneg (a := q)]))
  have hsmul (x : ℍ[ℝ]) : c • x = x * (c : ℍ[ℝ]) := by
    ext <;> simp [mul_comm]
  have h0 : (ℍ[ℝ]ᵐᵒᵖ ∙ (![1, 0] : Fin 2 → ℍ[ℝ])).map
      (mulVecRightLinear ℍ[ℝ] (orthBasisUnit q).1) = ℍ[ℝ]ᵐᵒᵖ ∙ (![1, q] : Fin 2 → ℍ[ℝ]) := by
    rw [Submodule.map_span, Set.image_singleton]
    have hv : mulVecRightLinear ℍ[ℝ] (orthBasisUnit q).1 ![1, 0] =
        MulOpposite.op (c : ℍ[ℝ]) • (![1, q] : Fin 2 → ℍ[ℝ]) := by
      refine vec2_ext ?_ ?_ <;>
        simp [orthBasisMat_def, c, hsmul]
    rw [hv]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (fun h ↦
      hc_ne (by simpa using congrArg (fun x ↦ (MulOpposite.unop x).re) h))) _
  have h1 : (ℍ[ℝ]ᵐᵒᵖ ∙ (![0, 1] : Fin 2 → ℍ[ℝ])).map
      (mulVecRightLinear ℍ[ℝ] (orthBasisUnit q).1) = ℍ[ℝ]ᵐᵒᵖ ∙ (![-star q, 1] : Fin 2 → ℍ[ℝ]) := by
    rw [Submodule.map_span, Set.image_singleton]
    have hv : mulVecRightLinear ℍ[ℝ] (orthBasisUnit q).1 ![0, 1] =
        MulOpposite.op (-(c : ℍ[ℝ])) • (![-star q, 1] : Fin 2 → ℍ[ℝ]) := by
      refine vec2_ext ?_ ?_ <;>
        simp [orthBasisMat_def, c, hsmul]
    rw [hv]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (fun h ↦
      hc_ne (by simpa using congrArg (fun x ↦ (MulOpposite.unop x).re) h))) _
  rw [orthSystem_zero, orthSystem_def, Set.image_pair, h0, h1]

/-- A $2 \times 2$ matrix over a division ring is **monomial** if it is either diagonal with nonzero
diagonal entries or anti-diagonal with nonzero off-diagonal entries. -/
def IsMonomialMatrix {K : Type*} [DivisionRing K] (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0) ∨
    (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 ≠ 0 ∧ A 1 1 ≠ 0)

theorem isMonomialMatrix_iff {K : Type*} [DivisionRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    IsMonomialMatrix A ↔
      (A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0) ∨
        (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 ≠ 0 ∧ A 1 1 ≠ 0) := by exact Iff.rfl

/-- An invertible $2 \times 2$ matrix preserves the standard orthogonal system `(1, 0)` iff it is
monomial. -/
theorem preserves_orthSystem_zero_iff_isMonomialMatrix {K : Type*} [DivisionRing K] [StarRing K]
    (g : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    (∀ V ∈ orthSystem (0 : K), V.map (mulVecRightLinear K g.1) ∈ orthSystem (0 : K)) ↔
      IsMonomialMatrix g.1 := by
  have he0_ne : (![1, 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  have he1_ne : (![0, 1] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 1)
  have hspan0 (v : Fin 2 → K) :
      Kᵐᵒᵖ ∙ v = Kᵐᵒᵖ ∙ (![1, 0] : Fin 2 → K) ↔ v 0 ≠ 0 ∧ v 1 = 0 := by
    constructor
    · intro h
      have hv : v ∈ Kᵐᵒᵖ ∙ (![1, 0] : Fin 2 → K) := h ▸ Submodule.mem_span_singleton_self v
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, hc⟩
      have h1 : v 1 = 0 := by simpa using (congr_fun hc 1).symm
      have h0 : v 0 ≠ 0 := by
        intro hz
        have hv0 : v = 0 := vec2_ext hz h1
        rw [hv0, Submodule.span_zero_singleton] at h
        have : (![1, 0] : Fin 2 → K) ∈ (⊥ : Submodule Kᵐᵒᵖ (Fin 2 → K)) :=
          h.symm ▸ Submodule.mem_span_singleton_self _
        exact he0_ne ((Submodule.mem_bot _).mp this)
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      have hv : v = MulOpposite.op (v 0) • (![1, 0] : Fin 2 → K) :=
        vec2_ext (by simp) (by simp [h1])
      rw [hv]
      exact Submodule.span_singleton_smul_eq
        (IsUnit.mk0 _ (fun h ↦ h0 (congrArg MulOpposite.unop h))) _
  have hspan1 (v : Fin 2 → K) :
      Kᵐᵒᵖ ∙ v = Kᵐᵒᵖ ∙ (![0, 1] : Fin 2 → K) ↔ v 0 = 0 ∧ v 1 ≠ 0 := by
    constructor
    · intro h
      have hv : v ∈ Kᵐᵒᵖ ∙ (![0, 1] : Fin 2 → K) := h ▸ Submodule.mem_span_singleton_self v
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, hc⟩
      have h0 : v 0 = 0 := by simpa using (congr_fun hc 0).symm
      have h1 : v 1 ≠ 0 := by
        intro hz
        have hv0 : v = 0 := vec2_ext h0 hz
        rw [hv0, Submodule.span_zero_singleton] at h
        have : (![0, 1] : Fin 2 → K) ∈ (⊥ : Submodule Kᵐᵒᵖ (Fin 2 → K)) :=
          h.symm ▸ Submodule.mem_span_singleton_self _
        exact he1_ne ((Submodule.mem_bot _).mp this)
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      have hv : v = MulOpposite.op (v 1) • (![0, 1] : Fin 2 → K) :=
        vec2_ext (by simp [h0]) (by simp)
      rw [hv]
      exact Submodule.span_singleton_smul_eq
        (IsUnit.mk0 _ (fun h ↦ h1 (congrArg MulOpposite.unop h))) _
  have hg0 : mulVecRightLinear K g.1 ![1, 0] = ![g.1 0 0, g.1 1 0] :=
    vec2_ext (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hg1 : mulVecRightLinear K g.1 ![0, 1] = ![g.1 0 1, g.1 1 1] :=
    vec2_ext (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  rw [orthSystem_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Submodule.map_span, Set.image_singleton, hg0, hg1, hspan0, hspan1, Matrix.cons_val_zero,
    Matrix.cons_val_one, isMonomialMatrix_iff]
  constructor
  · rintro ⟨(⟨h00, h10⟩ | ⟨h00, h10⟩), (⟨h01, h11⟩ | ⟨h01, h11⟩)⟩
    · exfalso
      have hrow1 : ∀ v : Fin 2 → K, (g.1 *ᵥ v) 1 = 0 := fun v ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]
      have := hrow1 (g⁻¹.1 *ᵥ ![0, 1])
      rw [Matrix.mulVec_mulVec, unit_mul_inv, Matrix.one_mulVec] at this
      exact one_ne_zero this
    · exact Or.inr ⟨h01, h10, h00, h11⟩
    · exact Or.inl ⟨h00, h11, h01, h10⟩
    · exfalso
      have hrow0 : ∀ v : Fin 2 → K, (g.1 *ᵥ v) 0 = 0 := fun v ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
      have := hrow0 (g⁻¹.1 *ᵥ ![1, 0])
      rw [Matrix.mulVec_mulVec, unit_mul_inv, Matrix.one_mulVec] at this
      exact one_ne_zero this
  · rintro (⟨h00, h11, h01, h10⟩ | ⟨h01, h10, h00, h11⟩)
    · exact ⟨Or.inr ⟨h00, h10⟩, Or.inl ⟨h01, h11⟩⟩
    · exact ⟨Or.inl ⟨h00, h10⟩, Or.inr ⟨h01, h11⟩⟩

/-- A unitary $2 \times 2$ matrix over `K` is monomial iff one entry of its first column
vanishes. -/
theorem isMonomialMatrix_of_unitary_iff {K : Type*} [DivisionRing K] [StarRing K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    IsMonomialMatrix A ↔ A 0 0 = 0 ∨ A 1 0 = 0 := by
  have hcol0 : star (A 0 0) * A 0 0 + star (A 1 0) * A 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congr_fun (congr_fun (unitary_conjTranspose_mul hA) 0) 0
  have hcol1 : star (A 0 1) * A 0 1 + star (A 1 1) * A 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congr_fun (congr_fun (unitary_conjTranspose_mul hA) 1) 1
  have horth : star (A 0 0) * A 0 1 + star (A 1 0) * A 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congr_fun (congr_fun (unitary_conjTranspose_mul hA) 0) 1
  constructor
  · rintro (⟨h00, _, _, _⟩ | ⟨_, h10, _, _⟩)
    · exact Or.inl h00
    · exact Or.inr h10
  · rintro (h00 | h10)
    · have h10_ne : A 1 0 ≠ 0 := by
        intro h10; rw [h00, h10, star_zero, mul_zero, add_zero] at hcol0; exact zero_ne_one hcol0
      have h11 : A 1 1 = 0 := by
        rw [h00, star_zero, zero_mul, zero_add] at horth
        exact (mul_eq_zero.mp horth).resolve_left (by simp [h10_ne])
      have h01_ne : A 0 1 ≠ 0 := by
        intro h01; rw [h01, h11, star_zero, mul_zero, add_zero] at hcol1; exact zero_ne_one hcol1
      exact Or.inl ⟨h00, h11, h01_ne, h10_ne⟩
    · have h00_ne : A 0 0 ≠ 0 := by
        intro h00; rw [h00, h10, star_zero, mul_zero, add_zero] at hcol0; exact zero_ne_one hcol0
      have h01 : A 0 1 = 0 := by
        rw [h10, star_zero, zero_mul, add_zero] at horth
        exact (mul_eq_zero.mp horth).resolve_left (by simp [h00_ne])
      have h11_ne : A 1 1 ≠ 0 := by
        intro h11; rw [h01, h11, star_zero, mul_zero, add_zero] at hcol1; exact zero_ne_one hcol1
      exact Or.inr ⟨h01, h10, h00_ne, h11_ne⟩

end OrthSystem

end Papers.arxiv_2601_17075
end
