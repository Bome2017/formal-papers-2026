module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jarek Liesen, Jörg Liesen,
   Petr Tichý, "On the cyclic limiting behavior of the restarted Arnoldi algorithm for real
   symmetric matrices with restart length $s=2$", arXiv:2610.16492,
   https://arxiv.org/abs/2610.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16492.LanczosCubic

/-!
# Rayleigh Quotient Convergence and Main Cyclic Convergence Theorem for $s = 2$

Completes Section 5 (`\label{sec:S4}`) and proves the main theorem (`\label{thm:main}`) of
*On the cyclic limiting behavior of the restarted Arnoldi algorithm for real symmetric matrices
with restart length $s = 2$* (`arnoldi_s2_new.tex`):

1. **Gram determinant identity and Lemma 5.3** (`exists_rayleighQuotient_recurrence`): proves
   $\Delta_k = -H_k^2 \langle z, f_k \rangle_k$ and the two-step Rayleigh quotient recurrence
   $\rho_{k+2} - \rho_k = -\kappa_k \alpha_k + E_k$ with $\sum_k |E_k| < \infty$.
2. **Even Rayleigh quotient convergence and grade-four convergence**
   (`rayleighQuotient_even_dichotomy_and_tendsto`,
   `tendsto_restartedArnoldiSeq_of_limitActive_card_eq_four`): deduces $\rho_{2k} \to \rho_*$ and
   applies the $4 \times 4$ evaluation uniqueness system to prove convergence when $|S| = 4$.
3. **Main theorem** (`restartedArnoldi_two_converges`): for every real symmetric matrix
   $A \in \mathbb{R}^{I \times I}$ and every unit vector $v_0$ with $m(A, v_0) \ge 3$, both the
   even-index sequence $(v_{2k})$ and the odd-index sequence $(v_{2k+1})$ converge.

## Main declarations

- `Papers.«arxiv-2610.16492».exists_rayleighQuotient_recurrence`,
  `Papers.«arxiv-2610.16492».rayleighQuotient_even_dichotomy_and_tendsto`,
  `Papers.«arxiv-2610.16492».tendsto_restartedArnoldiSeq_of_limitActive_card_eq_four`.
- `Papers.«arxiv-2610.16492».restartedArnoldi_two_converges`.

## Source correspondence

- `arnoldi_s2_new.tex`, Section `\label{sec:S4}`:
  - `\label{lem2}` (`\eqref{eq:lanczos-determinant}`, `\eqref{eq:lanczos-first-moment}`,
    `\eqref{eq:lanczos-rho}`, `\eqref{eq:lanczos-rho1}`): `exists_rayleighQuotient_recurrence`.
  - Unlabelled dichotomy and finite-total-variation convergence lemma for $\{\rho_{2k}\}$:
    `rayleighQuotient_even_dichotomy_and_tendsto`.
  - Closing $4 \times 4$ linear system and singleton limit set argument:
    `tendsto_restartedArnoldiSeq_of_limitActive_card_eq_four`.
- `arnoldi_s2_new.tex`, Section 1 (`\label{thm:main}`):
  - `restartedArnoldi_two_converges`.
-/

public section

namespace Papers.arxiv_2610_16492

open Filter Matrix Polynomial Topology
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Gram Determinant Identity and Lemma 5.3 -/

section RayleighRecurrence
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma krylovGramDet4_eq_neg_residualSq_sq_mul_inner {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (k : ℕ) :
    krylovGramDet4 A (A.restartedArnoldiSeq 2 v₀ k) =
      -(A.restartedArnoldiResidualSq 2 v₀ k) ^ 2 *
        A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) Polynomial.X
          (lanczosCubicPoly A v₀ k) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let pk := A.restartedArnoldiPoly 2 v₀ k
  let fk := lanczosCubicPoly A v₀ k
  let Hk := A.restartedArnoldiResidualSq 2 v₀ k
  let β := pk.coeff 1
  let γ := pk.coeff 0
  have hpk_eq : pk = Polynomial.C γ + Polynomial.C β * Polynomial.X + Polynomial.X ^ 2 := by
    have hsum := Polynomial.as_sum_range' pk 3
      (by dsimp only [pk]; rw [restartedArnoldiPoly_def, A.arnoldiPoly_natDegree 2 vk]; omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hp2 : pk.coeff 2 = 1 := by
      dsimp only [pk]; rw [restartedArnoldiPoly_def]
      have hlc := (A.arnoldiPoly_monic 2 vk).leadingCoeff
      rwa [Polynomial.leadingCoeff, A.arnoldiPoly_natDegree 2 vk] at hlc
    rw [hsum, hp2]
    dsimp only [γ, β]; simp [← Polynomial.C_mul_X_pow_eq_monomial]
  let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦
    if i = j then 1
    else if i = 2 ∧ j = 0 then γ
    else if i = 2 ∧ j = 1 then β
    else if i = 3 ∧ j = 1 then γ
    else if i = 3 ∧ j = 2 then β
    else 0
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦
    if i = j then 1
    else if j = 3 then fk.coeff (i : ℕ)
    else 0
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hR_tri : R.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [R]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    simp [R]
  let rowP : Fin 4 → ℝ[X] := ![1, Polynomial.X, pk, Polynomial.X * pk]
  let colP : Fin 4 → ℝ[X] := ![1, Polynomial.X, Polynomial.X ^ 2, fk]
  have hrowP : ∀ i : Fin 4, rowP i =
      ∑ r : Fin 4, Polynomial.C (L i r) * Polynomial.X ^ (r : ℕ) := fun i ↦ by
    fin_cases i <;> simp [rowP, L, Fin.sum_univ_four, hpk_eq]; ring
  have hcolP : ∀ j : Fin 4, colP j =
      ∑ s : Fin 4, Polynomial.C (R s j) * Polynomial.X ^ (s : ℕ) := fun j ↦ by
    have hfk_sum : fk = ∑ s : Fin 4, Polynomial.C (fk.coeff (s : ℕ)) * Polynomial.X ^ (s : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun s ↦ Polynomial.C (fk.coeff s) * Polynomial.X ^ s)]
      simp only [Polynomial.C_mul_X_pow_eq_monomial]
      exact Polynomial.as_sum_range' fk 4 (by rw [lanczosCubicPoly_natDegree]; norm_num)
    have hfk3 : fk.coeff 3 = 1 := by
      have hlc := (lanczosCubicPoly_monic A v₀ k).leadingCoeff
      rwa [Polynomial.leadingCoeff, lanczosCubicPoly_natDegree] at hlc
    fin_cases j <;> dsimp only
    · simp [colP, R]
    · simp [colP, R]
    · simp [colP, R]
    · change fk = ∑ s : Fin 4, Polynomial.C (R s 3) * Polynomial.X ^ (s : ℕ)
      rw [hfk_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      fin_cases s <;> simp [R, hfk3]
  let M : Matrix (Fin 4) (Fin 4) ℝ := L * A.krylovGram 4 vk * R
  have hM_entry : ∀ i j : Fin 4, M i j = A.krylovPolyInner vk (rowP i) (colP j) := fun i j ↦ by
    rw [hrowP i, hcolP j]
    simp only [M, Matrix.mul_apply, krylovGram_apply, krylovPolyInner_def,
      map_sum, LinearMap.sum_apply, sum_inner, inner_sum, map_mul, aeval_C, aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  obtain ⟨hfk_1, hfk_pk, hfk_Xpk⟩ :=
    krylovPolyInner_lanczosCubicPoly_eq_zero hA hv₀_norm hv₀_grade k
  have hvk_norm := hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k
  have h11 : M 0 0 = 1 := by
    rw [hM_entry 0 0]
    simp only [rowP, colP, Matrix.cons_val_zero, krylovPolyInner_def, map_one, one_apply_eq_self,
      real_inner_self_eq_norm_sq]
    rw [hvk_norm, one_pow]
  have h20 : M 2 0 = 0 := by
    rw [hM_entry 2 0]; dsimp only [rowP, colP, pk]; rw [restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 vk (Polynomial.mem_degreeLT.mpr (by simp))
  have h21 : M 2 1 = 0 := by
    rw [hM_entry 2 1]
    change A.krylovPolyInner vk pk Polynomial.X = 0
    dsimp only [pk]; rw [restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 vk
      (Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; norm_num))
  have h30 : M 3 0 = 0 := by
    rw [hM_entry 3 0]
    change A.krylovPolyInner vk (X * pk) 1 = 0
    rw [hAh.krylovPolyInner_mul_left, mul_one, hAh.krylovPolyInner_symm]
    dsimp only [pk]; rw [restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 vk
      (Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; norm_num))
  have h31 : M 3 1 = Hk := by
    rw [hM_entry 3 1]
    change A.krylovPolyInner vk (X * pk) X = Hk
    rw [hAh.krylovPolyInner_symm, ← hAh.krylovPolyInner_mul_left, ← sq]
    exact krylovPolyInner_X_sq_restartedArnoldiPoly_eq hA v₀ k
  have h22 : M 2 2 = Hk := by
    rw [hM_entry 2 2]
    change A.krylovPolyInner vk pk (X ^ 2) = Hk
    rw [hAh.krylovPolyInner_symm]
    exact krylovPolyInner_X_sq_restartedArnoldiPoly_eq hA v₀ k
  have h03 : M 0 3 = 0 := by
    rw [hM_entry 0 3]
    change A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) 1 (lanczosCubicPoly A v₀ k) = 0
    rw [hAh.krylovPolyInner_symm]; exact hfk_1
  have h13 : M 1 3 = A.krylovPolyInner vk Polynomial.X fk := by rw [hM_entry 1 3]; rfl
  have h23 : M 2 3 = 0 := by
    rw [hM_entry 2 3]
    change A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (A.restartedArnoldiPoly 2 v₀ k) (lanczosCubicPoly A v₀ k) = 0
    rw [hAh.krylovPolyInner_symm]; exact hfk_pk
  have h33 : M 3 3 = 0 := by
    rw [hM_entry 3 3]
    change A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k)
      (X * A.restartedArnoldiPoly 2 v₀ k) (lanczosCubicPoly A v₀ k) = 0
    rw [hAh.krylovPolyInner_symm]; exact hfk_Xpk
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 3
  have h0 : σ₀ 0 = 0 := by decide
  have h1 : σ₀ 1 = 3 := by decide
  have h2 : σ₀ 2 = 2 := by decide
  have h3 : σ₀ 3 = 1 := by decide
  have hM_det : M.det = -Hk ^ 2 * A.krylovPolyInner vk Polynomial.X fk := by
    rw [Matrix.det_apply, Finset.sum_eq_single σ₀]
    · have hsign : (Equiv.Perm.sign σ₀ : ℝ) = -1 := by
        rw [show σ₀ = Equiv.swap (1 : Fin 4) 3 from rfl,
          Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
        norm_num
      rw [Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul,
        hsign, h0, h1, h2, h3, h11, h31, h22, h13]
      ring
    · intro σ _ hσ
      by_cases hσ3 : σ 3 = 1
      · by_cases hσ0 : σ 0 = 0
        · by_cases hσ1 : σ 1 = 3
          · have h2' : σ 2 = σ₀ 2 := by
              rw [h2]; apply Fin.ext
              have hlt : (σ 2).val < 4 := (σ 2).isLt
              have hv0 : (σ 2).val ≠ 0 := fun h ↦
                absurd (σ.injective ((Fin.ext h).trans hσ0.symm)) (by decide)
              have hv1 : (σ 2).val ≠ 1 := fun h ↦
                absurd (σ.injective ((Fin.ext h).trans hσ3.symm)) (by decide)
              have hv3 : (σ 2).val ≠ 3 := fun h ↦
                absurd (σ.injective ((Fin.ext h).trans hσ1.symm)) (by decide)
              omega
            exfalso; apply hσ; ext i : 1; fin_cases i
            · exact hσ0.trans h0.symm
            · exact hσ1.trans h1.symm
            · exact h2'
            · exact hσ3.trans h3.symm
          · have h1_ne0 : σ 1 ≠ 0 := fun h ↦
              absurd (σ.injective (h.trans hσ0.symm)) (by decide)
            have h1_ne1 : σ 1 ≠ 1 := fun h ↦
              absurd (σ.injective (h.trans hσ3.symm)) (by decide)
            have h1_lt : (σ 1).val < 4 := (σ 1).isLt
            have hv0 : (σ 1).val ≠ 0 := fun h ↦ h1_ne0 (Fin.ext h)
            have hv1 : (σ 1).val ≠ 1 := fun h ↦ h1_ne1 (Fin.ext h)
            have hv3 : (σ 1).val ≠ 3 := fun h ↦ hσ1 (Fin.ext h)
            have h1_2 : σ 1 = 2 := Fin.ext (by omega)
            simp [Fin.prod_univ_four, h1_2, h21]
        · have h0_ne1 : σ 0 ≠ 1 := fun h ↦
            absurd (σ.injective (h.trans hσ3.symm)) (by decide)
          have h0_lt : (σ 0).val < 4 := (σ 0).isLt
          have hv0 : (σ 0).val ≠ 0 := fun h ↦ hσ0 (Fin.ext h)
          have hv1 : (σ 0).val ≠ 1 := fun h ↦ h0_ne1 (Fin.ext h)
          rcases (by omega : (σ 0).val = 2 ∨ (σ 0).val = 3) with hv | hv
          · have h0_2 : σ 0 = 2 := Fin.ext hv
            simp [Fin.prod_univ_four, h0_2, h20]
          · have h0_3 : σ 0 = 3 := Fin.ext hv
            simp [Fin.prod_univ_four, h0_3, h30]
      · have h3_lt : (σ 3).val < 4 := (σ 3).isLt
        have hv1 : (σ 3).val ≠ 1 := fun h ↦ hσ3 (Fin.ext h)
        rcases (by omega : (σ 3).val = 0 ∨ (σ 3).val = 2 ∨ (σ 3).val = 3) with hv | hv | hv
        · have h3_0 : σ 3 = 0 := Fin.ext hv
          simp [Fin.prod_univ_four, h3_0, h03]
        · have h3_2 : σ 3 = 2 := Fin.ext hv
          simp [Fin.prod_univ_four, h3_2, h23]
        · have h3_3 : σ 3 = 3 := Fin.ext hv
          simp [Fin.prod_univ_four, h3_3, h33]
    · intro hnot; exact absurd (Finset.mem_univ σ₀) hnot
  have hdet_eq : M.det = krylovGramDet4 A vk := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, hL_det, hR_det, krylovGramDet4_def]
    ring
  rw [← hdet_eq, hM_det]

private lemma rayleighQuotient_add_two_sub_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (k : ℕ) :
    let vk := A.restartedArnoldiSeq 2 v₀ k
    let Hk := A.restartedArnoldiResidualSq 2 v₀ k
    let Hk1 := A.restartedArnoldiResidualSq 2 v₀ (k + 1)
    let rk := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k -
      Polynomial.C Hk
    rayleighQuotient A (A.restartedArnoldiSeq 2 v₀ (k + 2)) - rayleighQuotient A vk =
      (2 * A.krylovPolyInner vk Polynomial.X rk) / Hk1 +
        A.krylovPolyInner vk (Polynomial.X - Polynomial.C (rayleighQuotient A vk)) (rk ^ 2) /
          (Hk * Hk1) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let Hk := A.restartedArnoldiResidualSq 2 v₀ k
  let Hk1 := A.restartedArnoldiResidualSq 2 v₀ (k + 1)
  let qk := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k
  let rk := qk - Polynomial.C Hk
  have hHk_pos : 0 < Hk := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade k
  have hHk1_pos : 0 < Hk1 := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade (k + 1)
  have hshift := krylovPolyInner_restartedArnoldiSeq_add_two A 2 v₀ k Polynomial.X 1
  have hqk_X : A.krylovPolyInner vk (qk * Polynomial.X) (qk * 1) =
      A.krylovPolyInner vk Polynomial.X (qk ^ 2) := by
    rw [mul_one, mul_comm qk Polynomial.X, hAh.krylovPolyInner_mul_left, ← sq]
  have hqk_sq : qk ^ 2 = Polynomial.C (Hk ^ 2) + (2 * Hk) • rk + rk ^ 2 := by
    have hC_smul : (2 * Hk) • rk = Polynomial.C (2 * Hk) * rk := Algebra.smul_def _ _
    rw [show qk = Polynomial.C Hk + rk by simp [rk], hC_smul, add_pow_two, ← map_pow]
    simp only [map_mul, Polynomial.C_ofNat]
  have hinner_C : A.krylovPolyInner vk Polynomial.X (Polynomial.C (Hk ^ 2)) =
      Hk ^ 2 * rayleighQuotient A vk := by
    rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_right,
      rayleighQuotient_eq_krylovPolyInner]
  have hinner_rk : A.krylovPolyInner vk Polynomial.X ((2 * Hk) • rk) =
      2 * Hk * A.krylovPolyInner vk Polynomial.X rk := by
    rw [krylovPolyInner_smul_right]
  have hrk_energy : A.krylovPolyInner vk 1 (rk ^ 2) = Hk * Hk1 - Hk ^ 2 := by
    have he := krylovPolyInner_residualPoly_self_eq hA hv₀_norm hv₀_grade k
    change A.krylovPolyInner vk rk rk = Hk * (Hk1 - Hk) at he
    rw [← one_mul rk, hAh.krylovPolyInner_mul_left, one_mul, ← sq] at he
    linarith
  have hsub_left : A.krylovPolyInner vk (Polynomial.X - Polynomial.C (rayleighQuotient A vk))
      (rk ^ 2) = A.krylovPolyInner vk Polynomial.X (rk ^ 2) -
        A.krylovPolyInner vk (Polynomial.C (rayleighQuotient A vk)) (rk ^ 2) := by
    simp [Matrix.krylovPolyInner_def, map_sub, inner_sub_left]
  have hsub_C : A.krylovPolyInner vk (Polynomial.X - Polynomial.C (rayleighQuotient A vk))
      (rk ^ 2) = A.krylovPolyInner vk Polynomial.X (rk ^ 2) -
        rayleighQuotient A vk * (Hk * Hk1 - Hk ^ 2) := by
    rw [hsub_left, Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
      krylovPolyInner_smul_left, star_trivial, hrk_energy]
  dsimp only [vk, Hk, Hk1, rk]
  rw [rayleighQuotient_eq_krylovPolyInner, hshift, hqk_X, hqk_sq,
    krylovPolyInner_add_right, krylovPolyInner_add_right,
    hinner_C, hinner_rk, hsub_C]
  dsimp only [vk, Hk, Hk1, rk, qk] at hHk_pos hHk1_pos ⊢
  field_simp [hHk_pos.ne', hHk1_pos.ne']
  ring

/-- Lemma 5.3 (`\label{lem2}`, `\eqref{eq:lanczos-rho}`--`\eqref{eq:lanczos-rho1}`): setting
$\kappa_k = \frac{2 \Delta_k}{H_k^2 H_{k+1}}$ and
$E_k = \rho_{k+2} - \rho_k + \kappa_k \alpha_k$, we have $0 \le \kappa_k \le C$,
$|E_k| \le C(H_{k+1} - H_k + \vartheta^k)$ eventually, and $\sum_{k=0}^\infty |E_k| < \infty$. -/
theorem exists_rayleighQuotient_recurrence {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (hne : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ (k + 1) ≠
      A.restartedArnoldiResidualSq 2 v₀ k)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H_lim : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {pStar qStar : ℝ[X]} (hpStar_monic : pStar.Monic) (hpStar_deg : pStar.natDegree = 2)
    (hqStar_monic : qStar.Monic) (hqStar_deg : qStar.natDegree = 2)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    (hS_card : (limitActiveEigenvalues S_tail (pStar * qStar) H_lim).card = 4)
    (hgrade4 : ∃ vStar : EuclideanSpace ℝ I,
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        A.krylovBreakdownIdx vStar = 4) :
    let ρ : ℕ → ℝ := fun k ↦ rayleighQuotient A (A.restartedArnoldiSeq 2 v₀ k)
    let α : ℕ → ℝ := cubicResidualCoeff A v₀ (pStar * qStar)
    let κ : ℕ → ℝ := fun k ↦
      2 * krylovGramDet4 A (A.restartedArnoldiSeq 2 v₀ k) /
        (A.restartedArnoldiResidualSq 2 v₀ k ^ 2 *
          A.restartedArnoldiResidualSq 2 v₀ (k + 1))
    let E : ℕ → ℝ := fun k ↦ ρ (k + 2) - ρ k + κ k * α k
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      (∀ k, 0 ≤ κ k ∧ κ k ≤ C) ∧
      (∀ᶠ k in atTop, |E k| ≤ C *
        ((A.restartedArnoldiResidualSq 2 v₀ (k + 1) -
          A.restartedArnoldiResidualSq 2 v₀ k) + θ ^ k)) ∧
      Summable (fun k ↦ |E k|) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let S := limitActiveEigenvalues S_tail (pStar * qStar) H_lim
  have hQ_eq : pStar * qStar = nodePoly S + Polynomial.C H_lim :=
    doubleLimitPoly_eq_nodePoly_add_C hpStar_monic hpStar_deg hqStar_monic hqStar_deg hS_card
  obtain ⟨C_ext, hC_ext_pos, θ, hθ_pos, hθ_lt, hext⟩ :=
    exists_exteriorWeightSum_decay hA hv₀_norm hv₀_grade hne hS_tail hH
      hpStar_monic hpStar_deg hqStar_monic hqStar_deg hpStar hqStar hS_card hgrade4
  obtain ⟨C_Δ, hC_Δ_pos, hC_Δ⟩ := exists_krylovGramDet4_bound A hv₀_norm
  obtain ⟨C_pi1, hC_pi1_pos, hC_pi1⟩ := abs_krylovPolyInner_nodePoly_le_const hA hS_tail S
  obtain ⟨C_g, hC_g_pos, hC_g⟩ :=
    exists_polyNorm3_lanczosRemainder_le hA hv₀_norm hv₀_grade hS_tail hS_card H_lim
  obtain ⟨C_up, hC_up_pos, hC_up⟩ := exists_krylovPolyInner_self_le_polyNorm3_sq hA
  have hH0_pos : 0 < A.restartedArnoldiResidualSq 2 v₀ 0 :=
    hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade 0
  have hH_ge : ∀ k, A.restartedArnoldiResidualSq 2 v₀ 0 ≤ A.restartedArnoldiResidualSq 2 v₀ k :=
    fun k ↦ hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade (Nat.zero_le k)
  let H0 := A.restartedArnoldiResidualSq 2 v₀ 0
  let Op := 1 + ‖A‖
  have hOp_pos : 0 < Op := by positivity
  let C_κ := 2 * C_Δ / H0 ^ 3
  let C_E1 := 2 * (C_pi1 * Op + Op * Real.sqrt C_up * C_g) * C_ext / H0
  let C_E2 := 2 * Op / H0
  let C := max C_κ (max C_E1 C_E2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let ρ : ℕ → ℝ := fun k ↦ rayleighQuotient A (A.restartedArnoldiSeq 2 v₀ k)
  let α : ℕ → ℝ := cubicResidualCoeff A v₀ (pStar * qStar)
  let κ : ℕ → ℝ := fun k ↦
    2 * krylovGramDet4 A (A.restartedArnoldiSeq 2 v₀ k) /
      (A.restartedArnoldiResidualSq 2 v₀ k ^ 2 *
        A.restartedArnoldiResidualSq 2 v₀ (k + 1))
  let E : ℕ → ℝ := fun k ↦ ρ (k + 2) - ρ k + κ k * α k
  have hκ_bdd : ∀ k, 0 ≤ κ k ∧ κ k ≤ C := fun k ↦ by
    have hvk := hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k
    have hHk_pos := hH0_pos.trans_le (hH_ge k)
    have hHk1_pos := hH0_pos.trans_le (hH_ge (k + 1))
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (krylovGramDet4_nonneg _ _)) (by positivity), ?_⟩
    calc
      κ k ≤ 2 * C_Δ / (H0 ^ 2 * H0) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hC_Δ _ hvk) (by norm_num))
          (by positivity) (mul_le_mul (pow_le_pow_left₀ hH0_pos.le (hH_ge k) 2)
            (hH_ge (k + 1)) hH0_pos.le (by positivity))
      _ = C_κ := by dsimp only [C_κ]; ring
      _ ≤ C := le_max_left _ _
  have hE_ev : ∀ᶠ k in atTop, |E k| ≤ C *
      ((A.restartedArnoldiResidualSq 2 v₀ (k + 1) -
        A.restartedArnoldiResidualSq 2 v₀ k) + θ ^ k) := by
    refine (eventually_ge_atTop K_stab).and hext |>.mono fun k ⟨hk_stab, hk_ext⟩ ↦ ?_
    let vk := A.restartedArnoldiSeq 2 v₀ k
    let Hk := A.restartedArnoldiResidualSq 2 v₀ k
    let Hk1 := A.restartedArnoldiResidualSq 2 v₀ (k + 1)
    let rk := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k -
      Polynomial.C Hk
    let fk := lanczosCubicPoly A v₀ k
    let gk := rk - nodePoly S - Polynomial.C (α k) * fk
    have hvk_norm := hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k
    have hHk_pos : 0 < Hk := hH0_pos.trans_le (hH_ge k)
    have hHk1_pos : 0 < Hk1 := hH0_pos.trans_le (hH_ge (k + 1))
    have hΔ := krylovGramDet4_eq_neg_residualSq_sq_mul_inner hA hv₀_norm hv₀_grade k
    have hκα : κ k * α k = -2 * A.krylovPolyInner vk Polynomial.X (Polynomial.C (α k) * fk) /
        Hk1 := by
      dsimp only [κ, vk, Hk1, fk] at hΔ ⊢
      dsimp only [Hk] at hHk_pos
      rw [hΔ, ← Polynomial.smul_eq_C_mul, krylovPolyInner_smul_right]
      field_simp [hHk_pos.ne', hHk1_pos.ne']
    have hrk_dec : rk = nodePoly S + Polynomial.C (α k) * fk + gk := by
      dsimp only [gk]; ring
    have hE_eq : E k =
        2 * (A.krylovPolyInner vk Polynomial.X (nodePoly S) +
          A.krylovPolyInner vk Polynomial.X gk) / Hk1 +
        A.krylovPolyInner vk (Polynomial.X - Polynomial.C (ρ k)) (rk ^ 2) / (Hk * Hk1) := by
      dsimp only [E, ρ]
      rw [rayleighQuotient_add_two_sub_eq hA hv₀_norm hv₀_grade k, hκα]
      have hX_rk : A.krylovPolyInner vk Polynomial.X rk =
          A.krylovPolyInner vk Polynomial.X (nodePoly S) +
            A.krylovPolyInner vk Polynomial.X (Polynomial.C (α k) * fk) +
            A.krylovPolyInner vk Polynomial.X gk := by
        conv_lhs => rw [hrk_dec]
        simp [krylovPolyInner_add_right]
      rw [hX_rk]; ring
    have hX_pi : |A.krylovPolyInner vk Polynomial.X (nodePoly S)| ≤
        C_pi1 * Op * exteriorWeightSum A hA v₀ S_tail S k := by
      rw [hAh.krylovPolyInner_symm]
      refine hC_pi1 k hk_stab Polynomial.X Op fun μ hμ ↦ ?_
      simp only [Polynomial.eval_X]
      have hμ_act : μ ∈ hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ K_stab) :=
        (hS_tail K_stab le_rfl).symm ▸ hμ
      have hu_norm := hAh.norm_activeUnitEigenvector_eq_one hμ_act
      have hμ_le : |μ| ≤ ‖A‖ := by
        have h1 : ‖A.toEuclideanLin
            (hAh.activeUnitEigenvector (A.restartedArnoldiSeq 2 v₀ K_stab) μ)‖ ≤
            ‖A‖ * ‖hAh.activeUnitEigenvector (A.restartedArnoldiSeq 2 v₀ K_stab) μ‖ := by
          simpa [toEuclideanLin, toLpLin_apply] using
            A.l2_opNorm_mulVec (hAh.activeUnitEigenvector (A.restartedArnoldiSeq 2 v₀ K_stab) μ)
        rw [hAh.toEuclideanLin_activeUnitEigenvector, norm_smul, Real.norm_eq_abs,
          hu_norm, mul_one, mul_one] at h1
        exact h1
      dsimp only [Op]; linarith
    have hgk_mem : gk ∈ Polynomial.degreeLE ℝ 3 := by
      have hgk2 : gk ∈ Polynomial.degreeLE ℝ 2 := by
        have h := lanczosSystemPoly_mem_degreeLE_two A v₀ k
          (-A.krylovPolyInner vk (nodePoly S) 1)
          (-A.krylovPolyInner vk (nodePoly S) (A.restartedArnoldiPoly 2 v₀ k))
          (-A.krylovPolyInner vk (nodePoly S) (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k))
        rwa [← lanczosRemainder_eq_lanczosSystemPoly hA hv₀_norm hv₀_grade hS_card H_lim k,
          ← hQ_eq] at h
      exact Polynomial.degreeLE_mono (by norm_num) hgk2
    have hgk_norm_le : polyNorm3 gk ≤ C_g * exteriorWeightSum A hA v₀ S_tail S k := by
      have hcg := hC_g k hk_stab
      dsimp only at hcg
      change polyNorm3 (rk - nodePoly S - Polynomial.C (α k) * fk) ≤
        C_g * exteriorWeightSum A hA v₀ S_tail S k
      dsimp only [α]
      rwa [← hQ_eq] at hcg
    have hX_gk : |A.krylovPolyInner vk Polynomial.X gk| ≤
        Op * Real.sqrt C_up * C_g * exteriorWeightSum A hA v₀ S_tail S k := by
      rw [krylovPolyInner_def, aeval_X]
      have h1 := abs_real_inner_le_norm (A.toEuclideanLin vk) (aeval A.toEuclideanLin gk vk)
      have hAv_le : ‖A.toEuclideanLin vk‖ ≤ Op := by
        have h2 : ‖A.toEuclideanLin vk‖ ≤ ‖A‖ := by
          simpa [toEuclideanLin, toLpLin_apply] using
            (A.l2_opNorm_mulVec vk).trans_eq (by rw [hvk_norm, mul_one])
        dsimp only [Op]; linarith
      have hgk_v_le : ‖aeval A.toEuclideanLin gk vk‖ ≤
          Real.sqrt C_up * C_g * exteriorWeightSum A hA v₀ S_tail S k := by
        have hsq : ‖aeval A.toEuclideanLin gk vk‖ ^ 2 ≤
            (Real.sqrt C_up * C_g * exteriorWeightSum A hA v₀ S_tail S k) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← Matrix.krylovPolyInner_def,
            mul_pow, mul_pow, Real.sq_sqrt hC_up_pos.le]
          exact ((hC_up vk hvk_norm.le gk hgk_mem).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (polyNorm3_nonneg _) hgk_norm_le 2) hC_up_pos.le)).trans_eq
            (by ring)
        exact (abs_le_of_sq_le_sq' hsq (by
          have := exteriorWeightSum_nonneg A hA v₀ S_tail S k; positivity)).2
      calc
        |⟪A.toEuclideanLin vk, aeval A.toEuclideanLin gk vk⟫_ℝ|
            ≤ ‖A.toEuclideanLin vk‖ * ‖aeval A.toEuclideanLin gk vk‖ := h1
        _ ≤ Op * (Real.sqrt C_up * C_g * exteriorWeightSum A hA v₀ S_tail S k) :=
            mul_le_mul hAv_le hgk_v_le (norm_nonneg _) hOp_pos.le
        _ = Op * Real.sqrt C_up * C_g * exteriorWeightSum A hA v₀ S_tail S k := by ring
    have hterm1 : |2 * (A.krylovPolyInner vk Polynomial.X (nodePoly S) +
        A.krylovPolyInner vk Polynomial.X gk) / Hk1| ≤ C_E1 * θ ^ k := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hHk1_pos]
      have hnum : |A.krylovPolyInner vk Polynomial.X (nodePoly S) +
          A.krylovPolyInner vk Polynomial.X gk| ≤
          (C_pi1 * Op + Op * Real.sqrt C_up * C_g) * C_ext * θ ^ k := by
        calc
          |A.krylovPolyInner vk Polynomial.X (nodePoly S) +
              A.krylovPolyInner vk Polynomial.X gk|
              ≤ |A.krylovPolyInner vk Polynomial.X (nodePoly S)| +
                  |A.krylovPolyInner vk Polynomial.X gk| := abs_add_le _ _
          _ ≤ (C_pi1 * Op + Op * Real.sqrt C_up * C_g) *
                exteriorWeightSum A hA v₀ S_tail S k := by linarith
          _ ≤ (C_pi1 * Op + Op * Real.sqrt C_up * C_g) * (C_ext * θ ^ k) :=
                mul_le_mul_of_nonneg_left hk_ext (by positivity)
          _ = (C_pi1 * Op + Op * Real.sqrt C_up * C_g) * C_ext * θ ^ k := by ring
      calc
        2 * |A.krylovPolyInner vk Polynomial.X (nodePoly S) +
            A.krylovPolyInner vk Polynomial.X gk| / Hk1
            ≤ 2 * ((C_pi1 * Op + Op * Real.sqrt C_up * C_g) * C_ext * θ ^ k) / H0 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
                hH0_pos (hH_ge (k + 1))
        _ = C_E1 * θ ^ k := by dsimp only [C_E1]; ring
    have hH_le_succ : 0 ≤ Hk1 - Hk := sub_nonneg.mpr
      (hAh.restartedArnoldiResidualSq_le_succ (by omega) hv₀_norm hv₀_grade k)
    have hterm2 : |A.krylovPolyInner vk (Polynomial.X - Polynomial.C (ρ k)) (rk ^ 2) /
        (Hk * Hk1)| ≤ C_E2 * (Hk1 - Hk) := by
      rw [abs_div, abs_of_pos (mul_pos hHk_pos hHk1_pos)]
      have hadj : A.krylovPolyInner vk (Polynomial.X - Polynomial.C (ρ k)) (rk ^ 2) =
          A.krylovPolyInner vk ((Polynomial.X - Polynomial.C (ρ k)) * rk) rk := by
        rw [sq, hAh.krylovPolyInner_mul_right]
      have hnum2 : |A.krylovPolyInner vk (Polynomial.X - Polynomial.C (ρ k)) (rk ^ 2)| ≤
          2 * Op * (Hk * (Hk1 - Hk)) := by
        rw [hadj, krylovPolyInner_def, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
        have h1 := abs_real_inner_le_norm
          (aeval A.toEuclideanLin (Polynomial.X - Polynomial.C (ρ k))
            (aeval A.toEuclideanLin rk vk))
          (aeval A.toEuclideanLin rk vk)
        have hlin_vec : ∀ w : EuclideanSpace ℝ I,
            ‖aeval A.toEuclideanLin (Polynomial.X - Polynomial.C (ρ k)) w‖ ≤
              2 * Op * ‖w‖ := fun w ↦ by
          rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
            LinearMap.smul_apply, one_apply_eq_self]
          have hAw : ‖A.toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖ := by
            simpa [toEuclideanLin, toLpLin_apply] using A.l2_opNorm_mulVec w
          have hρw : ‖ρ k • w‖ ≤ Op * ‖w‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              ((abs_rayleighQuotient_le_opNorm A hvk_norm).trans (by dsimp only [Op]; linarith))
              (norm_nonneg w)
          calc
            ‖A.toEuclideanLin w - ρ k • w‖ ≤ ‖A.toEuclideanLin w‖ + ‖ρ k • w‖ := norm_sub_le _ _
            _ ≤ Op * ‖w‖ + Op * ‖w‖ := by
                have : ‖A‖ * ‖w‖ ≤ Op * ‖w‖ :=
                  mul_le_mul_of_nonneg_right (by dsimp only [Op]; linarith) (norm_nonneg w)
                linarith
            _ = 2 * Op * ‖w‖ := by ring
        have hrk_energy : ‖aeval A.toEuclideanLin rk vk‖ ^ 2 = Hk * (Hk1 - Hk) := by
          rw [← real_inner_self_eq_norm_sq, ← Matrix.krylovPolyInner_def]
          exact krylovPolyInner_residualPoly_self_eq hA hv₀_norm hv₀_grade k
        calc
          |⟪aeval A.toEuclideanLin (Polynomial.X - Polynomial.C (ρ k))
              (aeval A.toEuclideanLin rk vk), aeval A.toEuclideanLin rk vk⟫_ℝ|
              ≤ ‖aeval A.toEuclideanLin (Polynomial.X - Polynomial.C (ρ k))
                  (aeval A.toEuclideanLin rk vk)‖ * ‖aeval A.toEuclideanLin rk vk‖ := h1
          _ ≤ (2 * Op * ‖aeval A.toEuclideanLin rk vk‖) * ‖aeval A.toEuclideanLin rk vk‖ :=
                mul_le_mul_of_nonneg_right (hlin_vec _) (norm_nonneg _)
          _ = 2 * Op * ‖aeval A.toEuclideanLin rk vk‖ ^ 2 := by ring
          _ = 2 * Op * (Hk * (Hk1 - Hk)) := by rw [hrk_energy]
      calc
        |A.krylovPolyInner vk (Polynomial.X - Polynomial.C (ρ k)) (rk ^ 2)| / (Hk * Hk1)
            ≤ (2 * Op * (Hk * (Hk1 - Hk))) / (Hk * Hk1) :=
              div_le_div₀ (by positivity) hnum2 (mul_pos hHk_pos hHk1_pos) le_rfl
        _ = (2 * Op / Hk1) * (Hk1 - Hk) := by field_simp [hHk_pos.ne', hHk1_pos.ne']
        _ ≤ (2 * Op / H0) * (Hk1 - Hk) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) hH0_pos (hH_ge (k + 1))) hH_le_succ
        _ = C_E2 * (Hk1 - Hk) := by dsimp only [C_E2]
    rw [hE_eq]
    calc
      |2 * (A.krylovPolyInner vk Polynomial.X (nodePoly S) +
          A.krylovPolyInner vk Polynomial.X gk) / Hk1 +
          A.krylovPolyInner vk (Polynomial.X - Polynomial.C (ρ k)) (rk ^ 2) / (Hk * Hk1)|
          ≤ |2 * (A.krylovPolyInner vk Polynomial.X (nodePoly S) +
              A.krylovPolyInner vk Polynomial.X gk) / Hk1| +
            |A.krylovPolyInner vk (Polynomial.X - Polynomial.C (ρ k)) (rk ^ 2) / (Hk * Hk1)| :=
            abs_add_le _ _
      _ ≤ C_E1 * θ ^ k + C_E2 * (Hk1 - Hk) := add_le_add hterm1 hterm2
      _ ≤ C * ((Hk1 - Hk) + θ ^ k) := by
            have h1 : C_E1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
            have h2 : C_E2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
            have hth_nn : 0 ≤ θ ^ k := pow_nonneg hθ_pos.le k
            nlinarith
  have hH_sum : Summable (fun k ↦ A.restartedArnoldiResidualSq 2 v₀ (k + 1) -
      A.restartedArnoldiResidualSq 2 v₀ k) := by
    refine summable_of_sum_range_le (c := H_lim - H0) (fun k ↦ sub_nonneg.mpr
      (hAh.restartedArnoldiResidualSq_le_succ (by omega) hv₀_norm hv₀_grade k)) fun N ↦ ?_
    rw [Finset.sum_range_sub (A.restartedArnoldiResidualSq 2 v₀) N]
    have hN_le : A.restartedArnoldiResidualSq 2 v₀ N ≤ H_lim :=
      ge_of_tendsto hH (eventually_atTop.mpr ⟨N, fun m hm ↦
        hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade hm⟩)
    linarith
  have hθ_sum : Summable (fun k : ℕ ↦ θ ^ k) :=
    summable_geometric_of_lt_one hθ_pos.le hθ_lt
  have hE_sum : Summable (fun k ↦ |E k|) := by
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hE_ev
    refine (summable_nat_add_iff K₀).mp
      (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun n ↦ hK₀ (n + K₀) (Nat.le_add_left K₀ n))
        (((hH_sum.add hθ_sum).mul_left C).comp_injective (add_left_injective K₀)))
  exact ⟨C, θ, hC_pos, hθ_pos, hθ_lt, hκ_bdd, hE_ev, hE_sum⟩

end RayleighRecurrence

/-! ### 2. Even Rayleigh Quotient Convergence, Grade-Four Convergence, and Main Theorem -/

section GradeFourAndMain
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma eq_of_tendsto_polyNorm3_zero {f : ℕ → ℝ[X]} {p₁ p₂ : ℝ[X]}
    (hp₁ : p₁ ∈ Polynomial.degreeLE ℝ 3) (hp₂ : p₂ ∈ Polynomial.degreeLE ℝ 3)
    (hl₁ : Tendsto (fun k ↦ polyNorm3 (f k - p₁)) atTop (𝓝 0))
    (hl₂ : Tendsto (fun k ↦ polyNorm3 (f k - p₂)) atTop (𝓝 0)) : p₁ = p₂ := by
  refine sub_eq_zero.mp ((polyNorm3_eq_zero_iff (Submodule.sub_mem _ hp₁ hp₂)).mp
    (le_antisymm ?_ (polyNorm3_nonneg _)))
  refine ge_of_tendsto (by simpa using hl₁.add hl₂) (Eventually.of_forall fun k ↦ ?_)
  rw [show p₁ - p₂ = -(f k - p₁) + (f k - p₂) by ring]
  exact (polyNorm3_add_le _ _).trans_eq (by rw [polyNorm3_neg])

private lemma tendsto_cubicResidualCoeff_of_even_odd {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {H_lim : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {pStar qStar : ℝ[X]} (hpStar_monic : pStar.Monic) (hpStar_deg : pStar.natDegree = 2)
    (hqStar_monic : qStar.Monic) (hqStar_deg : qStar.natDegree = 2)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0)) :
    Tendsto (cubicResidualCoeff A v₀ (pStar * qStar)) atTop (𝓝 0) := by
  obtain ⟨-, -, pStar', qStar', -, -, hp'_m, hp'_d, hq'_m, hq'_d, hp'_l, hq'_l, hQ'_l, -⟩ :=
    restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade hH
  have hp_eq : pStar' = pStar := eq_of_tendsto_polyNorm3_zero
    (Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hp'_m.ne_zero, hp'_d]; norm_num))
    (Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hpStar_monic.ne_zero, hpStar_deg]; norm_num))
    hp'_l hpStar
  have hq_eq : qStar' = qStar := eq_of_tendsto_polyNorm3_zero
    (Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hq'_m.ne_zero, hq'_d]; norm_num))
    (Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hqStar_monic.ne_zero, hqStar_deg]; norm_num))
    hq'_l hqStar
  rw [hp_eq, hq_eq] at hQ'_l
  exact tendsto_cubicResidualCoeff_zero A v₀ hQ'_l

/-- Section 5 unlabelled dichotomy and finite-total-variation convergence lemma: for any
$\eta \in (\vartheta, 1)$, either $|\alpha_k| < \eta^k$ eventually (so $\alpha_k = O(\eta^k)$) or
$|\alpha_k| \ge \eta^k$ eventually with fixed nonzero sign, $\sum_{k=0}^\infty |\rho_{2k+2} -
\rho_{2k}| < \infty$, and $\rho_{2k} \to \rho_*$. -/
theorem rayleighQuotient_even_dichotomy_and_tendsto {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (hne : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ (k + 1) ≠
      A.restartedArnoldiResidualSq 2 v₀ k)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H_lim : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {pStar qStar : ℝ[X]} (hpStar_monic : pStar.Monic) (hpStar_deg : pStar.natDegree = 2)
    (hqStar_monic : qStar.Monic) (hqStar_deg : qStar.natDegree = 2)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    (hS_card : (limitActiveEigenvalues S_tail (pStar * qStar) H_lim).card = 4)
    (hgrade4 : ∃ vStar : EuclideanSpace ℝ I,
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        A.krylovBreakdownIdx vStar = 4) :
    let ρ : ℕ → ℝ := fun k ↦ rayleighQuotient A (A.restartedArnoldiSeq 2 v₀ k)
    let α : ℕ → ℝ := cubicResidualCoeff A v₀ (pStar * qStar)
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ η : ℝ, θ < η → η < 1 →
        (((∀ᶠ k in atTop, |α k| < η ^ k) ∧ ∃ C₁ > 0, ∀ k, |α k| ≤ C₁ * η ^ k) ∨
          ((∀ᶠ k in atTop, η ^ k ≤ |α k|) ∧
            ((∀ᶠ k in atTop, 0 < α k) ∨ (∀ᶠ k in atTop, α k < 0)))) ∧
        ¬ ((∀ᶠ k in atTop, |α k| < η ^ k) ∧ (∀ᶠ k in atTop, η ^ k ≤ |α k|)) ∧
        Summable (fun k : ℕ ↦ |ρ (2 * (k + 1)) - ρ (2 * k)|) ∧
        ∃ ρStar : ℝ, Tendsto (fun k : ℕ ↦ ρ (2 * k)) atTop (𝓝 ρStar) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨C₁, θ₁, hC₁_pos, hθ₁_pos, hθ₁_lt, hα_step⟩ :=
    abs_cubicResidualCoeff_sub_le hA hv₀_norm hv₀_grade hne hS_tail hH
      hpStar_monic hpStar_deg hqStar_monic hqStar_deg hpStar hqStar hS_card hgrade4
  obtain ⟨C₂, θ₂, hC₂_pos, hθ₂_pos, hθ₂_lt, hκ_bdd, -, hE_sum⟩ :=
    exists_rayleighQuotient_recurrence hA hv₀_norm hv₀_grade hne hS_tail hH
      hpStar_monic hpStar_deg hqStar_monic hqStar_deg hpStar hqStar hS_card hgrade4
  have hα_lim := tendsto_cubicResidualCoeff_of_even_odd hA hv₀_norm hv₀_grade hH
    hpStar_monic hpStar_deg hqStar_monic hqStar_deg hpStar hqStar
  let ρ : ℕ → ℝ := fun k ↦ rayleighQuotient A (A.restartedArnoldiSeq 2 v₀ k)
  let α : ℕ → ℝ := cubicResidualCoeff A v₀ (pStar * qStar)
  let κ : ℕ → ℝ := fun k ↦
    2 * krylovGramDet4 A (A.restartedArnoldiSeq 2 v₀ k) /
      (A.restartedArnoldiResidualSq 2 v₀ k ^ 2 * A.restartedArnoldiResidualSq 2 v₀ (k + 1))
  let E : ℕ → ℝ := fun k ↦ ρ (k + 2) - ρ k + κ k * α k
  let θ := max θ₁ θ₂
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθ₁_pos (le_max_left _ _)
  have hθ_lt : θ < 1 := max_lt hθ₁_lt hθ₂_lt
  let C := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  let M := ‖A‖
  have hα_ev : ∀ᶠ k in atTop, |α (k + 1) - α k| ≤ C * (α k ^ 2 + θ ^ k) := by
    refine hα_step.mono fun k hk ↦ hk.trans ?_
    exact mul_le_mul (le_max_left C₁ C₂)
      (add_le_add_right (pow_le_pow_left₀ hθ₁_pos.le (le_max_left θ₁ θ₂) k) (α k ^ 2))
      (by positivity) hC_pos.le
  have hκ_ev : ∀ k : ℕ, 0 ≤ κ k ∧ κ k ≤ C := fun k ↦
    ⟨(hκ_bdd k).1, (hκ_bdd k).2.trans (le_max_right C₁ C₂)⟩
  have hρ_bdd : ∀ k : ℕ, |ρ k| ≤ M := fun k ↦
    abs_rayleighQuotient_le_opNorm A
      (hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k)
  refine ⟨θ, hθ_pos, hθ_lt, fun η hθη hη_lt ↦ ?_⟩
  exact alpha_rho_dichotomy_and_tendsto (α := α) (ρ := ρ) (κ := κ) (E := E)
    hC_pos.le hθ_pos hθη hη_lt hα_lim hα_ev
    (Eventually.of_forall fun _ ↦ by dsimp only [E]; ring) hκ_ev hE_sum hρ_bdd

private lemma sum_equiv_fin_four {T : Finset ℝ} (e : Fin 4 ≃ ↥T) {M : Type*} [AddCommMonoid M]
    (f : ℝ → M) :
    ∑ i : Fin 4, f (e i : ℝ) = ∑ μ ∈ T, f μ := by
  calc
    ∑ i : Fin 4, f (e i : ℝ) = ∑ x : ↥T, f (x : ℝ) :=
      Fintype.sum_equiv e (fun i ↦ f (e i : ℝ)) (fun x ↦ f (x : ℝ)) fun _ ↦ rfl
    _ = ∑ μ ∈ T, f μ := Finset.sum_coe_sort T f

/-- Section 5 grade-four convergence theorem (`\label{sec:S4}`): when
`limitActiveEigenvalues S_tail (pStar * qStar) H` has cardinality `4`, both the even-index
subsequence `(v_{2j})` and the odd-index subsequence `(v_{2j+1})` converge. -/
theorem tendsto_restartedArnoldiSeq_of_limitActive_card_eq_four {A : Matrix I I ℝ}
    (hA : A.IsSymm) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (hne : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ (k + 1) ≠
      A.restartedArnoldiResidualSq 2 v₀ k)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    {pStar qStar : ℝ[X]} (hpStar_monic : pStar.Monic) (hpStar_deg : pStar.natDegree = 2)
    (hqStar_monic : qStar.Monic) (hqStar_deg : qStar.natDegree = 2)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    (hcard : (limitActiveEigenvalues S_tail (pStar * qStar) H).card = 4) :
    (∃ vStar : EuclideanSpace ℝ I,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) atTop (𝓝 vStar)) ∧
    (∃ wStar : EuclideanSpace ℝ I,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + 1)) atTop (𝓝 wStar)) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  by_cases hconv : ∃ vStar : EuclideanSpace ℝ I,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) atTop (𝓝 vStar)
  · obtain ⟨vStar, hvStar⟩ := hconv
    exact ⟨⟨vStar, hvStar⟩, ⟨A.arnoldiMap 2 vStar,
      hAh.tendsto_odd_of_tendsto_even_restartedArnoldiSeq (by omega) hv₀_norm hv₀_grade hvStar⟩⟩
  · have hp3 : pStar ∈ Polynomial.degreeLE ℝ 3 := Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hpStar_monic.ne_zero, hpStar_deg]; norm_num)
    have hq3 : qStar ∈ Polynomial.degreeLE ℝ 3 := Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hqStar_monic.ne_zero, hqStar_deg]; norm_num)
    have hgrade4 :=
      exists_grade_four_even_clusterPt_of_not_tendsto hA hv₀_norm hv₀_grade hconv
    obtain ⟨θ, hθ_pos, hθ_lt, hdich⟩ := rayleighQuotient_even_dichotomy_and_tendsto
      hA hv₀_norm hv₀_grade hne hS_tail hH hpStar_monic hpStar_deg hqStar_monic hqStar_deg
      hpStar hqStar hcard hgrade4
    obtain ⟨-, -, -, ρStar, hρ_lim⟩ := hdich ((1 + θ) / 2) (by linarith) (by linarith)
    let S := limitActiveEigenvalues S_tail (pStar * qStar) H
    let u := hAh.activeUnitEigenvector v₀
    let Ω : Set (EuclideanSpace ℝ I) := {vStar |
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j))}
    have hS_sub := (activeEigenvalues_clusterPt_subset_limitActive hA hv₀_norm hv₀_grade
      hS_tail hH hp3 hq3 hpStar hqStar).1
    have hpoly_eq := (restartedArnoldi_two_clusterPt_poly_eq hA hv₀_norm hv₀_grade hH
      hp3 hq3 hpStar hqStar).1
    have hfin : Ω.Finite := by
      by_cases hΩ_ne : Ω.Nonempty
      · obtain ⟨vRef, hvRef⟩ := hΩ_ne
        let e : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hcard)).symm
        let lam : Fin 4 → ℝ := fun i ↦ (e i : ℝ)
        have hlam_inj : Function.Injective lam := Subtype.val_injective.comp e.injective
        let w : EuclideanSpace ℝ I → Fin 4 → ℝ := fun z i ↦ ⟪u (lam i), z⟫_ℝ ^ 2
        have hsys : ∀ z ∈ Ω,
            (∑ i : Fin 4, w z i = 1) ∧
            (∑ i : Fin 4, w z i * lam i = ρStar) ∧
            (∑ i : Fin 4, w z i * pStar.eval (lam i) = 0) ∧
            (∑ i : Fin 4, w z i * lam i * pStar.eval (lam i) = 0) ∧
            z = ∑ i : Fin 4, ⟪u (lam i), z⟫_ℝ • u (lam i) := fun z hz ↦ by
          have hz_cl : MapClusterPt z atTop
              (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) := hz
          have hz0 : MapClusterPt z atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + 0)) := by
            simpa using hz_cl
          obtain ⟨hz_sum, hz_sq, hz_inner⟩ := clusterPt_restartedArnoldiSeq_subset_expansion
            hA hv₀_norm hv₀_grade 0 hz0 (hS_sub 0 z hz0)
          have hρ_cl : MapClusterPt (rayleighQuotient A z) atTop
              (fun j : ℕ ↦ rayleighQuotient A (A.restartedArnoldiSeq 2 v₀ (2 * j))) :=
            Filter.mapClusterPt_comp_of_continuousAt hz_cl
              (continuous_rayleighQuotient A).continuousAt
          have hρz : rayleighQuotient A z = ρStar := by
            by_contra hne_ρ
            obtain ⟨U, V, hU, hV, hρU, hρV, hdisj⟩ := t2_separation hne_ρ
            obtain ⟨n, hnU, hnV⟩ :=
              ((mapClusterPt_iff_frequently.mp hρ_cl U (hU.mem_nhds hρU)).and_eventually
                (hρ_lim.eventually (hV.mem_nhds hρV))).exists
            exact Set.disjoint_left.mp hdisj hnU hnV
          have hpz : A.arnoldiPoly 2 z = pStar := (hpoly_eq z hz_cl).1
          have horth1 : A.krylovPolyInner z pStar 1 = 0 :=
            hpz ▸ A.arnoldiPoly_orthog_degreeLT 2 z (Polynomial.mem_degreeLT.mpr (by simp))
          have horthX : A.krylovPolyInner z pStar Polynomial.X = 0 :=
            hpz ▸ A.arnoldiPoly_orthog_degreeLT 2 z
              (Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; norm_num))
          refine ⟨(sum_equiv_fin_four e (fun μ ↦ ⟪u μ, z⟫_ℝ ^ 2)).trans hz_sq, ?_, ?_, ?_,
            hz_sum.trans (sum_equiv_fin_four e (fun μ ↦ ⟪u μ, z⟫_ℝ • u μ)).symm⟩
          · dsimp only [w, lam]
            rw [← hρz, rayleighQuotient_eq_krylovPolyInner, hz_inner Polynomial.X 1,
              sum_equiv_fin_four e (fun μ ↦ ⟪u μ, z⟫_ℝ ^ 2 * μ)]
            exact Finset.sum_congr rfl fun μ _ ↦ by
              dsimp only [u, hAh]; rw [Polynomial.eval_X, Polynomial.eval_one]; ring
          · dsimp only [w, lam]
            rw [horth1.symm.trans (hz_inner pStar 1),
              sum_equiv_fin_four e (fun μ ↦ ⟪u μ, z⟫_ℝ ^ 2 * pStar.eval μ)]
            exact Finset.sum_congr rfl fun μ _ ↦ by
              dsimp only [u, hAh]; rw [Polynomial.eval_one]; ring
          · dsimp only [w, lam]
            rw [horthX.symm.trans (hz_inner pStar Polynomial.X),
              sum_equiv_fin_four e (fun μ ↦ ⟪u μ, z⟫_ℝ ^ 2 * μ * pStar.eval μ)]
            exact Finset.sum_congr rfl fun μ _ ↦ by
              dsimp only [u, hAh]; rw [Polynomial.eval_X]; ring
        obtain ⟨href_1, href_x, href_p, href_xp, -⟩ := hsys vRef hvRef
        refine ((finite_setOf_sq_eq (w vRef)).image
          (fun α : Fin 4 → ℝ ↦ ∑ i : Fin 4, α i • u (lam i))).subset fun vStar hvStar ↦ ?_
        obtain ⟨hv_1, hv_x, hv_p, hv_xp, hv_vec⟩ := hsys vStar hvStar
        have hw_eq := unique_eval_four_system hlam_inj hpStar_monic hpStar_deg
          (hv_1.trans href_1.symm) (hv_x.trans href_x.symm)
          (hv_p.trans href_p.symm) (hv_xp.trans href_xp.symm)
        exact ⟨fun i ↦ ⟪u (lam i), vStar⟫_ℝ, fun i ↦ congr_fun hw_eq i, hv_vec.symm⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hΩ_ne]; exact Set.finite_empty
    have hmaps : ∀ᶠ j in atTop,
        A.restartedArnoldiSeq 2 v₀ (2 * j) ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 :=
      Eventually.of_forall fun j ↦ by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade (2 * j)
    have hstep : Tendsto
        (fun j : ℕ ↦ dist (A.restartedArnoldiSeq 2 v₀ (2 * (j + 1)))
          (A.restartedArnoldiSeq 2 v₀ (2 * j))) atTop (𝓝 0) :=
      ((hAh.tendsto_dist_restartedArnoldiSeq_add_two (by omega) hv₀_norm hv₀_grade).comp
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ (by omega : N ≤ 2 * j)⟩)).congr fun j ↦ by
          dsimp only [Function.comp_apply]; rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    obtain ⟨vStar, -, hvStar_lim⟩ :=
      Filter.exists_tendsto_atTop_of_setOf_mapClusterPt_finite
        (isCompact_sphere (0 : EuclideanSpace ℝ I) 1) hmaps hstep hfin
    exact ⟨⟨vStar, hvStar_lim⟩, ⟨A.arnoldiMap 2 vStar,
      hAh.tendsto_odd_of_tendsto_even_restartedArnoldiSeq (by omega) hv₀_norm hv₀_grade hvStar_lim⟩⟩

/-- **Main Theorem (`\label{thm:main}`)**: if $A = A^T \in \mathbb{R}^{I \times I}$, $s = 2$, and
$v_0 \in \mathbb{R}^I$ has unit Euclidean norm $\|v_0\| = 1$ and Krylov grade $d(A, v_0) \ge 3$,
then the even-index sequence $\{v_{2k}\}$ in the restarted Arnoldi algorithm converges to a single
limit vector, and hence the odd-index sequence $\{v_{2k+1}\}$ also converges to a single limit
vector. -/
theorem restartedArnoldi_two_converges {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) :
    (∃ vStar : EuclideanSpace ℝ I,
      Tendsto (fun k : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * k)) atTop (𝓝 vStar)) ∧
    (∃ wStar : EuclideanSpace ℝ I,
      Tendsto (fun k : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * k + 1)) atTop (𝓝 wStar)) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  by_cases hstat : ∃ k : ℕ,
      A.restartedArnoldiResidualSq 2 v₀ (k + 1) = A.restartedArnoldiResidualSq 2 v₀ k
  · exact hAh.tendsto_restartedArnoldiSeq_of_residualSq_eq (by omega) hv₀_norm hv₀_grade hstat
  · push Not at hstat
    obtain ⟨H, -, hH, -⟩ :=
      hAh.exists_tendsto_restartedArnoldiResidualSq (by omega) hv₀_norm hv₀_grade
    obtain ⟨-, -, pStar, qStar, -, -, hp_m, hp_d, hq_m, hq_d, hp_l, hq_l, -, -⟩ :=
      restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade hH
    have hp3 : pStar ∈ Polynomial.degreeLE ℝ 3 := Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hp_m.ne_zero, hp_d]; norm_num)
    have hq3 : qStar ∈ Polynomial.degreeLE ℝ 3 := Polynomial.mem_degreeLE.mpr
      (by rw [Polynomial.degree_eq_natDegree hq_m.ne_zero, hq_d]; norm_num)
    obtain ⟨K_stab, hK_stab⟩ := exists_stabilized_activeEigenvalues hA v₀
    obtain ⟨-, hcard_ge, hcard_le⟩ := activeEigenvalues_clusterPt_subset_limitActive
      hA hv₀_norm hv₀_grade hK_stab hH hp3 hq3 hp_l hq_l
    have hcases : (limitActiveEigenvalues
        (hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ K_stab)) (pStar * qStar) H).card = 3 ∨
      (limitActiveEigenvalues
        (hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ K_stab))
          (pStar * qStar) H).card = 4 := by
      omega
    rcases hcases with hcard3 | hcard4
    · exact tendsto_restartedArnoldiSeq_of_limitActive_card_eq_three
        hA hv₀_norm hv₀_grade hK_stab hH hp3 hq3 hp_l hq_l hcard3
    · exact tendsto_restartedArnoldiSeq_of_limitActive_card_eq_four
        hA hv₀_norm hv₀_grade hstat hK_stab hH hp_m hp_d hq_m hq_d hp_l hq_l hcard4

end GradeFourAndMain

end Papers.arxiv_2610_16492

end
