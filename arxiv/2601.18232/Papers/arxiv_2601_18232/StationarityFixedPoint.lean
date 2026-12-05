module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18232.StationarityEquiv

/-!
# Stationary Points of Bethe Free Energy and SPA Fixed Points (`arXiv:2601.18232v1`)

This module completes Appendix C, Theorem 12 (`thm:stationary:fixedpoint`,
`main_long.tex:1207-1272`) of Zhou and Vontobel (`arXiv:2601.18232v1`) using only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Forward direction (`betheStationaryPoint_to_spaFixedPoint`)**:
   Every interior stationary point $\boldsymbol{\beta}$ of $F_{\mathrm{B}}(\boldsymbol{\theta})$
   (with $\boldsymbol{\theta}, \boldsymbol{\beta}$ in `Complex.slitPlane`) gives rise to a
   non-diagonal Hermitian SPA fixed point `m : SPAMessages n` with nonzero normalization
   denominators and `spaFixedPointBelief θ 0 m = β`.
2. **Sharp repaired reverse direction and positive-real biconditional**:
   `SPAMessagesLogCompatible` isolates principal-branch logarithm additivity, yielding
   `spaFixedPoint_to_betheStationaryPoint`, the explicit argument-sum criterion
   `spaFixedPoint_to_betheStationaryPoint_of_arg_bounds`, and the unconditional positive-real
   biconditional `interiorStationaryPoint_iff_spaFixedPoint_pos`.

The $2 \times 2$ branch-cut/phase-wrapping counterexample to the unconstrained reverse direction and
the complex non-vacuity witness live in `StationarityCounterexample.lean`.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-- Entrywise extensionality for $2 \times 2$ complex matrices. -/
lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext x y; fin_cases x <;> fin_cases y <;> assumption

private lemma deEdgeWeightMat_zero_ne_zero {θ : ℂ} (hθ : θ ≠ 0) (x x' : Fin 2) :
    deEdgeWeightMat θ 0 x x' ≠ 0 := by
  fin_cases x <;> fin_cases x'
  · simp [deEdgeWeightMat_zero_zero]
  · simp [deEdgeWeightMat_zero_one, hθ]
  · simp [deEdgeWeightMat_one_zero, hθ]
  · simp [deEdgeWeightMat_one_one, hθ]

private lemma deEdgeWeightMat_zero_mem_slitPlane' {θ : ℂ} (hθ : θ ∈ Complex.slitPlane)
    (x x' : Fin 2) : deEdgeWeightMat θ 0 x x' ∈ Complex.slitPlane := by
  have hst : star θ ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union] at hθ ⊢
    rcases hθ with hre | him
    · left; simpa using hre
    · right; simpa using him
  fin_cases x <;> fin_cases x'
  · simp [deEdgeWeightMat_zero_zero]
  · simpa [deEdgeWeightMat_zero_one, Complex.star_def] using hst
  · simpa [deEdgeWeightMat_one_zero] using hθ
  · change deEdgeWeightMat θ 0 1 1 ∈ Complex.slitPlane
    rw [deEdgeWeightMat_one_one_normSq, add_zero, Complex.slitPlane_eq_union]
    left
    change 0 < ((‖θ‖ ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hθ))

private lemma deEdgeWeightMat_isHermitian' (θ : ℂ) (ε : ℝ) :
    (deEdgeWeightMat θ ε).IsHermitian := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.conjTranspose_apply, deEdgeWeightMat_zero_zero, deEdgeWeightMat_zero_one,
      deEdgeWeightMat_one_zero, deEdgeWeightMat_one_one, mul_comm]

private lemma slitPlane_not_negReal' {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ¬(z.re < 0 ∧ z.im = 0) := by
  rw [Complex.slitPlane_eq_union] at hz
  rcases hz with hre | him
  · exact fun h => not_lt_of_gt hre h.1
  · exact fun h => him h.2

private lemma log_mat_isHermitian' {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (hcut : ∀ l k, M l k ∈ Complex.slitPlane) :
    (Matrix.of fun l k => Complex.log (M l k)).IsHermitian := by
  ext l k
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hz0 : M k l ≠ 0 := Complex.slitPlane_ne_zero (hcut k l)
  have hstar0 : star (M k l) ≠ 0 := star_ne_zero.mpr hz0
  have hconj : Complex.log (star (M k l)) = star (Complex.log (M k l)) := by
    rw [← cLog_of_ne_zero hstar0, ← cLog_of_ne_zero hz0]
    exact cLog_conj (slitPlane_not_negReal' (hcut k l))
  rw [← hconj]
  congr 1
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM l) k

/-- A $2 \times 2$ Hermitian matrix with unit diagonal and off-diagonal entry $u$ satisfying
$|u|^2 < 1$ is strictly positive definite. -/
lemma posDef_fin2_of_unit_diag {u : ℂ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = u) (h10 : M 1 0 = star u) (h11 : M 1 1 = 1)
    (hu : Complex.normSq u < 1) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [Matrix.conjTranspose_apply, h00, h01, h10, h11]
  · set a : ℂ := x 0
    set b : ℂ := x 1
    have hdot : star x ⬝ᵥ M.mulVec x =
        ((Complex.normSq a + Complex.normSq b + 2 * (star a * u * b).re : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        h00, h01, h10, h11, a, b]
      apply Complex.ext
      · simp [Complex.normSq_apply]; ring
      · simp; ring
    rw [hdot, Complex.lt_def]
    refine ⟨?_, rfl⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    have hsq : Complex.normSq (a + u * b) =
        Complex.normSq a + 2 * (star a * u * b).re + Complex.normSq u * Complex.normSq b := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    by_cases hb : b = 0
    · have ha : a ≠ 0 := fun ha0 => hx (by ext i; fin_cases i <;> simp [a, b, ha0, hb])
      have hna : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
      simpa [hb] using hna
    · have hnb : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
      have hns : 0 ≤ Complex.normSq (a + u * b) := Complex.normSq_nonneg _
      nlinarith

private lemma entrySum_pos_im_zero_of_isHermitian_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (hre : 0 < (entrySum M).re) :
    (entrySum M).im = 0 ∧ 0 < (entrySum M).re := by
  have him : (entrySum M).im = 0 := by
    have hstar : star (entrySum M) = entrySum M := by
      calc star (entrySum M)
          = ∑ l : Fin m, ∑ k : Fin m, star (M l k) := by
            rw [entrySum_eq_sum]; simp only [star_sum]
        _ = ∑ l : Fin m, ∑ k : Fin m, M k l :=
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM k) l
        _ = ∑ k : Fin m, ∑ l : Fin m, M k l := Finset.sum_comm
        _ = entrySum M := (entrySum_eq_sum M).symm
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact ⟨him, hre⟩

private lemma spaUnnormLeftBelief_isHermitian {n : ℕ} {m : SPAMessages n}
    (hherm : IsHermitianSPAMessages m) (i : Fin n) :
    (spaUnnormLeftBelief m i).IsHermitian := by
  rw [isHermitianSPAMessages_def] at hherm
  ext l k
  simp only [Matrix.conjTranspose_apply, spaUnnormLeftBelief_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (hherm i j).1 (if j = l then 1 else 0)) (if j = k then 1 else 0)

private lemma spaUnnormRightBelief_isHermitian {n : ℕ} {m : SPAMessages n}
    (hherm : IsHermitianSPAMessages m) (j : Fin n) :
    (spaUnnormRightBelief m j).IsHermitian := by
  rw [isHermitianSPAMessages_def] at hherm
  ext l k
  simp only [Matrix.conjTranspose_apply, spaUnnormRightBelief_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (hherm i j).2.1 (if i = l then 1 else 0)) (if i = k then 1 else 0)

private lemma marginalMat_spaUnnormLeftBelief {n : ℕ} (m : SPAMessages n) (i j : Fin n) :
    marginalMat (spaUnnormLeftBelief m i) j =
      hadamardMul (m.muLeftL i j) (spaLeftCheckUpdate (m.muLeftL i) j) := by
  set S : Finset (Fin n) := Finset.univ.erase j
  have hpeel : ∀ l k : Fin n,
      spaUnnormLeftBelief m i l k =
        m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0) *
          ∏ j' ∈ S, m.muLeftL i j' (if j' = l then 1 else 0) (if j' = k then 1 else 0) :=
    fun l k => by
      rw [spaUnnormLeftBelief_apply]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [marginalMat_zero_zero, hadamardMul_apply, spaLeftCheckUpdate_zero_zero]
    have hsplit : ∀ l ∈ S,
        (∑ k ∈ S, spaUnnormLeftBelief m i l k) =
          spaUnnormLeftBelief m i l l + ∑ k ∈ S.erase l, spaUnnormLeftBelief m i l k :=
      fun l hl => (Finset.add_sum_erase S (fun k => spaUnnormLeftBelief m i l k) hl).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hlj : j ≠ l := (Finset.ne_of_mem_erase hl).symm
      rw [hpeel l l]; simp only [hlj, ↓reduceIte]
      rw [← Finset.mul_prod_erase S _ hl]; simp only [↓reduceIte]
      congr 2
      refine Finset.prod_congr rfl fun j'' hj'' => ?_
      simp [Finset.ne_of_mem_erase hj'']
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlj : j ≠ l := (Finset.ne_of_mem_erase hl).symm
      have hkj : j ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
      have hkl : k ≠ l := Finset.ne_of_mem_erase hk
      rw [hpeel l k]; simp only [hlj, hkj, ↓reduceIte]
      rw [← Finset.mul_prod_erase S _ hl, ← Finset.mul_prod_erase (S.erase l) _ hk]
      simp only [↓reduceIte, hkl, hkl.symm, mul_assoc]
      congr 3
      refine Finset.prod_congr rfl fun j'' hj'' => ?_
      simp [Finset.ne_of_mem_erase hj'', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj'')]
  · simp only [marginalMat_zero_one, hadamardMul_apply, spaLeftCheckUpdate_zero_one,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : j ≠ l := (Finset.ne_of_mem_erase hl).symm
    rw [hpeel l j]; simp only [hlj, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hl]; simp only [↓reduceIte, hlj.symm]
    congr 2
    refine Finset.prod_congr rfl fun j'' hj'' => ?_
    simp [Finset.ne_of_mem_erase hj'', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj'')]
  · simp only [marginalMat_one_zero, hadamardMul_apply, spaLeftCheckUpdate_one_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [hpeel j k]; simp only [hkj, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hk]; simp only [↓reduceIte, hkj.symm]
    congr 2
    refine Finset.prod_congr rfl fun j'' hj'' => ?_
    simp [Finset.ne_of_mem_erase hj'', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj'')]
  · simp only [marginalMat_one_one, hadamardMul_apply, spaLeftCheckUpdate_one_one]
    rw [hpeel j j]; simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j' hj' => ?_
    simp [Finset.ne_of_mem_erase hj']

private lemma marginalMat_spaUnnormRightBelief {n : ℕ} (m : SPAMessages n) (i j : Fin n) :
    marginalMat (spaUnnormRightBelief m j) i =
      hadamardMul (m.muRightR i j) (spaRightCheckUpdate (fun i' => m.muRightR i' j) i) := by
  let m' : SPAMessages n :=
    { muLeftL := fun j' i' => m.muRightR i' j'
      muRightL := m.muRightL
      muLeftR := m.muLeftR
      muRightR := m.muRightR }
  have h := marginalMat_spaUnnormLeftBelief m' j i
  have h1 : spaUnnormLeftBelief m' j = spaUnnormRightBelief m j := by
    ext l k; simp [spaUnnormLeftBelief_apply, spaUnnormRightBelief_apply, m']
  rw [h1] at h
  simpa [m', spaRightCheckUpdate_def] using h

private noncomputable def lagrangianSPAMessages {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (lL lR : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ) : SPAMessages n where
  muLeftL := fun i j => Matrix.of fun x x' => Complex.exp (lL i j x x')
  muRightL := fun i j => Matrix.of fun x x' =>
    (deEdgeWeightMat (θ i j) 0 x x')⁻¹ * Complex.exp (lR i j x x')
  muLeftR := fun i j => Matrix.of fun x x' =>
    (deEdgeWeightMat (θ i j) 0 x x')⁻¹ * Complex.exp (lL i j x x')
  muRightR := fun i j => Matrix.of fun x x' => Complex.exp (lR i j x x')

private lemma lagrangianSPAMessages_spec {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {β : PseudoBelief n}
    (hβ : IsInteriorBelief β) (hθ : MatrixInSlitPlane θ) (hβcut : BeliefInSlitPlane β)
    {γL γR : Fin n → ℝ} {γE : Fin n → Fin n → ℝ}
    {lL lR : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hherm : ∀ i j, (lL i j).IsHermitian ∧ (lR i j).IsHermitian)
    (hbE : ∀ i j x x',
      Complex.log (β.bE i j x x') =
        -Complex.log (deEdgeWeightMat (θ i j) 0 x x') +
          lL i j x x' + lR i j x x' - 1 + (γE i j : ℂ))
    (hbL : ∀ i l k,
      Complex.log (β.bL i l k) =
        (∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) -
          1 - (γL i : ℂ))
    (hbR : ∀ j l k,
      Complex.log (β.bR j l k) =
        (∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) -
          1 - (γR j : ℂ)) :
    let m := lagrangianSPAMessages θ lL lR
    IsSPAFixedPoint θ 0 m ∧
    IsNonDiagonalSPAMessages m ∧
    IsHermitianSPAMessages m ∧
    SPAMessagesNonzeroDenom θ m ∧
    spaFixedPointBelief θ 0 m = β := by
  intro m
  rw [isInteriorBelief_def] at hβ
  rw [matrixInSlitPlane_def] at hθ
  rw [beliefInSlitPlane_def] at hβcut
  have hW0 : ∀ i j x x', deEdgeWeightMat (θ i j) 0 x x' ≠ 0 := fun i j x x' =>
    deEdgeWeightMat_zero_ne_zero (Complex.slitPlane_ne_zero (hθ i j)) x x'
  have hnd : IsNonDiagonalSPAMessages m := by
    rw [isNonDiagonalSPAMessages_def]
    intro i j
    refine ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _,
      Complex.exp_ne_zero _, Complex.exp_ne_zero _,
      mul_ne_zero (inv_ne_zero (hW0 i j 0 1)) (Complex.exp_ne_zero _),
      mul_ne_zero (inv_ne_zero (hW0 i j 1 0)) (Complex.exp_ne_zero _),
      mul_ne_zero (inv_ne_zero (hW0 i j 0 1)) (Complex.exp_ne_zero _),
      mul_ne_zero (inv_ne_zero (hW0 i j 1 0)) (Complex.exp_ne_zero _)⟩
  have hmHerm : IsHermitianSPAMessages m := by
    rw [isHermitianSPAMessages_def]
    intro i j
    have hW := deEdgeWeightMat_isHermitian' (θ i j) 0
    have hL : (m.muLeftL i j).IsHermitian := by
      ext x x'
      simp only [m, lagrangianSPAMessages, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def]
      congr 1; simpa [Matrix.conjTranspose_apply] using (hherm i j).1.apply x x'
    have hR : (m.muRightR i j).IsHermitian := by
      ext x x'
      simp only [m, lagrangianSPAMessages, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def]
      congr 1; simpa [Matrix.conjTranspose_apply] using (hherm i j).2.apply x x'
    have hRL : (m.muRightL i j).IsHermitian := by
      ext x x'
      simp only [m, lagrangianSPAMessages, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
        star_inv₀]
      have hWx : star (deEdgeWeightMat (θ i j) 0 x' x) = deEdgeWeightMat (θ i j) 0 x x' := by
        simpa [Matrix.conjTranspose_apply] using hW.apply x x'
      have hRx : star (lR i j x' x) = lR i j x x' := by
        simpa [Matrix.conjTranspose_apply] using (hherm i j).2.apply x x'
      rw [hWx, Complex.star_def, ← Complex.exp_conj, ← Complex.star_def, hRx, mul_comm]
    have hLR : (m.muLeftR i j).IsHermitian := by
      ext x x'
      simp only [m, lagrangianSPAMessages, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
        star_inv₀]
      have hWx : star (deEdgeWeightMat (θ i j) 0 x' x) = deEdgeWeightMat (θ i j) 0 x x' := by
        simpa [Matrix.conjTranspose_apply] using hW.apply x x'
      have hLx : star (lL i j x' x) = lL i j x x' := by
        simpa [Matrix.conjTranspose_apply] using (hherm i j).1.apply x x'
      rw [hWx, Complex.star_def, ← Complex.exp_conj, ← Complex.star_def, hLx, mul_comm]
    exact ⟨hL, hR, hRL, hLR⟩
  have hpoly := (mem_beliefPolytope_iff β).mp hβ.1
  have hbL_eq : ∀ i : Fin n,
      β.bL i = Complex.exp (-1 - (γL i : ℂ)) • spaUnnormLeftBelief m i := fun i => by
    ext l k
    have hb0 : β.bL i l k ≠ 0 := Complex.slitPlane_ne_zero (hβcut.1 i l k)
    calc β.bL i l k
        = Complex.exp (Complex.log (β.bL i l k)) := (Complex.exp_log hb0).symm
      _ = Complex.exp (-1 - (γL i : ℂ) +
            ∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) := by
          rw [hbL i l k]; ring_nf
      _ = Complex.exp (-1 - (γL i : ℂ)) * spaUnnormLeftBelief m i l k := by
          rw [Complex.exp_add, Complex.exp_sum, spaUnnormLeftBelief_apply]; rfl
  have hbR_eq : ∀ j : Fin n,
      β.bR j = Complex.exp (-1 - (γR j : ℂ)) • spaUnnormRightBelief m j := fun j => by
    ext l k
    have hb0 : β.bR j l k ≠ 0 := Complex.slitPlane_ne_zero (hβcut.2.1 j l k)
    calc β.bR j l k
        = Complex.exp (Complex.log (β.bR j l k)) := (Complex.exp_log hb0).symm
      _ = Complex.exp (-1 - (γR j : ℂ) +
            ∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) := by
          rw [hbR j l k]; ring_nf
      _ = Complex.exp (-1 - (γR j : ℂ)) * spaUnnormRightBelief m j l k := by
          rw [Complex.exp_add, Complex.exp_sum, spaUnnormRightBelief_apply]; rfl
  have hbE_eq : ∀ i j : Fin n,
      β.bE i j = Complex.exp (-1 + (γE i j : ℂ)) • spaUnnormEdgeBelief θ 0 m i j :=
    fun i j => by
      ext x x'
      have hExp := isLagrangianStationary_bE_eq_exp
        ((matrixInSlitPlane_def θ).mpr hθ) ((beliefInSlitPlane_def β).mpr hβcut) (hbE i j x x')
      simp only [Matrix.smul_apply, smul_eq_mul, spaUnnormEdgeBelief_def, Matrix.zero_apply,
        hadamardMul_apply, m, lagrangianSPAMessages, Matrix.of_apply]
      have hW := hW0 i j x x'
      rw [hExp]
      have hsplit : Complex.exp (lL i j x x' + lR i j x x' - 1 + (γE i j : ℂ)) =
          Complex.exp (-1 + (γE i j : ℂ)) *
            (Complex.exp (lR i j x x') * Complex.exp (lL i j x x')) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [hsplit]; field_simp
  have hsumL : ∀ i, entrySum (spaUnnormLeftBelief m i) ≠ 0 ∧
      (entrySum (spaUnnormLeftBelief m i))⁻¹ = Complex.exp (-1 - (γL i : ℂ)) := fun i => by
    have h1 : (1 : ℂ) = Complex.exp (-1 - (γL i : ℂ)) * entrySum (spaUnnormLeftBelief m i) := by
      calc (1 : ℂ) = entrySum (β.bL i) := (hpoly.1 i).1.symm
        _ = _ := by rw [hbL_eq i, entrySum_smul]
    have hne : entrySum (spaUnnormLeftBelief m i) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; exact one_ne_zero h1
    exact ⟨hne, (eq_inv_of_mul_eq_one_left h1.symm).symm⟩
  have hsumR : ∀ j, entrySum (spaUnnormRightBelief m j) ≠ 0 ∧
      (entrySum (spaUnnormRightBelief m j))⁻¹ = Complex.exp (-1 - (γR j : ℂ)) := fun j => by
    have h1 : (1 : ℂ) =
        Complex.exp (-1 - (γR j : ℂ)) * entrySum (spaUnnormRightBelief m j) := by
      calc (1 : ℂ) = entrySum (β.bR j) := (hpoly.2.1 j).1.symm
        _ = _ := by rw [hbR_eq j, entrySum_smul]
    have hne : entrySum (spaUnnormRightBelief m j) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; exact one_ne_zero h1
    exact ⟨hne, (eq_inv_of_mul_eq_one_left h1.symm).symm⟩
  have hsumE : ∀ i j, entrySum (spaUnnormEdgeBelief θ 0 m i j) ≠ 0 ∧
      (entrySum (spaUnnormEdgeBelief θ 0 m i j))⁻¹ = Complex.exp (-1 + (γE i j : ℂ)) :=
    fun i j => by
      have h1 : (1 : ℂ) =
          Complex.exp (-1 + (γE i j : ℂ)) * entrySum (spaUnnormEdgeBelief θ 0 m i j) := by
        calc (1 : ℂ) = entrySum (β.bE i j) := (hpoly.2.2.1 i j).1.symm
          _ = _ := by rw [hbE_eq i j, entrySum_smul]
      have hne : entrySum (spaUnnormEdgeBelief θ 0 m i j) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact one_ne_zero h1
      exact ⟨hne, (eq_inv_of_mul_eq_one_left h1.symm).symm⟩
  have hbel : spaFixedPointBelief θ 0 m = β := by
    ext i l k
    · rw [spaFixedPointBelief_bL, spaLeftBelief_def, (hsumL i).2, ← hbL_eq i]
    · rw [spaFixedPointBelief_bR, spaRightBelief_def, (hsumR i).2, ← hbR_eq i]
    rw [spaFixedPointBelief_bE, spaEdgeBelief_def, (hsumE _ _).2, ← hbE_eq _ _]
  have hfp : IsSPAFixedPoint θ 0 m := by
    rw [isSPAFixedPoint_def]
    refine ⟨fun i j => Complex.exp (-(γL i : ℂ) - (γE i j : ℂ)),
      fun i j => Complex.exp (-(γR j : ℂ) - (γE i j : ℂ)),
      fun _ _ => 1, fun _ _ => 1,
      fun i j => ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _, one_ne_zero, one_ne_zero⟩,
      fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · have hcons := hpoly.2.2.2.1 i j
      rw [hbE_eq i j, hbL_eq i, marginalMat_smul, marginalMat_spaUnnormLeftBelief] at hcons
      ext x x'
      have hx := congrFun (congrFun hcons x) x'
      simp only [Matrix.smul_apply, smul_eq_mul, spaUnnormEdgeBelief_def, Matrix.zero_apply,
        hadamardMul_apply] at hx ⊢
      have hW := hW0 i j x x'
      have hL0 : m.muLeftL i j x x' ≠ 0 := Complex.exp_ne_zero _
      have hLR : deEdgeWeightMat (θ i j) 0 x x' * m.muLeftR i j x x' = m.muLeftL i j x x' := by
        simp only [m, lagrangianSPAMessages, Matrix.of_apply]; field_simp
      have hx' : Complex.exp (-1 + (γE i j : ℂ)) *
          (deEdgeWeightMat (θ i j) 0 x x' * m.muLeftR i j x x') * m.muRightL i j x x' =
          Complex.exp (-1 - (γL i : ℂ)) *
            (m.muLeftL i j x x' * spaLeftCheckUpdate (m.muLeftL i) j x x') := by
        linear_combination hx
      rw [hLR] at hx'
      have hcancel : Complex.exp (-1 + (γE i j : ℂ)) * m.muRightL i j x x' =
          Complex.exp (-1 - (γL i : ℂ)) * spaLeftCheckUpdate (m.muLeftL i) j x x' :=
        mul_left_cancel₀ hL0 (by linear_combination hx')
      have hexp : Complex.exp (-(γL i : ℂ) - (γE i j : ℂ)) *
          Complex.exp (-1 + (γE i j : ℂ)) = Complex.exp (-1 - (γL i : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he0 : Complex.exp (-1 + (γE i j : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      calc m.muRightL i j x x'
          = (Complex.exp (-1 + (γE i j : ℂ)))⁻¹ *
              (Complex.exp (-1 + (γE i j : ℂ)) * m.muRightL i j x x') := by field_simp
        _ = (Complex.exp (-1 + (γE i j : ℂ)))⁻¹ *
              (Complex.exp (-1 - (γL i : ℂ)) * spaLeftCheckUpdate (m.muLeftL i) j x x') := by
            rw [hcancel]
        _ = Complex.exp (-(γL i : ℂ) - (γE i j : ℂ)) *
              spaLeftCheckUpdate (m.muLeftL i) j x x' := by rw [← hexp]; field_simp
    · have hcons := hpoly.2.2.2.2 i j
      rw [hbE_eq i j, hbR_eq j, marginalMat_smul, marginalMat_spaUnnormRightBelief] at hcons
      ext x x'
      have hx := congrFun (congrFun hcons x) x'
      simp only [Matrix.smul_apply, smul_eq_mul, spaUnnormEdgeBelief_def, Matrix.zero_apply,
        hadamardMul_apply] at hx ⊢
      have hW := hW0 i j x x'
      have hR0 : m.muRightR i j x x' ≠ 0 := Complex.exp_ne_zero _
      have hRL : deEdgeWeightMat (θ i j) 0 x x' * m.muRightL i j x x' =
          m.muRightR i j x x' := by
        simp only [m, lagrangianSPAMessages, Matrix.of_apply]; field_simp
      have hx' : Complex.exp (-1 + (γE i j : ℂ)) *
          (deEdgeWeightMat (θ i j) 0 x x' * m.muRightL i j x x') * m.muLeftR i j x x' =
          Complex.exp (-1 - (γR j : ℂ)) *
            (m.muRightR i j x x' * spaRightCheckUpdate (fun i' => m.muRightR i' j) i x x') := by
        linear_combination hx
      rw [hRL] at hx'
      have hcancel : Complex.exp (-1 + (γE i j : ℂ)) * m.muLeftR i j x x' =
          Complex.exp (-1 - (γR j : ℂ)) *
            spaRightCheckUpdate (fun i' => m.muRightR i' j) i x x' :=
        mul_left_cancel₀ hR0 (by linear_combination hx')
      have hexp : Complex.exp (-(γR j : ℂ) - (γE i j : ℂ)) *
          Complex.exp (-1 + (γE i j : ℂ)) = Complex.exp (-1 - (γR j : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he0 : Complex.exp (-1 + (γE i j : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      calc m.muLeftR i j x x'
          = (Complex.exp (-1 + (γE i j : ℂ)))⁻¹ *
              (Complex.exp (-1 + (γE i j : ℂ)) * m.muLeftR i j x x') := by field_simp
        _ = (Complex.exp (-1 + (γE i j : ℂ)))⁻¹ *
              (Complex.exp (-1 - (γR j : ℂ)) *
                spaRightCheckUpdate (fun i' => m.muRightR i' j) i x x') := by
            rw [hcancel]
        _ = Complex.exp (-(γR j : ℂ) - (γE i j : ℂ)) *
              spaRightCheckUpdate (fun i' => m.muRightR i' j) i x x' := by
            rw [← hexp]; field_simp
    · ext x x'
      simp only [one_smul, spaEdgeUpdateLeft_def, hadamardMul_apply, Matrix.zero_apply, m,
        lagrangianSPAMessages, Matrix.of_apply]
      have hW := hW0 i j x x'; field_simp
    · ext x x'
      simp only [one_smul, spaEdgeUpdateRight_def, hadamardMul_apply, Matrix.zero_apply, m,
        lagrangianSPAMessages, Matrix.of_apply]
      have hW := hW0 i j x x'; field_simp
  have hden : SPAMessagesNonzeroDenom θ m := by
    rw [spaMessagesNonzeroDenom_def]
    exact ⟨fun i => (hsumL i).1, fun j => (hsumR j).1, fun i j => (hsumE i j).1⟩
  exact ⟨hfp, hnd, hmHerm, hden, hbel⟩

/-! ### Section 1: Forward Direction (Interior Stationary Point to SPA Fixed Point) -/

/-- Forward direction of Appendix C, Theorem 12 (`thm:stationary:fixedpoint`,
`main_long.tex:1207-1272`): every interior stationary point $\boldsymbol{\beta}$ of
$F_{\mathrm{B}}(\boldsymbol{\theta})$ (with $\boldsymbol{\theta}, \boldsymbol{\beta}$ avoiding
`Complex.slitPlane` complement) yields a non-diagonal Hermitian SPA fixed point
`m : SPAMessages n` with nonzero normalization denominators whose fixed-point belief equals
$\boldsymbol{\beta}$. -/
theorem betheStationaryPoint_to_spaFixedPoint {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {β : PseudoBelief n}
    (hβ : IsInteriorBelief β) (hθ : MatrixInSlitPlane θ) (hβcut : BeliefInSlitPlane β)
    (hstat : IsBetheStationaryPoint θ β) :
    ∃ m : SPAMessages n,
      IsSPAFixedPoint θ 0 m ∧
      IsNonDiagonalSPAMessages m ∧
      IsHermitianSPAMessages m ∧
      SPAMessagesNonzeroDenom θ m ∧
      spaFixedPointBelief θ 0 m = β := by
  have hβ1 := ((isInteriorBelief_def β).mp hβ).1
  obtain ⟨γL, γR, γE, lL, lR, hherm, hbE, hbL, hbR⟩ :=
    (isLagrangianStationary_def θ β).mp
      ((isBetheStationaryPoint_iff_isLagrangianStationary hβ1 hθ hβcut).mp hstat)
  exact ⟨lagrangianSPAMessages θ lL lR,
    lagrangianSPAMessages_spec hβ hθ hβcut hherm hbE hbL hbR⟩

/-! ### Section 3: Sharp Repaired Reverse Direction and Positive-Real Biconditional -/

/-- Principal-branch logarithm compatibility for an SPA message family `m`:
1. The unnormalized left and right check-node belief entry sums have positive real part.
2. The principal logarithm of each unnormalized check-node belief equals the sum of the principal
   logarithms of its incoming SPA messages.
3. On each edge $(i, j)$, the principal logarithm of
   $\mathbf{W}_{i,j}(x,x')^{-1} \overleftarrow{\mu}^{\mathrm{L}}_{i,j}(x,x')
   \overrightarrow{\mu}^{\mathrm{R}}_{i,j}(x,x')$ equals
   $-\mathrm{Log}(\mathbf{W}_{i,j}(x,x')) +
   \mathrm{Log}(\overleftarrow{\mu}^{\mathrm{L}}_{i,j}(x,x'))
   + \mathrm{Log}(\overrightarrow{\mu}^{\mathrm{R}}_{i,j}(x,x'))$. -/
def SPAMessagesLogCompatible {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (m : SPAMessages n) : Prop :=
  (∀ i, 0 < (entrySum (spaUnnormLeftBelief m i)).re) ∧
  (∀ j, 0 < (entrySum (spaUnnormRightBelief m j)).re) ∧
  (∀ i l k,
    Complex.log (spaUnnormLeftBelief m i l k) =
      ∑ j : Fin n,
        Complex.log (m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0))) ∧
  (∀ j l k,
    Complex.log (spaUnnormRightBelief m j l k) =
      ∑ i : Fin n,
        Complex.log (m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0))) ∧
  (∀ i j x x',
    Complex.log ((deEdgeWeightMat (θ i j) 0 x x')⁻¹ *
      m.muLeftL i j x x' * m.muRightR i j x x') =
      -Complex.log (deEdgeWeightMat (θ i j) 0 x x') +
        Complex.log (m.muLeftL i j x x') + Complex.log (m.muRightR i j x x'))

lemma spaMessagesLogCompatible_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (m : SPAMessages n) :
    SPAMessagesLogCompatible θ m ↔
      (∀ i, 0 < (entrySum (spaUnnormLeftBelief m i)).re) ∧
      (∀ j, 0 < (entrySum (spaUnnormRightBelief m j)).re) ∧
      (∀ i l k,
        Complex.log (spaUnnormLeftBelief m i l k) =
          ∑ j : Fin n,
            Complex.log (m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0))) ∧
      (∀ j l k,
        Complex.log (spaUnnormRightBelief m j l k) =
          ∑ i : Fin n,
            Complex.log (m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0))) ∧
      (∀ i j x x',
        Complex.log ((deEdgeWeightMat (θ i j) 0 x x')⁻¹ *
          m.muLeftL i j x x' * m.muRightR i j x x') =
          -Complex.log (deEdgeWeightMat (θ i j) 0 x x') +
            Complex.log (m.muLeftL i j x x') + Complex.log (m.muRightR i j x x')) := by
  rfl

private lemma herm_slitPlane_zero_zero_pos {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : M.IsHermitian) (hcut : M 0 0 ∈ Complex.slitPlane) :
    0 < (M 0 0).re ∧ (M 0 0).im = 0 := by
  have him : (M 0 0).im = 0 := by
    have hstar : star (M 0 0) = M 0 0 := by
      simpa [Matrix.conjTranspose_apply] using hH.apply 0 0
    have him' := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  rw [Complex.slitPlane_eq_union] at hcut
  rcases hcut with hre | him_ne
  · exact ⟨hre, him⟩
  · exact False.elim (him_ne him)

private lemma posReal_div_of_posReal {a b : ℂ}
    (ha : 0 < a.re ∧ a.im = 0) (hb : 0 < b.re ∧ b.im = 0) :
    0 < (a / b).re ∧ (a / b).im = 0 := by
  have ha' : a = (a.re : ℂ) := Complex.ext rfl ha.2
  have hb' : b = (b.re : ℂ) := Complex.ext rfl hb.2
  rw [ha', hb', ← Complex.ofReal_div]
  exact ⟨div_pos ha.1 hb.1, rfl⟩

private lemma spaFixedPoint_edge_scaling {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {m : SPAMessages n}
    (hθ : MatrixInSlitPlane θ)
    (hfp : IsSPAFixedPoint θ 0 m)
    (hmHerm : IsHermitianSPAMessages m)
    (hmcut : SPAMessagesInSlitPlane m)
    (hden : SPAMessagesNonzeroDenom θ m)
    (hβint : IsInteriorBelief (spaFixedPointBelief θ 0 m))
    (hβcut : BeliefInSlitPlane (spaFixedPointBelief θ 0 m)) (i j : Fin n) :
    ∃ c : ℝ, 0 < c ∧ ∀ x x' : Fin 2,
      (spaFixedPointBelief θ 0 m).bE i j x x' =
        (c : ℂ) * ((deEdgeWeightMat (θ i j) 0 x x')⁻¹ *
          m.muLeftL i j x x' * m.muRightR i j x x') := by
  have hθ' := (matrixInSlitPlane_def θ).mp hθ
  have hmHerm' := (isHermitianSPAMessages_def m).mp hmHerm
  have hmcut' := (spaMessagesInSlitPlane_def m).mp hmcut
  have hE0 := ((spaMessagesNonzeroDenom_def θ m).mp hden).2.2 i j
  have hβE_pd := ((isInteriorBelief_def _).mp hβint).2.2.2 i j
  have hβE_cut := ((beliefInSlitPlane_def _).mp hβcut).2.2 i j 0 0
  obtain ⟨_, _, cLL, cRR, hc, _, _, hLL, hRR⟩ := (isSPAFixedPoint_def θ 0 m).mp hfp
  have hcLL0 := (hc i j).2.2.1
  have hcRR0 := (hc i j).2.2.2
  have hL00 := herm_slitPlane_zero_zero_pos (hmHerm' i j).1 (hmcut' i j 0 0).1
  have hR00 := herm_slitPlane_zero_zero_pos (hmHerm' i j).2.1 (hmcut' i j 0 0).2.1
  have hRL00 := herm_slitPlane_zero_zero_pos (hmHerm' i j).2.2.1 (hmcut' i j 0 0).2.2.1
  have hLR00 := herm_slitPlane_zero_zero_pos (hmHerm' i j).2.2.2 (hmcut' i j 0 0).2.2.2
  have hβ00 := herm_slitPlane_zero_zero_pos hβE_pd.isHermitian hβE_cut
  have hcLL_pos : 0 < (cLL i j).re ∧ (cLL i j).im = 0 := by
    have h00 := congrFun (congrFun (hLL i j) 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, spaEdgeUpdateLeft_def, hadamardMul_apply,
      Matrix.zero_apply, deEdgeWeightMat_zero_zero, one_mul] at h00
    have hne : m.muLeftR i j 0 0 ≠ 0 := Complex.slitPlane_ne_zero (hmcut' i j 0 0).2.2.2
    have hdiv : cLL i j = m.muLeftL i j 0 0 / m.muLeftR i j 0 0 :=
      (eq_div_of_mul_eq hne h00.symm)
    rw [hdiv]
    exact posReal_div_of_posReal hL00 hLR00
  have hcRR_pos : 0 < (cRR i j).re ∧ (cRR i j).im = 0 := by
    have h00 := congrFun (congrFun (hRR i j) 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, spaEdgeUpdateRight_def, hadamardMul_apply,
      Matrix.zero_apply, deEdgeWeightMat_zero_zero, one_mul] at h00
    have hne : m.muRightL i j 0 0 ≠ 0 := Complex.slitPlane_ne_zero (hmcut' i j 0 0).2.2.1
    have hdiv : cRR i j = m.muRightR i j 0 0 / m.muRightL i j 0 0 :=
      (eq_div_of_mul_eq hne h00.symm)
    rw [hdiv]
    exact posReal_div_of_posReal hR00 hRL00
  have hEsum_pos : 0 < (entrySum (spaUnnormEdgeBelief θ 0 m i j)).re ∧
      (entrySum (spaUnnormEdgeBelief θ 0 m i j)).im = 0 := by
    have h00 : (spaFixedPointBelief θ 0 m).bE i j 0 0 =
        (entrySum (spaUnnormEdgeBelief θ 0 m i j))⁻¹ *
          (m.muRightL i j 0 0 * m.muLeftR i j 0 0) := by
      rw [spaFixedPointBelief_bE, spaEdgeBelief_def, Matrix.smul_apply, smul_eq_mul,
        spaUnnormEdgeBelief_def, Matrix.zero_apply, hadamardMul_apply, hadamardMul_apply,
        deEdgeWeightMat_zero_zero, one_mul]
    have hβ0 : (spaFixedPointBelief θ 0 m).bE i j 0 0 ≠ 0 :=
      Complex.slitPlane_ne_zero hβE_cut
    have hE_eq : entrySum (spaUnnormEdgeBelief θ 0 m i j) =
        (m.muRightL i j 0 0 * m.muLeftR i j 0 0) / (spaFixedPointBelief θ 0 m).bE i j 0 0 := by
      have hmul : (spaFixedPointBelief θ 0 m).bE i j 0 0 *
          entrySum (spaUnnormEdgeBelief θ 0 m i j) =
          m.muRightL i j 0 0 * m.muLeftR i j 0 0 := by
        rw [h00]; field_simp
      rw [mul_comm] at hmul
      exact eq_div_of_mul_eq hβ0 hmul
    have hprod_pos : 0 < (m.muRightL i j 0 0 * m.muLeftR i j 0 0).re ∧
        (m.muRightL i j 0 0 * m.muLeftR i j 0 0).im = 0 := by
      have h1 : m.muRightL i j 0 0 = ((m.muRightL i j 0 0).re : ℂ) := Complex.ext rfl hRL00.2
      have h2 : m.muLeftR i j 0 0 = ((m.muLeftR i j 0 0).re : ℂ) := Complex.ext rfl hLR00.2
      rw [h1, h2, ← Complex.ofReal_mul]
      exact ⟨mul_pos hRL00.1 hLR00.1, rfl⟩
    rw [hE_eq]
    exact posReal_div_of_posReal hprod_pos hβ00
  let Esum : ℝ := (entrySum (spaUnnormEdgeBelief θ 0 m i j)).re
  let c : ℝ := (Esum * (cLL i j).re * (cRR i j).re)⁻¹
  refine ⟨c, inv_pos.mpr (mul_pos (mul_pos hEsum_pos.1 hcLL_pos.1) hcRR_pos.1), fun x x' => ?_⟩
  have hE_cast : entrySum (spaUnnormEdgeBelief θ 0 m i j) = (Esum : ℂ) :=
    Complex.ext rfl hEsum_pos.2
  have hcLL_cast : cLL i j = ((cLL i j).re : ℂ) := Complex.ext rfl hcLL_pos.2
  have hcRR_cast : cRR i j = ((cRR i j).re : ℂ) := Complex.ext rfl hcRR_pos.2
  have hW0 := Complex.slitPlane_ne_zero (deEdgeWeightMat_zero_mem_slitPlane' (hθ' i j) x x')
  have hLx := congrFun (congrFun (hLL i j) x) x'
  have hRx := congrFun (congrFun (hRR i j) x) x'
  simp only [Matrix.smul_apply, smul_eq_mul, spaEdgeUpdateLeft_def, spaEdgeUpdateRight_def,
    hadamardMul_apply, Matrix.zero_apply] at hLx hRx
  have hmLR_eq : m.muLeftR i j x x' =
      (cLL i j)⁻¹ * (deEdgeWeightMat (θ i j) 0 x x')⁻¹ * m.muLeftL i j x x' := by
    rw [hLx]; field_simp
  have hmRL_eq : m.muRightL i j x x' =
      (cRR i j)⁻¹ * (deEdgeWeightMat (θ i j) 0 x x')⁻¹ * m.muRightR i j x x' := by
    rw [hRx]; field_simp
  rw [spaFixedPointBelief_bE, spaEdgeBelief_def, Matrix.smul_apply, smul_eq_mul, hE_cast,
    spaUnnormEdgeBelief_def, Matrix.zero_apply, hadamardMul_apply, hadamardMul_apply,
    hmLR_eq, hmRL_eq, hcLL_cast, hcRR_cast]
  have hE0' : Esum ≠ 0 := hEsum_pos.1.ne'
  have hcLL0' : (cLL i j).re ≠ 0 := hcLL_pos.1.ne'
  have hcRR0' : (cRR i j).re ≠ 0 := hcRR_pos.1.ne'
  simp only [c, Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp

/-- Repaired reverse direction of Appendix C, Theorem 12 (`thm:stationary:fixedpoint`,
`main_long.tex:1207-1272`): every Hermitian, slit-plane, log-compatible SPA fixed point `m` whose
fixed-point belief $\boldsymbol{\beta}_{\mathrm{F}}$ lies in the interior of $\mathcal{B}$ and in
`Complex.slitPlane` yields a Bethe stationary point `IsBetheStationaryPoint θ β_F`. -/
theorem spaFixedPoint_to_betheStationaryPoint {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {m : SPAMessages n}
    (hθ : MatrixInSlitPlane θ)
    (hfp : IsSPAFixedPoint θ 0 m)
    (hmHerm : IsHermitianSPAMessages m)
    (hmcut : SPAMessagesInSlitPlane m)
    (hden : SPAMessagesNonzeroDenom θ m)
    (hβint : IsInteriorBelief (spaFixedPointBelief θ 0 m))
    (hβcut : BeliefInSlitPlane (spaFixedPointBelief θ 0 m))
    (hlog : SPAMessagesLogCompatible θ m) :
    IsBetheStationaryPoint θ (spaFixedPointBelief θ 0 m) := by
  set β := spaFixedPointBelief θ 0 m
  have hθ' := (matrixInSlitPlane_def θ).mp hθ
  have hβ1 := ((isInteriorBelief_def β).mp hβint).1
  have hmHerm' := (isHermitianSPAMessages_def m).mp hmHerm
  have hmcut' := (spaMessagesInSlitPlane_def m).mp hmcut
  obtain ⟨hsumLpos, hsumRpos, hlogL, hlogR, hlogE⟩ := hlog
  have hscaleE : ∀ i j, ∃ c : ℝ, 0 < c ∧ ∀ x x' : Fin 2,
      β.bE i j x x' = (c : ℂ) * ((deEdgeWeightMat (θ i j) 0 x x')⁻¹ *
        m.muLeftL i j x x' * m.muRightR i j x x') :=
    fun i j => spaFixedPoint_edge_scaling hθ hfp hmHerm hmcut hden hβint hβcut i j
  choose cE hcEpos hcEeq using hscaleE
  let lL : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i j => Matrix.of fun x x' => Complex.log (m.muLeftL i j x x')
  let lR : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i j => Matrix.of fun x x' => Complex.log (m.muRightR i j x x')
  let γL : Fin n → ℝ := fun i => Real.log (entrySum (spaUnnormLeftBelief m i)).re - 1
  let γR : Fin n → ℝ := fun j => Real.log (entrySum (spaUnnormRightBelief m j)).re - 1
  let γE : Fin n → Fin n → ℝ := fun i j => Real.log (cE i j) + 1
  rw [isBetheStationaryPoint_iff_isLagrangianStationary hβ1 hθ hβcut, isLagrangianStationary_def]
  refine ⟨γL, γR, γE, lL, lR, fun i j => ?_, fun i j x x' => ?_, fun i l k => ?_,
    fun j l k => ?_⟩
  · exact ⟨log_mat_isHermitian' (hmHerm' i j).1 (fun x x' => (hmcut' i j x x').1),
      log_mat_isHermitian' (hmHerm' i j).2.1 (fun x x' => (hmcut' i j x x').2.1)⟩
  · have hw0 : deEdgeWeightMat (θ i j) 0 x x' ≠ 0 :=
      Complex.slitPlane_ne_zero (deEdgeWeightMat_zero_mem_slitPlane' (hθ' i j) x x')
    have hu0 : m.muLeftL i j x x' ≠ 0 := Complex.slitPlane_ne_zero (hmcut' i j x x').1
    have hv0 : m.muRightR i j x x' ≠ 0 := Complex.slitPlane_ne_zero (hmcut' i j x x').2.1
    have hprod0 : (deEdgeWeightMat (θ i j) 0 x x')⁻¹ *
        m.muLeftL i j x x' * m.muRightR i j x x' ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero hw0) hu0) hv0
    rw [hcEeq i j x x', Complex.log_ofReal_mul (hcEpos i j) hprod0, hlogE i j x x']
    simp only [lL, lR, γE, Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_one]
    ring
  · have hpos := entrySum_pos_im_zero_of_isHermitian_pos
      (spaUnnormLeftBelief_isHermitian hmHerm i) (hsumLpos i)
    set z : ℂ := spaUnnormLeftBelief m i l k
    have hz0 : z ≠ 0 := by
      dsimp only [z]; rw [spaUnnormLeftBelief_apply]
      exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        Complex.slitPlane_ne_zero (hmcut' i j _ _).1
    have hcast : entrySum (spaUnnormLeftBelief m i) =
        ((entrySum (spaUnnormLeftBelief m i)).re : ℂ) := Complex.ext rfl hpos.1
    have hinv : (entrySum (spaUnnormLeftBelief m i))⁻¹ =
        (((entrySum (spaUnnormLeftBelief m i)).re)⁻¹ : ℝ) := by
      conv_lhs => rw [hcast]
      rw [← Complex.ofReal_inv]
    have hb : β.bL i l k = (((entrySum (spaUnnormLeftBelief m i)).re)⁻¹ : ℝ) * z := by
      rw [spaFixedPointBelief_bL, spaLeftBelief_def, Matrix.smul_apply, smul_eq_mul, hinv]
    rw [hb, Complex.log_ofReal_mul (inv_pos.mpr hpos.2) hz0, Real.log_inv, hlogL i l k]
    simp only [lL, γL, Matrix.of_apply, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  · have hpos := entrySum_pos_im_zero_of_isHermitian_pos
      (spaUnnormRightBelief_isHermitian hmHerm j) (hsumRpos j)
    set z : ℂ := spaUnnormRightBelief m j l k
    have hz0 : z ≠ 0 := by
      dsimp only [z]; rw [spaUnnormRightBelief_apply]
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        Complex.slitPlane_ne_zero (hmcut' i j _ _).2.1
    have hcast : entrySum (spaUnnormRightBelief m j) =
        ((entrySum (spaUnnormRightBelief m j)).re : ℂ) := Complex.ext rfl hpos.1
    have hinv : (entrySum (spaUnnormRightBelief m j))⁻¹ =
        (((entrySum (spaUnnormRightBelief m j)).re)⁻¹ : ℝ) := by
      conv_lhs => rw [hcast]
      rw [← Complex.ofReal_inv]
    have hb : β.bR j l k = (((entrySum (spaUnnormRightBelief m j)).re)⁻¹ : ℝ) * z := by
      rw [spaFixedPointBelief_bR, spaRightBelief_def, Matrix.smul_apply, smul_eq_mul, hinv]
    rw [hb, Complex.log_ofReal_mul (inv_pos.mpr hpos.2) hz0, Real.log_inv, hlogR j l k]
    simp only [lR, γR, Matrix.of_apply, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring

private lemma complex_log_prod_of_sum_abs_arg_lt_pi {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hne : ∀ i ∈ s, f i ≠ 0) (harg : ∑ i ∈ s, |(f i).arg| < Real.pi) :
    Complex.log (∏ i ∈ s, f i) = ∑ i ∈ s, Complex.log (f i) ∧
      |(∏ i ∈ s, f i).arg| ≤ ∑ i ∈ s, |(f i).arg| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne_s : ∀ i ∈ s, f i ≠ 0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have ha0 : f a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hsum_ins : ∑ i ∈ insert a s, |(f i).arg| = |(f a).arg| + ∑ i ∈ s, |(f i).arg| :=
      Finset.sum_insert ha
    have harg_s : ∑ i ∈ s, |(f i).arg| < Real.pi := by
      have h0 : 0 ≤ |(f a).arg| := abs_nonneg _
      linarith
    obtain ⟨hlogs, hargs⟩ := ih hne_s harg_s
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne_s
    have hbound : |(f a).arg + (∏ i ∈ s, f i).arg| < Real.pi := by
      have htri : |(f a).arg + (∏ i ∈ s, f i).arg| ≤
          |(f a).arg| + |(∏ i ∈ s, f i).arg| := abs_add_le _ _
      linarith
    have hIoc : (f a).arg + (∏ i ∈ s, f i).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [abs_lt] at hbound; exact ⟨hbound.1, hbound.2.le⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Complex.log_mul ha0 hprod0 hIoc, hlogs]
    refine ⟨rfl, ?_⟩
    have him : (Complex.log (f a * ∏ i ∈ s, f i)).im = (f a).arg + (∏ i ∈ s, f i).arg := by
      rw [Complex.log_mul ha0 hprod0 hIoc, Complex.add_im, Complex.log_im, Complex.log_im]
    rw [← Complex.log_im, him, Finset.sum_insert ha]
    linarith [abs_add_le (f a).arg (∏ i ∈ s, f i).arg, hargs]

/-- Explicit argument-sum criterion implying `SPAMessagesLogCompatible`. -/
theorem spaMessagesLogCompatible_of_arg_bounds {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {m : SPAMessages n}
    (hθ : MatrixInSlitPlane θ)
    (hmcut : SPAMessagesInSlitPlane m)
    (hsumLpos : ∀ i, 0 < (entrySum (spaUnnormLeftBelief m i)).re)
    (hsumRpos : ∀ j, 0 < (entrySum (spaUnnormRightBelief m j)).re)
    (hargL : ∀ i l k,
      ∑ j : Fin n, |(m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0)).arg| <
        Real.pi)
    (hargR : ∀ j l k,
      ∑ i : Fin n, |(m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0)).arg| <
        Real.pi)
    (hargE : ∀ i j x x',
      |(deEdgeWeightMat (θ i j) 0 x x').arg| +
        |(m.muLeftL i j x x').arg| + |(m.muRightR i j x x').arg| < Real.pi) :
    SPAMessagesLogCompatible θ m := by
  have hθ' := (matrixInSlitPlane_def θ).mp hθ
  have hmcut' := (spaMessagesInSlitPlane_def m).mp hmcut
  refine ⟨hsumLpos, hsumRpos, fun i l k => ?_, fun j l k => ?_, fun i j x x' => ?_⟩
  · rw [spaUnnormLeftBelief_apply]
    exact (complex_log_prod_of_sum_abs_arg_lt_pi Finset.univ _
      (fun j _ => Complex.slitPlane_ne_zero (hmcut' i j _ _).1) (hargL i l k)).1
  · rw [spaUnnormRightBelief_apply]
    exact (complex_log_prod_of_sum_abs_arg_lt_pi Finset.univ _
      (fun i _ => Complex.slitPlane_ne_zero (hmcut' i j _ _).2.1) (hargR j l k)).1
  · set w := deEdgeWeightMat (θ i j) 0 x x'
    set u := m.muLeftL i j x x'
    set v := m.muRightR i j x x'
    have hwcut : w ∈ Complex.slitPlane := deEdgeWeightMat_zero_mem_slitPlane' (hθ' i j) x x'
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hwcut
    have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero (hmcut' i j x x').1
    have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero (hmcut' i j x x').2.1
    have hwpi : w.arg ≠ Real.pi := mt Complex.arg_eq_pi_iff.mp (slitPlane_not_negReal' hwcut)
    have harg_inv : w⁻¹.arg = -w.arg := by
      rw [Complex.arg_inv, ite_eq_right_iff.mpr (fun h => absurd h hwpi)]
    have h1 : |w.arg| + |u.arg| + |v.arg| < Real.pi := hargE i j x x'
    have hbound1 : |u.arg + v.arg| < Real.pi := by
      have h0 : 0 ≤ |w.arg| := abs_nonneg _
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    have hIoc1 : u.arg + v.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [abs_lt] at hbound1; exact ⟨hbound1.1, hbound1.2.le⟩
    have huv_arg : |(u * v).arg| ≤ |u.arg| + |v.arg| := by
      have him : (Complex.log (u * v)).im = u.arg + v.arg := by
        rw [Complex.log_mul hu0 hv0 hIoc1, Complex.add_im, Complex.log_im, Complex.log_im]
      rw [← Complex.log_im, him]
      exact abs_add_le _ _
    have hbound2 : |w⁻¹.arg + (u * v).arg| < Real.pi := by
      have htri : |w⁻¹.arg + (u * v).arg| ≤ |w.arg| + |(u * v).arg| := by
        calc |w⁻¹.arg + (u * v).arg| ≤ |w⁻¹.arg| + |(u * v).arg| := abs_add_le _ _
          _ = |w.arg| + |(u * v).arg| := by rw [harg_inv, abs_neg]
      linarith
    have hIoc2 : w⁻¹.arg + (u * v).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [abs_lt] at hbound2; exact ⟨hbound2.1, hbound2.2.le⟩
    rw [mul_assoc, Complex.log_mul (inv_ne_zero hw0) (mul_ne_zero hu0 hv0) hIoc2,
      Complex.log_inv w hwpi, Complex.log_mul hu0 hv0 hIoc1]
    ring

/-- Explicit-argument-bound corollary of `spaFixedPoint_to_betheStationaryPoint`. -/
theorem spaFixedPoint_to_betheStationaryPoint_of_arg_bounds {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {m : SPAMessages n}
    (hθ : MatrixInSlitPlane θ)
    (hfp : IsSPAFixedPoint θ 0 m)
    (hmHerm : IsHermitianSPAMessages m)
    (hmcut : SPAMessagesInSlitPlane m)
    (hden : SPAMessagesNonzeroDenom θ m)
    (hβint : IsInteriorBelief (spaFixedPointBelief θ 0 m))
    (hβcut : BeliefInSlitPlane (spaFixedPointBelief θ 0 m))
    (hsumLpos : ∀ i, 0 < (entrySum (spaUnnormLeftBelief m i)).re)
    (hsumRpos : ∀ j, 0 < (entrySum (spaUnnormRightBelief m j)).re)
    (hargL : ∀ i l k,
      ∑ j : Fin n, |(m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0)).arg| <
        Real.pi)
    (hargR : ∀ j l k,
      ∑ i : Fin n, |(m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0)).arg| <
        Real.pi)
    (hargE : ∀ i j x x',
      |(deEdgeWeightMat (θ i j) 0 x x').arg| +
        |(m.muLeftL i j x x').arg| + |(m.muRightR i j x x').arg| < Real.pi) :
    IsBetheStationaryPoint θ (spaFixedPointBelief θ 0 m) :=
  spaFixedPoint_to_betheStationaryPoint hθ hfp hmHerm hmcut hden hβint hβcut
    (spaMessagesLogCompatible_of_arg_bounds hθ hmcut hsumLpos hsumRpos hargL hargR hargE)

private lemma real_pos_mem_slitPlane {z : ℂ} (hre : 0 < z.re) :
    z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]; left; exact hre

private lemma complex_log_of_pos_real {z : ℂ} (hre : 0 < z.re) (him : z.im = 0) :
    Complex.log z = ((Real.log z.re : ℝ) : ℂ) := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl him
  conv_lhs => rw [hz]
  rw [← Complex.ofReal_log hre.le]

private lemma arg_eq_zero_of_pos_real {z : ℂ} (hre : 0 < z.re) (him : z.im = 0) :
    z.arg = 0 :=
  Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩

private lemma prod_pos_real_of_pos_real {n : ℕ} (f : Fin n → ℂ)
    (hf : ∀ j, 0 < (f j).re ∧ (f j).im = 0) :
    0 < (∏ j : Fin n, f j).re ∧ (∏ j : Fin n, f j).im = 0 := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_cast : f a = ((f a).re : ℂ) := Complex.ext rfl (hf a).2
    have hs_cast : (∏ x ∈ s, f x) = ((∏ x ∈ s, f x).re : ℂ) := Complex.ext rfl ih.2
    rw [ha_cast, hs_cast, ← Complex.ofReal_mul]
    exact ⟨mul_pos (hf a).1 ih.1, rfl⟩

private lemma entrySum_re_pos_of_pos_entries {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (i : Fin n) (hpos : ∀ l k : Fin n, 0 < (M l k).re ∧ (M l k).im = 0) :
    0 < (entrySum M).re := by
  rw [entrySum_eq_sum]
  have hne : Finset.Nonempty (Finset.univ : Finset (Fin n)) := ⟨i, Finset.mem_univ i⟩
  rw [Complex.re_sum]
  refine Finset.sum_pos (fun l _ => ?_) hne
  rw [Complex.re_sum]
  exact Finset.sum_pos (fun k _ => (hpos l k).1) hne

/-- Repaired biconditional for positive-real matrices and positive-real interior beliefs (the
classical setting of Yedidia–Freeman–Weiss Theorem 2 where branch cuts cannot wrap):
an entrywise positive-real interior pseudo-belief $\boldsymbol{\beta}$ is a stationary point of
$F_{\mathrm{B}}(\boldsymbol{\theta})$ if and only if it is the fixed-point belief of an
entrywise positive-real, non-diagonal, Hermitian SPA fixed point with nonzero normalization
denominators. -/
theorem interiorStationaryPoint_iff_spaFixedPoint_pos {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {β : PseudoBelief n}
    (hθpos : ∀ i j, 0 < (θ i j).re ∧ (θ i j).im = 0)
    (hβpos : (∀ i l k, 0 < (β.bL i l k).re ∧ (β.bL i l k).im = 0) ∧
      (∀ j l k, 0 < (β.bR j l k).re ∧ (β.bR j l k).im = 0) ∧
      (∀ i j x x', 0 < (β.bE i j x x').re ∧ (β.bE i j x x').im = 0))
    (hβint : IsInteriorBelief β) :
    IsBetheStationaryPoint θ β ↔
      ∃ m : SPAMessages n,
        IsSPAFixedPoint θ 0 m ∧
        IsNonDiagonalSPAMessages m ∧
        IsHermitianSPAMessages m ∧
        SPAMessagesNonzeroDenom θ m ∧
        (∀ i j x x',
          0 < (m.muLeftL i j x x').re ∧ (m.muLeftL i j x x').im = 0 ∧
          0 < (m.muRightR i j x x').re ∧ (m.muRightR i j x x').im = 0 ∧
          0 < (m.muRightL i j x x').re ∧ (m.muRightL i j x x').im = 0 ∧
          0 < (m.muLeftR i j x x').re ∧ (m.muLeftR i j x x').im = 0) ∧
        spaFixedPointBelief θ 0 m = β := by
  have hθcut : MatrixInSlitPlane θ := (matrixInSlitPlane_def θ).mpr fun i j =>
    real_pos_mem_slitPlane (hθpos i j).1
  have hβcut : BeliefInSlitPlane β := (beliefInSlitPlane_def β).mpr
    ⟨fun i l k => real_pos_mem_slitPlane (hβpos.1 i l k).1,
     fun j l k => real_pos_mem_slitPlane (hβpos.2.1 j l k).1,
     fun i j x x' => real_pos_mem_slitPlane (hβpos.2.2 i j x x').1⟩
  have hWpos : ∀ i j x x',
      0 < (deEdgeWeightMat (θ i j) 0 x x').re ∧ (deEdgeWeightMat (θ i j) 0 x x').im = 0 :=
    fun i j x x' => by
      have hre := (hθpos i j).1; have him := (hθpos i j).2
      have hθ_cast : θ i j = ((θ i j).re : ℂ) := Complex.ext rfl him
      rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl <;>
        rcases (by fin_cases x' <;> simp : x' = 0 ∨ x' = 1) with rfl | rfl
      · simp [deEdgeWeightMat_zero_zero]
      · simp [deEdgeWeightMat_zero_one, hre, him]
      · simp [deEdgeWeightMat_one_zero, hre, him]
      · rw [deEdgeWeightMat_one_one, hθ_cast]
        simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_zero, add_zero,
          ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨mul_pos hre hre, trivial⟩
  constructor
  · intro hstat
    have hβ1 := ((isInteriorBelief_def β).mp hβint).1
    obtain ⟨γL, γR, γE, lL, lR, hherm, hbE, hbL, hbR⟩ :=
      (isLagrangianStationary_def θ β).mp
        ((isBetheStationaryPoint_iff_isLagrangianStationary hβ1 hθcut hβcut).mp hstat)
    let lL' : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => Matrix.of fun x x' => ((lL i j x x').re : ℂ)
    let lR' : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => Matrix.of fun x x' => ((lR i j x x').re : ℂ)
    have hherm' : ∀ i j, (lL' i j).IsHermitian ∧ (lR' i j).IsHermitian := fun i j => by
      refine ⟨?_, ?_⟩ <;> ext x x' <;> simp only [lL', lR', Matrix.conjTranspose_apply,
        Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj]
      · simpa [Complex.star_def, Complex.conj_re] using
          (congrArg Complex.re ((hherm i j).1.apply x' x)).symm
      · simpa [Complex.star_def, Complex.conj_re] using
          (congrArg Complex.re ((hherm i j).2.apply x' x)).symm
    have hbE' : ∀ i j x x', Complex.log (β.bE i j x x') =
        -Complex.log (deEdgeWeightMat (θ i j) 0 x x') +
          lL' i j x x' + lR' i j x x' - 1 + (γE i j : ℂ) := fun i j x x' => by
      have hre := congrArg Complex.re (hbE i j x x')
      have h1 := complex_log_of_pos_real (hβpos.2.2 i j x x').1 (hβpos.2.2 i j x x').2
      have h2 := complex_log_of_pos_real (hWpos i j x x').1 (hWpos i j x x').2
      rw [h1, h2]
      rw [h1, h2] at hre
      apply Complex.ext
      · simpa [lL', lR', Matrix.of_apply] using hre
      · simp [lL', lR', Matrix.of_apply]
    have hbL' : ∀ i l k, Complex.log (β.bL i l k) =
        (∑ j : Fin n, lL' i j (if j = l then 1 else 0) (if j = k then 1 else 0)) -
          1 - (γL i : ℂ) := fun i l k => by
      have hre := congrArg Complex.re (hbL i l k)
      have h1 := complex_log_of_pos_real (hβpos.1 i l k).1 (hβpos.1 i l k).2
      rw [h1] at hre ⊢
      apply Complex.ext
      · simpa [lL', Matrix.of_apply, Complex.re_sum] using hre
      · simp [lL', Matrix.of_apply, Complex.im_sum]
    have hbR' : ∀ j l k, Complex.log (β.bR j l k) =
        (∑ i : Fin n, lR' i j (if i = l then 1 else 0) (if i = k then 1 else 0)) -
          1 - (γR j : ℂ) := fun j l k => by
      have hre := congrArg Complex.re (hbR j l k)
      have h1 := complex_log_of_pos_real (hβpos.2.1 j l k).1 (hβpos.2.1 j l k).2
      rw [h1] at hre ⊢
      apply Complex.ext
      · simpa [lR', Matrix.of_apply, Complex.re_sum] using hre
      · simp [lR', Matrix.of_apply, Complex.im_sum]
    obtain ⟨hfp, hnd, hmHerm, hden, hbel⟩ :=
      lagrangianSPAMessages_spec hβint hθcut hβcut hherm' hbE' hbL' hbR'
    refine ⟨lagrangianSPAMessages θ lL' lR', hfp, hnd, hmHerm, hden, fun i j x x' => ?_, hbel⟩
    have hWre := (hWpos i j x x').1
    have hWcast : deEdgeWeightMat (θ i j) 0 x x' =
        ((deEdgeWeightMat (θ i j) 0 x x').re : ℂ) := Complex.ext rfl (hWpos i j x x').2
    have hWinv : (deEdgeWeightMat (θ i j) 0 x x')⁻¹ =
        (((deEdgeWeightMat (θ i j) 0 x x').re)⁻¹ : ℝ) := by
      conv_lhs => rw [hWcast]
      rw [← Complex.ofReal_inv]
    simp only [lagrangianSPAMessages, lL', lR', Matrix.of_apply, ← Complex.ofReal_exp, hWinv,
      ← Complex.ofReal_mul]
    exact ⟨Real.exp_pos _, rfl, Real.exp_pos _, rfl,
      mul_pos (inv_pos.mpr hWre) (Real.exp_pos _), rfl,
      mul_pos (inv_pos.mpr hWre) (Real.exp_pos _), rfl⟩
  · rintro ⟨m, hfp, _hnd, hmHerm, hden, hmpos, rfl⟩
    have hmcut : SPAMessagesInSlitPlane m := (spaMessagesInSlitPlane_def m).mpr fun i j x x' =>
      let hp := hmpos i j x x'
      ⟨real_pos_mem_slitPlane hp.1, real_pos_mem_slitPlane hp.2.2.1,
        real_pos_mem_slitPlane hp.2.2.2.2.1,
        real_pos_mem_slitPlane hp.2.2.2.2.2.2.1⟩
    have hsumLpos : ∀ i, 0 < (entrySum (spaUnnormLeftBelief m i)).re := fun i =>
      entrySum_re_pos_of_pos_entries i fun l k => by
        rw [spaUnnormLeftBelief_apply]
        exact prod_pos_real_of_pos_real _ fun j =>
          ⟨(hmpos i j _ _).1, (hmpos i j _ _).2.1⟩
    have hsumRpos : ∀ j, 0 < (entrySum (spaUnnormRightBelief m j)).re := fun j =>
      entrySum_re_pos_of_pos_entries j fun l k => by
        rw [spaUnnormRightBelief_apply]
        exact prod_pos_real_of_pos_real _ fun i =>
          ⟨(hmpos i j _ _).2.2.1, (hmpos i j _ _).2.2.2.1⟩
    have hargL : ∀ i l k,
        ∑ j : Fin n, |(m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0)).arg| <
          Real.pi := fun i l k => by
      have hz : ∀ j : Fin n,
          (m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0)).arg = 0 := fun j =>
        arg_eq_zero_of_pos_real (hmpos i j _ _).1 (hmpos i j _ _).2.1
      simp only [hz, abs_zero, Finset.sum_const_zero]; exact Real.pi_pos
    have hargR : ∀ j l k,
        ∑ i : Fin n, |(m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0)).arg| <
          Real.pi := fun j l k => by
      have hz : ∀ i : Fin n,
          (m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0)).arg = 0 := fun i =>
        arg_eq_zero_of_pos_real (hmpos i j _ _).2.2.1 (hmpos i j _ _).2.2.2.1
      simp only [hz, abs_zero, Finset.sum_const_zero]; exact Real.pi_pos
    have hargE : ∀ i j x x',
        |(deEdgeWeightMat (θ i j) 0 x x').arg| +
          |(m.muLeftL i j x x').arg| + |(m.muRightR i j x x').arg| < Real.pi := fun i j x x' => by
      rw [arg_eq_zero_of_pos_real (hWpos i j x x').1 (hWpos i j x x').2,
        arg_eq_zero_of_pos_real (hmpos i j x x').1 (hmpos i j x x').2.1,
        arg_eq_zero_of_pos_real (hmpos i j x x').2.2.1 (hmpos i j x x').2.2.2.1]
      simpa using Real.pi_pos
    exact spaFixedPoint_to_betheStationaryPoint hθcut hfp hmHerm hmcut hden hβint hβcut
      (spaMessagesLogCompatible_of_arg_bounds hθcut hmcut hsumLpos hsumRpos hargL hargR hargE)

end

end Papers.arxiv_2601_18232
