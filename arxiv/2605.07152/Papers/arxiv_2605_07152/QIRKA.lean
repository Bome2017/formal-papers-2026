module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfo Borzi, Guofeng Zhang, "Symplectic H2
   Model Reduction for High-Dimensional Linear Quantum Systems", arXiv:2605.07152 (v1),
   https://arxiv.org/abs/2605.07152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07152.SymplecticStructure
public import Papers.arxiv_2605_07152.H2NormAndKrylov
public import Papers.arxiv_2605_07152.PhysicalRealizability

/-!
# Quantum IRKA (Q-IRKA) Algorithm and Structure Preservation

This module formalizes Section 4 (`\section{Quantum IRKA (Q-IRKA)}`, Algorithm 1 and
Implementation Details 1–5) of Borzì and Zhang,
*Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear Quantum Systems*
(`arXiv:2605.07152v1`).

## Main declarations

- `hurwitz_eigenvalue_re_neg`, `isUnit_neg_eig_sub_of_isHurwitzStable`: every eigenvalue $\lambda$
  of a Hurwitz-stable real matrix $A_r$ satisfies $\mathrm{Re}(\lambda) < 0$, so its mirror
  shift $\sigma = -\lambda$ (or $-\overline{\lambda}$) has $\mathrm{Re}(\sigma) > 0$ and
  never lies in $\mathrm{spec}(A)$ for any Hurwitz-stable full-order matrix $A$.
- `complexLexLE`, `IsUpperHalfPlanePoleSet`, `mirrorShifts`, `conjMirrorShifts`,
  `mirrorShifts_re_pos_of_isHurwitzStable`: lexicographic sorting of upper-half-plane poles
  ($\mathrm{Im}(\lambda_i) \ge 0$) and the mirror-image shift update rule
  $\sigma_i^{(k+1)} = -\lambda_i^{(k)}$ (Detail 4).
- `sympReorthogonalizeVec`, `sympReorthogonalizePair`, `sympReorthogonalizeVec_orth`,
  `sympReorthogonalizeVec_idempotent`: optional $J_n$-re-orthogonalization pass (Detail 1).
- `relShiftChange`, `relShiftChange_nonneg`, `relShiftChange_self`, `relShiftChange_eq_zero_iff`:
  relative shift change stopping criterion (Detail 5).
- `QIRKAIterate`, `mkQIRKAIterate`, `qirka_step_preserves_structure`,
  `qirka_iter_preserves_structure`, `qirka_iter_tangential_interp`,
  `qirka_iter_complexShift_interp`: formalization of Algorithm 1 proving preservation of
  symplecticity, left-inverse, physical realizability, and tangential interpolation at every step.

## Source correspondence

- `QIRKAv11.tex` (`arXiv:2605.07152v1`):
  - Section 3 (line 593) & Section 4 Main step 2 (lines 708–718) & Detail 4 (lines 992–1006):
    `hurwitz_eigenvalue_re_neg`, `isUnit_neg_eig_sub_of_isHurwitzStable`, `complexLexLE`,
    `IsUpperHalfPlanePoleSet`, `mirrorShifts`, `conjMirrorShifts`.
  - Section 4 Detail 1 (lines 915–921): `sympReorthogonalizeVec`, `sympReorthogonalizePair`.
  - Section 4 Algorithm 1 (`\label{alg:symp_qirka}`, lines 814–882) & Detail 5 (lines 1008–1016):
    `relShiftChange`, `QIRKAIterate`, `mkQIRKAIterate`, `qirka_step_preserves_structure`,
    `qirka_iter_preserves_structure`, `qirka_iter_tangential_interp`,
    `qirka_iter_complexShift_interp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_07152

open scoped Matrix

/-! ### 1. Hurwitz Eigenvalues and Pole-Mirroring Shift Regularity -/

section HurwitzShifts

/-- Every complex eigenvalue $\lambda$ of a Hurwitz-stable real matrix
$A \in \mathbb{R}^{d \times d}$ has strictly negative real part $\mathrm{Re}(\lambda) < 0$.

Proof via the continuous-time observability Lyapunov equation $A^\top Q + Q A + I = 0$ where
$Q = W_c(A^\top, I) \succeq 0$: for a right eigenvector $v \ne 0$ with
$A_{\mathbb{C}} v = \lambda v$, evaluating $\langle v, (A^\top Q + Q A + I) v \rangle = 0$ yields
$2 \mathrm{Re}(\lambda) \langle v, Q v \rangle + \|v\|_2^2 = 0$, hence
$\langle v, Q v \rangle > 0$ and $\mathrm{Re}(\lambda) < 0$. -/
theorem hurwitz_eigenvalue_re_neg {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : Matrix.IsHurwitzStable A)
    {lam : ℂ} {v : d → ℂ} (hv : v ≠ 0)
    (heig : (A.map Complex.ofReal) *ᵥ v = lam • v) :
    lam.re < 0 := by
  let Q : Matrix d d ℝ := Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix d d ℝ)
  have hlyap : Aᵀ * Q + Q * A + 1 = 0 := by
    have h := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix d d ℝ)
    rw [Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_one] at h
    exact add_eq_zero_iff_eq_neg.mpr h
  have hQpsd : Q.PosSemidef := Matrix.posSemidef_infiniteControllabilityGramian Aᵀ 1
  -- Lift `Aᵀ * Q + Q * A + 1 = 0` to `ℂ`:
  let Ac : Matrix d d ℂ := A.map Complex.ofReal
  let Qc : Matrix d d ℂ := Q.map Complex.ofReal
  have hlyapc : Acᴴ * Qc + Qc * Ac + (1 : Matrix d d ℂ) = 0 := by
    ext i j
    have hij := congrFun (congrFun hlyap i) j
    have hijc : Complex.ofReal ((Aᵀ * Q + Q * A + 1) i j) = 0 := by
      rw [hij, Matrix.zero_apply, Complex.ofReal_zero]
    simpa [Ac, Qc, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using hijc
  -- Quadratic form `q = ∑ i, star (v i) * (Qc *ᵥ v) i` is real and `≥ 0`:
  have hquad_nonneg : 0 ≤ (∑ i : d, star (v i) * (Qc *ᵥ v) i).re := by
    let x : d → ℝ := fun i ↦ (v i).re
    let y : d → ℝ := fun i ↦ (v i).im
    have hre_id : (∑ i : d, star (v i) * (Qc *ᵥ v) i).re =
        (∑ i : d, x i * (Q *ᵥ x) i) + (∑ i : d, y i * (Q *ᵥ y) i) := by
      rw [Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Qc, Matrix.mulVec, dotProduct, Matrix.map_apply, x, y, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hre_id]
    have hx : 0 ≤ ∑ i : d, x i * (Q *ᵥ x) i := by
      have hx0 := hQpsd.2 (Finsupp.equivFunOnFinite.symm x)
      simpa [Finsupp.sum_fintype, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] using hx0
    have hy : 0 ≤ ∑ i : d, y i * (Q *ᵥ y) i := by
      have hy0 := hQpsd.2 (Finsupp.equivFunOnFinite.symm y)
      simpa [Finsupp.sum_fintype, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] using hy0
    linarith
  -- Compute `∑ i, star (v i) * ((Acᴴ * Qc + Qc * Ac + 1) *ᵥ v) i = 0`:
  have hsum_zero : ∑ i : d, star (v i) * ((Acᴴ * Qc + Qc * Ac + 1) *ᵥ v) i = 0 := by
    rw [hlyapc, Matrix.zero_mulVec]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hterm1 : ∑ i : d, star (v i) * ((Acᴴ * Qc) *ᵥ v) i =
      star lam * ∑ i : d, star (v i) * (Qc *ᵥ v) i := by
    have hleft : ∀ j : d, ∑ i : d, star (v i) * Acᴴ i j = star lam * star (v j) := by
      intro j
      have hj := congrFun heig j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
      have hjc := congrArg star hj
      simp only [star_sum, star_mul] at hjc
      rw [mul_comm] at hjc
      exact hjc
    calc ∑ i : d, star (v i) * ((Acᴴ * Qc) *ᵥ v) i
        = ∑ i : d, star (v i) * ∑ j : d, Acᴴ i j * (Qc *ᵥ v) j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Matrix.mulVec_mulVec]
            rfl
      _ = ∑ j : d, (∑ i : d, star (v i) * Acᴴ i j) * (Qc *ᵥ v) j := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
      _ = ∑ j : d, (star lam * star (v j)) * (Qc *ᵥ v) j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hleft j]
      _ = star lam * ∑ j : d, star (v j) * (Qc *ᵥ v) j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm2 : ∑ i : d, star (v i) * ((Qc * Ac) *ᵥ v) i =
      lam * ∑ i : d, star (v i) * (Qc *ᵥ v) i := by
    calc ∑ i : d, star (v i) * ((Qc * Ac) *ᵥ v) i
        = ∑ i : d, star (v i) * (Qc *ᵥ (Ac *ᵥ v)) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Matrix.mulVec_mulVec]
      _ = ∑ i : d, star (v i) * (Qc *ᵥ (lam • v)) i := by rw [heig]
      _ = lam * ∑ i : d, star (v i) * (Qc *ᵥ v) i := by
            rw [Matrix.mulVec_smul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by
              simp only [Pi.smul_apply, smul_eq_mul]
              ring
  have hnorm_pos : 0 < (∑ i : d, star (v i) * ((1 : Matrix d d ℂ) *ᵥ v) i).re := by
    rw [Matrix.one_mulVec]
    have hne : ∃ i : d, v i ≠ 0 := Function.ne_iff.mp hv
    rcases hne with ⟨i₀, hi₀⟩
    have hsum_re : (∑ i : d, star (v i) * v i).re = ∑ i : d, Complex.normSq (v i) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]
      ring
    rw [hsum_re]
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hsplit : ∑ i : d, star (v i) * ((Acᴴ * Qc + Qc * Ac + 1) *ᵥ v) i =
      (star lam + lam) * (∑ i : d, star (v i) * (Qc *ᵥ v) i) +
        ∑ i : d, star (v i) * ((1 : Matrix d d ℂ) *ᵥ v) i := by
    simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib, hterm1, hterm2]
    ring
  rw [hsplit] at hsum_zero
  have hre0 := congrArg Complex.re hsum_zero
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_im, Complex.zero_re] at hre0
  set q : ℂ := ∑ i : d, star (v i) * (Qc *ᵥ v) i
  have hq_pos : 0 < q.re := by
    by_contra hle
    push Not at hle
    have hq0 : q.re = 0 := le_antisymm hle hquad_nonneg
    change (lam.re + lam.re) * q.re - (-lam.im + lam.im) * q.im +
      (∑ i : d, star (v i) * ((1 : Matrix d d ℂ) *ᵥ v) i).re = 0 at hre0
    rw [hq0] at hre0
    linarith
  change (lam.re + lam.re) * q.re - (-lam.im + lam.im) * q.im +
    (∑ i : d, star (v i) * ((1 : Matrix d d ℂ) *ᵥ v) i).re = 0 at hre0
  nlinarith

/-- If both $A$ and $A_r$ are Hurwitz stable and $\lambda \in \mathbb{C}$ is any eigenvalue of
$A_r$, then the mirror shift $\sigma = -\lambda$ satisfies $\mathrm{Re}(\sigma) > 0$,
so $\sigma I - A_{\mathbb{C}}$ is invertible (`IsUnit`) and $-\overline{\lambda} I - A_{\mathbb{C}}$
is likewise invertible (Section 3, line 593 & Section 4, Main step 2). -/
theorem isUnit_neg_eig_sub_of_isHurwitzStable
    {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {A_r : Matrix r r ℝ}
    (hA : Matrix.IsHurwitzStable A) (hAr : Matrix.IsHurwitzStable A_r)
    {lam : ℂ} {v : r → ℂ} (hv : v ≠ 0)
    (heig : (A_r.map Complex.ofReal) *ᵥ v = lam • v) :
    IsUnit ((-lam) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) ∧
      IsUnit ((-star lam) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) := by
  have hre : lam.re < 0 := hurwitz_eigenvalue_re_neg hAr hv heig
  have hneg : 0 ≤ (-lam).re := by
    simp only [Complex.neg_re]
    linarith
  have hconj : 0 ≤ (-star lam).re := by
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
    linarith
  exact ⟨isUnit_sub_of_isHurwitzStable hA hneg, isUnit_sub_of_isHurwitzStable hA hconj⟩

end HurwitzShifts

/-! ### 2. Pole Ordering and Mirror-Image Shift Update (Detail 4) -/

section ShiftUpdate

/-- Lexicographic order on $\mathbb{C}$ sorting by increasing imaginary part and, within ties,
by increasing real part (Section 4, Implementation detail 4, lines 1003–1004). -/
def complexLexLE (z w : ℂ) : Prop :=
  z.im < w.im ∨ (z.im = w.im ∧ z.re ≤ w.re)

noncomputable instance : DecidableRel complexLexLE := fun z w ↦
  inferInstanceAs (Decidable (z.im < w.im ∨ (z.im = w.im ∧ z.re ≤ w.re)))

theorem complexLexLE_refl (z : ℂ) : complexLexLE z z :=
  Or.inr ⟨rfl, le_rfl⟩

theorem complexLexLE_trans {z w u : ℂ} (h1 : complexLexLE z w) (h2 : complexLexLE w u) :
    complexLexLE z u := by
  rcases h1 with h1 | ⟨him1, hre1⟩ <;> rcases h2 with h2 | ⟨him2, hre2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (him2 ▸ h1)
  · exact Or.inl (him1.symm ▸ h2)
  · exact Or.inr ⟨him1.trans him2, le_trans hre1 hre2⟩

theorem complexLexLE_antisymm {z w : ℂ} (h1 : complexLexLE z w) (h2 : complexLexLE w z) :
    z = w := by
  rcases h1 with h1 | ⟨him1, hre1⟩ <;> rcases h2 with h2 | ⟨him2, hre2⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · linarith
  · linarith
  · exact Complex.ext (le_antisymm hre1 hre2) him1

/-- Upper-half-plane ordered pole tuple $\{\lambda_i\}_{i=1}^r$ of
$A_r \in \mathbb{R}^{2r \times 2r}$ (Detail 4): each $\lambda_i$ is an eigenvalue of $A_r$ with
$\mathrm{Im}(\lambda_i) \ge 0$, ordered lexicographically by
$(\mathrm{Im}(\lambda_i), \mathrm{Re}(\lambda_i))$. -/
def IsUpperHalfPlanePoleSet {r : ℕ}
    (A_r : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ) (lam : Fin r → ℂ) : Prop :=
  (∀ i : Fin r, ∃ v : (Fin r × Fin 2) → ℂ, v ≠ 0 ∧ (A_r.map Complex.ofReal) *ᵥ v = lam i • v) ∧
  (∀ i : Fin r, 0 ≤ (lam i).im) ∧
  (∀ i j : Fin r, i ≤ j → complexLexLE (lam i) (lam j))

/-- Mirror-image shift update $\sigma_i^{(k+1)} = -\lambda_i^{(k)}$ (Algorithm 1, line 871 &
Detail 4, line 998). -/
def mirrorShifts {r : ℕ} (lam : Fin r → ℂ) : Fin r → ℂ :=
  fun i ↦ -lam i

/-- Conjugate mirror-image shift update $\sigma_i^{(k+1)} = -\overline{\lambda_i^{(k)}}$
(Section 4, Main step 2, line 715). -/
def conjMirrorShifts {r : ℕ} (lam : Fin r → ℂ) : Fin r → ℂ :=
  fun i ↦ -star (lam i)

theorem mirrorShifts_re_pos_of_isHurwitzStable {r : ℕ}
    {A_r : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ}
    (hAr : Matrix.IsHurwitzStable A_r) {lam : Fin r → ℂ}
    (hpoles : IsUpperHalfPlanePoleSet A_r lam) (i : Fin r) :
    0 < (mirrorShifts lam i).re := by
  rcases hpoles.1 i with ⟨v, hv, heig⟩
  have hre := hurwitz_eigenvalue_re_neg hAr hv heig
  simp only [mirrorShifts, Complex.neg_re]
  linarith

end ShiftUpdate

/-! ### 3. Symplectic Re-Orthogonalization Pass (Detail 1) and Stopping Test (Detail 5) -/

section ReorthogonalizationAndStopping

/-- Optional $J_n$-re-orthogonalization pass (Detail 1, lines 915–921): given a $J_n$-orthogonal
basis $W_{\mathrm{prev}} \in \mathbb{R}^{2n \times 2k}$
($W_{\mathrm{prev}}^\top J_n W_{\mathrm{prev}} = J_k$), a second $J_n$-orthogonal projection
`sympGramSchmidtResidual W_prev v` preserves exact $J_n$-orthogonality against all columns of
$W_{\mathrm{prev}}$. -/
noncomputable def sympReorthogonalizeVec {n k : ℕ}
    (W_prev : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ)
    (v : (Fin n × Fin 2) → ℝ) : (Fin n × Fin 2) → ℝ :=
  sympGramSchmidtResidual W_prev v

/-- Applying the re-orthogonalization pass to a newly accepted symplectic pair $(v, J_n^\top v)$
yields a pair whose first component is $J_n$-orthogonal to $W_{\mathrm{prev}}$. -/
noncomputable def sympReorthogonalizePair {n k : ℕ}
    (W_prev : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ)
    (v : (Fin n × Fin 2) → ℝ) : Matrix (Fin n × Fin 2) (Fin 1 × Fin 2) ℝ :=
  sympConjugatePair (sympReorthogonalizeVec W_prev v)

theorem sympReorthogonalizeVec_orth {n k : ℕ}
    (W_prev : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ)
    (hW : IsSymplecticBasis W_prev) (v : (Fin n × Fin 2) → ℝ) :
    W_prevᵀ *ᵥ (sympJ n *ᵥ sympReorthogonalizeVec W_prev v) = 0 :=
  sympGramSchmidtResidual_orth (hW ▸ isUnit_sympJ k) v

theorem sympReorthogonalizeVec_idempotent {n k : ℕ}
    (W_prev : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ)
    (hW : IsSymplecticBasis W_prev) (v : (Fin n × Fin 2) → ℝ) :
    sympReorthogonalizeVec W_prev (sympReorthogonalizeVec W_prev v) =
      sympReorthogonalizeVec W_prev v := by
  have horth := sympReorthogonalizeVec_orth W_prev hW v
  conv_lhs => rw [sympReorthogonalizeVec, sympGramSchmidtResidual_def]
  rw [horth, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

/-- Relative shift change stopping criterion (Section 4, Algorithm 1 line 876 & Detail 5,
line 1011):
$$\mathrm{relchg}^{(k)} =
  \frac{\|\sigma^{(k+1)} - \sigma^{(k)}\|_2}{\max\{1, \|\sigma^{(k)}\|_2\}}.$$ -/
noncomputable def relShiftChange {r : ℕ} (sigmaNext sigmaCur : Fin r → ℂ) : ℝ :=
  ‖WithLp.toLp 2 (sigmaNext - sigmaCur)‖ / max 1 ‖WithLp.toLp 2 sigmaCur‖

theorem relShiftChange_nonneg {r : ℕ} (sigmaNext sigmaCur : Fin r → ℂ) :
    0 ≤ relShiftChange sigmaNext sigmaCur :=
  div_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))

theorem relShiftChange_self {r : ℕ} (sigma : Fin r → ℂ) :
    relShiftChange sigma sigma = 0 := by
  simp [relShiftChange]

theorem relShiftChange_eq_zero_iff {r : ℕ} (sigmaNext sigmaCur : Fin r → ℂ) :
    relShiftChange sigmaNext sigmaCur = 0 ↔ sigmaNext = sigmaCur := by
  have hden : max 1 ‖WithLp.toLp 2 sigmaCur‖ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  simp only [relShiftChange, div_eq_zero_iff, hden, or_false, norm_eq_zero,
    WithLp.toLp_eq_zero, sub_eq_zero]

end ReorthogonalizationAndStopping

/-! ### 4. Q-IRKA Iteration State, Step and Structure-Preservation Theorems (Algorithm 1) -/

section QIRKAAlgorithm

/-- Complete state of iteration $k$ in Symplectic Quantum IRKA (`Algorithm 1`, lines 814–882)
for a full-order quantum linear system $(A, B, C, D)$ of dimension $2n$ with $m$ bosonic channels
and reduced order $2r$. -/
structure QIRKAIterate (n m r : ℕ) where
  /-- Current shifts $\sigma^{(k)} \in \mathbb{C}^r$. -/
  shifts : Fin r → ℂ
  /-- Extracted $2r$-column matrix $W^{(k)} \in \mathbb{R}^{2n \times 2r}$ from the enriched
  rational Krylov candidate pool. -/
  extractedW : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ
  /-- Symplectic normalization factor $T^{(k)} \in \mathbb{R}^{2r \times 2r}$ satisfying
  $(T^{(k)})^\top ((W^{(k)})^\top J_n W^{(k)}) T^{(k)} = J_r$. -/
  normT : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ
  /-- Symplectic right projection basis $V^{(k)} = W^{(k)} T^{(k)}$. -/
  basisV : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ
  /-- Symplectic left test basis $U^{(k)} = J_r^{-1} (V^{(k)})^\top J_n$. -/
  testU : Matrix (Fin r × Fin 2) (Fin n × Fin 2) ℝ
  /-- Reduced state matrix $A_r^{(k)} = U^{(k)} A V^{(k)}$. -/
  redA : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ
  /-- Reduced input matrix $B_r^{(k)} = U^{(k)} B$. -/
  redB : Matrix (Fin r × Fin 2) (Fin m × Fin 2) ℝ
  /-- Reduced output matrix $C_r^{(k)} = C V^{(k)}$. -/
  redC : Matrix (Fin m × Fin 2) (Fin r × Fin 2) ℝ
  /-- Reduced feedthrough matrix $D_r^{(k)} = D$. -/
  redD : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ

/-- Construct a single Q-IRKA iterate from extracted $W$, normalization $T$, and shifts $\sigma$,
following Steps 3–6 of Algorithm 1. -/
noncomputable def mkQIRKAIterate {n m r : ℕ}
    (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ)
    (shifts : Fin r → ℂ)
    (W : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ)
    (T : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ) :
    QIRKAIterate n m r :=
  let V := W * T
  let U := sympTestBasis V
  { shifts := shifts
    extractedW := W
    normT := T
    basisV := V
    testU := U
    redA := U * A * V
    redB := U * B
    redC := C * V
    redD := D }

/-- **Main Q-IRKA Single-Step Structure-Preservation Theorem**:
Whenever $(A, B, C, D)$ is physically realizable and the extracted matrix
$W \in \mathbb{R}^{2n \times 2r}$ has restricted pairing $S = W^\top J_n W$ normalized via
$T^\top S T = J_r$, the Q-IRKA iterate constructed in Algorithm 1 satisfies:
1. $V = W T$ is a symplectic basis ($V^\top J_n V = J_r$, $\Delta_{\mathrm{symp}} = 0$),
2. $U = J_r^{-1} V^\top J_n$ is a left inverse of $V$ ($U V = I_{2r}$,
   $\Delta_{\mathrm{left}} = 0$),
3. The reduced model $(A_r, B_r, C_r, D_r)$ is physically realizable
   ($\Delta_{\mathrm{PR},1} = \Delta_{\mathrm{PR},2} = \Delta_{\mathrm{PR},3} = 0$). -/
theorem qirka_step_preserves_structure {n m r : ℕ}
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A B C D)
    (shifts : Fin r → ℂ)
    (W : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ)
    (T : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ)
    (hT : Tᵀ * (Wᵀ * sympJ n * W) * T = sympJ r) :
    let iter := mkQIRKAIterate A B C D shifts W T
    IsSymplecticBasis iter.basisV ∧
      iter.testU * iter.basisV = 1 ∧
      IsPhysicallyRealizable iter.redA iter.redB iter.redC iter.redD ∧
      sympDefect iter.basisV = 0 ∧
      leftInvDefect iter.basisV = 0 ∧
      prDefect1 iter.redA iter.redB = 0 ∧
      prDefect2 iter.redB iter.redC iter.redD = 0 ∧
      prDefect3 iter.redD = 0 := by
  dsimp only [mkQIRKAIterate]
  have hV : IsSymplecticBasis (W * T) :=
    isSymplecticBasis_mul_of_transpose_mul_mul_eq_sympJ hT
  have hUV : sympTestBasis (W * T) * (W * T) = 1 :=
    hV.sympTestBasis_mul_self
  have hPRr : IsPhysicallyRealizable
      (sympTestBasis (W * T) * A * (W * T))
      (sympTestBasis (W * T) * B)
      (C * (W * T)) D :=
    hPR.symplecticProject (W * T)
  rcases hPRr.prDefects_eq_zero with ⟨hd1, hd2, hd3⟩
  exact ⟨hV, hUV, hPRr, hV.sympDefect_eq_zero, hV.leftInvDefect_eq_zero, hd1, hd2, hd3⟩

/-- **Multi-Step Q-IRKA Structure-Preservation Theorem**: along any sequence of $K$ Q-IRKA
iterations $(W^{(k)}, T^{(k)})$ where each pairing $S^{(k)} = (W^{(k)})^\top J_n W^{(k)}$ is
symplectically normalized via $(T^{(k)})^\top S^{(k)} T^{(k)} = J_r$, every iterate $k$ preserves
symplecticity, left-inverse, and physical realizability identically. -/
theorem qirka_iter_preserves_structure {n m r : ℕ}
    {A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    {B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ}
    {C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ}
    {D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ}
    (hPR : IsPhysicallyRealizable A B C D)
    (shifts : ℕ → Fin r → ℂ)
    (W : ℕ → Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ)
    (T : ℕ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ)
    (hT : ∀ k : ℕ, (T k)ᵀ * ((W k)ᵀ * sympJ n * W k) * T k = sympJ r)
    (k : ℕ) :
    let iter := mkQIRKAIterate A B C D (shifts k) (W k) (T k)
    IsSymplecticBasis iter.basisV ∧
      iter.testU * iter.basisV = 1 ∧
      IsPhysicallyRealizable iter.redA iter.redB iter.redC iter.redD := by
  have h := qirka_step_preserves_structure hPR (shifts k) (W k) (T k) (hT k)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Q-IRKA Right Tangential Interpolation Theorem**: at iteration $k$, if a shift $\sigma$ and
tangential direction $b \in \mathbb{R}^{2m}$ satisfy $\sigma \notin \mathrm{spec}(A)$,
$\sigma \notin \mathrm{spec}(A_r^{(k)})$, and
$(\sigma I - A)^{-1} B b \in \mathrm{range}(V^{(k)})$, then the Q-IRKA reduced model
matches $\Xi_G(\sigma) b$. -/
theorem qirka_iter_tangential_interp {n m r : ℕ}
    (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ)
    (iter : QIRKAIterate n m r)
    (hV : IsSymplecticBasis iter.basisV)
    (hU : iter.testU = sympTestBasis iter.basisV)
    (hAr : iter.redA = iter.testU * A * iter.basisV)
    (hBr : iter.redB = iter.testU * B)
    (hCr : iter.redC = C * iter.basisV)
    (hDr : iter.redD = D)
    (σ : ℝ) (b : (Fin m × Fin 2) → ℝ)
    (hfull : IsUnit (σ • 1 - A))
    (hred : IsUnit (σ • 1 - iter.redA))
    (hrange : (σ • 1 - A)⁻¹ *ᵥ (B *ᵥ b) ∈ LinearMap.range iter.basisV.mulVecLin) :
    quantumTransfer A B C D σ *ᵥ b =
      quantumTransfer iter.redA iter.redB iter.redC iter.redD σ *ᵥ b := by
  have hUV : iter.testU * iter.basisV = 1 := by
    rw [hU]
    exact hV.sympTestBasis_mul_self
  rw [hAr, hBr, hCr, hDr]
  rw [hAr] at hred
  exact petrovGalerkin_quantumTransfer_tangential_interp
    A B C D iter.basisV iter.testU σ b hUV hfull hred hrange

/-- **Q-IRKA Complex-Shift Interpolation Theorem**: at iteration $k$, if a shift
$\sigma \in \mathbb{C}$ and tangential direction $t \in \mathbb{R}^{2m}$ satisfy
$\sigma \notin \mathrm{spec}(A)$, $\sigma \notin \mathrm{spec}(A_r^{(k)})$, and both real and
imaginary parts of the complex Krylov vector
$z(\sigma, t) = (\sigma I - A_{\mathbb{C}})^{-1} B_{\mathbb{C}} t$ lie in
$\mathrm{range}(V^{(k)})$, then the Q-IRKA reduced model matches the full-order transfer
matrix along $t$ at both $\sigma$ and $\overline{\sigma}$. -/
theorem qirka_iter_complexShift_interp {n m r : ℕ}
    (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (B : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (D : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ)
    (iter : QIRKAIterate n m r)
    (hV : IsSymplecticBasis iter.basisV)
    (hU : iter.testU = sympTestBasis iter.basisV)
    (hAr : iter.redA = iter.testU * A * iter.basisV)
    (hBr : iter.redB = iter.testU * B)
    (hCr : iter.redC = C * iter.basisV)
    (hDr : iter.redD = D)
    (σ : ℂ) (t : (Fin m × Fin 2) → ℝ)
    (hfull : IsUnit (σ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) - A.map Complex.ofReal))
    (hred :
      IsUnit (σ • (1 : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) - iter.redA.map Complex.ofReal))
    (hre :
      (fun i ↦ (complexShiftResolventVec A B σ t i).re) ∈ LinearMap.range iter.basisV.mulVecLin)
    (him :
      (fun i ↦ (complexShiftResolventVec A B σ t i).im) ∈ LinearMap.range iter.basisV.mulVecLin) :
    quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) σ *ᵥ (Complex.ofReal ∘ t) =
      quantumTransfer (iter.redA.map Complex.ofReal) (iter.redB.map Complex.ofReal)
        (iter.redC.map Complex.ofReal) (iter.redD.map Complex.ofReal) σ *ᵥ (Complex.ofReal ∘ t) ∧
    quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) (star σ) *ᵥ (Complex.ofReal ∘ t) =
      quantumTransfer (iter.redA.map Complex.ofReal) (iter.redB.map Complex.ofReal)
        (iter.redC.map Complex.ofReal)
        (iter.redD.map Complex.ofReal) (star σ) *ᵥ (Complex.ofReal ∘ t) := by
  have hUV : iter.testU * iter.basisV = 1 := by
    rw [hU]
    exact hV.sympTestBasis_mul_self
  rw [hAr, hBr, hCr, hDr]
  rw [hAr] at hred
  exact petrovGalerkin_quantumTransfer_complexShift_realBasis_interp
    A B C D iter.basisV iter.testU σ t hUV hfull hred hre him

end QIRKAAlgorithm

end Papers.arxiv_2605_07152
