module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Papers.arxiv_2602_14786.Defs
public import Papers.arxiv_2602_14786.KrylovHelpers
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Global Arnoldi Process and Global GMRES for Matrix Equations

Formalization of Section 2.1 of `arXiv:2602.14786v3` (`main.tex`):
1. Constructive Modified Gram–Schmidt Global Arnoldi (Gl-Arnoldi) iteration on
   $\mathbb{R}^{n \times s}$ with the Frobenius inner product (Section 2.1).
2. Upper-Hessenberg compression, extended and split block Arnoldi relations,
   entrywise and diamond-product formulas $h_{i,j} = \langle V_i, A V_j \rangle_F$,
   $F$-orthonormality and global Krylov span identities under non-breakdown, and the reduced
   least-squares residual norm identity (Eq. (2.4), Proposition 2.1).
3. Petrov–Galerkin orthogonality characterizations for Gl-GMRES solutions and existence of a
   Gl-GMRES minimizer via the Moore–Penrose pseudoinverse of $\bar{H}_k$.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`), Section 2.1:
  - Gl-Arnoldi iteration: `glArnoldiVec`, `glArnoldiColCoeff`, `glArnoldiRes`,
    `glArnoldiSubdiag`, `glArnoldiBasis`, `glArnoldiH`, `glArnoldiHBar`,
    `IsGlArnoldiNonBreakdown`.
  - Proposition 2.1 (Eq. (2.5)):
    `isUpperHessenberg_glArnoldiH`, `glArnoldi_step_eq`, `glArnoldi_blockHoriz_eq`,
    `glArnoldi_blockHoriz_split_eq`, `isFOrthonormal_glArnoldiBasis`, `span_glArnoldiBasis_eq`,
    `span_glArnoldiBasis_succ_eq`, `glArnoldiH_eq_frobeniusInner`,
    `diamondInner_glArnoldiBasis_mul_eq`, `frobenius_norm_residual_glArnoldi_eq`, `IsGlGMRESSol`,
    `isGlGMRESSol_iff_frobeniusInner_eq_zero`,
    `isGlGMRESSol_iff_forall_pow_frobeniusInner_eq_zero`, `exists_isGlGMRESSol`.
-/

public section

namespace Papers.arxiv_2602_14786

open Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Constructive Modified Gram–Schmidt Global Arnoldi Iteration (Section 2.1) -/

section GlArnoldiDefs

variable {n s : Type*} [Fintype n] [Fintype s]

/-- Constructive Modified Gram–Schmidt Gl-Arnoldi matrix sequence $(V_r)_{r \in \mathbb{N}}$ in
$\mathbb{R}^{n \times s}$ (0-indexed: $V_0 = \|R_0\|_F^{-1} R_0$ and
$V_{r+1} = \|R_r^{\mathrm{mgs}}\|_F^{-1} R_r^{\mathrm{mgs}}$, Section 2.1). -/
@[nolint defsWithUnderscore]
noncomputable def glArnoldiVec (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) : ℕ → Matrix n s ℝ
  | 0 => ‖R₀‖⁻¹ • R₀
  | r + 1 =>
    let res := mgsFinalRes ℝ
      (fun i : Fin (r + 1) ↦ glArnoldiVec A R₀ i) (A * glArnoldiVec A R₀ r)
    ‖res‖⁻¹ • res
termination_by k => k
decreasing_by all_goals omega

/-- Modified Gram–Schmidt projection column $h_{\bullet, r} \in \mathbb{R}^{r+1}$ at Gl-Arnoldi
step $r$, orthogonalizing $A V_r$ against $(V_0, \dots, V_r)$ in the Frobenius inner product. -/
@[nolint defsWithUnderscore]
noncomputable def glArnoldiColCoeff (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    Fin (r + 1) → ℝ :=
  mgsCoeff ℝ (fun i : Fin (r + 1) ↦ glArnoldiVec A R₀ i) (A * glArnoldiVec A R₀ r)

/-- Unnormalized Modified Gram–Schmidt residual matrix $W \in \mathbb{R}^{n \times s}$ at the end
of Gl-Arnoldi step $r$. -/
@[nolint defsWithUnderscore]
noncomputable def glArnoldiRes (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) : Matrix n s ℝ :=
  mgsFinalRes ℝ
    (fun i : Fin (r + 1) ↦ glArnoldiVec A R₀ i) (A * glArnoldiVec A R₀ r)

/-- Definitional expansion of `glArnoldiRes`. -/
theorem glArnoldiRes_def (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    glArnoldiRes A R₀ r =
      mgsFinalRes ℝ
        (fun i : Fin (r + 1) ↦ glArnoldiVec A R₀ i) (A * glArnoldiVec A R₀ r) := by rfl

/-- Subdiagonal Frobenius norm $h_{r+1, r} = \|W\|_F \in \mathbb{R}$ at Gl-Arnoldi step $r$. -/
@[nolint defsWithUnderscore]
noncomputable def glArnoldiSubdiag (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) : ℝ :=
  ‖glArnoldiRes A R₀ r‖

/-- Definitional expansion of `glArnoldiSubdiag`. -/
theorem glArnoldiSubdiag_def (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    glArnoldiSubdiag A R₀ r = ‖glArnoldiRes A R₀ r‖ := by rfl

/-- Initial Gl-Arnoldi block $V_0 = \|R_0\|_F^{-1} R_0$. -/
@[simp, grind =]
theorem glArnoldiVec_zero (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) :
    glArnoldiVec A R₀ 0 = ‖R₀‖⁻¹ • R₀ := by rw [glArnoldiVec]

/-- Stepwise Gl-Arnoldi block recurrence $V_{r+1} = h_{r+1, r}^{-1} W_r$. -/
@[simp, grind =]
theorem glArnoldiVec_succ (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    glArnoldiVec A R₀ (r + 1) = (glArnoldiSubdiag A R₀ r)⁻¹ • glArnoldiRes A R₀ r := by
  rw [glArnoldiVec]; rfl

/-- Tuple $(V_0, \dots, V_{k-1})$ of the first $k$ Gl-Arnoldi basis blocks. -/
@[nolint defsWithUnderscore]
noncomputable def glArnoldiBasis (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    Fin k → Matrix n s ℝ := fun i ↦ glArnoldiVec A R₀ i

/-- Entrywise evaluation of `glArnoldiBasis`. -/
theorem glArnoldiBasis_apply (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) (i : Fin k) :
    glArnoldiBasis A R₀ k i = glArnoldiVec A R₀ i := by rfl

/-- Square upper-Hessenberg matrix $H_k \in \mathbb{R}^{k \times k}$ generated by $k$ steps of
Gl-Arnoldi. -/
@[nolint defsWithUnderscore]
noncomputable def glArnoldiH (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) ≤ (j : ℕ) then glArnoldiColCoeff A R₀ j ⟨i, Nat.lt_succ_of_le h⟩
    else if (i : ℕ) = (j : ℕ) + 1 then glArnoldiSubdiag A R₀ j
    else 0

/-- Extended upper-Hessenberg matrix $\bar{H}_k \in \mathbb{R}^{(k+1) \times k}$ generated by $k$
steps of Gl-Arnoldi. -/
@[nolint defsWithUnderscore]
noncomputable def glArnoldiHBar (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) ≤ (j : ℕ) then glArnoldiColCoeff A R₀ j ⟨i, Nat.lt_succ_of_le h⟩
    else if (i : ℕ) = (j : ℕ) + 1 then glArnoldiSubdiag A R₀ j
    else 0

/-- Non-breakdown hypothesis for $k$ steps of Gl-Arnoldi: $R_0 \ne 0$ and $h_{i+1, i} \ne 0$ for
all $0 \le i < k$. -/
@[expose, nolint defsWithUnderscore]
def IsGlArnoldiNonBreakdown (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) : Prop :=
  R₀ ≠ 0 ∧ ∀ i : Fin k, glArnoldiSubdiag A R₀ i ≠ 0

end GlArnoldiDefs

/-! ### 2. Block Arnoldi Relations, Orthonormality, and Residual Reduction (Proposition 2.1) -/

section GlArnoldiProps

variable {n s : Type*} [Fintype n] [Fintype s]

/-- For every $k \in \mathbb{N}$, `glArnoldiH A R₀ k` is upper Hessenberg unconditionally. -/
theorem isUpperHessenberg_glArnoldiH (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    (glArnoldiH A R₀ k).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]; intro i j hij
  dsimp only [glArnoldiH, Matrix.of_apply]; split_ifs <;> first | omega | rfl

private lemma subdiag_smul_glArnoldiVec_succ (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    glArnoldiSubdiag A R₀ r • glArnoldiVec A R₀ (r + 1) = glArnoldiRes A R₀ r := by
  rw [glArnoldiVec_succ]
  rcases eq_or_ne (glArnoldiRes A R₀ r) 0 with h0 | hne
  · simp [h0, glArnoldiSubdiag]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hne) _

private lemma frobenius_smul_eq (c : ℝ) (X : Matrix n s ℝ) :
    @HSMul.hSMul ℝ (Matrix n s ℝ) (Matrix n s ℝ)
      (@instHSMul ℝ (Matrix n s ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul) c X =
      c • X := by
  apply ext_inner_right ℝ; intro Y
  rw [inner_smul_left, RCLike.conj_to_real, ← frobeniusInner_eq_inner, ← frobeniusInner_eq_inner,
    frobeniusInner_smul_left]

/-- Unconditional Gl-Arnoldi step identity:
$A V_r = \sum_{i=0}^r h_{i, r} V_i + h_{r+1, r} V_{r+1}$. -/
theorem glArnoldi_step_eq (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    A * glArnoldiVec A R₀ r =
      (∑ i : Fin (r + 1), glArnoldiColCoeff A R₀ r i • glArnoldiVec A R₀ i) +
        glArnoldiSubdiag A R₀ r • glArnoldiVec A R₀ (r + 1) := by
  have h := eq_sum_mgsCoeff_smul_add_mgsFinalRes ℝ
    (fun i : Fin (r + 1) ↦ glArnoldiVec A R₀ i) (A * glArnoldiVec A R₀ r)
  simp_rw [frobenius_smul_eq] at h
  rwa [subdiag_smul_glArnoldiVec_succ, glArnoldiColCoeff, glArnoldiRes]

private lemma diamondMul_glArnoldiHBar_apply (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ)
    (j : Fin k) :
    diamondMul (glArnoldiBasis A R₀ (k + 1)) (glArnoldiHBar A R₀ k) j =
      A * glArnoldiVec A R₀ j := by
  rw [diamondMul_apply, glArnoldi_step_eq]
  let emb : Fin ((j : ℕ) + 2) ↪ Fin (k + 1) :=
    ⟨fun i ↦ ⟨i, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have hsum : ∑ i : Fin (k + 1), glArnoldiHBar A R₀ k i j • glArnoldiBasis A R₀ (k + 1) i =
      ∑ i : Fin ((j : ℕ) + 2),
        glArnoldiHBar A R₀ k ⟨i, by omega⟩ j • glArnoldiBasis A R₀ (k + 1) ⟨i, by omega⟩ := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ emb.injective hab)]; rfl
    · intro i _ hi_not
      have hlt : (j : ℕ) + 1 < (i : ℕ) := by
        by_contra hle
        exact hi_not (Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [glArnoldiHBar, Matrix.of_apply]; split_ifs <;> first | omega | simp
  rw [hsum, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [glArnoldiHBar, glArnoldiBasis, Matrix.of_apply, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  · dsimp only [glArnoldiHBar, glArnoldiBasis, Matrix.of_apply, Fin.val_last]
    split_ifs <;> first | omega | rfl

/-- Extended block Arnoldi relation $A \mathcal{V}_k = \mathcal{V}_{k+1} \diamond \bar{H}_k$
(Proposition 2.1). -/
theorem glArnoldi_blockHoriz_eq (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    A * Matrix.blockHorizontal (glArnoldiBasis A R₀ k) =
      Matrix.blockHorizontal
        (diamondMul (glArnoldiBasis A R₀ (k + 1)) (glArnoldiHBar A R₀ k)) := by
  rw [Matrix.mul_blockHorizontal_left]
  congr 1
  ext j : 1
  exact (diamondMul_glArnoldiHBar_apply A R₀ k j).symm

/-- Split block Arnoldi relation
$A \mathcal{V}_k = \mathcal{V}_k \diamond H_k + h_{k+1, k} [O, \dots, O, V_{k+1}]$
(Proposition 2.1). -/
theorem glArnoldi_blockHoriz_split_eq (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    A * Matrix.blockHorizontal (glArnoldiBasis A R₀ k) =
      Matrix.blockHorizontal (diamondMul (glArnoldiBasis A R₀ k) (glArnoldiH A R₀ k)) +
        Matrix.blockHorizontal fun j : Fin k ↦
          if (j : ℕ) + 1 = k then glArnoldiSubdiag A R₀ (k - 1) • glArnoldiVec A R₀ k
          else 0 := by
  rw [glArnoldi_blockHoriz_eq]
  ext row ⟨j, col⟩
  simp only [Matrix.blockHorizontal_apply, diamondMul_apply, Fin.sum_univ_castSucc,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine congr_arg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [glArnoldiHBar, glArnoldiH, glArnoldiBasis, Matrix.of_apply, Fin.val_castSucc]
  · by_cases hk : (j : ℕ) + 1 = k
    · simp only [glArnoldiHBar, glArnoldiBasis, Matrix.of_apply, Fin.val_last, ↓reduceIte, hk.symm]
      rw [dite_eq_right (by omega), Matrix.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
    · have hne : k ≠ (j : ℕ) + 1 := by omega
      simp only [glArnoldiHBar, glArnoldiBasis, Matrix.of_apply, Fin.val_last, ↓reduceIte, hne, hk]
      rw [dite_eq_right (by omega), zero_mul, Matrix.zero_apply]

private lemma isFOrthonormal_and_span_succ_of_nonBreakdown (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) :
    ∀ k : ℕ, IsGlArnoldiNonBreakdown A R₀ k →
      Matrix.IsFrobeniusOrthonormal (glArnoldiBasis A R₀ (k + 1)) ∧
        Submodule.span ℝ (Set.range (glArnoldiBasis A R₀ (k + 1))) =
          globalKrylovSubspace A R₀ (k + 1)
  | 0, ⟨hR₀, _⟩ => by
    have horth : Orthonormal ℝ (glArnoldiBasis A R₀ 1) := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim⟩
      fin_cases i
      simp only [glArnoldiBasis, glArnoldiVec_zero]
      exact norm_smul_inv_norm hR₀
    refine ⟨(isFrobeniusOrthonormal_iff_orthonormal _).mpr horth, ?_⟩
    rw [globalKrylovSubspace_def, Module.End.krylovSubspace_one]
    have hrange : Set.range (glArnoldiBasis A R₀ 1) = {‖R₀‖⁻¹ • R₀} := by
      ext x; simp [glArnoldiBasis, eq_comm]
    rw [hrange, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr hR₀)))]
  | m + 1, ⟨hR₀, hsub⟩ => by
    obtain ⟨horthF_m, hspan_m⟩ :=
      isFOrthonormal_and_span_succ_of_nonBreakdown A R₀ m ⟨hR₀, fun i ↦ hsub i.castSucc⟩
    have horth_m : Orthonormal ℝ (glArnoldiBasis A R₀ (m + 1)) :=
      (isFrobeniusOrthonormal_iff_orthonormal _).mp horthF_m
    have hres_m : glArnoldiRes A R₀ m ≠ 0 := fun h0 ↦
      hsub (Fin.last m) (by simp [glArnoldiSubdiag, h0])
    have hpair : ∀ a : Fin (m + 1),
        ⟪glArnoldiBasis A R₀ (m + 2) a.castSucc,
          glArnoldiBasis A R₀ (m + 2) (Fin.last (m + 1))⟫_ℝ = 0 := by
      intro a
      simp only [glArnoldiBasis, Fin.val_castSucc, Fin.val_last, glArnoldiVec_succ]
      rw [← frobeniusInner_eq_inner, frobeniusInner_smul_right, frobeniusInner_eq_inner]
      change (glArnoldiSubdiag A R₀ m)⁻¹ *
        ⟪glArnoldiBasis A R₀ (m + 1) a,
          mgsFinalRes ℝ (glArnoldiBasis A R₀ (m + 1))
            (A * glArnoldiVec A R₀ m)⟫_ℝ = 0
      rw [inner_mgsFinalRes_eq_zero ℝ horth_m _ a, mul_zero]
    have horth_succ : Orthonormal ℝ (glArnoldiBasis A R₀ (m + 2)) := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · cases i using Fin.lastCases with
        | cast i' => exact horth_m.1 i'
        | last =>
          simp only [glArnoldiBasis, Fin.val_last, glArnoldiVec_succ, glArnoldiSubdiag]
          exact norm_smul_inv_norm hres_m
      · cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact (hij rfl).elim
          | cast j' => exact (real_inner_comm _ _).trans (hpair j')
        | cast i' =>
          cases j using Fin.lastCases with
          | last => exact hpair i'
          | cast j' => exact horth_m.2 (fun h ↦ hij (congr_arg Fin.castSucc h))
    refine ⟨(isFrobeniusOrthonormal_iff_orthonormal _).mpr horth_succ, le_antisymm ?_ ?_⟩
    · have hmono : globalKrylovSubspace A R₀ (m + 1) ≤ globalKrylovSubspace A R₀ (m + 2) := by
        rw [globalKrylovSubspace_def, globalKrylovSubspace_def]
        exact Module.End.krylovSubspace_mono (Matrix.mulLeftLinearMap ℝ s A) R₀ (Nat.le_succ _)
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hbasis_mem : ∀ t : Fin (m + 1),
          glArnoldiBasis A R₀ (m + 1) t ∈ globalKrylovSubspace A R₀ (m + 1) := fun t ↦ by
        rw [← hspan_m]; exact Submodule.subset_span ⟨t, rfl⟩
      cases i using Fin.lastCases with
      | cast i' =>
        exact hmono (hbasis_mem i')
      | last =>
        simp only [glArnoldiBasis, Fin.val_last, glArnoldiVec_succ]
        refine (globalKrylovSubspace A R₀ (m + 2)).smul_mem _ ?_
        rw [glArnoldiRes, mgsFinalRes_eq_sub_sum]
        simp_rw [frobenius_smul_eq]
        exact Submodule.sub_mem _ (mul_mem_globalKrylovSubspace_succ (hbasis_mem (Fin.last m)))
          (Submodule.sum_mem _ fun t _ ↦ (globalKrylovSubspace A R₀ (m + 2)).smul_mem _
            (hmono (hbasis_mem t)))
    · rw [globalKrylovSubspace_def, Module.End.krylovSubspace_def, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hmem : (Matrix.mulLeftLinearMap ℝ s A ^ j) R₀ ∈
            globalKrylovSubspace A R₀ (m + 1) := by
          rw [globalKrylovSubspace_def]
          exact Module.End.pow_apply_mem_krylovSubspace (Matrix.mulLeftLinearMap ℝ s A) R₀ hlt
        rw [← hspan_m] at hmem
        exact Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨t.castSucc, rfl⟩) hmem
      · have hmem_m : (Matrix.mulLeftLinearMap ℝ s A ^ m) R₀ ∈
            Submodule.span ℝ (Set.range (glArnoldiBasis A R₀ (m + 1))) := by
          rw [hspan_m, globalKrylovSubspace_def]
          exact Module.End.pow_apply_mem_krylovSubspace
            (Matrix.mulLeftLinearMap ℝ s A) R₀ (Nat.lt_succ_self m)
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem_m
        have hstep : (Matrix.mulLeftLinearMap ℝ s A ^ (m + 1)) R₀ =
            ∑ t : Fin (m + 1), c t • (A * glArnoldiVec A R₀ t) := by
          rw [pow_succ', mul_apply_eq_comp, ← hc, map_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [map_smul, Matrix.mulLeftLinearMap_apply]; rfl
        change (Matrix.mulLeftLinearMap ℝ s A ^ (m + 1)) R₀ ∈ _
        rw [hstep]
        refine Submodule.sum_mem _ fun t _ ↦ (Submodule.span ℝ _).smul_mem _ ?_
        rw [glArnoldi_step_eq]
        exact Submodule.add_mem _
          (Submodule.sum_mem _ fun u _ ↦ (Submodule.span ℝ _).smul_mem _
            (Submodule.subset_span ⟨⟨u, by omega⟩, rfl⟩))
          ((Submodule.span ℝ _).smul_mem _ (Submodule.subset_span ⟨⟨(t : ℕ) + 1, by omega⟩, rfl⟩))

/-- Under non-breakdown for $k$ steps, the $k + 1$ Gl-Arnoldi blocks $V_0, \dots, V_k$ are
$F$-orthonormal (Proposition 2.1). -/
theorem isFOrthonormal_glArnoldiBasis {A : Matrix n n ℝ} {R₀ : Matrix n s ℝ} {k : ℕ}
    (hnb : IsGlArnoldiNonBreakdown A R₀ k) :
    Matrix.IsFrobeniusOrthonormal (glArnoldiBasis A R₀ (k + 1)) :=
  (isFOrthonormal_and_span_succ_of_nonBreakdown A R₀ k hnb).1

/-- Under non-breakdown for $k$ steps, $(V_0, \dots, V_k)$ spans $\mathcal{K}_{k+1}(A, R_0)$. -/
theorem span_glArnoldiBasis_succ_eq {A : Matrix n n ℝ} {R₀ : Matrix n s ℝ} {k : ℕ}
    (hnb : IsGlArnoldiNonBreakdown A R₀ k) :
    Submodule.span ℝ (Set.range (glArnoldiBasis A R₀ (k + 1))) =
      globalKrylovSubspace A R₀ (k + 1) :=
  (isFOrthonormal_and_span_succ_of_nonBreakdown A R₀ k hnb).2

/-- Under non-breakdown for $k$ steps, $(V_0, \dots, V_{k-1})$ spans $\mathcal{K}_k(A, R_0)$
(Section 2.1). -/
theorem span_glArnoldiBasis_eq {A : Matrix n n ℝ} {R₀ : Matrix n s ℝ} {k : ℕ}
    (hnb : IsGlArnoldiNonBreakdown A R₀ k) :
    Submodule.span ℝ (Set.range (glArnoldiBasis A R₀ k)) = globalKrylovSubspace A R₀ k := by
  cases k with
  | zero => rw [Set.range_eq_empty _, Submodule.span_empty, globalKrylovSubspace_zero]
  | succ m => exact span_glArnoldiBasis_succ_eq ⟨hnb.1, fun i ↦ hnb.2 i.castSucc⟩

/-- Entrywise formula $h_{i,j} = \langle V_i, A V_j \rangle_F = \mathrm{Trace}(V_i^T A V_j)$
for the upper Hessenberg matrix $H_k$ in Proposition 2.1. -/
theorem glArnoldiH_eq_frobeniusInner {A : Matrix n n ℝ} {R₀ : Matrix n s ℝ} {k : ℕ}
    (hnb : IsGlArnoldiNonBreakdown A R₀ k) (i j : Fin k) :
    glArnoldiH A R₀ k i j = frobeniusInner (glArnoldiVec A R₀ i) (A * glArnoldiVec A R₀ j) := by
  have hentry : glArnoldiH A R₀ k i j = glArnoldiHBar A R₀ k i.castSucc j := by rfl
  rw [hentry, frobeniusInner_eq_inner, ← diamondMul_glArnoldiHBar_apply A R₀ k j, diamondMul_apply]
  exact ((isFOrthonormal_glArnoldiBasis hnb).inner_sum_smul
    (fun r : Fin (k + 1) ↦ glArnoldiHBar A R₀ k r j) i.castSucc).symm

/-- Diamond-product formula $\mathcal{V}_k^T \diamond (A \mathcal{V}_k) = H_k$
(Proposition 2.1). -/
theorem diamondInner_glArnoldiBasis_mul_eq {A : Matrix n n ℝ} {R₀ : Matrix n s ℝ} {k : ℕ}
    (hnb : IsGlArnoldiNonBreakdown A R₀ k) :
    diamondInner (glArnoldiBasis A R₀ k) (fun j ↦ A * glArnoldiVec A R₀ j) =
      glArnoldiH A R₀ k := by
  ext i j
  rw [diamondInner_apply, glArnoldiBasis_apply]
  exact (glArnoldiH_eq_frobeniusInner hnb i j).symm

/-- Reduced least-squares Frobenius norm identity for Gl-Arnoldi approximations: for any
$z \in \mathbb{R}^k$,
$\|B - A(X_0 + \sum_{i=0}^{k-1} z_i V_i)\|_F = \|\|R_0\|_F e_0 - \bar{H}_k z\|_2$
(Section 2.1, Eq. (2.5)). -/
theorem frobenius_norm_residual_glArnoldi_eq {A : Matrix n n ℝ} {B X₀ : Matrix n s ℝ} {k : ℕ}
    (hnb : IsGlArnoldiNonBreakdown A (B - A * X₀) k) (z : Fin k → ℝ) :
    ‖B - A * (X₀ + ∑ i : Fin k, z i • glArnoldiVec A (B - A * X₀) i)‖ =
      ‖WithLp.toLp 2
        ((‖B - A * X₀‖ • (Pi.single 0 1 : Fin (k + 1) → ℝ)) -
          glArnoldiHBar A (B - A * X₀) k *ᵥ z)‖ := by
  set R₀ := B - A * X₀
  set rhs : Fin (k + 1) → ℝ := ‖R₀‖ • Pi.single 0 1
  set HBar := glArnoldiHBar A R₀ k
  have hR₀_eq : R₀ = ∑ j : Fin (k + 1), rhs j • glArnoldiBasis A R₀ (k + 1) j := by
    rw [Finset.sum_eq_single 0]
    · simp [rhs, glArnoldiBasis, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hnb.1)]
    · intro j _ hj0; simp [rhs, hj0]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  have hAz_eq : A * (∑ i : Fin k, z i • glArnoldiVec A R₀ i) =
      ∑ j : Fin (k + 1), (HBar *ᵥ z) j • glArnoldiBasis A R₀ (k + 1) j := by
    rw [Matrix.mul_sum]
    have hterm : ∀ i : Fin k, A * (z i • glArnoldiVec A R₀ i) =
        ∑ j : Fin (k + 1), (z i * HBar j i) • glArnoldiBasis A R₀ (k + 1) j := fun i ↦ by
      rw [Matrix.mul_smul, ← diamondMul_glArnoldiHBar_apply A R₀ k i, diamondMul_apply,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hres_eq : B - A * (X₀ + ∑ i : Fin k, z i • glArnoldiVec A R₀ i) =
      ∑ j : Fin (k + 1), (rhs - HBar *ᵥ z) j • glArnoldiBasis A R₀ (k + 1) j := by
    calc
      B - A * (X₀ + ∑ i : Fin k, z i • glArnoldiVec A R₀ i)
          = R₀ - A * (∑ i : Fin k, z i • glArnoldiVec A R₀ i) := by rw [Matrix.mul_add, ← sub_sub]
      _ = ∑ j : Fin (k + 1), rhs j • glArnoldiBasis A R₀ (k + 1) j -
            ∑ j : Fin (k + 1), (HBar *ᵥ z) j • glArnoldiBasis A R₀ (k + 1) j := by
          rw [← hR₀_eq, ← hAz_eq]
      _ = ∑ j : Fin (k + 1), (rhs - HBar *ᵥ z) j • glArnoldiBasis A R₀ (k + 1) j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, sub_smul]
  rw [hres_eq]
  exact (isFOrthonormal_glArnoldiBasis hnb).norm_sum_smul (rhs - HBar *ᵥ z)

end GlArnoldiProps

/-! ### 3. Gl-GMRES Variational & Petrov–Galerkin Characterizations and Existence -/

section GlGMRESSol

/-- Variational characterization of a $k$-step Global GMRES (Gl-GMRES) iterate $X_k$:
$X_k - X_0 \in \mathcal{K}_k(A, R_0)$ and $\|B - A X_k\|_F = \min_{Z \in \mathcal{K}_k(A, R_0)}
\|R_0 - A Z\|_F$. -/
@[expose, nolint defsWithUnderscore]
def IsGlGMRESSol {n s : Type*} [Fintype n] [Fintype s] (A : Matrix n n ℝ)
    (B X₀ : Matrix n s ℝ) (k : ℕ) (Xk : Matrix n s ℝ) : Prop :=
  Xk - X₀ ∈ globalKrylovSubspace A (B - A * X₀) k ∧
    ∀ Z ∈ globalKrylovSubspace A (B - A * X₀) k, ‖B - A * Xk‖ ≤ ‖(B - A * X₀) - A * Z‖

/-- Petrov–Galerkin orthogonality equivalence for Gl-GMRES (Section 2.1): $X_k$ solves the
minimum-residual problem on $X_0 + \mathcal{K}_k(A, R_0)$ if and only if
$X_k - X_0 \in \mathcal{K}_k(A, R_0)$ and $\langle A Z, B - A X_k \rangle_F = 0$ for all
$Z \in \mathcal{K}_k(A, R_0)$. -/
theorem isGlGMRESSol_iff_frobeniusInner_eq_zero {n s : Type*} [Fintype n] [Fintype s]
    (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ) (k : ℕ) (Xk : Matrix n s ℝ) :
    IsGlGMRESSol A B X₀ k Xk ↔
      Xk - X₀ ∈ globalKrylovSubspace A (B - A * X₀) k ∧
        ∀ Z ∈ globalKrylovSubspace A (B - A * X₀) k,
          frobeniusInner (A * Z) (B - A * Xk) = 0 := by
  refine and_congr_right fun hXk ↦ ?_
  set R₀ := B - A * X₀
  set Rk := B - A * Xk
  have hRk : Rk = R₀ - A * (Xk - X₀) := by simp only [Rk, R₀, Matrix.mul_sub]; abel
  refine ⟨fun hmin Z hZ ↦ ?_, fun horth Z hZ ↦ ?_⟩
  · have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖A * Z‖ ^ 2 - 2 * t * frobeniusInner (A * Z) Rk := by
      intro t
      have htZ : (Xk - X₀) + t • Z ∈ globalKrylovSubspace A R₀ k :=
        Submodule.add_mem _ hXk ((globalKrylovSubspace A R₀ k).smul_mem t hZ)
      have hle := hmin ((Xk - X₀) + t • Z) htZ
      have hdiff : R₀ - A * ((Xk - X₀) + t • Z) = Rk - t • (A * Z) := by
        rw [Matrix.mul_add, Matrix.mul_smul, ← sub_sub, ← hRk]
      rw [hdiff] at hle
      have hsq : ‖Rk‖ ^ 2 ≤ ‖Rk - t • (A * Z)‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
      conv_rhs at hsq =>
        rw [norm_sub_sq_real, real_inner_comm, ← frobeniusInner_eq_inner,
          frobeniusInner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith
    by_contra hne
    set c := frobeniusInner (A * Z) Rk
    set t := c / (‖A * Z‖ ^ 2 + 1)
    have hpos : 0 < ‖A * Z‖ ^ 2 + 1 := by positivity
    have hq := hquad t
    have hid : t ^ 2 * ‖A * Z‖ ^ 2 - 2 * t * c =
        -(c ^ 2 * (‖A * Z‖ ^ 2 + 2)) / (‖A * Z‖ ^ 2 + 1) ^ 2 := by
      simp only [t]; field_simp [hpos.ne']; ring
    rw [hid, neg_div] at hq
    linarith [div_pos (mul_pos (sq_pos_of_ne_zero hne) (by positivity : 0 < ‖A * Z‖ ^ 2 + 2))
      (sq_pos_of_ne_zero (by positivity : ‖A * Z‖ ^ 2 + 1 ≠ 0))]
  · set W := Z - (Xk - X₀)
    have hW : W ∈ globalKrylovSubspace A R₀ k := Submodule.sub_mem _ hZ hXk
    have hdiff : R₀ - A * Z = Rk - A * W := by simp only [W, Rk, R₀, Matrix.mul_sub]; abel
    rw [hdiff]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    conv_rhs => rw [norm_sub_sq_real, real_inner_comm, ← frobeniusInner_eq_inner, horth W hW]
    nlinarith [sq_nonneg ‖A * W‖]

/-- Monomial Petrov–Galerkin characterization of Gl-GMRES (Section 2.1):
$X_k - X_0 \in \mathcal{K}_k(A, R_0)$ and $\langle A^j R_0, R_k \rangle_F = 0$ for all
$1 \le j \le k$. -/
theorem isGlGMRESSol_iff_forall_pow_frobeniusInner_eq_zero {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ) (k : ℕ) (Xk : Matrix n s ℝ) :
    IsGlGMRESSol A B X₀ k Xk ↔
      Xk - X₀ ∈ globalKrylovSubspace A (B - A * X₀) k ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k → frobeniusInner (A ^ j * (B - A * X₀)) (B - A * Xk) = 0 := by
  rw [isGlGMRESSol_iff_frobeniusInner_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h j hj1 hjk ↦ ?_, fun h Z hZ ↦ ?_⟩
  · have hmem : A ^ (j - 1) * (B - A * X₀) ∈ globalKrylovSubspace A (B - A * X₀) k :=
      pow_mul_mem_globalKrylovSubspace A (B - A * X₀) (by omega)
    have hpow : A * (A ^ (j - 1) * (B - A * X₀)) = A ^ j * (B - A * X₀) := by
      rw [← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
    rw [← hpow]
    exact h _ hmem
  · rw [globalKrylovSubspace_def, Module.End.krylovSubspace_def] at hZ
    refine Submodule.span_induction (fun _ hmem ↦ ?_) (by simp)
      (fun U V _ _ hU hV ↦ by rw [Matrix.mul_add, frobeniusInner_add_left, hU, hV, add_zero])
      (fun c U _ hU ↦ by rw [Matrix.mul_smul, frobeniusInner_smul_left, hU, mul_zero]) hZ
    rcases hmem with ⟨i, hi, rfl⟩
    simp only [Set.mem_Iio] at hi
    change frobeniusInner
      (A * (Matrix.mulLeftLinearMap ℝ s A ^ i) (B - A * X₀)) (B - A * Xk) = 0
    rw [Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply, ← Matrix.mul_assoc,
      ← pow_succ']
    exact h (i + 1) (by omega) (by omega)
where
  frobeniusInner_add_left (U V W : Matrix n s ℝ) :
      frobeniusInner (U + V) W = frobeniusInner U W + frobeniusInner V W := by
    simp only [frobeniusInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Under Gl-Arnoldi non-breakdown for $k$ steps, the pseudoinverse least-squares iterate
$X_k = X_0 + \sum_{i=0}^{k-1} (\bar{H}_k^+ (\|R_0\|_F e_0))_i V_i$ is a Gl-GMRES solution
(Section 2.1, Eq. (2.5)). -/
theorem exists_isGlGMRESSol {n s : Type*} [Fintype n] [Fintype s]
    {A : Matrix n n ℝ} {B X₀ : Matrix n s ℝ} {k : ℕ}
    (hnb : IsGlArnoldiNonBreakdown A (B - A * X₀) k) :
    ∃ Xk : Matrix n s ℝ, IsGlGMRESSol A B X₀ k Xk := by
  set R₀ := B - A * X₀
  set HBar := glArnoldiHBar A R₀ k
  set rhs : Fin (k + 1) → ℝ := ‖R₀‖ • Pi.single 0 1
  set zStar : Fin k → ℝ := HBar.pinv *ᵥ rhs
  refine ⟨X₀ + ∑ i : Fin k, zStar i • glArnoldiVec A R₀ i, ?_, ?_⟩
  · rw [add_sub_cancel_left, ← span_glArnoldiBasis_eq hnb]
    exact Submodule.sum_mem _ fun i _ ↦
      (Submodule.span ℝ _).smul_mem (zStar i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro Z hZ
    rw [← span_glArnoldiBasis_eq hnb, Submodule.mem_span_range_iff_exists_fun] at hZ
    obtain ⟨z, rfl⟩ := hZ
    have hZ_eq : (B - A * X₀) - A * (∑ i : Fin k, z i • glArnoldiBasis A R₀ k i) =
        B - A * (X₀ + ∑ i : Fin k, z i • glArnoldiVec A R₀ i) := by
      simp only [glArnoldiBasis, Matrix.mul_add, sub_sub]
    rw [hZ_eq, frobenius_norm_residual_glArnoldi_eq hnb zStar,
      frobenius_norm_residual_glArnoldi_eq hnb z]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    set rStar : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (rhs - HBar *ᵥ zStar)
    set diff : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (HBar *ᵥ (z - zStar))
    have hsplit : WithLp.toLp 2 (rhs - HBar *ᵥ z) = rStar - diff := by
      apply WithLp.ofLp_injective 2; ext j; simp [rStar, diff, Matrix.mulVec_sub]
    have horth : ⟪rStar, diff⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      have hnormEq : (HBarᴴ * HBar) *ᵥ zStar = HBarᴴ *ᵥ rhs :=
        Matrix.conjTranspose_mul_self_mulVec_pinv HBar rhs
      have hdot : (HBarᴴ *ᵥ (rhs - HBar *ᵥ zStar)) ⬝ᵥ (z - zStar) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec zStar HBarᴴ HBar, hnormEq, sub_self,
          zero_dotProduct]
      calc
        ∑ j : Fin (k + 1), ⟪rStar.ofLp j, diff.ofLp j⟫_ℝ
            = ∑ j : Fin (k + 1), (rhs - HBar *ᵥ zStar) j * (HBar *ᵥ (z - zStar)) j :=
              Finset.sum_congr rfl fun j _ ↦ by simp [rStar, diff, mul_comm]
        _ = (HBarᴴ *ᵥ (rhs - HBar *ᵥ zStar)) ⬝ᵥ (z - zStar) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
              conj_trivial, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := hdot
    rw [hsplit, norm_sub_sq_real, horth]
    nlinarith [sq_nonneg ‖diff‖]

end GlGMRESSol

end Papers.arxiv_2602_14786
