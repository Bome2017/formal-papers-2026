module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2602_14105.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Feshbach Projection, Lead Green's Function & Schur Resolvent (`arXiv:2602.14105`)

Formalization of the Feshbach projection formalism (`eq710`--`eq810`), finite tridiagonal
cofactor recurrence and infinite-dimensional Wiener--Hopf lead Green's function on `ℓ²(ℕ, ℂ)`
(`appD`), and Dyson series / algebraic Schur complement resolvent identity (`eq1120`, `appE1`)
from Hatano and Ordonez (`arXiv:2602.14105v1`).

## Main declarations

* `Papers.arxiv_2602_14105.feshbachP`, `Papers.arxiv_2602_14105.feshbachQ`: Feshbach
  projectors and block projections of `tbBlockOp` (`eq710`--`eq720`, `eq800`).
* `Papers.arxiv_2602_14105.blockOp_eigen_iff`,
  `Papers.arxiv_2602_14105.blockOp_feshbach_reduction_iff`: Feshbach eigenvalue reduction
  (`eq750`--`eq790`).
* `Papers.arxiv_2602_14105.tridiagMatrix`, `tridiagMatrix_det_recurrence`,
  `tridiagMatrix_inv_zero_zero_recurrence`, `leadGreen_selfConsistency_iff`,
  `leadGreen_joukowsky_roots`: tridiagonal recurrence, Cramer `(0, 0)` entry, and Joukowsky
  roots (`eqD20`--`eqD90`).
* `Papers.arxiv_2602_14105.leadGreenOp`, `tbQHQGreenOp`, `tbEffectiveOp`,
  `leadGreenOp_single_zero_apply`, `tbPHQ_comp_tbQHQGreenOp_comp_tbQHP`: Wiener--Hopf lead
  Green's operator on `ℓ²(ℕ, ℂ)` (`‖λ‖ < 1`, `λ ≠ 0`) and self-energy (`eq810`, `L2926`--`L2930`).
* `Papers.arxiv_2602_14105.dyson_equation`, `dyson_hasSum`, `tbH₀`, `tbH₁`,
  `blockOp_resolvent_schur_inv`, `tbBlockOp_schur_resolvent`, `tableOneBenchmark_schur_witness`:
  Dyson series (`eqE10`--`eqE90`), Schur resolvent (`eq1120`, `eqE100`), and benchmark witness.

## Source correspondence

* `RMP-Hatano-Ordonez.tex`: Sec. 3.1 (`eq710`--`eq810`, `fig13`), App. D (`eqD20`--`eqD90`,
  `figD1`), and App. E.1 (`eq1120`, `eqE10`--`eqE100`).

## Formalization Notes

None in Sec. 3.1, App. D, or App. E.1.
-/

public section

namespace Papers.arxiv_2602_14105

open scoped ENNReal InnerProductSpace Matrix

noncomputable section

/-! ### 1. Orthogonal Feshbach Projectors (`eq710`--`eq720`, `eq800`) -/

/-- Feshbach system projector `P̂ = |0⟩⟨0| + |a⟩⟨a|` on `SplitHilbert` (`eq710`). -/
def feshbachP : SplitHilbert →L[ℂ] SplitHilbert := ContinuousLinearMap.blockOp 1 0 0 0

/-- Feshbach environment projector `Q̂ = I - P̂` on `SplitHilbert` (`eq710`). -/
def feshbachQ : SplitHilbert →L[ℂ] SplitHilbert := ContinuousLinearMap.blockOp 0 0 0 1

theorem feshbachP_def :
    feshbachP = ContinuousLinearMap.blockOp (1 : SystemVec →L[ℂ] SystemVec) 0 0 0 := by rfl

theorem feshbachQ_def :
    feshbachQ = ContinuousLinearMap.blockOp 0 0 0 (1 : EnvSpace →L[ℂ] EnvSpace) := by rfl

@[simp, grind =]
theorem feshbachP_apply (x : SplitHilbert) :
    feshbachP x = WithLp.toLp 2 (x.fst, (0 : EnvSpace)) := by
  rw [feshbachP_def, ContinuousLinearMap.blockOp_apply]; simp

@[simp, grind =]
theorem feshbachQ_apply (x : SplitHilbert) :
    feshbachQ x = WithLp.toLp 2 ((0 : SystemVec), x.snd) := by
  rw [feshbachQ_def, ContinuousLinearMap.blockOp_apply]; simp

theorem feshbachP_eq_inlL_comp_fstL :
    feshbachP = WithLp.inlL 2 ℂ SystemVec EnvSpace ∘L WithLp.fstL 2 ℂ SystemVec EnvSpace := by
  ext x; exact WithLp.ofLp_injective 2 <| by simp

theorem feshbachQ_eq_inrL_comp_sndL :
    feshbachQ = WithLp.inrL 2 ℂ SystemVec EnvSpace ∘L WithLp.sndL 2 ℂ SystemVec EnvSpace := by
  ext x; exact WithLp.ofLp_injective 2 <| by simp

theorem feshbachP_idem : feshbachP ∘L feshbachP = feshbachP := by
  rw [feshbachP_def, ContinuousLinearMap.blockOp_comp_blockOp]; simp [ContinuousLinearMap.one_def]

theorem feshbachQ_idem : feshbachQ ∘L feshbachQ = feshbachQ := by
  rw [feshbachQ_def, ContinuousLinearMap.blockOp_comp_blockOp]; simp [ContinuousLinearMap.one_def]

theorem feshbachP_add_feshbachQ :
    feshbachP + feshbachQ = ContinuousLinearMap.id ℂ SplitHilbert := by
  rw [feshbachP_def, feshbachQ_def, ← ContinuousLinearMap.blockOp_add]
  simp [ContinuousLinearMap.one_def]

theorem feshbachP_comp_feshbachQ : feshbachP ∘L feshbachQ = 0 := by
  rw [feshbachP_def, feshbachQ_def, ContinuousLinearMap.blockOp_comp_blockOp]; simp

theorem feshbachQ_comp_feshbachP : feshbachQ ∘L feshbachP = 0 := by
  rw [feshbachP_def, feshbachQ_def, ContinuousLinearMap.blockOp_comp_blockOp]; simp

theorem isSelfAdjoint_feshbachP : IsSelfAdjoint feshbachP := by
  rw [feshbachP_def, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  exact ⟨IsSelfAdjoint.one _, IsSelfAdjoint.zero _, by simp⟩

theorem isSelfAdjoint_feshbachQ : IsSelfAdjoint feshbachQ := by
  rw [feshbachQ_def, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  exact ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.one _, by simp⟩

theorem feshbachP_comp_tbBlockOp_comp_feshbachP (tb : TightBindingImpurity) :
    feshbachP ∘L tbBlockOp tb ∘L feshbachP = ContinuousLinearMap.blockOp (tbPHP tb) 0 0 0 := by
  simp [feshbachP_def, tbBlockOp_def, ContinuousLinearMap.one_def]

theorem feshbachP_comp_tbBlockOp_comp_feshbachQ (tb : TightBindingImpurity) :
    feshbachP ∘L tbBlockOp tb ∘L feshbachQ = ContinuousLinearMap.blockOp 0 (tbPHQ tb) 0 0 := by
  simp [feshbachP_def, feshbachQ_def, tbBlockOp_def, ContinuousLinearMap.one_def]

theorem feshbachQ_comp_tbBlockOp_comp_feshbachP (tb : TightBindingImpurity) :
    feshbachQ ∘L tbBlockOp tb ∘L feshbachP = ContinuousLinearMap.blockOp 0 0 (tbQHP tb) 0 := by
  simp [feshbachP_def, feshbachQ_def, tbBlockOp_def, ContinuousLinearMap.one_def]

theorem feshbachQ_comp_tbBlockOp_comp_feshbachQ (tb : TightBindingImpurity) :
    feshbachQ ∘L tbBlockOp tb ∘L feshbachQ = ContinuousLinearMap.blockOp 0 0 0 (tbQHQ tb) := by
  simp [feshbachQ_def, tbBlockOp_def, ContinuousLinearMap.one_def]

/-! ### 2. Feshbach Eigenvalue Reduction (`eq730`--`eq790`) -/

section FeshbachReduction

variable {𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]

/-- Projected component equations for `blockOp A B C D x = E • x` (`eq750a`--`eq750b`). -/
theorem blockOp_eigen_iff (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
    (D : E₂ →L[𝕜] E₂) (E : 𝕜) (x : WithLp 2 (E₁ × E₂)) :
    ContinuousLinearMap.blockOp A B C D x = E • x ↔
      A x.fst + B x.snd = E • x.fst ∧ C x.fst + D x.snd = E • x.snd :=
  ⟨fun h ↦ ⟨by simpa using congrArg WithLp.fst h, by simpa using congrArg WithLp.snd h⟩,
   fun ⟨h1, h2⟩ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simpa using h1) (by simpa using h2)⟩

/-- Feshbach effective-Hamiltonian reduction of the eigenvalue equation (`eq760`, `eq790`). -/
theorem blockOp_feshbach_reduction_iff (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁)
    (C : E₁ →L[𝕜] E₂) (D R_Q : E₂ →L[𝕜] E₂) (E : 𝕜)
    (hRQ₁ : (E • ContinuousLinearMap.id 𝕜 E₂ - D) ∘L R_Q = 1)
    (hRQ₂ : R_Q ∘L (E • ContinuousLinearMap.id 𝕜 E₂ - D) = 1)
    (x : WithLp 2 (E₁ × E₂)) :
    ContinuousLinearMap.blockOp A B C D x = E • x ↔
      (A + B ∘L R_Q ∘L C) x.fst = E • x.fst ∧ x.snd = R_Q (C x.fst) := by
  rw [blockOp_eigen_iff]
  have hQ : C x.fst + D x.snd = E • x.snd ↔ x.snd = R_Q (C x.fst) := by
    refine ⟨fun h ↦ ?_, fun hsnd ↦ ?_⟩
    · have hleft := congrArg (fun T : E₂ →L[𝕜] E₂ ↦ T x.snd) hRQ₂
      rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hleft
      exact hleft.symm.trans (congrArg R_Q (sub_eq_iff_eq_add.mpr h.symm))
    · have happ := congrArg (E • ContinuousLinearMap.id 𝕜 E₂ - D) hsnd
      have hright := congrArg (fun T : E₂ →L[𝕜] E₂ ↦ T (C x.fst)) hRQ₁
      rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hright
      rw [hright] at happ; exact (sub_eq_iff_eq_add.mp happ).symm
  exact ⟨fun ⟨hp, hq⟩ ↦ let hs := hQ.mp hq; ⟨by simpa [hs] using hp, hs⟩,
    fun ⟨hp, hs⟩ ↦ ⟨by simpa [hs] using hp, hQ.mpr hs⟩⟩

end FeshbachReduction

/-! ### 3. Finite Tridiagonal Cofactor Recurrence & Quadratic Self-Consistency (`appD`) -/

/-- `n × n` tridiagonal matrix with diagonal `E` and sub/superdiagonal `W` (`L2868`--`L2876`). -/
def tridiagMatrix (n : ℕ) (E W : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then E else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then W else 0

theorem tridiagMatrix_def (n : ℕ) (E W : ℂ) :
    tridiagMatrix n E W = Matrix.of fun i j : Fin n ↦
      if i = j then E
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then W else 0 := by rfl

@[simp, grind =]
theorem tridiagMatrix_apply (n : ℕ) (E W : ℂ) (i j : Fin n) :
    tridiagMatrix n E W i j =
      if i = j then E
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then W else 0 := by rfl

theorem tridiagMatrix_submatrix_succ (n : ℕ) (E W : ℂ) :
    (tridiagMatrix (n + 1) E W).submatrix Fin.succ Fin.succ = tridiagMatrix n E W := by
  ext i j; simp [Fin.ext_iff]

theorem tridiagMatrix_det_zero (E W : ℂ) : (tridiagMatrix 0 E W).det = 1 := by simp

theorem tridiagMatrix_det_one (E W : ℂ) : (tridiagMatrix 1 E W).det = E := by
  rw [Matrix.det_unique]; simp

theorem tridiagMatrix_det_two (E W : ℂ) : (tridiagMatrix 2 E W).det = E ^ 2 - W ^ 2 := by
  rw [Matrix.det_fin_two]; simp [pow_two]

/-- Finite tridiagonal determinant cofactor recurrence (`eqD40` finite form). -/
theorem tridiagMatrix_det_recurrence (n : ℕ) (E W : ℂ) :
    (tridiagMatrix (n + 2) E W).det =
      E * (tridiagMatrix (n + 1) E W).det - W ^ 2 * (tridiagMatrix n E W).det := by
  let M := tridiagMatrix (n + 2) E W
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
  have hsub0 : M.submatrix Fin.succ ((0 : Fin (n + 2)).succAbove) =
      tridiagMatrix (n + 1) E W := by ext i j; simp [M, Fin.succAbove_zero, Fin.ext_iff]
  have h0s : ∀ j : Fin n, M 0 j.succ.succ = 0 := fun j ↦ by
    have hne : (0 : Fin (n + 2)) ≠ j.succ.succ := by simp [Fin.ext_iff]
    simp [M, hne]
  have hrest : (∑ j : Fin n, (-1 : ℂ) ^ (j.succ.succ : ℕ) * M 0 j.succ.succ *
      (M.submatrix Fin.succ j.succ.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h0s j]; simp
  rw [Fin.val_zero, pow_zero, one_mul, show M 0 0 = E by simp [M], hsub0, Fin.sum_univ_succ,
    hrest, add_zero]
  let A₁ := M.submatrix Fin.succ ((1 : Fin (n + 2)).succAbove)
  have hA1 : A₁.det = W * (tridiagMatrix n E W).det := by
    rw [Matrix.det_succ_column_zero A₁, Fin.sum_univ_succ, Fin.succAbove_zero]
    have hAsub : A₁.submatrix Fin.succ Fin.succ = tridiagMatrix n E W := by
      ext r c; simp [A₁, M, Fin.ext_iff]
    have hi0 : ∀ i : Fin n, M i.succ.succ 0 = 0 := fun i ↦ by
      have hne : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      simp [M, hne]
    have hArest : (∑ i : Fin n, (-1 : ℂ) ^ (i.succ : ℕ) * A₁ i.succ 0 *
        (A₁.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [A₁, hi0 i]
    rw [Fin.val_zero, pow_zero, one_mul, show A₁ 0 0 = W by simp [A₁, M], hAsub, hArest, add_zero]
  have h01 : M 0 (1 : Fin (n + 2)) = W := by
    have hne : (0 : Fin (n + 2)) ≠ 1 := by simp
    simp [M, hne]
  rw [show (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) from rfl, Fin.val_one, pow_one, h01, hA1]
  ring

theorem tridiagMatrix_adjugate_zero_zero (n : ℕ) (E W : ℂ) :
    (tridiagMatrix (n + 1) E W).adjugate 0 0 = (tridiagMatrix n E W).det := by
  let M := tridiagMatrix (n + 1) E W
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub0 : (M.updateRow 0 (Pi.single 0 (1 : ℂ))).submatrix
      Fin.succ ((0 : Fin (n + 1)).succAbove) = tridiagMatrix n E W := by
    ext i j; simp [M, Fin.succAbove_zero, Fin.ext_iff]
  have hrest : (∑ j : Fin n, (-1 : ℂ) ^ (j.succ : ℕ) *
      (M.updateRow 0 (Pi.single 0 (1 : ℂ))) 0 j.succ *
      ((M.updateRow 0 (Pi.single 0 (1 : ℂ))).submatrix Fin.succ j.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.updateRow_self, Fin.succ_ne_zero j]
  rw [Fin.val_zero, pow_zero, one_mul, hsub0, hrest, add_zero, Matrix.updateRow_self,
    Pi.single_eq_same, one_mul]

/-- Cramer `(0, 0)` inverse entry `(M_{n+1}⁻¹) 0 0 = det M_n / det M_{n+1}` (`eqD20`). -/
theorem tridiagMatrix_inv_zero_zero (n : ℕ) (E W : ℂ)
    (hdet : (tridiagMatrix (n + 1) E W).det ≠ 0) :
    (tridiagMatrix (n + 1) E W)⁻¹ 0 0 =
      (tridiagMatrix n E W).det / (tridiagMatrix (n + 1) E W).det := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, tridiagMatrix_adjugate_zero_zero]
  simp [Ring.inverse, hdet, div_eq_inv_mul]

/-- `(0, 0)` entry recurrence for finite tridiagonal inverses (`eqD40`). -/
theorem tridiagMatrix_inv_zero_zero_recurrence (n : ℕ) (E W : ℂ)
    (h1 : (tridiagMatrix (n + 1) E W).det ≠ 0) (h2 : (tridiagMatrix (n + 2) E W).det ≠ 0) :
    (tridiagMatrix (n + 2) E W)⁻¹ 0 0 = 1 / (E - W ^ 2 * (tridiagMatrix (n + 1) E W)⁻¹ 0 0) := by
  rw [tridiagMatrix_inv_zero_zero (n + 1) E W h2, tridiagMatrix_inv_zero_zero n E W h1,
    tridiagMatrix_det_recurrence n E W]; field_simp [h1, h2]

/-- Quadratic self-consistency `G = (E - W² G)⁻¹ ↔ W² G² - E G + 1 = 0` (`L2907`--`L2911`). -/
theorem leadGreen_selfConsistency_iff (E W G : ℂ) (h : E - W ^ 2 * G ≠ 0) :
    G = (E - W ^ 2 * G)⁻¹ ↔ W ^ 2 * G ^ 2 - E * G + 1 = 0 := by
  refine ⟨fun hG ↦ ?_, fun hq ↦ eq_inv_of_mul_eq_one_right (by linear_combination -hq)⟩
  have hmul : (E - W ^ 2 * G) * G = 1 := by nth_rw 2 [hG]; exact mul_inv_cancel₀ h
  linear_combination -hmul

/-- Discriminant formula `G = (E ± s) / (2 W²)` for `s² = E² - 4 W²` (`L2915`). -/
theorem leadGreen_discriminant_iff {E W G s : ℂ} (hW : W ≠ 0) (hs : s ^ 2 = E ^ 2 - 4 * W ^ 2) :
    W ^ 2 * G ^ 2 - E * G + 1 = 0 ↔
      G = (E + s) / (2 * W ^ 2) ∨ G = (E - s) / (2 * W ^ 2) := by
  have hW2 : 2 * W ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hW)
  have hfac : 4 * W ^ 2 * (W ^ 2 * G ^ 2 - E * G + 1) =
      (2 * W ^ 2 * G - (E + s)) * (2 * W ^ 2 * G - (E - s)) := by linear_combination hs
  refine ⟨fun hq ↦ ?_,
    fun h ↦ by rcases h with rfl | rfl <;> field_simp [hW] <;> linear_combination hs⟩
  rcases mul_eq_zero.mp (by rw [← hfac, hq, mul_zero]) with h | h
  · exact Or.inl (eq_div_of_mul_eq hW2 (by linear_combination h))
  · exact Or.inr (eq_div_of_mul_eq hW2 (by linear_combination h))

/-- Exact Joukowsky roots `G = -(1 / W) λ` and `G = -(1 / W) λ⁻¹` for `E = -W (λ + λ⁻¹)`
(`eqD90`). -/
theorem leadGreen_joukowsky_roots {W lam : ℂ} (hW : W ≠ 0) (hlam : lam ≠ 0) :
    let E := -W * (lam + lam⁻¹)
    (W ^ 2 * (-(1 / W) * lam) ^ 2 - E * (-(1 / W) * lam) + 1 = 0 ∧
      -(1 / W) * lam = (E - W ^ 2 * (-(1 / W) * lam))⁻¹) ∧
    (W ^ 2 * (-(1 / W) * lam⁻¹) ^ 2 - E * (-(1 / W) * lam⁻¹) + 1 = 0 ∧
      -(1 / W) * lam⁻¹ = (E - W ^ 2 * (-(1 / W) * lam⁻¹))⁻¹) := by
  dsimp only
  have hq1 : W ^ 2 * (-(1 / W) * lam) ^ 2 - (-W * (lam + lam⁻¹)) * (-(1 / W) * lam) + 1 = 0 := by
    field_simp [hW, hlam]; ring
  have hq2 : W ^ 2 * (-(1 / W) * lam⁻¹) ^ 2 -
      (-W * (lam + lam⁻¹)) * (-(1 / W) * lam⁻¹) + 1 = 0 := by field_simp [hW, hlam]; ring
  have h1 : -W * (lam + lam⁻¹) - W ^ 2 * (-(1 / W) * lam) ≠ 0 := by
    rw [show -W * (lam + lam⁻¹) - W ^ 2 * (-(1 / W) * lam) = -(W * lam⁻¹) by
      field_simp [hW, hlam]; ring]; simp [hW, hlam]
  have h2 : -W * (lam + lam⁻¹) - W ^ 2 * (-(1 / W) * lam⁻¹) ≠ 0 := by
    rw [show -W * (lam + lam⁻¹) - W ^ 2 * (-(1 / W) * lam⁻¹) = -(W * lam) by
      field_simp [hW, hlam]; ring]; simp [hW, hlam]
  exact ⟨⟨hq1, (leadGreen_selfConsistency_iff _ W _ h1).mpr hq1⟩,
    ⟨hq2, (leadGreen_selfConsistency_iff _ W _ h2).mpr hq2⟩⟩

/-- Trigonometric Joukowsky identity `-(1 / W) (cos(K a) ± i sin(K a)) = -(1 / W) exp(± i K a)`
(`eqD90`). -/
theorem leadGreen_trig_eq_exp (W K a : ℂ) :
    -(1 / W) * (Complex.cos (K * a) + Complex.I * Complex.sin (K * a)) =
      -(1 / W) * Complex.exp (Complex.I * K * a) ∧
    -(1 / W) * (Complex.cos (K * a) - Complex.I * Complex.sin (K * a)) =
      -(1 / W) * Complex.exp (-(Complex.I * K * a)) :=
  ⟨by rw [show Complex.I * K * a = (K * a) * Complex.I by ring, Complex.exp_mul_I]; ring,
   by rw [show -(Complex.I * K * a) = -(K * a) * Complex.I by ring, Complex.exp_mul_I,
     Complex.cos_neg, Complex.sin_neg]; ring⟩

/-! ### 4. Infinite-Dimensional Wiener--Hopf Lead Green's Function (`eq810`, `appD`) -/

@[simp]
theorem leadShiftLeft_comp_leadShiftRight :
    leadShiftLeft ∘L leadShiftRight = ContinuousLinearMap.id ℂ LeadSeq := by ext f k; simp

theorem norm_leadShiftRight_apply (f : LeadSeq) : ‖leadShiftRight f‖ = ‖f‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖leadShiftRight f‖ ^ 2 = ‖f‖ ^ 2 := by
    have hfl := lp.norm_rpow_eq_tsum h2 (leadShiftRight f)
    have hfr := lp.norm_rpow_eq_tsum h2 f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hfl hfr
    have hs : Summable (fun k : ℕ ↦ ‖(leadShiftRight f) k‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (leadShiftRight f).2.summable h2
    rw [hfl, hfr, hs.tsum_eq_zero_add]; simp
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f), hsq]

theorem norm_leadShiftRight_le_one : ‖leadShiftRight‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, norm_leadShiftRight_apply]

theorem norm_leadShiftLeft_le_one : ‖leadShiftLeft‖ ≤ 1 := by
  rw [← leadShiftRight_adjoint]; simp [norm_leadShiftRight_le_one]

theorem norm_smul_leadShiftRight_lt_one {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ‖lam • leadShiftRight‖ < 1 := by
  rw [norm_smul]; nlinarith [norm_nonneg lam, norm_leadShiftRight_le_one]

theorem norm_smul_leadShiftLeft_lt_one {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ‖lam • leadShiftLeft‖ < 1 := by
  rw [norm_smul]; nlinarith [norm_nonneg lam, norm_leadShiftLeft_le_one]

/-- Exact Wiener--Hopf factorization of `E(λ) I - H_lead` on `ℓ²(ℕ, ℂ)` for `λ ≠ 0`. -/
theorem energy_sub_semiInfLeadOp_factor (tb : TightBindingImpurity) {lam : ℂ}
    (hlam : lam ≠ 0) :
    tb.energyOfLambda lam • ContinuousLinearMap.id ℂ LeadSeq - semiInfLeadOp tb.W =
      (-(tb.W : ℂ) / lam) •
        ((ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftLeft) ∘L
          (ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftRight)) := by
  have hmul : (ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftLeft) ∘L
      (ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftRight) =
      (1 + lam ^ 2) • ContinuousLinearMap.id ℂ LeadSeq -
        lam • (leadShiftLeft + leadShiftRight) := by
    ext f k
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, add_apply, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, leadShiftLeft_apply]
    cases k <;> simp <;> ring
  rw [hmul, semiInfLeadOp_def]
  ext f k
  simp only [TightBindingImpurity.energyOfLambda_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, add_apply, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hlam]; ring

/-- Retarded semi-infinite lead Green's operator `(E(λ) I - H_lead)⁻¹` on `ℓ²(ℕ, ℂ)` (`appD`). -/
def leadGreenOp (tb : TightBindingImpurity) (lam : ℂ) : LeadSeq →L[ℂ] LeadSeq :=
  if hlam : ‖lam‖ < 1 then
    (-(lam / (tb.W : ℂ))) •
      ((↑(Units.oneSub (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hlam))⁻¹ :
          LeadSeq →L[ℂ] LeadSeq) ∘L
        (↑(Units.oneSub (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hlam))⁻¹ :
          LeadSeq →L[ℂ] LeadSeq))
  else 0

theorem leadGreenOp_def (tb : TightBindingImpurity) (lam : ℂ) :
    leadGreenOp tb lam =
      if hlam : ‖lam‖ < 1 then
        (-(lam / (tb.W : ℂ))) •
          ((↑(Units.oneSub (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hlam))⁻¹ :
              LeadSeq →L[ℂ] LeadSeq) ∘L
            (↑(Units.oneSub (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hlam))⁻¹ :
              LeadSeq →L[ℂ] LeadSeq))
      else 0 := by rfl

theorem leadGreenOp_of_norm_lt_one (tb : TightBindingImpurity) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    leadGreenOp tb lam =
      (-(lam / (tb.W : ℂ))) •
        ((↑(Units.oneSub (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hlam))⁻¹ :
            LeadSeq →L[ℂ] LeadSeq) ∘L
          (↑(Units.oneSub (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hlam))⁻¹ :
            LeadSeq →L[ℂ] LeadSeq)) := by
  simp [leadGreenOp_def, hlam]

theorem energy_sub_semiInfLeadOp_comp_leadGreenOp (tb : TightBindingImpurity) {lam : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) :
    (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ LeadSeq - semiInfLeadOp tb.W) ∘L
        leadGreenOp tb lam = ContinuousLinearMap.id ℂ LeadSeq := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  rw [energy_sub_semiInfLeadOp_factor tb hne, leadGreenOp_of_norm_lt_one tb hnorm]
  set uR := Units.oneSub (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hnorm)
  set uL := Units.oneSub (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hnorm)
  have hL : ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftLeft = ↑uL := rfl
  have hR : ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftRight = ↑uR := rfl
  rw [hL, hR, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    show (-(tb.W : ℂ) / lam) * -(lam / (tb.W : ℂ)) = 1 by field_simp [hW, hne], one_smul,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    mul_assoc, ← mul_assoc (uR : LeadSeq →L[ℂ] LeadSeq), uR.mul_inv, one_mul, uL.mul_inv]; rfl

theorem leadGreenOp_comp_energy_sub_semiInfLeadOp (tb : TightBindingImpurity) {lam : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) :
    leadGreenOp tb lam ∘L
        (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ LeadSeq - semiInfLeadOp tb.W) =
      ContinuousLinearMap.id ℂ LeadSeq := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  rw [energy_sub_semiInfLeadOp_factor tb hne, leadGreenOp_of_norm_lt_one tb hnorm]
  set uR := Units.oneSub (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hnorm)
  set uL := Units.oneSub (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hnorm)
  have hL : ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftLeft = ↑uL := rfl
  have hR : ContinuousLinearMap.id ℂ LeadSeq - lam • leadShiftRight = ↑uR := rfl
  rw [hL, hR, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    show -(lam / (tb.W : ℂ)) * (-(tb.W : ℂ) / lam) = 1 by field_simp [hW, hne], one_smul,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    mul_assoc, ← mul_assoc (↑uL⁻¹ : LeadSeq →L[ℂ] LeadSeq), uL.inv_mul, one_mul, uR.inv_mul]; rfl

theorem isUnit_energy_sub_semiInfLeadOp (tb : TightBindingImpurity) {lam : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) :
    IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ LeadSeq - semiInfLeadOp tb.W) :=
  isUnit_iff_exists.mpr ⟨leadGreenOp tb lam,
    energy_sub_semiInfLeadOp_comp_leadGreenOp tb hnorm hne,
    leadGreenOp_comp_energy_sub_semiInfLeadOp tb hnorm hne⟩

theorem leadGreenOp_hasSum_neumann_factors {lam : ℂ} (hnorm : ‖lam‖ < 1) :
    HasSum (fun k : ℕ ↦ (lam • leadShiftRight) ^ k)
      (↑(Units.oneSub (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hnorm))⁻¹ :
        LeadSeq →L[ℂ] LeadSeq) ∧
    HasSum (fun k : ℕ ↦ (lam • leadShiftLeft) ^ k)
      (↑(Units.oneSub (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hnorm))⁻¹ :
        LeadSeq →L[ℂ] LeadSeq) := by
  have hR :=
    hasSum_geom_series_inverse (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hnorm)
  have hL :=
    hasSum_geom_series_inverse (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hnorm)
  rw [NormedRing.inverse_one_sub _ (norm_smul_leadShiftRight_lt_one hnorm)] at hR
  rw [NormedRing.inverse_one_sub _ (norm_smul_leadShiftLeft_lt_one hnorm)] at hL
  exact ⟨hR, hL⟩

private lemma memℓp_geometric_seq {lam : ℂ} (hlam : ‖lam‖ < 1) :
    Memℓp (fun k : ℕ ↦ lam ^ k) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (summable_geometric_of_lt_one (sq_nonneg ‖lam‖)
    (by nlinarith [norm_nonneg lam] : ‖lam‖ ^ 2 < 1)).congr fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow]; ring

/-- Action of the semi-infinite lead Green's operator on `|0⟩` (`L2926`, `L2930`). -/
@[simp]
theorem leadGreenOp_single_zero_apply (tb : TightBindingImpurity) {lam : ℂ}
    (hlam : ‖lam‖ < 1) (k : ℕ) :
    (leadGreenOp tb lam (lp.single 2 0 (1 : ℂ))) k = -(lam ^ (k + 1) / (tb.W : ℂ)) := by
  rw [leadGreenOp_of_norm_lt_one tb hlam]
  set uR := Units.oneSub (lam • leadShiftRight) (norm_smul_leadShiftRight_lt_one hlam)
  set uL := Units.oneSub (lam • leadShiftLeft) (norm_smul_leadShiftLeft_lt_one hlam)
  let e₀ : LeadSeq := lp.single 2 0 (1 : ℂ)
  have huLe₀ : (uL : LeadSeq →L[ℂ] LeadSeq) e₀ = e₀ := by
    ext j; change e₀ j - lam * (leadShiftLeft e₀) j = e₀ j
    simp [e₀, leadShiftLeft_apply, lp.single_apply]
  have hinvL : (↑uL⁻¹ : LeadSeq →L[ℂ] LeadSeq) e₀ = e₀ := by
    have h := congrArg (fun T : LeadSeq →L[ℂ] LeadSeq ↦ T e₀) uL.inv_mul
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, huLe₀,
      one_apply_eq_self] at h
  let g : LeadSeq := ⟨fun j : ℕ ↦ lam ^ j, memℓp_geometric_seq hlam⟩
  have huRg : (uR : LeadSeq →L[ℂ] LeadSeq) g = e₀ := by
    ext j; change g j - lam * (leadShiftRight g) j = e₀ j
    cases j <;> simp [g, e₀, lp.single_apply, pow_succ']
  have hinvR : (↑uR⁻¹ : LeadSeq →L[ℂ] LeadSeq) e₀ = g := by
    have h := congrArg (fun T : LeadSeq →L[ℂ] LeadSeq ↦ T g) uR.inv_mul
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, huRg,
      one_apply_eq_self] at h
  change -(lam / (tb.W : ℂ)) * ((↑uR⁻¹ : LeadSeq →L[ℂ] LeadSeq)
    ((↑uL⁻¹ : LeadSeq →L[ℂ] LeadSeq) e₀)) k = -(lam ^ (k + 1) / (tb.W : ℂ))
  rw [hinvL, hinvR]
  change -(lam / (tb.W : ℂ)) * lam ^ k = -(lam ^ (k + 1) / (tb.W : ℂ))
  rw [pow_succ']; ring

/-- Boundary Green's matrix element `⟨2a | (E - Q H Q)⁻¹ | 2a⟩ = -λ / W` (`L2926`, `L2930`). -/
theorem inner_single_zero_leadGreenOp (tb : TightBindingImpurity) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ⟪lp.single 2 0 (1 : ℂ), leadGreenOp tb lam (lp.single 2 0 (1 : ℂ))⟫_ℂ =
      -(lam / (tb.W : ℂ)) := by
  rw [lp.inner_single_left, leadGreenOp_single_zero_apply tb hlam 0]; simp

/-- Environmental Green's operator `(E(λ) I - Q H Q)⁻¹` on `EnvSpace` (`eq790`, `eq800d`). -/
def tbQHQGreenOp (tb : TightBindingImpurity) (lam : ℂ) : EnvSpace →L[ℂ] EnvSpace :=
  ContinuousLinearMap.blockOp (leadGreenOp tb lam) 0 0 (leadGreenOp tb lam)

theorem tbQHQGreenOp_def (tb : TightBindingImpurity) (lam : ℂ) :
    tbQHQGreenOp tb lam =
      ContinuousLinearMap.blockOp (leadGreenOp tb lam) 0 0 (leadGreenOp tb lam) := by rfl

@[simp, grind =]
theorem tbQHQGreenOp_apply (tb : TightBindingImpurity) (lam : ℂ) (q : EnvSpace) :
    tbQHQGreenOp tb lam q =
      WithLp.toLp 2 (leadGreenOp tb lam q.fst, leadGreenOp tb lam q.snd) := by
  rw [tbQHQGreenOp_def, ContinuousLinearMap.blockOp_apply]; simp

private lemma energy_sub_tbQHQ_eq (tb : TightBindingImpurity) (lam : ℂ) :
    tb.energyOfLambda lam • ContinuousLinearMap.id ℂ EnvSpace - tbQHQ tb =
      ContinuousLinearMap.blockOp
        (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ LeadSeq - semiInfLeadOp tb.W) 0 0
        (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ LeadSeq - semiInfLeadOp tb.W) := by
  rw [tbQHQ_def, ← ContinuousLinearMap.blockOp_id, ← ContinuousLinearMap.blockOp_smul,
    ← ContinuousLinearMap.blockOp_sub]; simp only [smul_zero, sub_zero]

theorem energy_sub_tbQHQ_comp_tbQHQGreenOp (tb : TightBindingImpurity) {lam : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) :
    (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ EnvSpace - tbQHQ tb) ∘L
        tbQHQGreenOp tb lam = ContinuousLinearMap.id ℂ EnvSpace := by
  rw [energy_sub_tbQHQ_eq, tbQHQGreenOp_def, ContinuousLinearMap.blockOp_comp_blockOp,
    energy_sub_semiInfLeadOp_comp_leadGreenOp tb hnorm hne]; simp

theorem tbQHQGreenOp_comp_energy_sub_tbQHQ (tb : TightBindingImpurity) {lam : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) :
    tbQHQGreenOp tb lam ∘L
        (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ EnvSpace - tbQHQ tb) =
      ContinuousLinearMap.id ℂ EnvSpace := by
  rw [energy_sub_tbQHQ_eq, tbQHQGreenOp_def, ContinuousLinearMap.blockOp_comp_blockOp,
    leadGreenOp_comp_energy_sub_semiInfLeadOp tb hnorm hne]; simp

private lemma leadGreenOp_single_zero_mul (tb : TightBindingImpurity) {lam : ℂ}
    (hlam : ‖lam‖ < 1) (c : ℂ) :
    (leadGreenOp tb lam (lp.single 2 0 c)) 0 = -(c * (lam / (tb.W : ℂ))) := by
  have hsmul : (lp.single 2 0 c : LeadSeq) = c • (lp.single 2 0 (1 : ℂ) : LeadSeq) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    leadGreenOp_single_zero_apply tb hlam 0]; ring

/-- Self-energy operator identity `P H Q (E - Q H Q)⁻¹ Q H P = Σ(λ) I_P` (`eq810`). -/
theorem tbPHQ_comp_tbQHQGreenOp_comp_tbQHP (tb : TightBindingImpurity) {lam : ℂ}
    (hlam : ‖lam‖ < 1) :
    tbPHQ tb ∘L tbQHQGreenOp tb lam ∘L tbQHP tb =
      tb.selfEnergy lam • ContinuousLinearMap.id ℂ SystemVec := by
  ext v i; fin_cases i
  · change (tbPHQ tb (tbQHQGreenOp tb lam (tbQHP tb v))) 0 = tb.selfEnergy lam * v 0
    rw [tbPHQ_apply_0]; simp only [tbQHQGreenOp_apply, WithLp.toLp_fst, tbQHP_apply_fst]
    rw [leadGreenOp_single_zero_mul tb hlam, TightBindingImpurity.selfEnergy_apply]; ring
  · change (tbPHQ tb (tbQHQGreenOp tb lam (tbQHP tb v))) 1 = tb.selfEnergy lam * v 1
    rw [tbPHQ_apply_1]; simp only [tbQHQGreenOp_apply, WithLp.toLp_snd, tbQHP_apply_snd]
    rw [leadGreenOp_single_zero_mul tb hlam, TightBindingImpurity.selfEnergy_apply]; ring

/-- Bounded linear operator on `SystemVec` induced by a `2 × 2` complex matrix. -/
def matrixToSystemOp (M : Matrix (Fin 2) (Fin 2) ℂ) : SystemVec →L[ℂ] SystemVec :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 2) ℂ).symm.toLinearMap ∘ₗ
      Matrix.toLin' M ∘ₗ (EuclideanSpace.equiv (Fin 2) ℂ).toLinearMap)

theorem matrixToSystemOp_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixToSystemOp M = LinearMap.toContinuousLinearMap
      ((EuclideanSpace.equiv (Fin 2) ℂ).symm.toLinearMap ∘ₗ
        Matrix.toLin' M ∘ₗ (EuclideanSpace.equiv (Fin 2) ℂ).toLinearMap) := by rfl

@[simp, grind =]
theorem matrixToSystemOp_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : SystemVec) (i : Fin 2) :
    matrixToSystemOp M v i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [matrixToSystemOp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem matrixToSystemOp_one : matrixToSystemOp (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext v i; fin_cases i <;> simp

@[simp] theorem matrixToSystemOp_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixToSystemOp (M - N) = matrixToSystemOp M - matrixToSystemOp N := by
  ext v i; fin_cases i <;> simp <;> ring

@[simp] theorem matrixToSystemOp_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixToSystemOp (c • M) = c • matrixToSystemOp M := by
  ext v i; fin_cases i <;> simp <;> ring

@[simp] theorem matrixToSystemOp_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixToSystemOp (M * N) = matrixToSystemOp M * matrixToSystemOp N := by
  ext v i; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem isUnit_matrixToSystemOp_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsUnit (matrixToSystemOp M) ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ hdet
    let N : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun k j ↦ ((↑u⁻¹ : SystemVec →L[ℂ] SystemVec) (WithLp.toLp 2 (Pi.single j 1))) k
    have hMN : M * N = 1 := by
      ext i j
      have h1 := congrArg (fun T : SystemVec →L[ℂ] SystemVec ↦
        (T (WithLp.toLp 2 (Pi.single j 1))) i) u.mul_inv
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hu,
        matrixToSystemOp_apply, one_apply_eq_self] at h1
      fin_cases i <;> fin_cases j <;> simpa [N, Matrix.mul_apply, Fin.sum_univ_two] using h1
    have hdet1 : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    simp [hdet] at hdet1
  · intro hdet
    obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact isUnit_iff_exists.mpr ⟨matrixToSystemOp ↑u⁻¹,
      by rw [← matrixToSystemOp_mul, u.mul_inv, matrixToSystemOp_one],
      by rw [← matrixToSystemOp_mul, u.inv_mul, matrixToSystemOp_one]⟩

/-- Effective `2 × 2` system Hamiltonian operator `H_eff(λ)` on `SystemVec` (`eq580`, `eq790`). -/
def tbEffectiveOp (tb : TightBindingImpurity) (lam : ℂ) : SystemVec →L[ℂ] SystemVec :=
  matrixToSystemOp (tb.effectiveMatrix lam)

theorem tbEffectiveOp_def (tb : TightBindingImpurity) (lam : ℂ) :
    tbEffectiveOp tb lam = matrixToSystemOp (tb.effectiveMatrix lam) := by rfl

@[simp, grind =]
theorem tbEffectiveOp_apply_0 (tb : TightBindingImpurity) (lam : ℂ) (v : SystemVec) :
    (tbEffectiveOp tb lam v) 0 =
      ((tb.V₀ : ℂ) + tb.selfEnergy lam) * v 0 - (tb.W₁ : ℂ) * v 1 := by
  simp [tbEffectiveOp_def, sub_eq_add_neg]

@[simp, grind =]
theorem tbEffectiveOp_apply_1 (tb : TightBindingImpurity) (lam : ℂ) (v : SystemVec) :
    (tbEffectiveOp tb lam v) 1 =
      -(tb.W₁ : ℂ) * v 0 + ((tb.V₀ : ℂ) + tb.selfEnergy lam) * v 1 := by
  simp [tbEffectiveOp_def]

/-- Feshbach effective Hamiltonian equals `tbEffectiveOp tb lam` (`eq790`, `eq810`, `eq580`). -/
theorem tbPHP_add_selfEnergy_eq_tbEffectiveOp (tb : TightBindingImpurity) {lam : ℂ}
    (hlam : ‖lam‖ < 1) :
    tbPHP tb + tbPHQ tb ∘L tbQHQGreenOp tb lam ∘L tbQHP tb = tbEffectiveOp tb lam := by
  rw [tbPHQ_comp_tbQHQGreenOp_comp_tbQHP tb hlam]; ext v i; fin_cases i
  · change (tbPHP tb v) 0 + tb.selfEnergy lam * v 0 = (tbEffectiveOp tb lam v) 0
    rw [tbPHP_apply_0, tbEffectiveOp_apply_0]; ring
  · change (tbPHP tb v) 1 + tb.selfEnergy lam * v 1 = (tbEffectiveOp tb lam v) 1
    rw [tbPHP_apply_1, tbEffectiveOp_apply_1]; ring

/-! ### 5. Dyson Equation, Resolvent Series & Global Schur Formula (`eq1120`, `appE1`) -/

section DysonSeries

/-- Dyson equation `(A - B)⁻¹ = A⁻¹ + A⁻¹ B (A - B)⁻¹` in any unital ring (`eqE20`). -/
theorem dyson_equation {R : Type*} [Ring R] {A B : R} (hA : IsUnit A) (hAB : IsUnit (A - B)) :
    Ring.inverse (A - B) = Ring.inverse A + Ring.inverse A * B * Ring.inverse (A - B) := by
  obtain ⟨uA, rfl⟩ := hA; obtain ⟨uAB, hAB_eq⟩ := hAB
  rw [← hAB_eq, Ring.inverse_unit, Ring.inverse_unit]
  have hmid : (uA : R) * (↑uA⁻¹ + ↑uA⁻¹ * B * ↑uAB⁻¹) * (uAB : R) =
      (uA : R) * (↑uAB⁻¹ : R) * (uAB : R) := by
    calc (uA : R) * (↑uA⁻¹ + ↑uA⁻¹ * B * ↑uAB⁻¹) * (uAB : R)
        = (uA * ↑uA⁻¹) * (uAB : R) + (uA * ↑uA⁻¹) * B * (↑uAB⁻¹ * uAB) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = (uAB : R) + B := by simp [uA.mul_inv, uAB.inv_mul]
      _ = (uA : R) := by rw [hAB_eq]; abel
      _ = (uA : R) * (↑uAB⁻¹ : R) * (uAB : R) := by simp [mul_assoc, uAB.inv_mul]
  simpa [mul_assoc, uA.inv_mul, uAB.mul_inv] using
    (congrArg (fun x ↦ (↑uA⁻¹ : R) * x * (↑uAB⁻¹ : R)) hmid).symm

private lemma inverse_mul_pow_comm {R : Type*} [Ring R] (C B : R) :
    ∀ n : ℕ, (C * B) ^ n * C = C * (B * C) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', mul_assoc (C * B), inverse_mul_pow_comm C B n,
      mul_assoc C B, ← mul_assoc B C, ← pow_succ']

/-- Finite `n`-term Dyson resolvent expansion (`eqE10`). -/
theorem dyson_finite_expansion {R : Type*} [Ring R] {A B : R}
    (hA : IsUnit A) (hAB : IsUnit (A - B)) (n : ℕ) :
    Ring.inverse (A - B) =
      (∑ k ∈ Finset.range n, Ring.inverse A * (B * Ring.inverse A) ^ k) +
        (Ring.inverse A * B) ^ n * Ring.inverse (A - B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ, add_assoc]; congr 1
    conv_lhs => rw [dyson_equation hA hAB]
    rw [mul_add, ← mul_assoc, inverse_mul_pow_comm (Ring.inverse A) B n, pow_succ]

/-- Convergent Dyson resolvent series `HasSum (fun k ↦ A⁻¹ (B A⁻¹)^k) (A - B)⁻¹` (`eqE10`). -/
theorem dyson_hasSum {R : Type*} [NormedRing R] [CompleteSpace R] {A B : R}
    (hA : IsUnit A) (hnorm : ‖Ring.inverse A * B‖ < 1) :
    IsUnit (A - B) ∧
      HasSum (fun k : ℕ ↦ Ring.inverse A * (B * Ring.inverse A) ^ k) (Ring.inverse (A - B)) := by
  obtain ⟨uA, rfl⟩ := hA; obtain ⟨u1, hu1_eq⟩ := isUnit_one_sub_of_norm_lt_one hnorm
  have hfac : (uA : R) - B = (uA : R) * (u1 : R) := by
    rw [hu1_eq, mul_sub, mul_one, Ring.inverse_unit, ← mul_assoc, uA.mul_inv, one_mul]
  have hinv_eq : Ring.inverse ((uA : R) - B) = (↑u1⁻¹ : R) * Ring.inverse (uA : R) := by
    rw [hfac, show (uA : R) * (u1 : R) = ((uA * u1 : Rˣ) : R) from rfl,
      Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev]; rfl
  have hgeom := hasSum_geom_series_inverse (Ring.inverse (uA : R) * B) hnorm
  rw [← hu1_eq, Ring.inverse_unit u1] at hgeom
  have hright := (hgeom.mul_right (Ring.inverse (uA : R))).congr_fun
    fun k ↦ (inverse_mul_pow_comm (Ring.inverse (uA : R)) B k).symm
  rw [← hinv_eq] at hright
  exact ⟨by rw [hfac]; exact uA.isUnit.mul u1.isUnit, hright⟩

end DysonSeries

/-- Uncoupled block-diagonal Hamiltonian `H₀ = P H P + Q H Q` (`eqE30a`). -/
def tbH₀ (tb : TightBindingImpurity) : SplitHilbert →L[ℂ] SplitHilbert :=
  ContinuousLinearMap.blockOp (tbPHP tb) 0 0 (tbQHQ tb)

/-- System-environment coupling Hamiltonian `H₁ = P H Q + Q H P` (`eqE30b`). -/
def tbH₁ (tb : TightBindingImpurity) : SplitHilbert →L[ℂ] SplitHilbert :=
  ContinuousLinearMap.blockOp 0 (tbPHQ tb) (tbQHP tb) 0

theorem tbH₀_def (tb : TightBindingImpurity) :
    tbH₀ tb = ContinuousLinearMap.blockOp (tbPHP tb) 0 0 (tbQHQ tb) := by rfl

theorem tbH₁_def (tb : TightBindingImpurity) :
    tbH₁ tb = ContinuousLinearMap.blockOp 0 (tbPHQ tb) (tbQHP tb) 0 := by rfl

@[simp, grind =] theorem tbH₀_apply (tb : TightBindingImpurity) (x : SplitHilbert) :
    tbH₀ tb x = WithLp.toLp 2 (tbPHP tb x.fst, tbQHQ tb x.snd) := by
  rw [tbH₀_def, ContinuousLinearMap.blockOp_apply]; simp

@[simp, grind =] theorem tbH₁_apply (tb : TightBindingImpurity) (x : SplitHilbert) :
    tbH₁ tb x = WithLp.toLp 2 (tbPHQ tb x.snd, tbQHP tb x.fst) := by
  rw [tbH₁_def, ContinuousLinearMap.blockOp_apply]; simp

theorem tbBlockOp_eq_tbH₀_add_tbH₁ (tb : TightBindingImpurity) :
    tbBlockOp tb = tbH₀ tb + tbH₁ tb := by
  rw [tbBlockOp_def, tbH₀_def, tbH₁_def, ← ContinuousLinearMap.blockOp_add]; simp

section BlockSeries

variable {𝕜 E₁ E₂ : Type*} [CommRing 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- Even and odd terms of the projected resolvent series `(R₀ H₁)ⁿ R₀` (`eqE40`, `eqE90`). -/
theorem blockOp_resolvent_series_blocks (R_P : E₁ →L[𝕜] E₁) (R_Q : E₂ →L[𝕜] E₂)
    (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (k : ℕ) :
    let R₀ := ContinuousLinearMap.blockOp R_P 0 0 R_Q
    let H₁ := ContinuousLinearMap.blockOp (0 : E₁ →L[𝕜] E₁) B C 0
    let Sig := B ∘L R_Q ∘L C
    ((R₀ * H₁) ^ (2 * k) * R₀).blockEntry11 = R_P ∘L (Sig ∘L R_P) ^ k ∧
      ((R₀ * H₁) ^ (2 * k + 1) * R₀).blockEntry11 = 0 := by
  intro R₀ H₁ Sig
  have hstep : R₀ * H₁ = ContinuousLinearMap.blockOp 0 (R_P ∘L B) (R_Q ∘L C) 0 := by simp [R₀, H₁]
  have hsq : (R₀ * H₁) * (R₀ * H₁) =
      ContinuousLinearMap.blockOp (R_P ∘L Sig) 0 0 (R_Q ∘L C ∘L R_P ∘L B) := by
    rw [hstep, ContinuousLinearMap.blockOp_mul_blockOp]; simp [Sig, ContinuousLinearMap.comp_assoc]
  have heven : ∀ m : ℕ, ∃ D_m : E₂ →L[𝕜] E₂,
      (R₀ * H₁) ^ (2 * m) = ContinuousLinearMap.blockOp ((R_P ∘L Sig) ^ m) 0 0 D_m := by
    intro m; induction m with
    | zero => exact ⟨1, by simp [ContinuousLinearMap.one_def]⟩
    | succ m ih =>
      rcases ih with ⟨D_m, hm⟩
      refine ⟨D_m * (R_Q ∘L C ∘L R_P ∘L B), ?_⟩
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, hm, pow_two, hsq,
        ContinuousLinearMap.blockOp_mul_blockOp]; simp [pow_succ, ContinuousLinearMap.mul_def]
  rcases heven k with ⟨D_k, hk⟩
  have hcomm : ((R_P ∘L Sig) ^ k) ∘L R_P = R_P ∘L (Sig ∘L R_P) ^ k := by
    simpa [ContinuousLinearMap.mul_def] using inverse_mul_pow_comm R_P Sig k
  exact ⟨by rw [hk, show R₀ = ContinuousLinearMap.blockOp R_P 0 0 R_Q from rfl,
      ContinuousLinearMap.blockOp_mul_blockOp]; simp [hcomm],
    by rw [pow_succ, hk, hstep, ContinuousLinearMap.blockOp_mul_blockOp,
      show R₀ = ContinuousLinearMap.blockOp R_P 0 0 R_Q from rfl,
      ContinuousLinearMap.blockOp_mul_blockOp]; simp⟩

end BlockSeries

section GlobalSchur

variable {𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]

private lemma sub_blockOp_eq (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
    (D : E₂ →L[𝕜] E₂) (E : 𝕜) :
    E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) - ContinuousLinearMap.blockOp A B C D =
      ContinuousLinearMap.blockOp (E • ContinuousLinearMap.id 𝕜 E₁ - A) (-B) (-C)
        (E • ContinuousLinearMap.id 𝕜 E₂ - D) := by
  rw [← ContinuousLinearMap.blockOp_id, ← ContinuousLinearMap.blockOp_smul,
    ← ContinuousLinearMap.blockOp_sub]; simp

private lemma opSchurComplement22_sub_eq (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁)
    (C : E₁ →L[𝕜] E₂) (R_Q : E₂ →L[𝕜] E₂) (E : 𝕜) :
    ContinuousLinearMap.opSchurComplement22
        (E • ContinuousLinearMap.id 𝕜 E₁ - A) (-B) (-C) R_Q =
      E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C) := by
  ext x; simp [ContinuousLinearMap.opSchurComplement22_apply, sub_eq_add_neg]; abel

/-- Exact global algebraic Schur resolvent identity (`eq1120`, `eqE100`). -/
theorem blockOp_resolvent_schur_inv (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
    (D R_Q : E₂ →L[𝕜] E₂) (R_eff : E₁ →L[𝕜] E₁) (E : 𝕜)
    (hRQ₁ : (E • ContinuousLinearMap.id 𝕜 E₂ - D) ∘L R_Q = 1)
    (hRQ₂ : R_Q ∘L (E • ContinuousLinearMap.id 𝕜 E₂ - D) = 1)
    (hReff₁ : (E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C)) ∘L R_eff = 1)
    (hReff₂ : R_eff ∘L (E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C)) = 1) :
    let R_H := ContinuousLinearMap.opSchurInv22 (-B) (-C) R_Q R_eff
    (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
        ContinuousLinearMap.blockOp A B C D) ∘L R_H = 1 ∧
      R_H ∘L (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
        ContinuousLinearMap.blockOp A B C D) = 1 ∧
      IsUnit (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
        ContinuousLinearMap.blockOp A B C D) ∧
      WithLp.fstL 2 𝕜 E₁ E₂ ∘L R_H ∘L WithLp.inlL 2 𝕜 E₁ E₂ = R_eff := by
  intro R_H
  have hcomp := opSchurComplement22_sub_eq A B C R_Q E
  have h1 : (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
      ContinuousLinearMap.blockOp A B C D) ∘L R_H = 1 := by
    rw [sub_blockOp_eq]
    exact ContinuousLinearMap.blockOp_comp_opSchurInv22 hRQ₁ (hcomp.symm ▸ hReff₁)
  have h2 : R_H ∘L (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
      ContinuousLinearMap.blockOp A B C D) = 1 := by
    rw [sub_blockOp_eq]
    exact ContinuousLinearMap.opSchurInv22_comp_blockOp hRQ₂ (hcomp.symm ▸ hReff₂)
  have h11 : WithLp.fstL 2 𝕜 E₁ E₂ ∘L R_H ∘L WithLp.inlL 2 𝕜 E₁ E₂ = R_eff := by
    change R_H.blockEntry11 = R_eff
    rw [show R_H = ContinuousLinearMap.opSchurInv22 (-B) (-C) R_Q R_eff from rfl,
      ContinuousLinearMap.opSchurInv22_def, ContinuousLinearMap.blockEntry11_blockOp]
  exact ⟨h1, h2, isUnit_iff_exists.mpr ⟨R_H, h1, h2⟩, h11⟩

/-- Resolvent invertibility equivalence (`eq1120`). -/
theorem isUnit_sub_blockOp_iff (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
    (D R_Q : E₂ →L[𝕜] E₂) (E : 𝕜)
    (hRQ₁ : (E • ContinuousLinearMap.id 𝕜 E₂ - D) ∘L R_Q = 1)
    (hRQ₂ : R_Q ∘L (E • ContinuousLinearMap.id 𝕜 E₂ - D) = 1) :
    IsUnit (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
        ContinuousLinearMap.blockOp A B C D) ↔
      IsUnit (E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C)) := by
  rw [sub_blockOp_eq, ContinuousLinearMap.isUnit_blockOp_iff_of_inverse22 _ _ _ hRQ₁ hRQ₂,
    opSchurComplement22_sub_eq]

/-- Converse Schur resolvent identity (`eq1120`). -/
theorem schur_resolvent_converse (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
    (D R_Q : E₂ →L[𝕜] E₂) (R_H : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)) (E : 𝕜)
    (hRQ₁ : (E • ContinuousLinearMap.id 𝕜 E₂ - D) ∘L R_Q = 1)
    (hRQ₂ : R_Q ∘L (E • ContinuousLinearMap.id 𝕜 E₂ - D) = 1)
    (hRH₁ : (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
      ContinuousLinearMap.blockOp A B C D) ∘L R_H = 1)
    (hRH₂ : R_H ∘L (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
      ContinuousLinearMap.blockOp A B C D) = 1) :
    let R_eff := WithLp.fstL 2 𝕜 E₁ E₂ ∘L R_H ∘L WithLp.inlL 2 𝕜 E₁ E₂
    (E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C)) ∘L R_eff = 1 ∧
      R_eff ∘L (E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C)) = 1 ∧
      R_H = ContinuousLinearMap.opSchurInv22 (-B) (-C) R_Q R_eff := by
  have huH : IsUnit (E • ContinuousLinearMap.id 𝕜 (WithLp 2 (E₁ × E₂)) -
      ContinuousLinearMap.blockOp A B C D) := isUnit_iff_exists.mpr ⟨R_H, hRH₁, hRH₂⟩
  obtain ⟨uEff, huEff⟩ := (isUnit_sub_blockOp_iff A B C D R_Q E hRQ₁ hRQ₂).mp huH
  have huEff₁ : (E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C)) ∘L
      (↑uEff⁻¹ : E₁ →L[𝕜] E₁) = 1 := by rw [← huEff]; exact uEff.mul_inv
  have huEff₂ : (↑uEff⁻¹ : E₁ →L[𝕜] E₁) ∘L
      (E • ContinuousLinearMap.id 𝕜 E₁ - (A + B ∘L R_Q ∘L C)) = 1 := by
    rw [← huEff]; exact uEff.inv_mul
  obtain ⟨hS₁, _, _, h11⟩ :=
    blockOp_resolvent_schur_inv A B C D R_Q (↑uEff⁻¹) E hRQ₁ hRQ₂ huEff₁ huEff₂
  have huniq : R_H = ContinuousLinearMap.opSchurInv22 (-B) (-C) R_Q (↑uEff⁻¹) := by
    rw [← ContinuousLinearMap.comp_id R_H, ← ContinuousLinearMap.one_def, ← hS₁,
      ← ContinuousLinearMap.comp_assoc, hRH₂, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  rw [show WithLp.fstL 2 𝕜 E₁ E₂ ∘L R_H ∘L WithLp.inlL 2 𝕜 E₁ E₂ = (↑uEff⁻¹ : E₁ →L[𝕜] E₁)
    from huniq ▸ h11]
  exact ⟨huEff₁, huEff₂, huniq⟩

end GlobalSchur

theorem isUnit_energy_sub_tbBlockOp_iff (tb : TightBindingImpurity) {lam : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) :
    IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert - tbBlockOp tb) ↔
      IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
        tbEffectiveOp tb lam) := by
  rw [tbBlockOp_def, isUnit_sub_blockOp_iff _ _ _ _ (tbQHQGreenOp tb lam) _
      (energy_sub_tbQHQ_comp_tbQHQGreenOp tb hnorm hne)
      (tbQHQGreenOp_comp_energy_sub_tbQHQ tb hnorm hne),
    tbPHP_add_selfEnergy_eq_tbEffectiveOp tb hnorm]

/-- Tight-binding Schur resolvent formula `P (E - H)⁻¹ P = P (E - H_eff)⁻¹ P` (`eq1120`) for
`‖λ‖ < 1`, `λ ≠ 0`. -/
theorem tbBlockOp_schur_resolvent (tb : TightBindingImpurity) {lam : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0)
    (hEff : IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
      tbEffectiveOp tb lam)) :
    IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert - tbBlockOp tb) ∧
      WithLp.fstL 2 ℂ SystemVec EnvSpace ∘L
        Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert -
          tbBlockOp tb) ∘L WithLp.inlL 2 ℂ SystemVec EnvSpace =
        Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
          tbEffectiveOp tb lam) ∧
      feshbachP ∘L Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert -
          tbBlockOp tb) ∘L feshbachP =
        ContinuousLinearMap.blockOp
          (Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
            tbEffectiveOp tb lam)) 0 0 0 := by
  obtain ⟨uEff, huEff⟩ := hEff
  have huEff₁ : (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
      (tbPHP tb + tbPHQ tb ∘L tbQHQGreenOp tb lam ∘L tbQHP tb)) ∘L
      (↑uEff⁻¹ : SystemVec →L[ℂ] SystemVec) = 1 := by
    rw [tbPHP_add_selfEnergy_eq_tbEffectiveOp tb hnorm, ← huEff]; exact uEff.mul_inv
  have huEff₂ : (↑uEff⁻¹ : SystemVec →L[ℂ] SystemVec) ∘L
      (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
        (tbPHP tb + tbPHQ tb ∘L tbQHQGreenOp tb lam ∘L tbQHP tb)) = 1 := by
    rw [tbPHP_add_selfEnergy_eq_tbEffectiveOp tb hnorm, ← huEff]; exact uEff.inv_mul
  obtain ⟨h1, h2, hu, h11⟩ := blockOp_resolvent_schur_inv (tbPHP tb) (tbPHQ tb) (tbQHP tb)
    (tbQHQ tb) (tbQHQGreenOp tb lam) (↑uEff⁻¹) (tb.energyOfLambda lam)
    (energy_sub_tbQHQ_comp_tbQHQGreenOp tb hnorm hne)
    (tbQHQGreenOp_comp_energy_sub_tbQHQ tb hnorm hne) huEff₁ huEff₂
  rw [← tbBlockOp_def] at h1 h2 hu
  let R_H := ContinuousLinearMap.opSchurInv22 (-tbPHQ tb) (-tbQHP tb)
    (tbQHQGreenOp tb lam) ↑uEff⁻¹
  have huH : Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert -
      tbBlockOp tb) = R_H :=
    Ring.inverse_unit (⟨tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert -
      tbBlockOp tb, R_H, h1, h2⟩ : (SplitHilbert →L[ℂ] SplitHilbert)ˣ)
  have hinvEff : Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
      tbEffectiveOp tb lam) = ↑uEff⁻¹ := by rw [← huEff]; exact Ring.inverse_unit uEff
  have hproj : feshbachP ∘L R_H ∘L feshbachP = ContinuousLinearMap.blockOp (↑uEff⁻¹) 0 0 0 := by
    rw [← ContinuousLinearMap.blockOp_blockEntries R_H, feshbachP_def,
      ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_comp_blockOp]
    simp [ContinuousLinearMap.one_def, show R_H.blockEntry11 = ↑uEff⁻¹ from h11]
  exact ⟨hu, by rw [huH, hinvEff]; exact h11, by rw [huH, hinvEff]; exact hproj⟩

/-- Explicit non-vacuity witness on `TightBindingImpurity.tableOneBenchmark` at `λ = 1 / 3`
(`‖1 / 3‖ < 1`, `E = -10 W / 3 < -2 W`, both resolvents exist, `eq1120` & `eq810` hold). -/
theorem tableOneBenchmark_schur_witness :
    let tb := TightBindingImpurity.tableOneBenchmark
    let lam : ℂ := 1 / 3
    ‖lam‖ < 1 ∧ lam ≠ 0 ∧
      IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
        tbEffectiveOp tb lam) ∧
      IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert - tbBlockOp tb) ∧
      WithLp.fstL 2 ℂ SystemVec EnvSpace ∘L
        Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SplitHilbert -
          tbBlockOp tb) ∘L WithLp.inlL 2 ℂ SystemVec EnvSpace =
        Ring.inverse (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
          tbEffectiveOp tb lam) ∧
      ⟪lp.single 2 0 (1 : ℂ), leadGreenOp tb lam (lp.single 2 0 (1 : ℂ))⟫_ℂ =
        -(1 / (3 * (tb.W : ℂ))) := by
  intro tb lam
  have hnorm : ‖lam‖ < 1 := by
    rw [show lam = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num
  have hne : lam ≠ 0 := by norm_num [lam]
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hV₀ : (tb.V₀ : ℂ) = 0 := by
    have hv := TightBindingImpurity.tableOneBenchmark_v₀
    rw [TightBindingImpurity.v₀_def, div_eq_zero_iff] at hv
    exact_mod_cast hv.resolve_right tb.hW.ne'
  have hW₁ : (tb.W₁ : ℂ) = (tb.W : ℂ) / 2 := by
    have hw := TightBindingImpurity.tableOneBenchmark_w₁
    rw [TightBindingImpurity.w₁_def, div_eq_iff tb.hW.ne'] at hw
    exact_mod_cast (by linarith : tb.W₁ = tb.W / 2)
  let M := tb.energyOfLambda lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - tb.effectiveMatrix lam
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hval : M 0 0 * M 1 1 - M 0 1 * M 1 0 = ((165 : ℂ) / 16) * (tb.W : ℂ) ^ 2 := by
      simp [M, lam, hV₀, hW₁]; field_simp [hW]; ring
    rw [hval]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hW)
  have hEff : IsUnit (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ SystemVec -
      tbEffectiveOp tb lam) := by
    rw [tbEffectiveOp_def, ← ContinuousLinearMap.one_def, ← matrixToSystemOp_one,
      ← matrixToSystemOp_smul, ← matrixToSystemOp_sub, isUnit_matrixToSystemOp_iff]
    exact hdet
  obtain ⟨hu, hschur, _⟩ := tbBlockOp_schur_resolvent tb hnorm hne hEff
  have hgreen : ⟪lp.single 2 0 (1 : ℂ), leadGreenOp tb lam (lp.single 2 0 (1 : ℂ))⟫_ℂ =
      -(1 / (3 * (tb.W : ℂ))) := by
    rw [inner_single_zero_leadGreenOp tb hnorm]; simp [lam]; ring
  exact ⟨hnorm, hne, hEff, hu, hschur, hgreen⟩

end

end Papers.arxiv_2602_14105
