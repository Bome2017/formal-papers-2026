module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Closed-Form Lyapunov Certificates for Sign-Structured Linear GRN Systems

Formalization of Section 4 of Ismail Belgacem,
*"State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form
Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability"* (`arXiv:2606.08798`),
covering:

1. **Structural matrix, diagonal weighting, and quadratic Lyapunov function**:
   `LogisticGRN.signStructMatrix`, `LogisticGRN.lyapDiagMatrix`, `LogisticGRN.structLyapFun`,
   inner-product representation, coercivity, and quadratic upper bounds.
2. **Closed-form strict Lyapunov certificate**: exact Lyapunov matrix identity
   `LogisticGRN.signStructMatrix_lyapunov_eq`, derivative formula and decay bound
   `LogisticGRN.hasDerivWithinAt_structLyapFun_of_linear`, exponential decay of `V`
   (`LogisticGRN.structLyapFun_decay_of_linear`), and norm decay
   (`LogisticGRN.norm_decay_of_linear`).
3. **Tightness, diagonal uniqueness, and exact spectrum**: matched-rate equality (`α = β`),
   equal-weight monotonicity (`A = B`), uniqueness of the diagonal family `c * diag(B, A)`
   (`c > 0`), Routh–Hurwitz stability, oscillatory real part, and rate-gap comparison.
4. **Explicit settling-time bound**: `LogisticGRN.settlingTime`,
   `LogisticGRN.norm_le_mul_of_ge_settlingBound`,
   and `LogisticGRN.settlingTime_le_of_signStructLinear`.
5. **Input-to-state stability (ISS)**: `LogisticGRN.sqrt_le_affine_exp_of_hasDerivWithinAt_le`,
   `LogisticGRN.hasDerivWithinAt_structLyapFun_perturbed`,
   `LogisticGRN.norm_le_iss_of_signStructPerturbed`, and
   `LogisticGRN.limsup_norm_le_of_signStructPerturbed`.

## Main declarations

* `LogisticGRN.signStructMatrix`, `LogisticGRN.signStructMatrix_def`,
  `LogisticGRN.signStructMatrix_apply`, `LogisticGRN.trace_signStructMatrix`,
  `LogisticGRN.det_signStructMatrix`.
* `LogisticGRN.lyapDiagMatrix`, `LogisticGRN.lyapDiagMatrix_def`,
  `LogisticGRN.lyapDiagMatrix_apply`, `LogisticGRN.lyapDiagMatrix_transpose`.
* `LogisticGRN.structLyapFun`, `LogisticGRN.structLyapFun_def`, `LogisticGRN.structLyapFun_zero`,
  `LogisticGRN.structLyapFun_neg`, `LogisticGRN.structLyapFun_smul`,
  `LogisticGRN.structLyapFun_nonneg`, `LogisticGRN.structLyapFun_eq_inner`,
  `LogisticGRN.min_mul_norm_sq_le_structLyapFun`, `LogisticGRN.structLyapFun_le_max_mul_norm_sq`.
* `LogisticGRN.signStructMatrix_lyapunov_eq`,
  `LogisticGRN.hasDerivWithinAt_structLyapFun_of_linear`,
  `LogisticGRN.structLyapFun_decay_of_linear`, `LogisticGRN.norm_decay_of_linear`.
* `LogisticGRN.hasDerivWithinAt_structLyapFun_of_eq`, `LogisticGRN.structLyapFun_eq_of_linear_eq`,
  `LogisticGRN.norm_decay_of_linear_eq_weights`, `LogisticGRN.antitoneOn_norm_of_linear_eq_weights`,
  `LogisticGRN.isDiag_lyap_iff_ratio`, `LogisticGRN.isDiag_lyap_iff_exists_pos_smul`,
  `LogisticGRN.signStructMatrix_isHurwitzStable`,
  `LogisticGRN.signStructMatrix_root_re_eq_of_oscillatory`,
  `LogisticGRN.exists_signStructMatrix_oscillatory_roots`, `LogisticGRN.min_le_half_add`,
  `LogisticGRN.half_add_sub_min_eq`.
* `LogisticGRN.settlingTime`, `LogisticGRN.settlingTime_def`, `LogisticGRN.settlingTime_nonneg`,
  `LogisticGRN.norm_le_mul_of_ge_settlingBound`, `LogisticGRN.settlingTime_le_of_signStructLinear`.
* `LogisticGRN.sqrt_le_affine_exp_of_hasDerivWithinAt_le`,
  `LogisticGRN.hasDerivWithinAt_structLyapFun_perturbed`,
  `LogisticGRN.norm_le_iss_of_signStructPerturbed`,
  `LogisticGRN.limsup_norm_le_of_signStructPerturbed`.

## Source correspondence

- Source: `Paper_StateFeedback_arxiv.tex`
  (`\label{sec:lyapunov}`, lines 771–978).
- `\label{eq:M_structure}`, `\label{eq:norm_decay}`: `LogisticGRN.signStructMatrix`,
  `LogisticGRN.lyapDiagMatrix`, `LogisticGRN.structLyapFun`, `LogisticGRN.structLyapFun_eq_inner`,
  `LogisticGRN.min_mul_norm_sq_le_structLyapFun`, `LogisticGRN.structLyapFun_le_max_mul_norm_sq`,
  `LogisticGRN.signStructMatrix_lyapunov_eq`,
  `LogisticGRN.hasDerivWithinAt_structLyapFun_of_linear`,
  `LogisticGRN.structLyapFun_decay_of_linear`, `LogisticGRN.norm_decay_of_linear`.
- `\label{rem:lyap_tight}`: `LogisticGRN.hasDerivWithinAt_structLyapFun_of_eq`,
  `LogisticGRN.structLyapFun_eq_of_linear_eq`, `LogisticGRN.norm_decay_of_linear_eq_weights`,
  `LogisticGRN.antitoneOn_norm_of_linear_eq_weights`, `LogisticGRN.isDiag_lyap_iff_ratio`,
  `LogisticGRN.isDiag_lyap_iff_exists_pos_smul`, `LogisticGRN.signStructMatrix_isHurwitzStable`,
  `LogisticGRN.signStructMatrix_root_re_eq_of_oscillatory`,
  `LogisticGRN.exists_signStructMatrix_oscillatory_roots`, `LogisticGRN.min_le_half_add`,
  `LogisticGRN.half_add_sub_min_eq`.
- `\label{cor:settling}`, `\label{eq:iss_bound}`:
  `LogisticGRN.settlingTime`, `LogisticGRN.norm_le_mul_of_ge_settlingBound`,
  `LogisticGRN.settlingTime_le_of_signStructLinear`,
  `LogisticGRN.sqrt_le_affine_exp_of_hasDerivWithinAt_le`,
  `LogisticGRN.hasDerivWithinAt_structLyapFun_perturbed`,
  `LogisticGRN.norm_le_iss_of_signStructPerturbed`,
  `LogisticGRN.limsup_norm_le_of_signStructPerturbed`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

/-! ### 1. Structural Matrix, Diagonal Weighting, and Quadratic Lyapunov Function -/

section Definitions

/-- The `2 × 2` sign-structured activator–repressor matrix
`[[ -α, -A ], [ B, -β ]]`. -/
def signStructMatrix (α β A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -α else -A) else (if j = 0 then B else -β)

/-- Explicit defining equation for `LogisticGRN.signStructMatrix`. -/
theorem signStructMatrix_def (α β A B : ℝ) :
    signStructMatrix α β A B = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -α else -A) else (if j = 0 then B else -β) := rfl

/-- Entrywise evaluation of `LogisticGRN.signStructMatrix`. -/
@[simp, grind =]
theorem signStructMatrix_apply (α β A B : ℝ) (i j : Fin 2) :
    signStructMatrix α β A B i j =
      if i = 0 then (if j = 0 then -α else -A) else (if j = 0 then B else -β) := rfl

/-- Trace of `LogisticGRN.signStructMatrix`: `-(α + β)`. -/
@[simp, grind =]
theorem trace_signStructMatrix (α β A B : ℝ) :
    (signStructMatrix α β A B).trace = -(α + β) := by
  rw [Matrix.trace_fin_two]
  simp only [signStructMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring

/-- Determinant of `LogisticGRN.signStructMatrix`: `α * β + A * B`. -/
@[simp, grind =]
theorem det_signStructMatrix (α β A B : ℝ) :
    (signStructMatrix α β A B).det = α * β + A * B := by
  rw [Matrix.det_fin_two]
  simp only [signStructMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring

/-- The diagonal Lyapunov weighting matrix `diag(B, A)`. -/
def lyapDiagMatrix (A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![B, A]

/-- Explicit defining equation for `LogisticGRN.lyapDiagMatrix`. -/
theorem lyapDiagMatrix_def (A B : ℝ) : lyapDiagMatrix A B = Matrix.diagonal ![B, A] := rfl

/-- Entrywise evaluation of `LogisticGRN.lyapDiagMatrix`. -/
@[simp, grind =]
theorem lyapDiagMatrix_apply (A B : ℝ) (i j : Fin 2) :
    lyapDiagMatrix A B i j = if i = j then (if i = 0 then B else A) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [lyapDiagMatrix_def]

/-- `LogisticGRN.lyapDiagMatrix` is symmetric. -/
@[simp, grind =]
theorem lyapDiagMatrix_transpose (A B : ℝ) : (lyapDiagMatrix A B)ᵀ = lyapDiagMatrix A B := by
  ext i j; simp only [Matrix.transpose_apply, lyapDiagMatrix_apply]
  split_ifs with h1 h2 h3 <;> simp_all

/-- The closed-form weighted quadratic Lyapunov function `V(e) = B * e 0 ^ 2 + A * e 1 ^ 2`. -/
noncomputable def structLyapFun (A B : ℝ) (e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  B * e 0 ^ 2 + A * e 1 ^ 2

/-- Explicit defining equation for `LogisticGRN.structLyapFun`. -/
theorem structLyapFun_def (A B : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    structLyapFun A B e = B * e 0 ^ 2 + A * e 1 ^ 2 := rfl

/-- `LogisticGRN.structLyapFun` vanishes at `0`. -/
@[simp, grind =]
theorem structLyapFun_zero (A B : ℝ) : structLyapFun A B 0 = 0 := by simp [structLyapFun_def]

/-- `LogisticGRN.structLyapFun` is even. -/
@[simp, grind =]
theorem structLyapFun_neg (A B : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    structLyapFun A B (-e) = structLyapFun A B e := by simp [structLyapFun_def]

/-- `LogisticGRN.structLyapFun` scales quadratically under scalar multiplication. -/
@[simp, grind =]
theorem structLyapFun_smul (A B c : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    structLyapFun A B (c • e) = c ^ 2 * structLyapFun A B e := by
  simp only [structLyapFun_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Inner-product representation
`structLyapFun A B e = ⟪e, Matrix.toEuclideanCLM (lyapDiagMatrix A B) e⟫_ℝ`. -/
theorem structLyapFun_eq_inner (A B : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    structLyapFun A B e =
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (lyapDiagMatrix A B) e) := by
  rw [structLyapFun_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
  simp only [star_trivial, Fin.sum_univ_two, lyapDiagMatrix_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero]; ring

/-- Nonnegativity of `LogisticGRN.structLyapFun` for nonnegative weights `A, B ≥ 0`. -/
theorem structLyapFun_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (e : EuclideanSpace ℝ (Fin 2)) : 0 ≤ structLyapFun A B e := by
  rw [structLyapFun_def]
  positivity

private lemma norm_sq_fin_two (e : EuclideanSpace ℝ (Fin 2)) : ‖e‖ ^ 2 = e 0 ^ 2 + e 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Quadratic coercivity lower bound `min A B * ‖e‖ ^ 2 ≤ structLyapFun A B e`. -/
theorem min_mul_norm_sq_le_structLyapFun (A B : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    min A B * ‖e‖ ^ 2 ≤ structLyapFun A B e := by
  rw [structLyapFun_def, norm_sq_fin_two]
  have h1 := mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg (e 0))
  have h2 := mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg (e 1))
  linarith

/-- Quadratic upper bound `structLyapFun A B e ≤ max A B * ‖e‖ ^ 2`. -/
theorem structLyapFun_le_max_mul_norm_sq (A B : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    structLyapFun A B e ≤ max A B * ‖e‖ ^ 2 := by
  rw [structLyapFun_def, norm_sq_fin_two]
  have h1 := mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg (e 0))
  have h2 := mul_le_mul_of_nonneg_right (le_max_left A B) (sq_nonneg (e 1))
  linarith

end Definitions

/-! ### 2. Closed-Form Strict Lyapunov Certificate -/

section LyapunovProposition

private lemma hasDerivWithinAt_coord {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (he : HasDerivWithinAt e v s t) (i : Fin 2) :
    HasDerivWithinAt (fun u ↦ e u i) (v i) s t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t he

private lemma hasDerivWithinAt_structLyapFun_gen (A B : ℝ)
    {e : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (he : HasDerivWithinAt e v s t) :
    HasDerivWithinAt (fun u ↦ structLyapFun A B (e u))
      (2 * (B * e t 0 * v 0 + A * e t 1 * v 1)) s t := by
  have hadd := (((hasDerivWithinAt_coord he 0).pow 2).const_mul B).add
    (((hasDerivWithinAt_coord he 1).pow 2).const_mul A)
  have hfun : (fun u ↦ structLyapFun A B (e u)) = fun u ↦ B * e u 0 ^ 2 + A * e u 1 ^ 2 := rfl
  rw [hfun]
  refine hadd.congr_deriv ?_; simp only [Nat.cast_ofNat]; ring

private lemma toEuclideanCLM_signStructMatrix_apply (α β A B : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) x 0 = -α * x 0 - A * x 1 ∧
    Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) x 1 = B * x 0 - β * x 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
  simp only [Fin.sum_univ_two, signStructMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  constructor <;> ring

/-- Exact Lyapunov matrix equation `Mᵀ * P + P * M = diag(-2 * α * B, -2 * β * A)`
for `M = signStructMatrix α β A B` and `P = lyapDiagMatrix A B`. -/
theorem signStructMatrix_lyapunov_eq (α β A B : ℝ) :
    (signStructMatrix α β A B)ᵀ * lyapDiagMatrix A B +
        lyapDiagMatrix A B * signStructMatrix α β A B =
      Matrix.diagonal ![-2 * α * B, -2 * β * A] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Along any right-differentiable solution `e` of `e'(t) = M e(t)` on `[0, ∞)` with
`M = signStructMatrix α β A B` and `0 ≤ A, B`, `V(e(t)) = structLyapFun A B (e t)`
has derivative `-2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2`, which is bounded
above by `-2 * min α β * V(e(t))`. -/
theorem hasDerivWithinAt_structLyapFun_of_linear {α β A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {e : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (he : HasDerivWithinAt e
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t)) (Ici 0) t) :
    HasDerivWithinAt (fun s ↦ structLyapFun A B (e s))
        (-2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2) (Ici 0) t ∧
      -2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2 ≤
        -2 * min α β * structLyapFun A B (e t) := by
  have hd := hasDerivWithinAt_structLyapFun_gen A B he
  obtain ⟨hv0, hv1⟩ := toEuclideanCLM_signStructMatrix_apply α β A B (e t)
  refine ⟨hd.congr_deriv (by rw [hv0, hv1]; ring), ?_⟩
  rw [structLyapFun_def]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left α β) (mul_nonneg hB (sq_nonneg (e t 0)))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right α β) (mul_nonneg hA (sq_nonneg (e t 1)))
  linarith

/-- Exponential decay of `structLyapFun A B (e t)` along solutions of
`e'(t) = signStructMatrix α β A B * e(t)` on `[0, ∞)` when `0 ≤ A, B`. -/
theorem structLyapFun_decay_of_linear {α β A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ),
      structLyapFun A B (e t) ≤ structLyapFun A B (e 0) * Real.exp (-2 * min α β * t) := by
  let V : ℝ → ℝ := fun t ↦ structLyapFun A B (e t)
  let V' : ℝ → ℝ := fun t ↦ -2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_structLyapFun_of_linear hA hB (he s hs)).1
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hVd s hs).continuousWithinAt
  have hle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(2 * min α β) * V s := fun s hs ↦ by
    have hb := (hasDerivWithinAt_structLyapFun_of_linear hA hB (he s hs)).2
    linarith
  intro t ht
  simpa [V, mul_assoc] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    hV_cont (fun s hs ↦ (hVd s hs).mono (Ici_subset_Ici.mpr hs)) hle ht

/-- Explicit Euclidean norm decay bound
`‖e t‖ ≤ Real.sqrt (max A B / min A B) * ‖e 0‖ * Real.exp (-min α β * t)`
along solutions of `e'(t) = signStructMatrix α β A B * e(t)` on `[0, ∞)` for `0 < A, B`. -/
theorem norm_decay_of_linear {α β A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ),
      ‖e t‖ ≤ Real.sqrt (max A B / min A B) * ‖e 0‖ * Real.exp (-min α β * t) := by
  intro t ht
  have hmin : 0 < min A B := lt_min hA hB
  have hmax : 0 < max A B := lt_max_of_lt_left hA
  have hV := structLyapFun_decay_of_linear hA.le hB.le he t ht
  have hlow := min_mul_norm_sq_le_structLyapFun A B (e t)
  have hup := structLyapFun_le_max_mul_norm_sq A B (e 0)
  have hsq : ‖e t‖ ^ 2 ≤
      (Real.sqrt (max A B / min A B) * ‖e 0‖ * Real.exp (-min α β * t)) ^ 2 := by
    have h1 : min A B * ‖e t‖ ^ 2 ≤
        max A B * ‖e 0‖ ^ 2 * Real.exp (-2 * min α β * t) := by
      calc min A B * ‖e t‖ ^ 2 ≤ structLyapFun A B (e t) := hlow
        _ ≤ structLyapFun A B (e 0) * Real.exp (-2 * min α β * t) := hV
        _ ≤ (max A B * ‖e 0‖ ^ 2) * Real.exp (-2 * min α β * t) :=
          mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
    have h2 : ‖e t‖ ^ 2 ≤ (max A B / min A B) * ‖e 0‖ ^ 2 * Real.exp (-2 * min α β * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmin]
      linarith
    have hexp : (Real.exp (-min α β * t)) ^ 2 = Real.exp (-2 * min α β * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc ‖e t‖ ^ 2 ≤ (max A B / min A B) * ‖e 0‖ ^ 2 * Real.exp (-2 * min α β * t) := h2
      _ = (Real.sqrt (max A B / min A B) * ‖e 0‖ * Real.exp (-min α β * t)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hmax hmin).le, hexp]
  exact le_of_sq_le_sq hsq (by positivity)

end LyapunovProposition

/-! ### 3. Tightness, Diagonal Uniqueness, and Exact Spectrum -/

section TightnessAndSpectrum

/-- When `α = β` (matched degradation rates), the derivative of `structLyapFun A B (e t)`
along `e'(t) = signStructMatrix α α A B * e(t)` equals `-2 * α * structLyapFun A B (e t)`
exactly. -/
theorem hasDerivWithinAt_structLyapFun_of_eq {α A B : ℝ}
    {e : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (he : HasDerivWithinAt e
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α α A B) (e t)) (Ici 0) t) :
    HasDerivWithinAt (fun s ↦ structLyapFun A B (e s))
      (-2 * α * structLyapFun A B (e t)) (Ici 0) t := by
  have hd := hasDerivWithinAt_structLyapFun_gen A B he
  obtain ⟨hv0, hv1⟩ := toEuclideanCLM_signStructMatrix_apply α α A B (e t)
  refine hd.congr_deriv ?_; rw [hv0, hv1, structLyapFun_def]; ring

/-- When `α = β`, `structLyapFun A B (e t)` satisfies the exact exponential identity
`structLyapFun A B (e t) = structLyapFun A B (e 0) * Real.exp (-2 * α * t)` for all `t ≥ 0`. -/
theorem structLyapFun_eq_of_linear_eq {α A B : ℝ}
    {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α α A B) (e t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ),
      structLyapFun A B (e t) = structLyapFun A B (e 0) * Real.exp (-2 * α * t) := by
  let V : ℝ → ℝ := fun t ↦ structLyapFun A B (e t)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (-2 * α * V s) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_structLyapFun_of_eq (he s hs)
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hVd s hs).continuousWithinAt
  intro t ht
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2 * α) hV_cont
    (fun s hs ↦ (hVd s hs).mono (Ici_subset_Ici.mpr hs)) (fun s _ ↦ by linarith) ht
  have hge := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -V s)
    (V' := fun s ↦ -(-2 * α * V s)) (lam := 2 * α) hV_cont.neg
    (fun s hs ↦ ((hVd s hs).mono (Ici_subset_Ici.mpr hs)).neg) (fun s _ ↦ by linarith) ht
  have hle' : V t ≤ V 0 * Real.exp (-2 * α * t) := by simpa [V, neg_mul, mul_assoc] using hle
  have hge' : V 0 * Real.exp (-2 * α * t) ≤ V t := by
    have hneg : -V t ≤ -V 0 * Real.exp (-2 * α * t) := by simpa [V, neg_mul, mul_assoc] using hge
    linarith
  exact le_antisymm hle' hge'

/-- When `A = B` (equal weights), the prefactor `Real.sqrt (max A B / min A B)` equals `1`,
yielding `‖e t‖ ≤ ‖e 0‖ * Real.exp (-min α β * t)` for all `t ≥ 0`. -/
theorem norm_decay_of_linear_eq_weights {α β A : ℝ} (hA : 0 < A)
    {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A A) (e t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ), ‖e t‖ ≤ ‖e 0‖ * Real.exp (-min α β * t) := fun t ht ↦ by
  simpa [div_self hA.ne'] using norm_decay_of_linear hA hA he t ht

/-- When `A = B` (equal weights) and `0 ≤ α, β`, `0 < A`, `t ↦ ‖e t‖` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_norm_of_linear_eq_weights {α β A : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 < A)
    {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A A) (e t)) (Ici 0) t) :
    AntitoneOn (fun t ↦ ‖e t‖) (Ici 0) := by
  let V : ℝ → ℝ := fun t ↦ structLyapFun A A (e t)
  let V' : ℝ → ℝ := fun t ↦ -2 * α * A * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2
  have hVd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' u) (Ici 0) u := fun u hu ↦
    (hasDerivWithinAt_structLyapFun_of_linear hA.le hA.le (he u hu)).1
  have hV_cont : ContinuousOn V (Ici 0) := fun u hu ↦ (hVd u hu).continuousWithinAt
  have hV_eq : ∀ u, V u = A * ‖e u‖ ^ 2 := fun u ↦ by
    rw [show V u = structLyapFun A A (e u) from rfl, structLyapFun_def, norm_sq_fin_two]; ring
  intro s hs t _ hst
  have hle : ∀ u ∈ Ici s, V' u ≤ -(0 : ℝ) * V u := fun u hu ↦ by
    have hb := (hasDerivWithinAt_structLyapFun_of_linear hA.le hA.le (he u (hs.trans hu))).2
    have hVnn : 0 ≤ V u := structLyapFun_nonneg hA.le hA.le (e u)
    have hneg : 0 ≤ 2 * min α β * V u :=
      mul_nonneg (mul_nonneg zero_le_two (le_min hα hβ)) hVnn
    linarith
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (hV_cont.mono (Ici_subset_Ici.mpr hs))
    (fun u hu ↦ (hVd u (hs.trans hu)).mono (Ici_subset_Ici.mpr (hs.trans hu))) hle hst
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hVt
  rw [hV_eq t, hV_eq s] at hVt
  exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ hA).mp hVt) (norm_nonneg _)

/-- For `A ≠ 0` and `p₂ ≠ 0`, `Mᵀ * diag(p₁, p₂) + diag(p₁, p₂) * M` (with
`M = signStructMatrix α β A B`) is diagonal if and only if `p₁ / p₂ = B / A`. -/
theorem isDiag_lyap_iff_ratio (α β : ℝ) {A B p₁ p₂ : ℝ} (hA : A ≠ 0) (hp₂ : p₂ ≠ 0) :
    ((signStructMatrix α β A B)ᵀ * Matrix.diagonal ![p₁, p₂] +
        Matrix.diagonal ![p₁, p₂] * signStructMatrix α β A B).IsDiag ↔
      p₁ / p₂ = B / A := by
  let Q := (signStructMatrix α β A B)ᵀ * Matrix.diagonal ![p₁, p₂] +
    Matrix.diagonal ![p₁, p₂] * signStructMatrix α β A B
  have h01 : Q 0 1 = B * p₂ - A * p₁ := by
    simp only [Q, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      signStructMatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h10 : Q 1 0 = B * p₂ - A * p₁ := by
    simp only [Q, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      signStructMatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  constructor
  · intro hdiag
    have hzero : B * p₂ - A * p₁ = 0 := h01 ▸ hdiag (by decide : (0 : Fin 2) ≠ 1)
    rw [div_eq_div_iff hp₂ hA]; linarith
  · intro hratio i j hij
    have hzero : B * p₂ - A * p₁ = 0 := by rw [div_eq_div_iff hp₂ hA] at hratio; linarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01.trans hzero
    · exact h10.trans hzero
    · exact absurd rfl hij

/-- Uniqueness of the positive diagonal Lyapunov family `{c * diag(B, A) : c > 0}`:
for `0 < A, p₂`, `Mᵀ * diag(p₁, p₂) + diag(p₁, p₂) * M` is diagonal if and
only if `∃ c > 0, p₁ = c * B ∧ p₂ = c * A`. -/
theorem isDiag_lyap_iff_exists_pos_smul (α β : ℝ) {A B p₁ p₂ : ℝ} (hA : 0 < A) (hp₂ : 0 < p₂) :
    ((signStructMatrix α β A B)ᵀ * Matrix.diagonal ![p₁, p₂] +
        Matrix.diagonal ![p₁, p₂] * signStructMatrix α β A B).IsDiag ↔
      ∃ c > 0, p₁ = c * B ∧ p₂ = c * A := by
  rw [isDiag_lyap_iff_ratio α β hA.ne' hp₂.ne']
  constructor
  · intro hratio
    refine ⟨p₂ / A, div_pos hp₂ hA, ?_, by field_simp [hA.ne']⟩
    have hmul : p₁ * A = B * p₂ := (div_eq_div_iff hp₂.ne' hA.ne').mp hratio
    field_simp [hA.ne']; linarith
  · rintro ⟨c, hc, rfl, rfl⟩
    field_simp [hc.ne', hA.ne']

/-- Every matrix `signStructMatrix α β A B` with `α, β, A, B > 0` is Hurwitz stable. -/
theorem signStructMatrix_isHurwitzStable {α β A B : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) :
    (signStructMatrix α β A B).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  have hrh : (signStructMatrix α β A B).trace < 0 ∧ 0 < (signStructMatrix α β A B).det := by
    rw [trace_signStructMatrix, det_signStructMatrix]
    exact ⟨by linarith, add_pos (mul_pos hα hβ) (mul_pos hA hB)⟩
  have hchar := (ODE.forall_re_neg_of_charpoly_finTwo_iff (signStructMatrix α β A B)).mpr hrh
  intro z hz
  apply hchar z
  have hmap : (signStructMatrix α β A B).map Complex.ofReal =
      (signStructMatrix α β A B).map (algebraMap ℝ ℂ) := rfl
  rwa [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

private lemma charpoly_signStructMatrix_eval (α β A B : ℝ) (μ : ℂ) :
    Polynomial.aeval μ (signStructMatrix α β A B).charpoly = 0 ↔
      μ ^ 2 + ((α + β : ℝ) : ℂ) * μ + ((α * β + A * B : ℝ) : ℂ) = 0 := by
  have hmap : (signStructMatrix α β A B).map Complex.ofReal =
      (signStructMatrix α β A B).map (algebraMap ℝ ℂ) := rfl
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, ← hmap,
    ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  simp only [signStructMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hid :
      μ ^ 2 - ((-α + -β : ℝ) : ℂ) * μ + ((-α * -β - -A * B : ℝ) : ℂ) =
        μ ^ 2 + ((α + β : ℝ) : ℂ) * μ + ((α * β + A * B : ℝ) : ℂ) := by
    push_cast; ring
  rw [hid]

/-- When `(α - β) ^ 2 < 4 * A * B`, every characteristic root `μ` of
`signStructMatrix α β A B` has real part `-(α + β) / 2`. -/
theorem signStructMatrix_root_re_eq_of_oscillatory {α β A B : ℝ}
    (hosc : (α - β) ^ 2 < 4 * A * B) {μ : ℂ}
    (hμ : Polynomial.aeval μ (signStructMatrix α β A B).charpoly = 0) :
    μ.re = -(α + β) / 2 := by
  rw [charpoly_signStructMatrix_eval] at hμ
  have hre : μ.re ^ 2 - μ.im ^ 2 + (α + β) * μ.re + (α * β + A * B) = 0 := by
    simpa [sq, Complex.add_re, Complex.mul_re] using congrArg Complex.re hμ
  have him : (2 * μ.re + (α + β)) * μ.im = 0 := by
    have h0 := congrArg Complex.im hμ
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at h0
    linarith
  rcases mul_eq_zero.mp him with hlin | him0
  · linarith
  · exfalso
    rw [him0] at hre
    have hsq : (2 * μ.re + (α + β)) ^ 2 = (α - β) ^ 2 - 4 * A * B := by
      linear_combination 4 * hre
    linarith [sq_nonneg (2 * μ.re + (α + β))]

/-- When `(α - β) ^ 2 < 4 * A * B`, `signStructMatrix α β A B` has a complex-conjugate
pair of non-real characteristic roots `μ` and `starRingEnd ℂ μ` with real part
`-(α + β) / 2`. -/
theorem exists_signStructMatrix_oscillatory_roots {α β A B : ℝ}
    (hosc : (α - β) ^ 2 < 4 * A * B) :
    ∃ μ : ℂ, μ.im ≠ 0 ∧ μ.re = -(α + β) / 2 ∧
      Polynomial.aeval μ (signStructMatrix α β A B).charpoly = 0 ∧
      Polynomial.aeval (starRingEnd ℂ μ) (signStructMatrix α β A B).charpoly = 0 := by
  let y : ℝ := Real.sqrt (4 * A * B - (α - β) ^ 2) / 2
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  have hy_sq : y ^ 2 = (4 * A * B - (α - β) ^ 2) / 4 := by
    dsimp [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
  let μ : ℂ := ⟨-(α + β) / 2, y⟩
  have hμ : Polynomial.aeval μ (signStructMatrix α β A B).charpoly = 0 := by
    rw [charpoly_signStructMatrix_eval]
    apply Complex.ext
    · simp only [μ, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero]; linarith [hy_sq]
    · simp only [μ, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero]; ring
  have hμc : Polynomial.aeval (starRingEnd ℂ μ) (signStructMatrix α β A B).charpoly = 0 := by
    rw [charpoly_signStructMatrix_eval] at hμ ⊢
    have hconj :
        starRingEnd ℂ μ ^ 2 + ((α + β : ℝ) : ℂ) * starRingEnd ℂ μ +
            ((α * β + A * B : ℝ) : ℂ) =
          starRingEnd ℂ (μ ^ 2 + ((α + β : ℝ) : ℂ) * μ + ((α * β + A * B : ℝ) : ℂ)) := by
      simp only [map_add, map_mul, map_pow, Complex.conj_ofReal]
    rw [hconj, hμ, map_zero]
  exact ⟨μ, hy_pos.ne', rfl, hμ, hμc⟩

/-- Comparison between the Lyapunov rate `min α β` and the spectral real-part rate `(α + β) / 2`. -/
theorem min_le_half_add (α β : ℝ) : min α β ≤ (α + β) / 2 := by
  rcases le_total α β with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Exact rate-gap identity `(α + β) / 2 - min α β = |α - β| / 2`. -/
theorem half_add_sub_min_eq (α β : ℝ) : (α + β) / 2 - min α β = |α - β| / 2 := by
  rcases le_total α β with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

end TightnessAndSpectrum

/-! ### 4. Explicit Settling-Time Bound -/

section SettlingTime

/-- Relative-to-initial `δ`-settling time of a trajectory `e : ℝ → EuclideanSpace ℝ (Fin 2)`:
the infimum of all `t ≥ 0` after which `‖e s‖ ≤ δ * ‖e 0‖` holds for all `s ≥ t`. -/
noncomputable def settlingTime (e : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ s ≥ t, ‖e s‖ ≤ δ * ‖e 0‖}

/-- Explicit defining equation for `LogisticGRN.settlingTime`. -/
theorem settlingTime_def (e : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    settlingTime e δ = sInf {t : ℝ | 0 ≤ t ∧ ∀ s ≥ t, ‖e s‖ ≤ δ * ‖e 0‖} := rfl

/-- `LogisticGRN.settlingTime` is always nonnegative. -/
theorem settlingTime_nonneg (e : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    0 ≤ settlingTime e δ :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- For any solution `e` of `e'(t) = signStructMatrix α β A B * e(t)` on `[0, ∞)` with
`0 < α, β, A, B` and tolerance `δ ∈ (0, 1)`, every time `t` past the explicit
settling-time bound satisfies `‖e t‖ ≤ δ * ‖e 0‖`. -/
theorem norm_le_mul_of_ge_settlingBound {α β A B δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t)) (Ici 0) t) :
    ∀ t ≥ (min α β)⁻¹ * (Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B)),
      ‖e t‖ ≤ δ * ‖e 0‖ := by
  have hρ : 0 < min α β := lt_min hα hβ
  have hmin : 0 < min A B := lt_min hA hB
  have hmax : 0 < max A B := lt_max_of_lt_left hA
  have hcond_ge : 1 ≤ max A B / min A B := (one_le_div hmin).mpr (min_le_max)
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog_cond : 0 ≤ Real.log (max A B / min A B) := Real.log_nonneg hcond_ge
  have hT_nonneg :
      0 ≤ (min α β)⁻¹ * (Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B)) := by
    positivity
  intro t ht
  have ht0 : 0 ≤ t := hT_nonneg.trans ht
  have hmul : Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B) ≤ min α β * t := by
    have := mul_le_mul_of_nonneg_left ht hρ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at this
  have hexp_le : Real.exp (-min α β * t) ≤
      Real.exp (-(Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B))) := by
    apply Real.exp_le_exp.mpr; linarith
  have hsqrt_eq : Real.sqrt (max A B / min A B) =
      Real.exp ((1 / 2) * Real.log (max A B / min A B)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hmax hmin), mul_comm]
  have hexp_rhs :
      Real.exp (-(Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B))) =
        δ / Real.sqrt (max A B / min A B) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos one_pos hδ0),
      one_div, inv_inv, ← hsqrt_eq, div_eq_mul_inv]; ring
  have hfactor : Real.sqrt (max A B / min A B) * Real.exp (-min α β * t) ≤ δ := by
    have hsq_pos : 0 < Real.sqrt (max A B / min A B) := Real.sqrt_pos.mpr (div_pos hmax hmin)
    calc Real.sqrt (max A B / min A B) * Real.exp (-min α β * t)
        ≤ Real.sqrt (max A B / min A B) * (δ / Real.sqrt (max A B / min A B)) := by
          rw [← hexp_rhs]; exact mul_le_mul_of_nonneg_left hexp_le hsq_pos.le
      _ = δ := mul_div_cancel₀ δ hsq_pos.ne'
  calc ‖e t‖ ≤ Real.sqrt (max A B / min A B) * ‖e 0‖ * Real.exp (-min α β * t) :=
        norm_decay_of_linear hA hB he t ht0
    _ = (Real.sqrt (max A B / min A B) * Real.exp (-min α β * t)) * ‖e 0‖ := by ring
    _ ≤ δ * ‖e 0‖ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

/-- Explicit settling-time bound for `signStructMatrix α β A B` with `0 < α, β, A, B`
and `δ ∈ (0, 1)`: `0 ≤ settlingTime e δ` and
`settlingTime e δ ≤ (min α β)⁻¹ * (Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B))`. -/
theorem settlingTime_le_of_signStructLinear {α β A B δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t)) (Ici 0) t) :
    0 ≤ settlingTime e δ ∧
      settlingTime e δ ≤
        (min α β)⁻¹ * (Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B)) := by
  have hρ : 0 < min α β := lt_min hα hβ
  have hmin : 0 < min A B := lt_min hA hB
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog_cond : 0 ≤ Real.log (max A B / min A B) :=
    Real.log_nonneg ((one_le_div hmin).mpr min_le_max)
  let T : ℝ := (min α β)⁻¹ * (Real.log (1 / δ) + (1 / 2) * Real.log (max A B / min A B))
  refine ⟨settlingTime_nonneg e δ, ?_⟩
  rw [settlingTime_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩
    ⟨by positivity, norm_le_mul_of_ge_settlingBound hα hβ hA hB hδ0 hδ1 he⟩

end SettlingTime

/-! ### 5. Input-to-State Stability (ISS) Under Bounded Disturbances -/

section InputToStateStability

/-- Square-root affine exponential comparison on `[0, ∞)`: if `V` is continuous and
nonnegative on `Ici 0`, satisfies `HasDerivWithinAt V (V' t) (Ici 0) t`, and obeys
`V' t ≤ -2 * ρ * V t + 2 * c * Real.sqrt (V t)` with `0 < ρ` and `0 ≤ c`, then
`Real.sqrt (V t) ≤ Real.sqrt (V 0) * Real.exp (-ρ * t) + (c / ρ) * (1 - Real.exp (-ρ * t))`
for all `t ≥ 0`. -/
theorem sqrt_le_affine_exp_of_hasDerivWithinAt_le {V V' : ℝ → ℝ} {ρ c : ℝ}
    (hρ : 0 < ρ) (hc : 0 ≤ c) (hV_cont : ContinuousOn V (Ici 0))
    (hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt V (V' t) (Ici 0) t)
    (hle : ∀ t ≥ (0 : ℝ), V' t ≤ -2 * ρ * V t + 2 * c * Real.sqrt (V t)) :
    ∀ t ≥ (0 : ℝ),
      Real.sqrt (V t) ≤
        Real.sqrt (V 0) * Real.exp (-ρ * t) + (c / ρ) * (1 - Real.exp (-ρ * t)) := by
  intro t ht
  have hε_bound : ∀ ε > (0 : ℝ),
      Real.sqrt (V t) ≤
        Real.sqrt (V 0 + ε ^ 2) * Real.exp (-ρ * t) +
          ((ρ * ε + c) / ρ) * (1 - Real.exp (-ρ * t)) := by
    intro ε hε
    let W : ℝ → ℝ := fun s ↦ Real.sqrt (V s + ε ^ 2)
    let W' : ℝ → ℝ := fun s ↦ V' s / (2 * W s)
    have hVeps_pos : ∀ s ≥ (0 : ℝ), 0 < V s + ε ^ 2 := fun s hs ↦
      add_pos_of_nonneg_of_pos (hV_nn s hs) (sq_pos_of_pos hε)
    have hW_pos : ∀ s ≥ (0 : ℝ), 0 < W s := fun s hs ↦ Real.sqrt_pos.mpr (hVeps_pos s hs)
    have hW_cont : ContinuousOn W (Ici 0) := (hV_cont.add continuousOn_const).sqrt
    have hWd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
      have hd := (hVd s hs).mono (Ici_subset_Ici.mpr hs)
      exact (hd.add_const (ε ^ 2)).sqrt (hVeps_pos s hs).ne'
    have hWle : ∀ s ∈ Ici (0 : ℝ), W' s ≤ -ρ * W s + (ρ * ε + c) := fun s hs ↦ by
      have hWpos := hW_pos s hs
      have hWsq : W s ^ 2 = V s + ε ^ 2 := Real.sq_sqrt (hVeps_pos s hs).le
      have hε_le : ε ≤ W s := by
        calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
          _ ≤ Real.sqrt (V s + ε ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (hV_nn s hs))
      have hsqrt_le : Real.sqrt (V s) ≤ W s :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
      dsimp only [W']
      rw [div_le_iff₀ (mul_pos two_pos hWpos)]
      have h1 := hle s hs
      have h2 : 2 * ρ * ε ^ 2 ≤ 2 * ρ * ε * W s := by
        have := mul_le_mul_of_nonneg_left hε_le (mul_nonneg (mul_nonneg two_pos.le hρ.le) hε.le)
        linarith
      have h3 : 2 * c * Real.sqrt (V s) ≤ 2 * c * W s :=
        mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg two_pos.le hc)
      nlinarith [hWsq]
    have hW_bound := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hρ hW_cont hWd hWle ht
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))).trans hW_bound
  have htend : Tendsto
      (fun ε : ℝ ↦ Real.sqrt (V 0 + ε ^ 2) * Real.exp (-ρ * t) +
        ((ρ * ε + c) / ρ) * (1 - Real.exp (-ρ * t))) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (V 0) * Real.exp (-ρ * t) + (c / ρ) * (1 - Real.exp (-ρ * t)))) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (V 0 + ε ^ 2) * Real.exp (-ρ * t) +
        ((ρ * ε + c) / ρ) * (1 - Real.exp (-ρ * t))) := by fun_prop
    simpa only [sq, mul_zero, add_zero, zero_add] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

/-- Perturbed Lyapunov derivative identity and ISS differential inequality along
`e'(t) = signStructMatrix α β A B * e(t) + η(t)` with `‖η(t)‖ ≤ D` on `[0, ∞)` and
`0 < A, B`, `0 ≤ D`. -/
theorem hasDerivWithinAt_structLyapFun_perturbed {α β A B D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    {e η : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hη : ‖η t‖ ≤ D)
    (he : HasDerivWithinAt e
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t) + η t) (Ici 0) t) :
    HasDerivWithinAt (fun s ↦ structLyapFun A B (e s))
        (-2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2 +
          2 * (B * e t 0 * η t 0 + A * e t 1 * η t 1)) (Ici 0) t ∧
      -2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2 +
          2 * (B * e t 0 * η t 0 + A * e t 1 * η t 1) ≤
        -2 * min α β * structLyapFun A B (e t) +
          2 * max A B * D * Real.sqrt (structLyapFun A B (e t) / min A B) := by
  have hmin : 0 < min A B := lt_min hA hB
  have hmax : 0 < max A B := lt_max_of_lt_left hA
  have hd := hasDerivWithinAt_structLyapFun_gen A B he
  obtain ⟨hv0, hv1⟩ := toEuclideanCLM_signStructMatrix_apply α β A B (e t)
  have hd_eq :
      2 * (B * e t 0 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t) + η t) 0 +
          A * e t 1 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t) + η t) 1) =
        -2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2 +
          2 * (B * e t 0 * η t 0 + A * e t 1 * η t 1) := by
    simp only [PiLp.add_apply, hv0, hv1]; ring
  refine ⟨hd.congr_deriv hd_eq, ?_⟩
  have hhom : -2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2 ≤
      -2 * min α β * structLyapFun A B (e t) := by
    rw [structLyapFun_def]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left α β) (mul_nonneg hB.le (sq_nonneg (e t 0)))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right α β) (mul_nonneg hA.le (sq_nonneg (e t 1)))
    linarith
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![B * e t 0, A * e t 1]
  have hw_inner : B * e t 0 * η t 0 + A * e t 1 * η t 1 =
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ w (η t) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [w, star_trivial, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hw_norm : ‖w‖ ≤ max A B * ‖e t‖ := by
    have hsq : ‖w‖ ^ 2 ≤ (max A B * ‖e t‖) ^ 2 := by
      rw [norm_sq_fin_two, mul_pow, norm_sq_fin_two]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hB_sq : B ^ 2 ≤ max A B ^ 2 :=
        sq_le_sq' (by linarith [le_max_right A B]) (le_max_right A B)
      have hA_sq : A ^ 2 ≤ max A B ^ 2 :=
        sq_le_sq' (by linarith [le_max_left A B]) (le_max_left A B)
      nlinarith [sq_nonneg (e t 0), sq_nonneg (e t 1)]
    exact le_of_sq_le_sq hsq (mul_nonneg hmax.le (norm_nonneg _))
  have he_norm : ‖e t‖ ≤ Real.sqrt (structLyapFun A B (e t) / min A B) := by
    have hlow := min_mul_norm_sq_le_structLyapFun A B (e t)
    have hdiv : ‖e t‖ ^ 2 ≤ structLyapFun A B (e t) / min A B := by rw [le_div_iff₀ hmin]; linarith
    exact le_of_sq_le_sq (hdiv.trans_eq (Real.sq_sqrt (div_nonneg
      (structLyapFun_nonneg hA.le hB.le (e t)) hmin.le)).symm) (Real.sqrt_nonneg _)
  have hcross : B * e t 0 * η t 0 + A * e t 1 * η t 1 ≤
      max A B * D * Real.sqrt (structLyapFun A B (e t) / min A B) := by
    calc B * e t 0 * η t 0 + A * e t 1 * η t 1 =
          @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ w (η t) := hw_inner
      _ ≤ ‖w‖ * ‖η t‖ := real_inner_le_norm w (η t)
      _ ≤ (max A B * ‖e t‖) * D :=
        mul_le_mul hw_norm hη (norm_nonneg _) (mul_nonneg hmax.le (norm_nonneg _))
      _ ≤ max A B * D * Real.sqrt (structLyapFun A B (e t) / min A B) := by
        rw [mul_assoc, mul_comm ‖e t‖ D, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left he_norm (mul_nonneg hmax.le hD)
  linarith

/-- Explicit ISS trajectory bound for `e'(t) = signStructMatrix α β A B * e(t) + η(t)`
with `‖η(t)‖ ≤ D` for all `t ≥ 0`:
`‖e t‖ ≤ Real.sqrt (max A B / min A B) * ‖e 0‖ * Real.exp (-min α β * t) +`
`(max A B / min A B) * (D / min α β) * (1 - Real.exp (-min α β * t))`. -/
theorem norm_le_iss_of_signStructPerturbed {α β A B D : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    {e η : ℝ → EuclideanSpace ℝ (Fin 2)} (hη : ∀ t ≥ (0 : ℝ), ‖η t‖ ≤ D)
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t) + η t) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ),
      ‖e t‖ ≤ Real.sqrt (max A B / min A B) * ‖e 0‖ * Real.exp (-min α β * t) +
        (max A B / min A B) * (D / min α β) * (1 - Real.exp (-min α β * t)) := by
  have hρ : 0 < min α β := lt_min hα hβ
  have hmin : 0 < min A B := lt_min hA hB
  have hmax : 0 < max A B := lt_max_of_lt_left hA
  have hsqrt_min : 0 < Real.sqrt (min A B) := Real.sqrt_pos.mpr hmin
  let V : ℝ → ℝ := fun t ↦ structLyapFun A B (e t)
  let V' : ℝ → ℝ := fun t ↦ -2 * α * B * (e t 0) ^ 2 - 2 * β * A * (e t 1) ^ 2 +
    2 * (B * e t 0 * η t 0 + A * e t 1 * η t 1)
  let c : ℝ := max A B * D / Real.sqrt (min A B)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_structLyapFun_perturbed hA hB hD (hη s hs) (he s hs)).1
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hVd s hs).continuousWithinAt
  have hV_nn : ∀ s ≥ (0 : ℝ), 0 ≤ V s := fun s _ ↦ structLyapFun_nonneg hA.le hB.le (e s)
  have hle : ∀ s ≥ (0 : ℝ), V' s ≤ -2 * min α β * V s + 2 * c * Real.sqrt (V s) := fun s hs ↦ by
    have hpert := (hasDerivWithinAt_structLyapFun_perturbed hA hB hD (hη s hs) (he s hs)).2
    have hterm : 2 * max A B * D * Real.sqrt (V s / min A B) = 2 * c * Real.sqrt (V s) := by
      rw [Real.sqrt_div (hV_nn s hs) (min A B)]; dsimp [c]; ring
    linarith [hpert, hterm]
  have hsqrt_bound := sqrt_le_affine_exp_of_hasDerivWithinAt_le
    hρ (by positivity) hV_cont hV_nn hVd hle
  intro t ht
  have hlow_t : Real.sqrt (min A B) * ‖e t‖ ≤ Real.sqrt (V t) := by
    have hsq : (Real.sqrt (min A B) * ‖e t‖) ^ 2 ≤ V t := by
      rw [mul_pow, Real.sq_sqrt hmin.le]; exact min_mul_norm_sq_le_structLyapFun A B (e t)
    exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (hV_nn t ht)).symm) (Real.sqrt_nonneg _)
  have hup_0 : Real.sqrt (V 0) ≤ Real.sqrt (max A B) * ‖e 0‖ := by
    have hsq : V 0 ≤ (Real.sqrt (max A B) * ‖e 0‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmax.le]; exact structLyapFun_le_max_mul_norm_sq A B (e 0)
    exact le_of_sq_le_sq ((Real.sq_sqrt (hV_nn 0 le_rfl)).symm ▸ hsq) (by positivity)
  have hdiv_bound : ‖e t‖ ≤ Real.sqrt (V 0) / Real.sqrt (min A B) * Real.exp (-min α β * t) +
      (c / min α β / Real.sqrt (min A B)) * (1 - Real.exp (-min α β * t)) := by
    have h1 : ‖e t‖ ≤ Real.sqrt (V t) / Real.sqrt (min A B) :=
      (le_div_iff₀ hsqrt_min).mpr (by linarith)
    calc ‖e t‖ ≤ Real.sqrt (V t) / Real.sqrt (min A B) := h1
      _ ≤ (Real.sqrt (V 0) * Real.exp (-min α β * t) +
            (c / min α β) * (1 - Real.exp (-min α β * t))) / Real.sqrt (min A B) :=
          div_le_div_of_nonneg_right (hsqrt_bound t ht) hsqrt_min.le
      _ = Real.sqrt (V 0) / Real.sqrt (min A B) * Real.exp (-min α β * t) +
            (c / min α β / Real.sqrt (min A B)) * (1 - Real.exp (-min α β * t)) := by ring
  have hpref : Real.sqrt (V 0) / Real.sqrt (min A B) ≤ Real.sqrt (max A B / min A B) * ‖e 0‖ := by
    rw [Real.sqrt_div hmax.le]
    calc Real.sqrt (V 0) / Real.sqrt (min A B)
        ≤ (Real.sqrt (max A B) * ‖e 0‖) / Real.sqrt (min A B) :=
          div_le_div_of_nonneg_right hup_0 hsqrt_min.le
      _ = Real.sqrt (max A B) / Real.sqrt (min A B) * ‖e 0‖ := by ring
  have hsteady : c / min α β / Real.sqrt (min A B) = (max A B / min A B) * (D / min α β) := by
    dsimp [c]
    rw [div_div, div_div, mul_comm (Real.sqrt (min A B)) _, mul_assoc, Real.mul_self_sqrt hmin.le]
    ring
  have hexp_nn : 0 ≤ Real.exp (-min α β * t) := (Real.exp_pos _).le
  have h1exp : 0 ≤ 1 - Real.exp (-min α β * t) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) ht))
  calc ‖e t‖
      ≤ Real.sqrt (V 0) / Real.sqrt (min A B) * Real.exp (-min α β * t) +
          (c / min α β / Real.sqrt (min A B)) * (1 - Real.exp (-min α β * t)) := hdiv_bound
    _ ≤ (Real.sqrt (max A B / min A B) * ‖e 0‖) * Real.exp (-min α β * t) +
          ((max A B / min A B) * (D / min α β)) * (1 - Real.exp (-min α β * t)) := by
        rw [hsteady]; gcongr

/-- Asymptotic ISS ultimate bound for `e'(t) = signStructMatrix α β A B * e(t) + η(t)`
with `‖η(t)‖ ≤ D` on `[0, ∞)`: `t ↦ ‖e t‖` is bounded above at `Filter.atTop` and
`Filter.limsup (fun t ↦ ‖e t‖) Filter.atTop ≤ (max A B / min A B) * (D / min α β)`. -/
theorem limsup_norm_le_of_signStructPerturbed {α β A B D : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    {e η : ℝ → EuclideanSpace ℝ (Fin 2)} (hη : ∀ t ≥ (0 : ℝ), ‖η t‖ ≤ D)
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (signStructMatrix α β A B) (e t) + η t) (Ici 0) t) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ‖e t‖) ∧
      Filter.limsup (fun t ↦ ‖e t‖) Filter.atTop ≤ (max A B / min A B) * (D / min α β) := by
  have hρ : 0 < min α β := lt_min hα hβ
  have hbound := norm_le_iss_of_signStructPerturbed hα hβ hA hB hD hη he
  let C₀ : ℝ := Real.sqrt (max A B / min A B) * ‖e 0‖
  let Cinf : ℝ := (max A B / min A B) * (D / min α β)
  let g : ℝ → ℝ := fun t ↦ C₀ * Real.exp (-min α β * t) + Cinf * (1 - Real.exp (-min α β * t))
  have hg_ev : ∀ᶠ t in atTop, ‖e t‖ ≤ g t :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound t ht
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-min α β * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hρ tendsto_id)
  have hg_lim : Tendsto g atTop (𝓝 Cinf) := by
    have h := (hexp_lim.const_mul C₀).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul Cinf)
    simpa only [g, mul_zero, sub_zero, mul_one, zero_add] using h
  have hbdd_ev : ∀ᶠ t in atTop, ‖e t‖ ≤ max C₀ Cinf := by
    filter_upwards [hg_ev, eventually_ge_atTop (0 : ℝ)] with t hgt ht
    have hexp_nn : 0 ≤ Real.exp (-min α β * t) := (Real.exp_pos _).le
    have h1exp : 0 ≤ 1 - Real.exp (-min α β * t) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) ht))
    calc ‖e t‖ ≤ g t := hgt
      _ ≤ max C₀ Cinf * Real.exp (-min α β * t) + max C₀ Cinf * (1 - Real.exp (-min α β * t)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) h1exp)
      _ = max C₀ Cinf := by ring
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ‖e t‖) :=
    isCoboundedUnder_le_of_eventually_le (l := atTop) (x := (0 : ℝ))
      (Eventually.of_forall fun t ↦ norm_nonneg (e t))
  exact ⟨⟨max C₀ Cinf, hbdd_ev⟩,
    (limsup_le_limsup hg_ev hcobdd hg_lim.isBoundedUnder_le).trans_eq hg_lim.limsup_eq⟩

end InputToStateStability

end LogisticGRN

end Papers.arxiv_2606_08798

end
