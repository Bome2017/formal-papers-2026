module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Hicken, "A collocation scheme that is
   equivalent to discontinuous Galerkin discretizations", arXiv:2605.27327v1,
   https://arxiv.org/abs/2605.27327v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27327.Equivalence

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Nullspace Inconsistency, Local-Projection Stabilization, and Upwind SBP Operators

Formalization of Section 3.3 of Hicken (`arXiv:2605.27327`):

1. **Nullspace inconsistency and singular steady Jacobians** (`\label{sec:analysis}` §3.3):
   `IsNullspaceConsistent`, `mcOperator_mul_nullspace_eq_zero`,
   `not_isNullspaceConsistent_mcOperator_of_const_mem_range`,
   `not_isNullspaceConsistent_mcOperator_of_add_one_lt`,
   `mc_nullspace_mode_constant_of_unprojected_ic`, and `det_genLinearMcMatrix_eq_zero_of_lt`.
2. **Local-projection stabilization (LPS)** (`\label{def:lps}`): `lpsOperator`, `genLpsOperator`,
   `lpsOperator_eq_weightDiag_mul_proj`, `lpsOperator_mul_V_eq_zero`,
   `lpsOperator_mul_Z_eq_weightDiag_mul_Z`, `lpsOperator_transpose`,
   `dotProduct_lpsOperator_nonneg`, `one_vecMul_lpsOperator_eq_zero`, and
   `mc_linear_lps_charpoly_eq` (showing $-\mat{W}^{-1}\mat{P}\bm{u}$ preserves the modal DG
   spectrum while shifting the $N - N_P$ nullspace eigenvalues from $0$ to $-1$).
3. **Scaled LPS operator and erratum witness** (`\label{rmk:lps_scaling}`,
   `\label{eq:lps_scaled}`): `scaledLpsOperator`, `paperTypoScaledLpsOperator`,
   `scaledLpsOperator_mul_V_eq_zero`, `one_vecMul_scaledLpsOperator_eq_zero`,
   `scaledLpsOperator_transpose`, `dotProduct_scaledLpsOperator_nonneg`, and
   `paperTypoScaledLpsOperator_counterexample`.
4. **Upwind SBP operators** (`\label{sec:analysis}` §3.3, Remark after `\label{rmk:lps_scaling}`):
   `upwindSbpPlus`, `upwindSbpMinus`, `upwindSbpPlus_mul_V`, `upwindSbpMinus_mul_V`,
   `upwindSbp_boundary_accuracy`, and `upwindSbp_dissipation_nonneg`.

## Main declarations

- `Papers.arxiv_2605_27327`: `IsNullspaceConsistent`, `mcOperator_mul_nullspace_eq_zero`,
  `not_isNullspaceConsistent_mcOperator_of_const_mem_range`,
  `not_isNullspaceConsistent_mcOperator_of_add_one_lt`,
  `mc_nullspace_mode_constant_of_unprojected_ic`, `det_genLinearMcMatrix_eq_zero_of_lt`,
  `lpsOperator`, `genLpsOperator`, `lpsOperator_eq_weightDiag_mul_proj`,
  `lpsOperator_mul_V_eq_zero`, `lpsOperator_mul_Z_eq_weightDiag_mul_Z`, `lpsOperator_transpose`,
  `dotProduct_lpsOperator_nonneg`, `one_vecMul_lpsOperator_eq_zero`, `mc_linear_lps_charpoly_eq`,
  `scaledLpsOperator`, `paperTypoScaledLpsOperator`, `scaledLpsOperator_mul_V_eq_zero`,
  `one_vecMul_scaledLpsOperator_eq_zero`, `scaledLpsOperator_transpose`,
  `dotProduct_scaledLpsOperator_nonneg`, `paperTypoScaledLpsOperator_counterexample`,
  `upwindSbpPlus`, `upwindSbpMinus`, `upwindSbpPlus_mul_V`, `upwindSbpMinus_mul_V`,
  `upwindSbp_boundary_accuracy`, `upwindSbp_dissipation_nonneg`.

## Source correspondence

- `mc-sbp.tex` (`arXiv:2605.27327`, `\label{sec:analysis}` §3.3):
  - Nullspace inconsistency & Remark on unprojected initial conditions:
    `IsNullspaceConsistent`, `mcOperator_mul_nullspace_eq_zero`,
    `not_isNullspaceConsistent_mcOperator_of_const_mem_range`,
    `not_isNullspaceConsistent_mcOperator_of_add_one_lt`,
    `mc_nullspace_mode_constant_of_unprojected_ic`, `det_genLinearMcMatrix_eq_zero_of_lt`.
  - `\label{def:lps}`: `lpsOperator`, `genLpsOperator`, `lpsOperator_eq_weightDiag_mul_proj`,
    `lpsOperator_mul_V_eq_zero`, `lpsOperator_mul_Z_eq_weightDiag_mul_Z`,
    `lpsOperator_transpose`, `dotProduct_lpsOperator_nonneg`, `one_vecMul_lpsOperator_eq_zero`,
    `mc_linear_lps_charpoly_eq`.
  - `\label{rmk:lps_scaling}` & `\label{eq:lps_scaled}`: `scaledLpsOperator`,
    `paperTypoScaledLpsOperator`, `scaledLpsOperator_mul_V_eq_zero`,
    `one_vecMul_scaledLpsOperator_eq_zero`, `scaledLpsOperator_transpose`,
    `dotProduct_scaledLpsOperator_nonneg`, `paperTypoScaledLpsOperator_counterexample`.
  - Upwind SBP remark (`\mat{D}_{x_d}^{(\pm)} = \mat{H}^{-1}(\mat{Q}_{x_d} \pm \mat{P})`):
    `upwindSbpPlus`, `upwindSbpMinus`, `upwindSbpPlus_mul_V`, `upwindSbpMinus_mul_V`,
    `upwindSbp_boundary_accuracy`, `upwindSbp_dissipation_nonneg`.

## Formalization notes

- In Remark 5 (`\label{rmk:lps_scaling}`), Equation (27) (`\label{eq:lps_scaled}`) writes
  `(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T \mat{W}\mat{\Lambda}`
  `(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T` with a transpose on both projection factors;
  without the trailing transpose,
  `(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T \mat{W}\mat{\Lambda}`
  `(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})` satisfies polynomial exactness, conservation,
  symmetry, and energy stability (see `paperTypoScaledLpsOperator_counterexample` and
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2605_27327

open scoped Matrix

/-! ### 1. Nullspace Inconsistency and Singular Steady Systems (`\label{sec:analysis}` §3.3) -/

section NullspaceInconsistency

/-- A discrete first-derivative operator $\mat{D} \in \mathbb{R}^{N \times N}$ is *nullspace
consistent* (Svärd & Özcan 2019) if every vector $\bm{u} \in \ker(\mat{D})$ is constant. -/
def IsNullspaceConsistent {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ u : Fin N → ℝ, D *ᵥ u = 0 → ∃ c : ℝ, u = fun _ ↦ c

theorem isNullspaceConsistent_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    IsNullspaceConsistent D = (∀ u : Fin N → ℝ, D *ᵥ u = 0 → ∃ c : ℝ, u = fun _ ↦ c) := rfl

@[simp, grind =]
theorem isNullspaceConsistent_iff {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    IsNullspaceConsistent D ↔ ∀ u : Fin N → ℝ, D *ᵥ u = 0 → ∃ c : ℝ, u = fun _ ↦ c := Iff.rfl

/-- Every nullspace matrix $\mat{Z}$ satisfying $\mat{V}^T \mat{W} \mat{Z} = \mat{0}$ lies in the
nullspace of the MC operator: $\mat{D}_{x_d} \mat{Z} = \mat{0}_{N \times N_Z}$. -/
theorem mcOperator_mul_nullspace_eq_zero {N NP NZ : ℕ}
    {V V_x : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {Z : Matrix (Fin N) (Fin NZ) ℝ} (hVZ : Vᵀ * W * Z = 0) :
    mcOperator V V_x W * Z = 0 := by
  calc mcOperator V V_x W * Z
      = V_x * (Vᵀ * W * Z) := by simp only [mcOperator_def, Matrix.mul_assoc]
    _ = V_x * (0 : Matrix (Fin NP) (Fin NZ) ℝ) := by rw [hVZ]
    _ = 0 := Matrix.mul_zero V_x

/-- When $N_P < N$ and constants lie in the column space of $\mat{V}$ (as for every polynomial
space of degree $P \ge 0$), an MC operator is never nullspace consistent. -/
theorem not_isNullspaceConsistent_mcOperator_of_const_mem_range {N NP : ℕ}
    {V V_x : Matrix (Fin N) (Fin NP) ℝ} {w : Fin N → ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hconst : ∃ c : Fin NP → ℝ, V *ᵥ c = fun _ ↦ (1 : ℝ))
    (hlt : NP < N) :
    ¬ IsNullspaceConsistent (mcOperator V V_x (weightDiag w)) := by
  intro hcons
  obtain ⟨_, Z, hVZ, hZWZ, _⟩ := exists_weighted_orthonormal_nullspace_basis hw horth
  let k₀ : Fin (N - NP) := ⟨0, Nat.sub_pos_of_lt hlt⟩
  let z₀ : Fin N → ℝ := fun i ↦ Z i k₀
  have hDz₀ : mcOperator V V_x (weightDiag w) *ᵥ z₀ = 0 := by
    have hZ0 := mcOperator_mul_nullspace_eq_zero (V_x := V_x) hVZ
    ext i
    have h := congrFun (congrFun hZ0 i) k₀
    simpa [z₀, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  obtain ⟨α, hα⟩ := hcons z₀ hDz₀
  obtain ⟨c, hc⟩ := hconst
  have horth_c : z₀ ⬝ᵥ (weightDiag w *ᵥ (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [← hc, Matrix.mulVec_mulVec]
    have hZV : Zᵀ * (weightDiag w * V) = 0 := by
      have ht := congrArg Matrix.transpose hVZ
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, weightDiag_def,
        Matrix.diagonal_transpose, Matrix.transpose_zero, Matrix.mul_assoc] at ht
      exact ht
    have h0 := congrFun (congrArg (· *ᵥ c) hZV) k₀
    simp only [z₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at h0 ⊢
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc] at h0 ⊢
    rw [Finset.sum_comm]
    simpa only [Finset.mul_sum] using h0
  have hnorm : z₀ ⬝ᵥ (weightDiag w *ᵥ z₀) = 1 := by
    have h := congrFun (congrFun hZWZ k₀) k₀
    simpa [z₀, Matrix.mul_apply, Matrix.one_apply, dotProduct, weightDiag_def,
      Matrix.mulVec_diagonal, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc] using h
  have hsum_pos : 0 < ∑ i : Fin N, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [hα] at horth_c hnorm
  have hα0 : α = 0 := by
    have h1 : α * ∑ i : Fin N, w i = 0 := by
      simpa [dotProduct, weightDiag_def, Matrix.mulVec_diagonal, Finset.mul_sum,
        mul_comm, mul_left_comm, mul_assoc] using horth_c
    exact (mul_eq_zero.mp h1).resolve_right hsum_pos.ne'
  rw [hα0] at hnorm
  simp [dotProduct] at hnorm

/-- Even without assuming constants lie in $\mathrm{col}(\mat{V})$, whenever $N_P + 1 < N$ the
nullspace of $\mat{V}^T \mat{W}$ has dimension $\ge 2$ and hence cannot be contained in the
1-dimensional space of constant vectors. -/
theorem not_isNullspaceConsistent_mcOperator_of_add_one_lt {N NP : ℕ}
    {V V_x : Matrix (Fin N) (Fin NP) ℝ} {w : Fin N → ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hlt : NP + 1 < N) :
    ¬ IsNullspaceConsistent (mcOperator V V_x (weightDiag w)) := by
  intro hcons
  obtain ⟨_, Z, hVZ, hZWZ, _⟩ := exists_weighted_orthonormal_nullspace_basis hw horth
  let k₀ : Fin (N - NP) := ⟨0, by omega⟩
  let k₁ : Fin (N - NP) := ⟨1, by omega⟩
  have hk_ne : k₀ ≠ k₁ := by simp [k₀, k₁]
  let z₀ : Fin N → ℝ := fun i ↦ Z i k₀
  let z₁ : Fin N → ℝ := fun i ↦ Z i k₁
  have hDz₀ : mcOperator V V_x (weightDiag w) *ᵥ z₀ = 0 := by
    have hZ0 := mcOperator_mul_nullspace_eq_zero (V_x := V_x) hVZ
    ext i
    have h := congrFun (congrFun hZ0 i) k₀
    simpa [z₀, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  have hDz₁ : mcOperator V V_x (weightDiag w) *ᵥ z₁ = 0 := by
    have hZ0 := mcOperator_mul_nullspace_eq_zero (V_x := V_x) hVZ
    ext i
    have h := congrFun (congrFun hZ0 i) k₁
    simpa [z₁, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  obtain ⟨c₀, hc₀⟩ := hcons z₀ hDz₀
  obtain ⟨c₁, hc₁⟩ := hcons z₁ hDz₁
  have hn0 : z₀ ⬝ᵥ (weightDiag w *ᵥ z₀) = 1 := by
    have h := congrFun (congrFun hZWZ k₀) k₀
    simpa [z₀, Matrix.mul_apply, Matrix.one_apply, dotProduct, weightDiag_def,
      Matrix.mulVec_diagonal, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc] using h
  have horth01 : z₀ ⬝ᵥ (weightDiag w *ᵥ z₁) = 0 := by
    have h := congrFun (congrFun hZWZ k₀) k₁
    simpa [z₀, z₁, hk_ne, Matrix.mul_apply, Matrix.one_apply, dotProduct, weightDiag_def,
      Matrix.mulVec_diagonal, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc] using h
  rw [hc₀] at hn0 horth01
  rw [hc₁] at horth01
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0] at hn0
    simp [dotProduct] at hn0
  have hsum_pos : 0 < ∑ i : Fin N, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hprod0 : c₀ * (c₁ * ∑ i : Fin N, w i) = 0 := by
    simpa [dotProduct, weightDiag_def, Matrix.mulVec_diagonal, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc] using horth01
  have hc₁_eq0 : c₁ = 0 := by
    have h1 := (mul_eq_zero.mp hprod0).resolve_left hc₀_ne
    exact (mul_eq_zero.mp h1).resolve_right hsum_pos.ne'
  have hn1 : z₁ ⬝ᵥ (weightDiag w *ᵥ z₁) = 1 := by
    have h := congrFun (congrFun hZWZ k₁) k₁
    simpa [z₁, Matrix.mul_apply, Matrix.one_apply, dotProduct, weightDiag_def,
      Matrix.mulVec_diagonal, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc] using h
  rw [hc₁, hc₁_eq0] at hn1
  simp [dotProduct] at hn1

/-- **Remark on unprojected initial conditions (`\label{sec:analysis}` §3.3)**:
If a trajectory $\bm{u}(t)$ satisfies the MC ODE
$\frac{d\bm{u}}{dt} = \mathrm{mcStrongRhs}(\bm{u}, t)$ on $[0, T]$ without projecting the initial
condition ($\bm{u}(0) = \bm{u}_0$), the nullspace mode $\bm{u}_Z(t) = \mat{Z}^T \mat{W} \bm{u}(t)$
remains constant in time: $\bm{u}_Z(t) = \bm{u}_Z(0)$ for all $t \in [0, T]$. -/
theorem mc_nullspace_mode_constant_of_unprojected_ic {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    {g_Γ : ℝ → (Fin M → ℝ)}
    {s : (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    {Z : Matrix (Fin N) (Fin (N - NP)) ℝ} (hVZ : Vᵀ * weightDiag w * Z = 0)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin N → ℝ}
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt u
        (mcStrongRhs V V_x (weightDiag w) V_Γ W_Γ N_x f f_star g_Γ s (u t) t)
        (Set.Icc (0 : ℝ) T) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, (Zᵀ * weightDiag w) *ᵥ u t = (Zᵀ * weightDiag w) *ᵥ u 0 := by
  set W := weightDiag w
  have hw0 : ∀ i : Fin N, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hW_det : IsUnit W.det := by
    simp only [W, weightDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw0 i
  have hWT : Wᵀ = W := Matrix.diagonal_transpose w
  have hZV : Zᵀ * W * V = 0 := by
    have ht := congrArg Matrix.transpose hVZ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hWT, Matrix.transpose_zero,
      Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ (Zᵀ * W) *ᵥ u τ) 0 (Set.Icc (0 : ℝ) T) t := by
    intro t ht
    have hd := hasDerivWithinAt_mulVec (Zᵀ * W) (hode t ht)
    have hrhs0 : (Zᵀ * W) *ᵥ mcStrongRhs V V_x W V_Γ W_Γ N_x f f_star g_Γ s (u t) t = 0 := by
      have hZW_W : (Zᵀ * W) * W⁻¹ * W = Zᵀ * W := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W hW_det, Matrix.mul_one]
      calc (Zᵀ * W) *ᵥ mcStrongRhs V V_x W V_Γ W_Γ N_x f f_star g_Γ s (u t) t
          = ((Zᵀ * W) * W⁻¹) *ᵥ (W *ᵥ
              mcStrongRhs V V_x W V_Γ W_Γ N_x f f_star g_Γ s (u t) t) := by
            rw [Matrix.mulVec_mulVec, hZW_W]
        _ = ((Zᵀ * W) * W⁻¹) *ᵥ mcWeakRhs V V_x W V_Γ W_Γ f f_star g_Γ s (u t) t := by
            rw [weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs hw0 horth hsub hcompat]
        _ = 0 := by
            have hpref : ((Zᵀ * W) * W⁻¹) * (W * V) = 0 := by
              calc ((Zᵀ * W) * W⁻¹) * (W * V)
                  = ((Zᵀ * W) * W⁻¹ * W) * V := by simp only [Matrix.mul_assoc]
                _ = (Zᵀ * W) * V := by rw [hZW_W]
                _ = 0 := hZV
            have hR : ((Zᵀ * W) * W⁻¹) * (mcBoundaryProj V_Γ V W)ᵀ = 0 := by
              calc ((Zᵀ * W) * W⁻¹) * (mcBoundaryProj V_Γ V W)ᵀ
                  = (((Zᵀ * W) * W⁻¹) * (W * V)) * V_Γᵀ := by
                    simp only [mcBoundaryProj_def, Matrix.transpose_mul,
                      Matrix.transpose_transpose, hWT, Matrix.mul_assoc]
                _ = 0 := by rw [hpref, Matrix.zero_mul]
            rw [mcWeakRhs_def]
            dsimp only
            rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sum]
            simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
            rw [hR, Matrix.zero_mul, Matrix.zero_mulVec, sub_zero]
            have hsum0 : ∑ d : Fin D,
                (Zᵀ * W * W⁻¹ * W * V * (V_x d)ᵀ * W) *ᵥ f d (u t) = 0 := by
              refine Finset.sum_eq_zero fun d _ ↦ ?_
              have hterm : Zᵀ * W * W⁻¹ * W * V * (V_x d)ᵀ * W = 0 := by
                calc Zᵀ * W * W⁻¹ * W * V * (V_x d)ᵀ * W
                    = (((Zᵀ * W) * W⁻¹) * (W * V)) * (V_x d)ᵀ * W := by simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hpref, Matrix.zero_mul, Matrix.zero_mul]
              rw [hterm, Matrix.zero_mulVec]
            have hsrc0 : Zᵀ * W * W⁻¹ * W * V * Vᵀ * W = 0 := by
              calc Zᵀ * W * W⁻¹ * W * V * Vᵀ * W
                  = (((Zᵀ * W) * W⁻¹) * (W * V)) * Vᵀ * W := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hpref, Matrix.zero_mul, Matrix.zero_mul]
            simp only [hsum0, hsrc0, Matrix.zero_mulVec, add_zero]
    simpa only [hrhs0] using hd
  intro t ht
  have hnorm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (fun τ hτ ↦ (hderiv τ hτ).hasFDerivWithinAt)
    (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- When $N_P < N$, the linear MC system matrix $\mat{A}$ has $N - N_P \ge 1$ zero eigenvalues and
is therefore singular ($\det(\mat{A}) = 0$). -/
theorem det_genLinearMcMatrix_eq_zero_of_lt {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ)
    (hlt : NP < N) :
    (genLinearMcMatrix V V_x (weightDiag w) V_Γ W_Γ N_x C_flux F_star).det = 0 := by
  set A := genLinearMcMatrix V V_x (weightDiag w) V_Γ W_Γ N_x C_flux F_star
  have hchar := mc_linear_charpoly_eq hw horth hsub hcompat C_flux F_star
  have heval0 : A.charpoly.eval 0 = 0 := by
    rw [hchar, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, Fintype.card_fin] at heval0
  exact (mul_eq_zero.mp heval0).resolve_left (pow_ne_zero _ (by norm_num))

end NullspaceInconsistency

/-! ### 2. Local-Projection Stabilization (LPS) Operator (`\label{def:lps}`) -/

section LocalProjectionStabilization

/-- **Definition 4 (`\label{def:lps}`)**: Local-projection stabilization (LPS) operator
$\mat{P} = (\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T \mat{W}
(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})$. -/
def lpsOperator {N NP : ℕ} (V : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - V * Vᵀ * W)ᵀ * W * (1 - V * Vᵀ * W)

theorem lpsOperator_def {N NP : ℕ} (V : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    lpsOperator V W = (1 - V * Vᵀ * W)ᵀ * W * (1 - V * Vᵀ * W) := rfl

/-- Generalized LPS operator for a nonorthogonal basis $\hat{\mat{V}}$:
$\mat{P} = (\mat{I}_N - \hat{\mat{V}}\mat{M}^{-1}\hat{\mat{V}}^T\mat{W})^T \mat{W}
(\mat{I}_N - \hat{\mat{V}}\mat{M}^{-1}\hat{\mat{V}}^T\mat{W})$. -/
noncomputable def genLpsOperator {N NP : ℕ} (Vhat : Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W)ᵀ * W *
    (1 - Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W)

/-- **Definition 4 identity (`\label{def:lps}`)**: When $\mat{W}^T = \mat{W}$ and
$\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$,
$\mat{P} = \mat{W}(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})$. -/
theorem lpsOperator_eq_weightDiag_mul_proj {N NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : Wᵀ = W) (horth : massMatrix V W = 1) :
    lpsOperator V W = W * (1 - V * Vᵀ * W) := by
  have h1 : (1 - V * Vᵀ * W)ᵀ * W = W * (1 - V * Vᵀ * W) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hW, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_assoc]
  rw [lpsOperator_def, h1]
  calc W * (1 - V * Vᵀ * W) * (1 - V * Vᵀ * W)
      = W * ((1 - V * Vᵀ * W) * (1 - V * Vᵀ * W)) := by simp only [Matrix.mul_assoc]
    _ = W * (1 - V * Vᵀ * W) := by
        congr 1
        have hidem : (V * Vᵀ * W) * (V * Vᵀ * W) = V * Vᵀ * W := by
          calc (V * Vᵀ * W) * (V * Vᵀ * W)
              = (V * (Vᵀ * W * V)) * Vᵀ * W := by simp only [Matrix.mul_assoc]
            _ = (V * (1 : Matrix (Fin NP) (Fin NP) ℝ)) * Vᵀ * W := by
                rw [← massMatrix_def, horth]
            _ = V * Vᵀ * W := by rw [Matrix.mul_one V]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          hidem]
        simp only [Matrix.one_mul]
        abel_nf

/-- **Polynomial exactness of LPS (`\label{def:lps}`)**:
$\mat{P} \mat{V} = \mat{0}_{N \times N_P}$. -/
theorem lpsOperator_mul_V_eq_zero {N NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (horth : massMatrix V W = 1) :
    lpsOperator V W * V = 0 := by
  have hprojV : (1 - V * Vᵀ * W) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    calc V - (V * Vᵀ * W) * V
        = V - V * (Vᵀ * W * V) := by simp only [Matrix.mul_assoc]
      _ = V - V * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [← massMatrix_def, horth]
      _ = 0 := by rw [Matrix.mul_one V, sub_self]
  rw [lpsOperator_def, Matrix.mul_assoc, hprojV, Matrix.mul_zero]

/-- **Nullspace action of LPS (`\label{def:lps}`)**: When $\mat{W}^T = \mat{W}$,
$\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$, and $\mat{V}^T \mat{W} \mat{Z} = \mat{0}$,
$\mat{P} \mat{Z} = \mat{W} \mat{Z}$. -/
theorem lpsOperator_mul_Z_eq_weightDiag_mul_Z {N NP NZ : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {Z : Matrix (Fin N) (Fin NZ) ℝ}
    (hW : Wᵀ = W) (horth : massMatrix V W = 1) (hVZ : Vᵀ * W * Z = 0) :
    lpsOperator V W * Z = W * Z := by
  rw [lpsOperator_eq_weightDiag_mul_proj hW horth]
  calc W * (1 - V * Vᵀ * W) * Z
      = W * ((1 - V * Vᵀ * W) * Z) := by simp only [Matrix.mul_assoc]
    _ = W * (Z - V * (Vᵀ * W * Z)) := by
        rw [Matrix.sub_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = W * Z := by rw [hVZ, Matrix.mul_zero, sub_zero]

/-- Symmetry of the LPS operator: $\mat{P}^T = \mat{P}$ whenever $\mat{W}^T = \mat{W}$. -/
theorem lpsOperator_transpose {N NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) {W : Matrix (Fin N) (Fin N) ℝ} (hW : Wᵀ = W) :
    (lpsOperator V W)ᵀ = lpsOperator V W := by
  simp only [lpsOperator_def, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
    Matrix.mul_assoc]

/-- Energy/entropy stability of the LPS operator (`\label{def:lps}`): when $w_i \ge 0$,
$\bm{u} \cdot (\mat{P} \bm{u}) \ge 0$ for all $\bm{u} \in \mathbb{R}^N$. -/
theorem dotProduct_lpsOperator_nonneg {N NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) {w : Fin N → ℝ} (hw : ∀ i : Fin N, 0 ≤ w i)
    (u : Fin N → ℝ) :
    0 ≤ u ⬝ᵥ (lpsOperator V (weightDiag w) *ᵥ u) := by
  set E := 1 - V * Vᵀ * weightDiag w
  have h1 : lpsOperator V (weightDiag w) *ᵥ u = Eᵀ *ᵥ (weightDiag w *ᵥ (E *ᵥ u)) := by
    simp only [lpsOperator_def, E, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, weightDiag_def, Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hw i, sq_nonneg ((E *ᵥ u) i)]

/-- Conservation property of LPS (`\label{def:lps}`): whenever the constant vector $\bm{1}$ lies
in the column space of $\mat{V}$ ($\bm{1} = \mat{V} \bm{c}$), $\bm{1}^T \mat{P} = \bm{0}$. -/
theorem one_vecMul_lpsOperator_eq_zero {N NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : Wᵀ = W) (horth : massMatrix V W = 1)
    {c : Fin NP → ℝ} (hc : V *ᵥ c = fun _ ↦ (1 : ℝ)) :
    (fun _ : Fin N ↦ (1 : ℝ)) ᵥ* lpsOperator V W = 0 := by
  have hPT := lpsOperator_transpose V hW
  have hPV := lpsOperator_mul_V_eq_zero (W := W) horth
  have h1 : lpsOperator V W *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
    rw [← hc, Matrix.mulVec_mulVec, hPV, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_transpose, hPT, h1]

private theorem isUnit_det_weightDiag_of_ne {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i : Fin N, w i ≠ 0) :
    IsUnit (weightDiag w).det := by
  rw [weightDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i

/-- **Spectral shift of LPS-stabilized linear MC systems (`\label{def:lps}`)**:
Subtracting $\mat{W}^{-1} \mat{P} \bm{u}$ from the linear MC operator $\mat{A}$ preserves the
modal DG eigenvalues $\chi_{\tilde{\mat{A}}}(X)$ and shifts all $N - N_P$ nullspace eigenvalues
from $0$ to $-1$:
$\chi_{\mat{A} - \mat{W}^{-1}\mat{P}}(X) = \chi_{\tilde{\mat{A}}}(X) \cdot (X + 1)^{N - N_P}$. -/
theorem mc_linear_lps_charpoly_eq {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ) :
    (genLinearMcMatrix V V_x (weightDiag w) V_Γ W_Γ N_x C_flux F_star -
        (weightDiag w)⁻¹ * lpsOperator V (weightDiag w)).charpoly =
      (genLinearDgMatrix V V_x (weightDiag w) V_Γ W_Γ C_flux F_star).charpoly *
        (Polynomial.X + 1) ^ (N - NP) := by
  set W := weightDiag w
  set A := genLinearMcMatrix V V_x W V_Γ W_Γ N_x C_flux F_star
  set A_tilde := genLinearDgMatrix V V_x W V_Γ W_Γ C_flux F_star
  set P := lpsOperator V W
  have hw0 : ∀ i : Fin N, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hW_det : IsUnit W.det := isUnit_det_weightDiag_of_ne hw0
  have hWT : Wᵀ = W := Matrix.diagonal_transpose w
  have hM : IsUnit (massMatrix V W).det := by
    rw [horth, Matrix.det_one]
    exact isUnit_one
  obtain ⟨hNP_le, Z, hVZ, hZWZ, hdecomp⟩ := exists_weighted_orthonormal_nullspace_basis hw horth
  let L_V : Matrix (Fin NP) (Fin N) ℝ := Vᵀ * W
  let L_Z : Matrix (Fin (N - NP)) (Fin N) ℝ := Zᵀ * W
  have hLV_V : L_V * V = 1 := by simpa only [L_V, massMatrix_def] using horth
  have hLV_Z : L_V * Z = 0 := by simpa only [L_V] using hVZ
  have hLZ_V : L_Z * V = 0 := by
    have ht := congrArg Matrix.transpose hVZ
    dsimp only [L_Z, W, weightDiag_def] at ht ⊢
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.transpose_zero, Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht
  obtain ⟨hintertwine, hLZ_A⟩ :=
    genLinearMcMatrix_intertwines hw0 hM hsub hcompat hLZ_V C_flux F_star
  have hPV : P * V = 0 := lpsOperator_mul_V_eq_zero horth
  have hPZ : P * Z = W * Z := lpsOperator_mul_Z_eq_weightDiag_mul_Z hWT horth hVZ
  have hWinvP_V : (W⁻¹ * P) * V = 0 := by
    simp only [Matrix.mul_assoc, hPV, Matrix.mul_zero]
  have hWinvP_Z : (W⁻¹ * P) * Z = Z := by
    calc (W⁻¹ * P) * Z = W⁻¹ * (P * Z) := by simp only [Matrix.mul_assoc]
      _ = W⁻¹ * (W * Z) := by rw [hPZ]
      _ = (W⁻¹ * W) * Z := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin N) (Fin N) ℝ) * Z := by rw [Matrix.nonsing_inv_mul W hW_det]
      _ = Z := Matrix.one_mul Z
  let P_cols : Matrix (Fin N) (Fin NP ⊕ Fin (N - NP)) ℝ :=
    Matrix.of fun i s ↦ Sum.elim (V i) (Z i) s
  let P_inv : Matrix (Fin NP ⊕ Fin (N - NP)) (Fin N) ℝ :=
    Matrix.of fun s j ↦ Sum.elim (fun k ↦ L_V k j) (fun l ↦ L_Z l j) s
  have hP_right : P_cols * P_inv = 1 := by
    have hd : V * L_V + Z * L_Z = 1 := by
      simpa only [L_V, L_Z, W, Matrix.mul_assoc] using hdecomp
    ext i j
    have h := congrFun (congrFun hd i) j
    simpa [P_cols, P_inv, Matrix.mul_apply, Fintype.sum_sum_type] using h
  have hB : P_inv * (A - W⁻¹ * P) * P_cols =
      Matrix.fromBlocks A_tilde (L_V * A * Z)
        (0 : Matrix (Fin (N - NP)) (Fin NP) ℝ) (-1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ) := by
    have h11 : L_V * (A - W⁻¹ * P) * V = A_tilde := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc L_V (W⁻¹ * P) V, hWinvP_V,
        Matrix.mul_zero, sub_zero, Matrix.mul_assoc, hintertwine, ← Matrix.mul_assoc, hLV_V,
        Matrix.one_mul]
    have h12 : L_V * (A - W⁻¹ * P) * Z = L_V * A * Z := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc L_V (W⁻¹ * P) Z, hWinvP_Z, hLV_Z,
        sub_zero]
    have h21 : L_Z * (A - W⁻¹ * P) * V = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hLZ_A, Matrix.zero_mul,
        Matrix.mul_assoc L_Z (W⁻¹ * P) V, hWinvP_V, Matrix.mul_zero, sub_zero]
    have h22 : L_Z * (A - W⁻¹ * P) * Z = -1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hLZ_A, Matrix.zero_mul,
        Matrix.mul_assoc L_Z (W⁻¹ * P) Z, hWinvP_Z, hZWZ, zero_sub]
    ext (k | l) (k' | l')
    · have h := congrFun (congrFun h11 k) k'
      simpa [P_inv, P_cols, Matrix.fromBlocks, Matrix.mul_apply] using h
    · have h := congrFun (congrFun h12 k) l'
      simpa [P_inv, P_cols, Matrix.fromBlocks, Matrix.mul_apply] using h
    · have h := congrFun (congrFun h21 l) k'
      simpa [P_inv, P_cols, Matrix.fromBlocks, Matrix.mul_apply] using h
    · have h := congrFun (congrFun h22 l) l'
      simpa [P_inv, P_cols, Matrix.fromBlocks, Matrix.mul_apply] using h
  have hcomm :
      ((A - W⁻¹ * P) * P_cols * P_inv).charpoly = (P_inv * ((A - W⁻¹ * P) * P_cols)).charpoly := by
    have hc := Matrix.charpoly_mul_comm' ((A - W⁻¹ * P) * P_cols) P_inv
    have hcard : Fintype.card (Fin NP ⊕ Fin (N - NP)) = Fintype.card (Fin N) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hcard] at hc
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hc
  have hneg1 :
      (-1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ).charpoly = (Polynomial.X + 1) ^ (N - NP) := by
    have hdiag : (-1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ) =
        Matrix.diagonal (fun _ ↦ (-1 : ℝ)) := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hdiag, Matrix.charpoly_diagonal]
    simp [sub_neg_eq_add]
  calc (A - W⁻¹ * P).charpoly
      = ((A - W⁻¹ * P) * (1 : Matrix (Fin N) (Fin N) ℝ)).charpoly := by rw [Matrix.mul_one]
    _ = ((A - W⁻¹ * P) * P_cols * P_inv).charpoly := by rw [← hP_right, Matrix.mul_assoc]
    _ = (P_inv * ((A - W⁻¹ * P) * P_cols)).charpoly := hcomm
    _ = (P_inv * (A - W⁻¹ * P) * P_cols).charpoly := by simp only [Matrix.mul_assoc]
    _ = (Matrix.fromBlocks A_tilde (L_V * A * Z)
          (0 : Matrix (Fin (N - NP)) (Fin NP) ℝ)
          (-1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ)).charpoly := by rw [hB]
    _ = A_tilde.charpoly * (-1 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ).charpoly :=
          Matrix.charpoly_fromBlocks_zero₂₁ A_tilde (L_V * A * Z) (-1)
    _ = A_tilde.charpoly * (Polynomial.X + 1) ^ (N - NP) := by rw [hneg1]

end LocalProjectionStabilization

/-! ### 3. Scaled LPS Operator (`\label{rmk:lps_scaling}`, `\label{eq:lps_scaled}`) -/

section ScaledLPS

/-- **Repaired scaled LPS operator (`\label{rmk:lps_scaling}`)**:
$\mat{P}_{\mathrm{scaled}} = (\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T \mat{W} \mat{\Lambda}
(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})$. -/
def scaledLpsOperator {N NP : ℕ} (V : Matrix (Fin N) (Fin NP) ℝ)
    (W Λ : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - V * Vᵀ * W)ᵀ * W * Λ * (1 - V * Vᵀ * W)

/-- Literal Equation `\label{eq:lps_scaled}` in Remark `\label{rmk:lps_scaling}`, which carries an
erroneous trailing transpose on the right projection factor:
$(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T \mat{W} \mat{\Lambda}
(\mat{I}_N - \mat{V}\mat{V}^T\mat{W})^T$. -/
def paperTypoScaledLpsOperator {N NP : ℕ} (V : Matrix (Fin N) (Fin NP) ℝ)
    (W Λ : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - V * Vᵀ * W)ᵀ * W * Λ * (1 - V * Vᵀ * W)ᵀ

/-- Polynomial exactness of the repaired scaled LPS operator:
$\mat{P}_{\mathrm{scaled}} \mat{V} = \mat{0}_{N \times N_P}$. -/
theorem scaledLpsOperator_mul_V_eq_zero {N NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {W Λ : Matrix (Fin N) (Fin N) ℝ}
    (horth : massMatrix V W = 1) :
    scaledLpsOperator V W Λ * V = 0 := by
  have hprojV : (1 - V * Vᵀ * W) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    calc V - (V * Vᵀ * W) * V
        = V - V * (Vᵀ * W * V) := by simp only [Matrix.mul_assoc]
      _ = V - V * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [← massMatrix_def, horth]
      _ = 0 := by rw [Matrix.mul_one V, sub_self]
  rw [scaledLpsOperator, Matrix.mul_assoc, hprojV, Matrix.mul_zero]

/-- Symmetry of the repaired scaled LPS operator whenever $\mat{W} \mat{\Lambda}$ is symmetric. -/
theorem scaledLpsOperator_transpose {N NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) {W Λ : Matrix (Fin N) (Fin N) ℝ}
    (hWL : (W * Λ)ᵀ = W * Λ) :
    (scaledLpsOperator V W Λ)ᵀ = scaledLpsOperator V W Λ := by
  calc (scaledLpsOperator V W Λ)ᵀ
      = ((1 - V * Vᵀ * W)ᵀ * (W * Λ) * (1 - V * Vᵀ * W))ᵀ := by
        simp only [scaledLpsOperator, Matrix.mul_assoc]
    _ = (1 - V * Vᵀ * W)ᵀ * (W * Λ)ᵀ * (1 - V * Vᵀ * W) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = scaledLpsOperator V W Λ := by
        rw [hWL]
        simp only [scaledLpsOperator, Matrix.mul_assoc]

/-- Conservation of the repaired scaled LPS operator: $\bm{1}^T \mat{P}_{\mathrm{scaled}} = \bm{0}$
when $\bm{1} = \mat{V}\bm{c}$ and $(\mat{W}\mat{\Lambda})^T = \mat{W}\mat{\Lambda}$. -/
theorem one_vecMul_scaledLpsOperator_eq_zero {N NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {W Λ : Matrix (Fin N) (Fin N) ℝ}
    (hWL : (W * Λ)ᵀ = W * Λ) (horth : massMatrix V W = 1)
    {c : Fin NP → ℝ} (hc : V *ᵥ c = fun _ ↦ (1 : ℝ)) :
    (fun _ : Fin N ↦ (1 : ℝ)) ᵥ* scaledLpsOperator V W Λ = 0 := by
  have h1 : scaledLpsOperator V W Λ *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
    rw [← hc, Matrix.mulVec_mulVec, scaledLpsOperator_mul_V_eq_zero horth, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_transpose, scaledLpsOperator_transpose V hWL, h1]

/-- Energy/entropy stability of the repaired scaled LPS operator for positive diagonal weights
$w_i \ge 0$ and scaling $\lambda_i \ge 0$. -/
theorem dotProduct_scaledLpsOperator_nonneg {N NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) {w lam : Fin N → ℝ}
    (hw : ∀ i : Fin N, 0 ≤ w i) (hlam : ∀ i : Fin N, 0 ≤ lam i)
    (u : Fin N → ℝ) :
    0 ≤ u ⬝ᵥ (scaledLpsOperator V (weightDiag w) (weightDiag lam) *ᵥ u) := by
  set E := 1 - V * Vᵀ * weightDiag w
  have h1 : scaledLpsOperator V (weightDiag w) (weightDiag lam) *ᵥ u =
      Eᵀ *ᵥ ((weightDiag w * weightDiag lam) *ᵥ (E *ᵥ u)) := by
    simp only [scaledLpsOperator, E, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, weightDiag_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hterm : (E *ᵥ u) i * (w i * lam i * (E *ᵥ u) i) = (w i * lam i) * ((E *ᵥ u) i) ^ 2 := by
    ring
  rw [hterm]
  exact mul_nonneg (mul_nonneg (hw i) (hlam i)) (sq_nonneg _)

/-- **Counterexample to Equation `\label{eq:lps_scaled}` (`\label{rmk:lps_scaling}`)**:
On the 2-point degree-$P=0$ quadrature $w = (1/3, 2/3)$ with orthonormal constant basis
$\mat{V} = [1, 1]^T$ ($\mat{V}^T \mat{W} \mat{V} = 1$) and $\mat{\Lambda} = \mat{I}_2$, the
formula `\label{eq:lps_scaled}` (`paperTypoScaledLpsOperator`) fails polynomial exactness
($\mat{P} \mat{V} \neq \mat{0}$) and fails symmetry ($\mat{P}^T \neq \mat{P}$). -/
theorem paperTypoScaledLpsOperator_counterexample :
    let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let V : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    (∀ i : Fin 2, 0 < w i) ∧
      massMatrix V (weightDiag w) = 1 ∧
      paperTypoScaledLpsOperator V (weightDiag w) 1 * V ≠ 0 ∧
      (paperTypoScaledLpsOperator V (weightDiag w) 1)ᵀ ≠
        paperTypoScaledLpsOperator V (weightDiag w) 1 := by
  intro w V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [w]
  · ext i j
    fin_cases i; fin_cases j
    norm_num [w, V, massMatrix_def, weightDiag_def, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp [w, V, paperTypoScaledLpsOperator, weightDiag_def, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Function.swap] at h00
    norm_num at h00
  · intro hsym
    have h01 := congrFun (congrFun hsym 0) 1
    simp [w, V, paperTypoScaledLpsOperator, weightDiag_def, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Function.swap] at h01
    norm_num at h01

end ScaledLPS

/-! ### 4. Upwind SBP Operators (`\label{sec:analysis}` §3.3 Remark) -/

section UpwindSBP

/-- Positive upwind SBP derivative operator
$\mat{D}_{x_d}^{(+)} = \mat{W}^{-1}(\mat{Q}_{x_d} + \mat{P})$
(Remark following `\label{rmk:lps_scaling}`, Mattsson 2017). -/
noncomputable def upwindSbpPlus {N NP : ℕ}
    (V V_x : Matrix (Fin N) (Fin NP) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  W⁻¹ * (mcStiffness W (mcOperator V V_x W) + lpsOperator V W)

/-- Negative upwind SBP derivative operator
$\mat{D}_{x_d}^{(-)} = \mat{W}^{-1}(\mat{Q}_{x_d} - \mat{P})$. -/
noncomputable def upwindSbpMinus {N NP : ℕ}
    (V V_x : Matrix (Fin N) (Fin NP) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  W⁻¹ * (mcStiffness W (mcOperator V V_x W) - lpsOperator V W)

/-- Both upwind SBP operators differentiate polynomials in $\mathbb{P}^P(\Omega)$ exactly:
$\mat{D}_{x_d}^{(+)} \mat{V} = \mat{V}_{x_d}$. -/
theorem upwindSbpPlus_mul_V {N NP : ℕ}
    {V V_x : Matrix (Fin N) (Fin NP) ℝ} {w : Fin N → ℝ}
    (hw : ∀ i : Fin N, w i ≠ 0) (horth : massMatrix V (weightDiag w) = 1) :
    upwindSbpPlus V V_x (weightDiag w) * V = V_x := by
  set W := weightDiag w
  have hW_det : IsUnit W.det := isUnit_det_weightDiag_of_ne hw
  calc upwindSbpPlus V V_x W * V
      = W⁻¹ * ((mcStiffness W (mcOperator V V_x W)) * V + lpsOperator V W * V) := by
        rw [upwindSbpPlus, Matrix.mul_assoc, Matrix.add_mul]
    _ = W⁻¹ * (W * V_x * (Vᵀ * W * V) + 0) := by
        rw [lpsOperator_mul_V_eq_zero horth]
        simp only [mcStiffness_def, mcOperator_def, Matrix.mul_assoc]
    _ = (W⁻¹ * W) * V_x := by
        rw [← massMatrix_def, horth, Matrix.mul_one, add_zero]
        simp only [Matrix.mul_assoc]
    _ = V_x := by rw [Matrix.nonsing_inv_mul W hW_det, Matrix.one_mul]

/-- Negative upwind SBP polynomial exactness: $\mat{D}_{x_d}^{(-)} \mat{V} = \mat{V}_{x_d}$. -/
theorem upwindSbpMinus_mul_V {N NP : ℕ}
    {V V_x : Matrix (Fin N) (Fin NP) ℝ} {w : Fin N → ℝ}
    (hw : ∀ i : Fin N, w i ≠ 0) (horth : massMatrix V (weightDiag w) = 1) :
    upwindSbpMinus V V_x (weightDiag w) * V = V_x := by
  set W := weightDiag w
  have hW_det : IsUnit W.det := isUnit_det_weightDiag_of_ne hw
  calc upwindSbpMinus V V_x W * V
      = W⁻¹ * ((mcStiffness W (mcOperator V V_x W)) * V - lpsOperator V W * V) := by
        rw [upwindSbpMinus, Matrix.mul_assoc, Matrix.sub_mul]
    _ = W⁻¹ * (W * V_x * (Vᵀ * W * V) - 0) := by
        rw [lpsOperator_mul_V_eq_zero horth]
        simp only [mcStiffness_def, mcOperator_def, Matrix.mul_assoc]
    _ = (W⁻¹ * W) * V_x := by
        rw [← massMatrix_def, horth, Matrix.mul_one, sub_zero]
        simp only [Matrix.mul_assoc]
    _ = V_x := by rw [Matrix.nonsing_inv_mul W hW_det, Matrix.one_mul]

/-- **Upwind SBP summation-by-parts boundary identity**:
$\mat{Q}_{x_d}^{(+)} + (\mat{Q}_{x_d}^{(-)})^T = \mat{E}_{x_d}$, so
$\mat{V}^T (\mat{W}\mat{D}_{x_d}^{(+)} + (\mat{W}\mat{D}_{x_d}^{(-)})^T)\mat{V} = \mat{B}_{x_d}$. -/
theorem upwindSbp_boundary_accuracy {N NP : ℕ}
    {V V_x : Matrix (Fin N) (Fin NP) ℝ} {w : Fin N → ℝ} {B_x : Matrix (Fin NP) (Fin NP) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hboundary : Vᵀ * weightDiag w * V_x + V_xᵀ * weightDiag w * V = B_x) :
    Vᵀ * (weightDiag w * upwindSbpPlus V V_x (weightDiag w) +
      (weightDiag w * upwindSbpMinus V V_x (weightDiag w))ᵀ) * V = B_x := by
  set W := weightDiag w
  have hW_det : IsUnit W.det := isUnit_det_weightDiag_of_ne fun i ↦ (hw i).ne'
  have hWT : Wᵀ = W := Matrix.diagonal_transpose w
  have hQp : W * upwindSbpPlus V V_x W = mcStiffness W (mcOperator V V_x W) + lpsOperator V W := by
    simp only [upwindSbpPlus, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul]
  have hQm : W * upwindSbpMinus V V_x W = mcStiffness W (mcOperator V V_x W) - lpsOperator V W := by
    simp only [upwindSbpMinus, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul]
  rw [hQp, hQm, Matrix.transpose_sub, lpsOperator_transpose V hWT]
  have hsum : (mcStiffness W (mcOperator V V_x W) + lpsOperator V W) +
      ((mcStiffness W (mcOperator V V_x W))ᵀ - lpsOperator V W) =
      mcStiffness W (mcOperator V V_x W) + (mcStiffness W (mcOperator V V_x W))ᵀ := by abel
  rw [hsum]
  exact (mcOperator_isDiagonalNormSBP hw horth hboundary).boundary_accuracy

/-- **Upwind SBP dissipative jump**:
$\bm{u} \cdot ((\mat{W}\mat{D}_{x_d}^{(+)} - \mat{W}\mat{D}_{x_d}^{(-)})\bm{u}) =
2 \, \bm{u} \cdot (\mat{P}\bm{u}) \ge 0$. -/
theorem upwindSbp_dissipation_nonneg {N NP : ℕ}
    (V V_x : Matrix (Fin N) (Fin NP) ℝ) {w : Fin N → ℝ} (hw : ∀ i : Fin N, 0 < w i)
    (u : Fin N → ℝ) :
    0 ≤ u ⬝ᵥ ((weightDiag w * upwindSbpPlus V V_x (weightDiag w) -
      weightDiag w * upwindSbpMinus V V_x (weightDiag w)) *ᵥ u) := by
  set W := weightDiag w
  have hW_det : IsUnit W.det := isUnit_det_weightDiag_of_ne fun i ↦ (hw i).ne'
  have hdiff : W * upwindSbpPlus V V_x W - W * upwindSbpMinus V V_x W =
      lpsOperator V W + lpsOperator V W := by
    simp only [upwindSbpPlus, upwindSbpMinus, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul]
    abel
  rw [hdiff, Matrix.add_mulVec, dotProduct_add]
  have hnonneg := dotProduct_lpsOperator_nonneg V (fun i ↦ (hw i).le) u
  linarith

end UpwindSBP

end Papers.arxiv_2605_27327
