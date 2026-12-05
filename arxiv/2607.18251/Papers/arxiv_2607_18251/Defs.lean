module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Domoshnitsky, Oleg Kupervasser,
   Anatoly Polonsky, "Integro-differential equations in angular stabilization of drone motion by
   distributed feedback control", arXiv:2607.18251 (v1), https://arxiv.org/abs/2607.18251.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_18251/README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Auxiliary ODE Matrices, and Exponential Stability Bridges

Core definitions and Routh–Hurwitz / exponential-stability bridges for the formalization of
Domoshnitsky, Kupervasser, and Polonsky, *"Integro-differential equations in angular stabilization
of drone motion by distributed feedback control"* (`arXiv:2607.18251v1`).

## Main declarations

- `Papers.arxiv_2607_18251.IsExpDecaying`: exponential decay of a trajectory `y : ℝ → E` on
  `[0, ∞)`.
- `Papers.arxiv_2607_18251.IsGloballyExpStable`: global exponential stability of a finite
  autonomous linear ODE `y'(t) = M *ᵥ y(t)`.
- `Papers.arxiv_2607_18251.isGloballyExpStable_iff_isHurwitzStable`: equivalence between global
  exponential stability of `y'(t) = M *ᵥ y(t)` and Hurwitz stability `M.IsHurwitzStable`.
- `Papers.arxiv_2607_18251.bounded_of_hasDerivAt_add_of_isHurwitzStable`: Bohl–Perron / Duhamel
  boundedness on `[0, ∞)` for forced linear ODEs `y'(t) = M *ᵥ y(t) + g(t)` when `M` is Hurwitz
  stable and `g` is continuous and bounded.
- `Papers.arxiv_2607_18251.system44Matrix`, `Papers.arxiv_2607_18251.system49Matrix`,
  `Papers.arxiv_2607_18251.system411Matrix`, `Papers.arxiv_2607_18251.system54Matrix`:
  coefficient matrices for the auxiliary 3D and 4D ODE systems in Sections 4 and 5, together with
  their characteristic polynomials and Routh–Hurwitz stability equivalences.

## Source correspondence

- Equations (4.4), (4.9), (4.11), and (5.4) in `drone_stability.tex`.
- Bohl–Perron boundedness principle for system (5.3)–(5.4) in Section 5 (`drone_stability.tex`,
  lines 1192–1206).

## Formalization Notes

None in this foundational definitions module; see `README.md#formalization-notes` for
discrepancies identified in Sections 4.2 and 4.3.
-/

@[expose] public section

namespace Papers.arxiv_2607_18251

open Matrix Polynomial

/-! ### 1. Exponential Decay and Global Exponential Stability of Linear ODEs -/

/-- A trajectory `y : ℝ → E` decays exponentially on `[0, ∞)` if there exist constants `C > 0`
and `ω > 0` such that `‖y t‖ ≤ C * Real.exp (-ω * t)` for all `t ≥ 0`. -/
def IsExpDecaying {E : Type*} [Norm E] (y : ℝ → E) : Prop :=
  ∃ C ω : ℝ, 0 < C ∧ 0 < ω ∧ ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ C * Real.exp (-ω * t)

theorem isExpDecaying_def {E : Type*} [Norm E] (y : ℝ → E) :
    IsExpDecaying y =
      (∃ C ω : ℝ, 0 < C ∧ 0 < ω ∧ ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ C * Real.exp (-ω * t)) :=
  rfl

@[simp]
theorem isExpDecaying_iff {E : Type*} [Norm E] {y : ℝ → E} :
    IsExpDecaying y ↔
      ∃ C ω : ℝ, 0 < C ∧ 0 < ω ∧ ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ C * Real.exp (-ω * t) :=
  Iff.rfl

/-- Global exponential stability of the autonomous linear system `y'(t) = M *ᵥ y(t)` on
`Fin d → ℝ`: there exist uniform constants `K > 0` and `ω > 0` such that every global solution
`y` satisfies `‖y t‖ ≤ K * Real.exp (-ω * t) * ‖y 0‖` for all `t ≥ 0`. -/
def IsGloballyExpStable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ K ω : ℝ, 0 < K ∧ 0 < ω ∧
    ∀ y : ℝ → (Fin d → ℝ), (∀ t : ℝ, HasDerivAt y (M *ᵥ y t) t) →
      ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ K * Real.exp (-ω * t) * ‖y 0‖

theorem isGloballyExpStable_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    IsGloballyExpStable M =
      (∃ K ω : ℝ, 0 < K ∧ 0 < ω ∧
        ∀ y : ℝ → (Fin d → ℝ), (∀ t : ℝ, HasDerivAt y (M *ᵥ y t) t) →
          ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ K * Real.exp (-ω * t) * ‖y 0‖) :=
  rfl

@[simp]
theorem isGloballyExpStable_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    IsGloballyExpStable M ↔
      ∃ K ω : ℝ, 0 < K ∧ 0 < ω ∧
        ∀ y : ℝ → (Fin d → ℝ), (∀ t : ℝ, HasDerivAt y (M *ᵥ y t) t) →
          ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ K * Real.exp (-ω * t) * ‖y 0‖ :=
  Iff.rfl

/-- If `M` is Hurwitz stable, then `y'(t) = M *ᵥ y(t)` is globally exponentially stable. -/
theorem isGloballyExpStable_of_isHurwitzStable {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHurwitzStable) : IsGloballyExpStable M := by
  let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  have hA : A.IsHurwitzStable := (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff M).2 hM
  obtain ⟨K, ω, hK, hω, hdec⟩ := hA.exists_exp_decay
  refine ⟨K, ω, hK, hω, fun y hy t ht ↦ ?_⟩
  have hsol : ODE.IsLinearSol A 0 y := ODE.isLinearSol_iff.2 fun s ↦ by
    simpa only [A, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.zero_apply, add_zero]
      using hy s
  have heq : y t = NormedSpace.exp (t • A) (y 0) := by
    simpa only [sub_zero] using ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  rw [heq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hdec t ht) (norm_nonneg _))

/-- Every global solution of a Hurwitz-stable autonomous system `y'(t) = M *ᵥ y(t)` decays
exponentially on `[0, ∞)`. -/
theorem isExpDecaying_of_isHurwitzStable {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHurwitzStable) {y : ℝ → (Fin d → ℝ)} (hy : ∀ t : ℝ, HasDerivAt y (M *ᵥ y t) t) :
    IsExpDecaying y := by
  obtain ⟨K, ω, hK, hω, hbound⟩ := isGloballyExpStable_of_isHurwitzStable hM
  refine ⟨K * (‖y 0‖ + 1), ω, by positivity, hω, fun t ht ↦ ?_⟩
  have h1 : ‖y t‖ ≤ K * Real.exp (-ω * t) * ‖y 0‖ := hbound y hy t ht
  have h2 : K * Real.exp (-ω * t) * ‖y 0‖ ≤ K * (‖y 0‖ + 1) * Real.exp (-ω * t) := by
    have hexp : 0 < Real.exp (-ω * t) := Real.exp_pos _
    nlinarith
  exact h1.trans h2

/-- If `y'(t) = M *ᵥ y(t)` is globally exponentially stable, then `M` is Hurwitz stable. -/
theorem isHurwitzStable_of_isGloballyExpStable {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hstab : IsGloballyExpStable M) : M.IsHurwitzStable := by
  obtain ⟨K, ω, hK, hω, hdecay⟩ := hstab
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let u : Fin d → ℝ := fun i ↦ (v i).re
  let w : Fin d → ℝ := fun i ↦ (v i).im
  have hMu : M *ᵥ u = z.re • u - z.im • w := by
    ext i
    simpa [u, w, mulVec, dotProduct] using congrArg Complex.re (congrFun hmv i)
  have hMw : M *ᵥ w = z.im • u + z.re • w := by
    ext i
    simpa [u, w, mulVec, dotProduct, add_comm] using congrArg Complex.im (congrFun hmv i)
  let sol (a b : Fin d → ℝ) : ℝ → Fin d → ℝ := fun t ↦
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b)
  have hsol (a b : Fin d → ℝ) (ha : M *ᵥ a = z.re • a - z.im • b)
      (hb : M *ᵥ b = z.im • a + z.re • b) (s : ℝ) : HasDerivAt (sol a b) (M *ᵥ sol a b s) s := by
    have de := (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul z.re)
    have dc := (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul z.im)
    have ds := (Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul z.im)
    refine (de.smul ((dc.smul_const a).sub (ds.smul_const b))).congr_deriv ?_
    dsimp only [sol]
    rw [mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, ha, hb]
    ext i
    simp only [Function.comp_def, id_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have huw_pos : 0 < ‖u‖ + ‖w‖ := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg w]) (norm_nonneg u))
    have hw0 : w = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg u]) (norm_nonneg w))
    exact hv (funext fun i ↦ Complex.ext (congrFun hu0 i) (congrFun hw0 i))
  by_contra hge
  push Not at hge
  have hpos : 0 < z.re + ω := by linarith
  set t : ℝ := (2 * K) / (z.re + ω)
  have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have h1 : ‖sol u w t‖ ≤ K * Real.exp (-ω * t) * ‖u‖ := by
    simpa [sol] using hdecay (sol u w) (hsol u w hMu hMw) t ht
  have h2 : ‖sol w (-u) t‖ ≤ K * Real.exp (-ω * t) * ‖w‖ := by
    simpa [sol] using hdecay (sol w (-u))
      (hsol w (-u) (by simp [hMw, sub_neg_eq_add, add_comm])
        (by rw [mulVec_neg, hMu, smul_neg]; abel)) t ht
  have hcomb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x : Fin d → ℝ)
      (hx : a • sol u w t + b • sol w (-u) t = Real.exp (z.re * t) • x) :
      Real.exp (z.re * t) * ‖x‖ ≤ K * Real.exp (-ω * t) * (‖u‖ + ‖w‖) := by
    calc
      Real.exp (z.re * t) * ‖x‖ = ‖a • sol u w t + b • sol w (-u) t‖ := by
        rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ |a| * ‖sol u w t‖ + |b| * ‖sol w (-u) t‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_add_le (a • sol u w t) (b • sol w (-u) t)
      _ ≤ 1 * ‖sol u w t‖ + 1 * ‖sol w (-u) t‖ := by gcongr
      _ ≤ K * Real.exp (-ω * t) * (‖u‖ + ‖w‖) := by linarith
  have hnu := hcomb (Real.cos (z.im * t)) (Real.sin (z.im * t))
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) u (by
      ext i
      simp only [sol, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * u i * Real.cos_sq_add_sin_sq (z.im * t))
  have hnw := hcomb (-Real.sin (z.im * t)) (Real.cos (z.im * t))
    (by simpa using Real.abs_sin_le_one _) (Real.abs_cos_le_one _) w (by
      ext i
      simp only [sol, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * w i * Real.cos_sq_add_sin_sq (z.im * t))
  have hdiv : Real.exp (z.re * t) ≤ 2 * K * Real.exp (-ω * t) :=
    le_of_mul_le_mul_right (by linarith : Real.exp (z.re * t) * (‖u‖ + ‖w‖) ≤
      2 * K * Real.exp (-ω * t) * (‖u‖ + ‖w‖)) huw_pos
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (ω * t)).le
  rw [← Real.exp_add, show z.re * t + ω * t = (z.re + ω) * t by ring, mul_div_cancel₀ _ hpos.ne',
    mul_assoc, ← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp (2 * K)]

/-- Equivalence between global exponential stability of `y'(t) = M *ᵥ y(t)` and Hurwitz stability
of the coefficient matrix `M`. -/
theorem isGloballyExpStable_iff_isHurwitzStable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    IsGloballyExpStable M ↔ M.IsHurwitzStable :=
  ⟨isHurwitzStable_of_isGloballyExpStable, isGloballyExpStable_of_isHurwitzStable⟩

/-- **Bohl–Perron / Duhamel boundedness**: if `M` is Hurwitz stable and `g : ℝ → (Fin d → ℝ)` is
continuous and bounded on `ℝ`, then every solution `y` of the inhomogeneous linear ODE
`y'(t) = M *ᵥ y(t) + g(t)` is bounded on `[0, ∞)`. -/
theorem bounded_of_hasDerivAt_add_of_isHurwitzStable {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHurwitzStable) {g y : ℝ → (Fin d → ℝ)} (hg_cont : Continuous g)
    (hg_bdd : Bornology.IsBounded (Set.range g))
    (hy : ∀ t : ℝ, HasDerivAt y (M *ᵥ y t + g t) t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ B := by
  let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  have hA : A.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff M).2 hM
  obtain ⟨x_p, ⟨hx_p_sol, hx_p_bdd⟩, _⟩ :=
    ODE.existsUnique_bdd_isLinearSol_of_isSpectrallyHyperbolic
      hA.isSpectrallyHyperbolic hg_cont hg_bdd
  obtain ⟨B₀, hB₀⟩ := hx_p_bdd.exists_norm_le
  obtain ⟨K, ω, hK, hω, hhom⟩ := isGloballyExpStable_of_isHurwitzStable hM
  let z : ℝ → (Fin d → ℝ) := fun t ↦ y t - x_p t
  have hz_sol : ∀ t : ℝ, HasDerivAt z (M *ᵥ z t) t := fun t ↦ by
    have h1 := hy t
    have h2 : HasDerivAt x_p (M *ᵥ x_p t + g t) t := by
      simpa only [A, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] using
        ODE.isLinearSol_iff.1 hx_p_sol t
    refine (h1.sub h2).congr_deriv ?_
    rw [mulVec_sub]
    abel
  refine ⟨max B₀ 0 + K * ‖z 0‖, by positivity, fun t ht ↦ ?_⟩
  have hzt : ‖z t‖ ≤ K * Real.exp (-ω * t) * ‖z 0‖ := hhom z hz_sol t ht
  have hexp_le : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hzt' : ‖z t‖ ≤ K * ‖z 0‖ := by
    calc
      ‖z t‖ ≤ K * Real.exp (-ω * t) * ‖z 0‖ := hzt
      _ ≤ K * 1 * ‖z 0‖ := by gcongr
      _ = K * ‖z 0‖ := by ring
  have hxpt : ‖x_p t‖ ≤ max B₀ 0 := (hB₀ (x_p t) ⟨t, rfl⟩).trans (le_max_left B₀ 0)
  calc
    ‖y t‖ = ‖x_p t + z t‖ := by simp [z]
    _ ≤ ‖x_p t‖ + ‖z t‖ := norm_add_le _ _
    _ ≤ max B₀ 0 + K * ‖z 0‖ := add_le_add hxpt hzt'

/-! ### 2. Coefficient Matrices for the Auxiliary ODE Systems (Sections 4 and 5) -/

/-- `3 × 3` state-space matrix for system (4.4):
`x'' + γ₁ x' + γ₂ x = y`, `y' = -α y + β x`, in state `(x, x', y)`. -/
def system44Matrix (γ₁ γ₂ α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -γ₂
    | 1, 1 => -γ₁
    | 1, 2 => 1
    | 2, 0 => β
    | 2, 2 => -α
    | _, _ => 0

theorem system44Matrix_def (γ₁ γ₂ α β : ℝ) :
    system44Matrix γ₁ γ₂ α β =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1
        | 1, 0 => -γ₂
        | 1, 1 => -γ₁
        | 1, 2 => 1
        | 2, 0 => β
        | 2, 2 => -α
        | _, _ => 0 :=
  rfl

@[simp]
theorem system44Matrix_apply (γ₁ γ₂ α β : ℝ) (i j : Fin 3) :
    system44Matrix γ₁ γ₂ α β i j =
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -γ₂
      | 1, 1 => -γ₁
      | 1, 2 => 1
      | 2, 0 => β
      | 2, 2 => -α
      | _, _ => 0 :=
  rfl

/-- Characteristic polynomial of `system44Matrix γ₁ γ₂ α β` (Section 4.1, eq. 4.4):
`λ³ + (γ₁ + α) λ² + (α γ₁ + γ₂) λ + (α γ₂ - β)`. -/
theorem charpoly_system44Matrix (γ₁ γ₂ α β : ℝ) :
    (system44Matrix γ₁ γ₂ α β).charpoly =
      X ^ 3 + C (γ₁ + α) * X ^ 2 + C (α * γ₁ + γ₂) * X + C (α * γ₂ - β) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [system44Matrix_apply, map_zero, map_one, map_neg, map_add, map_sub, map_mul]
  ring

/-- Routh–Hurwitz criterion (4.5) for `system44Matrix γ₁ γ₂ α β`. -/
theorem isHurwitzStable_system44Matrix_iff (γ₁ γ₂ α β : ℝ) :
    (system44Matrix γ₁ γ₂ α β).IsHurwitzStable ↔
      0 < γ₁ + α ∧ 0 < α * γ₁ + γ₂ ∧ 0 < α * γ₂ - β ∧
        α * γ₂ - β < (γ₁ + α) * (α * γ₁ + γ₂) :=
  Matrix.isHurwitzStable_fin_three_iff_of_charpoly (charpoly_system44Matrix γ₁ γ₂ α β)

/-- `3 × 3` state-space matrix for system (4.9):
`x'' + γ₁ x' + γ₂ x = y`, `y' = -α y + β x'`, in state `(x, x', y)`. -/
def system49Matrix (γ₁ γ₂ α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -γ₂
    | 1, 1 => -γ₁
    | 1, 2 => 1
    | 2, 1 => β
    | 2, 2 => -α
    | _, _ => 0

theorem system49Matrix_def (γ₁ γ₂ α β : ℝ) :
    system49Matrix γ₁ γ₂ α β =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1
        | 1, 0 => -γ₂
        | 1, 1 => -γ₁
        | 1, 2 => 1
        | 2, 1 => β
        | 2, 2 => -α
        | _, _ => 0 :=
  rfl

@[simp]
theorem system49Matrix_apply (γ₁ γ₂ α β : ℝ) (i j : Fin 3) :
    system49Matrix γ₁ γ₂ α β i j =
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -γ₂
      | 1, 1 => -γ₁
      | 1, 2 => 1
      | 2, 1 => β
      | 2, 2 => -α
      | _, _ => 0 :=
  rfl

/-- Characteristic polynomial of `system49Matrix γ₁ γ₂ α β` (Section 4.2, eq. 4.9):
`λ³ + (γ₁ + α) λ² + (α γ₁ + γ₂ - β) λ + α γ₂`. -/
theorem charpoly_system49Matrix (γ₁ γ₂ α β : ℝ) :
    (system49Matrix γ₁ γ₂ α β).charpoly =
      X ^ 3 + C (γ₁ + α) * X ^ 2 + C (α * γ₁ + γ₂ - β) * X + C (α * γ₂) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [system49Matrix_apply, map_zero, map_one, map_neg, map_add, map_sub, map_mul]
  ring

/-- Routh–Hurwitz criterion (4.10) for `system49Matrix γ₁ γ₂ α β`. -/
theorem isHurwitzStable_system49Matrix_iff (γ₁ γ₂ α β : ℝ) :
    (system49Matrix γ₁ γ₂ α β).IsHurwitzStable ↔
      0 < γ₁ + α ∧ 0 < α * γ₁ + γ₂ - β ∧ 0 < α * γ₂ ∧
        α * γ₂ < (γ₁ + α) * (α * γ₁ + γ₂ - β) :=
  Matrix.isHurwitzStable_fin_three_iff_of_charpoly (charpoly_system49Matrix γ₁ γ₂ α β)

/-- `4 × 4` state-space matrix for system (4.11):
`x'' + γ₁ x' + γ₂ x = y₁ + y₂`, `y₁' = -α₁ y₁ + β₁ x`, `y₂' = -α₂ y₂ + β₂ x`, in state
`(x, x', y₁, y₂)`. -/
def system411Matrix (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -γ₂
    | 1, 1 => -γ₁
    | 1, 2 => 1
    | 1, 3 => 1
    | 2, 0 => β₁
    | 2, 2 => -α₁
    | 3, 0 => β₂
    | 3, 3 => -α₂
    | _, _ => 0

theorem system411Matrix_def (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) :
    system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1
        | 1, 0 => -γ₂
        | 1, 1 => -γ₁
        | 1, 2 => 1
        | 1, 3 => 1
        | 2, 0 => β₁
        | 2, 2 => -α₁
        | 3, 0 => β₂
        | 3, 3 => -α₂
        | _, _ => 0 :=
  rfl

@[simp]
theorem system411Matrix_apply (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) (i j : Fin 4) :
    system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂ i j =
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -γ₂
      | 1, 1 => -γ₁
      | 1, 2 => 1
      | 1, 3 => 1
      | 2, 0 => β₁
      | 2, 2 => -α₁
      | 3, 0 => β₂
      | 3, 3 => -α₂
      | _, _ => 0 :=
  rfl

/-- Characteristic polynomial of `system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂` (Section 4.3, eq. 4.11). -/
theorem charpoly_system411Matrix (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) :
    (system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).charpoly =
      X ^ 4 + C (γ₁ + α₁ + α₂) * X ^ 3 +
        C (α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂) * X ^ 2 +
        C (α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - β₂ - β₁) * X +
        C (α₁ * α₂ * γ₂ - α₂ * β₁ - α₁ * β₂) := by
  rw [Matrix.charpoly_fin_four_eq, Matrix.trace_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [system411Matrix_apply, map_zero, map_one, map_neg, map_add, map_sub, map_mul]
  ring

/-- Quartic Routh–Hurwitz criterion (4.12) for `system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂`. -/
theorem isHurwitzStable_system411Matrix_iff (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) :
    (system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).IsHurwitzStable ↔
      0 < γ₁ + α₁ + α₂ ∧
      0 < α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂ ∧
      0 < α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - β₂ - β₁ ∧
      0 < α₁ * α₂ * γ₂ - α₂ * β₁ - α₁ * β₂ ∧
      α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - β₂ - β₁ <
        (γ₁ + α₁ + α₂) * (α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂) ∧
      (α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - β₂ - β₁) ^ 2 +
        (γ₁ + α₁ + α₂) ^ 2 * (α₁ * α₂ * γ₂ - α₂ * β₁ - α₁ * β₂) <
        (γ₁ + α₁ + α₂) * (α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂) *
          (α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - β₂ - β₁) :=
  Matrix.isHurwitzStable_fin_four_iff_of_charpoly
    (charpoly_system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂)

/-- `4 × 4` state-space matrix for the drone stabilization system (5.4):
`x'' + γ₁ x' + γ₂ x = y₁ + y₂`, `y₁' = β₁ x`, `y₂' = -α₂ y₂ + β₂ x`, in state
`(x, x', y₁, y₂)` (the specialization `α₁ = 0` of `system411Matrix`). -/
def system54Matrix (γ₁ γ₂ α₂ β₁ β₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  system411Matrix γ₁ γ₂ 0 α₂ β₁ β₂

theorem system54Matrix_def (γ₁ γ₂ α₂ β₁ β₂ : ℝ) :
    system54Matrix γ₁ γ₂ α₂ β₁ β₂ = system411Matrix γ₁ γ₂ 0 α₂ β₁ β₂ :=
  rfl

@[simp]
theorem system54Matrix_apply (γ₁ γ₂ α₂ β₁ β₂ : ℝ) (i j : Fin 4) :
    system54Matrix γ₁ γ₂ α₂ β₁ β₂ i j = system411Matrix γ₁ γ₂ 0 α₂ β₁ β₂ i j :=
  rfl

/-- Characteristic polynomial of `system54Matrix γ₁ γ₂ α₂ β₁ β₂` (Section 5, eq. 5.4). -/
theorem charpoly_system54Matrix (γ₁ γ₂ α₂ β₁ β₂ : ℝ) :
    (system54Matrix γ₁ γ₂ α₂ β₁ β₂).charpoly =
      X ^ 4 + C (γ₁ + α₂) * X ^ 3 + C (γ₁ * α₂ + γ₂) * X ^ 2 +
        C (α₂ * γ₂ - (β₁ + β₂)) * X + C (-α₂ * β₁) := by
  rw [system54Matrix_def, charpoly_system411Matrix]
  simp only [zero_add, zero_mul, add_zero, sub_zero, map_zero, RingHom.map_neg, neg_mul,
    map_add, map_sub]
  ring

/-- Quartic Routh–Hurwitz criterion (5.5) for `system54Matrix γ₁ γ₂ α₂ β₁ β₂`. -/
theorem isHurwitzStable_system54Matrix_iff (γ₁ γ₂ α₂ β₁ β₂ : ℝ) :
    (system54Matrix γ₁ γ₂ α₂ β₁ β₂).IsHurwitzStable ↔
      0 < γ₁ + α₂ ∧
      0 < γ₁ * α₂ + γ₂ ∧
      0 < α₂ * γ₂ - (β₁ + β₂) ∧
      0 < -α₂ * β₁ ∧
      α₂ * γ₂ - (β₁ + β₂) < (γ₁ + α₂) * (γ₁ * α₂ + γ₂) ∧
      (α₂ * γ₂ - (β₁ + β₂)) ^ 2 + (γ₁ + α₂) ^ 2 * (-α₂ * β₁) <
        (γ₁ + α₂) * (γ₁ * α₂ + γ₂) * (α₂ * γ₂ - (β₁ + β₂)) := by
  rw [system54Matrix_def, isHurwitzStable_system411Matrix_iff]
  simp only [zero_add, zero_mul, add_zero, sub_eq_add_neg]
  constructor <;> intro h <;>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2607_18251
