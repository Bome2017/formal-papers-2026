module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner,
"GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods",
arXiv:2610.15775 (2026-10-11), https://arxiv.org/abs/2610.15775. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_15775.EulerEquations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HEVI Nodal and Column Restriction/Lift Operators and Stage Reduction

Formalization of the nodal and column restriction/lift operators `P`, `L`, the approximate full
HEVI Jacobian `J = L * J^V * P`, the equivalence of the full stage linear system with the vertical
column solve and explicit lift, and the orthogonal horizontal/vertical momentum splitting, following
the projection subsection of Section 3.3 of Artiano,
Rueda-Ramírez, Knoth, Ranocha, and Gassner, *GPU-Accelerated Nested Schur-Complement Solvers for
Atmospheric Flow Simulations Using Horizontally-Explicit, Vertically-Implicit Schemes and
Discontinuous Galerkin Methods* (`arXiv:2610.15775`, `main.tex`).

## Main declarations

- `Papers.arxiv_2610_15775.nodalRestriction`, `Papers.arxiv_2610_15775.nodalLift`,
  `nodalLift_eq_transpose`, `nodalRestriction_mulVec`, `nodalLift_mulVec`,
  `nodalRestriction_mul_nodalLift`: nodal operators `P_k ∈ ℝ^{3 × 5}` and `L_k ∈ ℝ^{5 × 3}`
  satisfying `L_k = P_kᵀ` and `P_k L_k = I₃` for unit normal `ν`.
- `Papers.arxiv_2610_15775.columnRestriction`, `Papers.arxiv_2610_15775.columnLift`,
  `Papers.arxiv_2610_15775.heviApproxJacobian`, `columnRestriction_mulVec`,
  `columnLift_mulVec`, `columnRestriction_mul_columnLift`: column-wise operators `P`, `L` and
  approximate HEVI Jacobian `J = L J^V P` satisfying `P L = I`.
- `heviStageSolve_iff_vertical_lift`, `heviStageLift_momentum_orthogonal_split`: exact
  equivalence between `((γdt)⁻¹ I - L J^V P) K = B` and the vertical subsystem solve plus
  explicit orthogonal momentum lift.

## Source correspondence

- `main.tex`:
  - Section 3.3 (, lines 860–911):
    - : `nodalRestriction`, `nodalLift`, `nodalLift_eq_transpose`,
      `nodalRestriction_mulVec`, `nodalLift_mulVec`, `nodalRestriction_mul_nodalLift`,
      `columnRestriction`, `columnLift`, `columnRestriction_mul_columnLift`.
    - `J = L J^V P`, , :
      `heviApproxJacobian`, `heviStageSolve_iff_vertical_lift`,
      `heviStageLift_momentum_orthogonal_split`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_15775

/-! ### 1. Nodal Restriction and Lift Operators -/

section NodalProjection

/-- Nodal restriction matrix `P_k ∈ ℝ^{3 × 5}` mapping
`(ρ, ρv₀, ρv₁, ρv₂, ρθ)ᵀ` to `(ρ, ρθ, ν ⬝ᵥ ρv)ᵀ`. -/
def nodalRestriction (ν : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => 1
    | 1, 4 => 1
    | 2, 1 => ν 0
    | 2, 2 => ν 1
    | 2, 3 => ν 2
    | _, _ => 0

/-- Nodal lift matrix `L_k ∈ ℝ^{5 × 3}` mapping
`(ρ, ρθ, ρw̃)ᵀ` to `(ρ, ν₀ ρw̃, ν₁ ρw̃, ν₂ ρw̃, ρθ)ᵀ` (`L_k = P_kᵀ`). -/
def nodalLift (ν : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => 1
    | 4, 1 => 1
    | 1, 2 => ν 0
    | 2, 2 => ν 1
    | 3, 2 => ν 2
    | _, _ => 0

lemma nodalRestriction_def (ν : Fin 3 → ℝ) :
    nodalRestriction ν = Matrix.of fun r c ↦
      match r.1, c.1 with
      | 0, 0 => 1
      | 1, 4 => 1
      | 2, 1 => ν 0
      | 2, 2 => ν 1
      | 2, 3 => ν 2
      | _, _ => 0 := by rfl

lemma nodalLift_def (ν : Fin 3 → ℝ) :
    nodalLift ν = Matrix.of fun r c ↦
      match r.1, c.1 with
      | 0, 0 => 1
      | 4, 1 => 1
      | 1, 2 => ν 0
      | 2, 2 => ν 1
      | 3, 2 => ν 2
      | _, _ => 0 := by rfl

/-- The nodal lift is the exact transpose of the nodal restriction: `L_k = P_kᵀ`. -/
theorem nodalLift_eq_transpose (ν : Fin 3 → ℝ) : nodalLift ν = (nodalRestriction ν)ᵀ := by
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

/-- Action of `nodalRestriction ν` on any 5-component Euler state `u`: `(ρ, ρθ, ν ⬝ᵥ ρv)`. -/
theorem nodalRestriction_mulVec (ν : Fin 3 → ℝ) (u : Fin 5 → ℝ) :
    nodalRestriction ν *ᵥ u = ![stateDensity u, statePotTempDensity u, ν ⬝ᵥ stateMomentum u] := by
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three, nodalRestriction,
      stateDensity_def, statePotTempDensity_def, stateMomentum_def]

/-- Action of `nodalLift ν` on any 3-component vertical state `![ρ, ρθ, ρw̃]`. -/
theorem nodalLift_mulVec (ν : Fin 3 → ℝ) (uV : Fin 3 → ℝ) :
    nodalLift ν *ᵥ uV = mkEulerState (uV 0) (uV 2 • ν) (uV 1) := by
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, nodalLift]
  · simp [mul_comm]
  · simp [mul_comm]
  · simp [mul_comm]

/-- Whenever `ν` has unit Euclidean norm (`ν ⬝ᵥ ν = 1`), `P_k * L_k = I₃`. -/
theorem nodalRestriction_mul_nodalLift {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1) :
    nodalRestriction ν * nodalLift ν = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, nodalRestriction, nodalLift]
  simpa [dotProduct, Fin.sum_univ_three] using hν

end NodalProjection

/-! ### 2. Column Operators and HEVI Stage Reduction -/

section ColumnProjection

/-- Column restriction operator `P` mapping full column state `(e, k, c)` on
`Fin Nz × Fin (N + 1) × Fin 5` to vertical-ordered `(e, v, k)` on `Fin Nz × Fin 3 × Fin (N + 1)`.
-/
def columnRestriction (Nz N : ℕ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin (N + 1) × Fin 5) ℝ :=
  Matrix.of fun (e, v, k) (e', k', c) ↦
    if e = e' ∧ k = k' then nodalRestriction (ν e k) v c else 0

/-- Column lift operator `L` mapping vertical-ordered `(e, v, k)` back to `(e, k, c)`. -/
def columnLift (Nz N : ℕ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    Matrix (Fin Nz × Fin (N + 1) × Fin 5) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ :=
  Matrix.of fun (e, k, c) (e', v, k') ↦
    if e = e' ∧ k = k' then nodalLift (ν e k) c v else 0

/-- Approximate full-system HEVI Jacobian `J = L * J^V * P` on one column. -/
noncomputable def heviApproxJacobian (Nz N : ℕ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ)
    (JV : Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ) :
    Matrix (Fin Nz × Fin (N + 1) × Fin 5) (Fin Nz × Fin (N + 1) × Fin 5) ℝ :=
  columnLift Nz N ν * JV * columnRestriction Nz N ν

lemma heviApproxJacobian_def (Nz N : ℕ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ)
    (JV : Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ) :
    heviApproxJacobian Nz N ν JV = columnLift Nz N ν * JV * columnRestriction Nz N ν := by rfl

/-- Row-wise action of `columnRestriction`: restricts `(e, k)` slice by `nodalRestriction (ν e k)`.
-/
lemma columnRestriction_mulVec (Nz N : ℕ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ)
    (X : (Fin Nz × Fin (N + 1) × Fin 5) → ℝ) (e : Fin Nz) (v : Fin 3) (k : Fin (N + 1)) :
    (columnRestriction Nz N ν *ᵥ X) (e, v, k) =
      (nodalRestriction (ν e k) *ᵥ fun c ↦ X (e, k, c)) v := by
  simp only [Matrix.mulVec, dotProduct, columnRestriction, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp
    · intro k' _ hkk'
      simp [Ne.symm hkk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro e' _ hee'
    simp [Ne.symm hee']
  · intro he; exact absurd (Finset.mem_univ e) he

/-- Row-wise action of `columnLift`: lifts `(e, ·, k)` slice by `nodalLift (ν e k)`. -/
lemma columnLift_mulVec (Nz N : ℕ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ)
    (Y : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) (c : Fin 5) :
    (columnLift Nz N ν *ᵥ Y) (e, k, c) = (nodalLift (ν e k) *ᵥ fun v ↦ Y (e, v, k)) c := by
  simp only [Matrix.mulVec, dotProduct, columnLift, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hkk'
      simp [Ne.symm hkk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro e' _ hee'
    simp [Ne.symm hee']
  · intro he; exact absurd (Finset.mem_univ e) he

/-- Whenever `ν e k ⬝ᵥ ν e k = 1` at every node, `columnRestriction * columnLift = 1`. -/
theorem columnRestriction_mul_columnLift {Nz N : ℕ}
    {ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ} (hν : ∀ e k, ν e k ⬝ᵥ ν e k = 1) :
    columnRestriction Nz N ν * columnLift Nz N ν = 1 := by
  ext ⟨e, v, k⟩ ⟨e', v', k'⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · by_cases he : e = e' <;> by_cases hk : k = k'
      · subst he hk
        simp only [columnRestriction, columnLift, Matrix.of_apply, ↓reduceIte, Prod.mk.injEq,
          true_and, and_true]
        have hmul := congrFun (congrFun (nodalRestriction_mul_nodalLift (hν e k)) v) v'
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      · simp [columnRestriction, columnLift, he, hk]
      · simp [columnRestriction, columnLift, he, hk]
      · simp [columnRestriction, columnLift, he, hk]
    · intro m _ hm
      simp [columnRestriction, Ne.symm hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro e'' _ he''
    simp [columnRestriction, Ne.symm he'']
  · intro he; exact absurd (Finset.mem_univ e) he

/-- **Equivalence of the full HEVI stage solve with the vertical column solve and lift**:
whenever `P * L = 1` and `γdt ≠ 0`, `((γdt⁻¹) • 1 - L * J^V * P) *ᵥ K = B` holds iff
`K = γdt • B + L *ᵥ (K^V - γdt • (P *ᵥ B))` for `K^V = P *ᵥ K` solving
`((γdt⁻¹) • 1 - J^V) *ᵥ K^V = P *ᵥ B`. -/
theorem heviStageSolve_iff_vertical_lift {ιV ιF : Type*} [Fintype ιV] [Fintype ιF]
    [DecidableEq ιV] [DecidableEq ιF]
    {P : Matrix ιV ιF ℝ} {L : Matrix ιF ιV ℝ} (hPL : P * L = 1)
    {JV : Matrix ιV ιV ℝ} {γdt : ℝ} (hγdt : γdt ≠ 0) (B K : ιF → ℝ) :
    ((γdt⁻¹ • (1 : Matrix ιF ιF ℝ) - L * JV * P) *ᵥ K = B) ↔
      let KV := P *ᵥ K
      (γdt⁻¹ • (1 : Matrix ιV ιV ℝ) - JV) *ᵥ KV = P *ᵥ B ∧
        K = γdt • B + L *ᵥ (KV - γdt • (P *ᵥ B)) := by
  dsimp only
  have hPL_vec : ∀ w : ιV → ℝ, P *ᵥ (L *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, hPL, Matrix.one_mulVec]
  constructor
  · intro hK
    have hK' : γdt⁻¹ • K - L *ᵥ (JV *ᵥ (P *ᵥ K)) = B := by
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec] using hK
    have hK_eq : K = γdt • B + L *ᵥ (γdt • (JV *ᵥ (P *ᵥ K))) := by
      have hsub := congrArg (γdt • ·) hK'
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hγdt, one_smul, ← Matrix.mulVec_smul] at hsub
      exact eq_add_of_sub_eq hsub
    have hKV : (γdt⁻¹ • (1 : Matrix ιV ιV ℝ) - JV) *ᵥ (P *ᵥ K) = P *ᵥ B := by
      have hP := congrArg (P *ᵥ ·) hK'
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPL_vec] at hP
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hP
    have hJV_eq : JV *ᵥ (P *ᵥ K) = γdt⁻¹ • (P *ᵥ K) - P *ᵥ B := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hKV
      ext i
      have hi := congrFun hKV i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hlhs : γdt • (JV *ᵥ (P *ᵥ K)) = P *ᵥ K - γdt • (P *ᵥ B) := by
      rw [hJV_eq, smul_sub, smul_smul, mul_inv_cancel₀ hγdt, one_smul]
    refine ⟨hKV, ?_⟩
    simpa only [hlhs] using hK_eq
  · rintro ⟨hKV, hK_lift⟩
    have hJV_eq : γdt • (JV *ᵥ (P *ᵥ K)) = P *ᵥ K - γdt • (P *ᵥ B) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hKV
      have h1 : JV *ᵥ (P *ᵥ K) = γdt⁻¹ • (P *ᵥ K) - P *ᵥ B := by
        ext i
        have hi := congrFun hKV i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      rw [h1, smul_sub, smul_smul, mul_inv_cancel₀ hγdt, one_smul]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc]
    simp only [← Matrix.mulVec_mulVec]
    have hscale := congrArg (γdt⁻¹ • ·) hK_lift
    rw [smul_add, smul_smul, inv_mul_cancel₀ hγdt, one_smul, ← Matrix.mulVec_smul,
      ← hJV_eq, smul_smul, inv_mul_cancel₀ hγdt, one_smul] at hscale
    exact sub_eq_iff_eq_add.mpr hscale

/-- Column specialization of `heviStageSolve_iff_vertical_lift` for `heviApproxJacobian` under
unit-normal vectors `ν e k ⬝ᵥ ν e k = 1` and `γdt ≠ 0`. -/
theorem heviApproxJacobian_stageSolve_iff {Nz N : ℕ}
    {ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ} (hν : ∀ e k, ν e k ⬝ᵥ ν e k = 1)
    (JV : Matrix (Fin Nz × Fin 3 × Fin (N + 1)) (Fin Nz × Fin 3 × Fin (N + 1)) ℝ)
    {γdt : ℝ} (hγdt : γdt ≠ 0) (B K : (Fin Nz × Fin (N + 1) × Fin 5) → ℝ) :
    ((γdt⁻¹ • (1 : Matrix _ _ ℝ) - heviApproxJacobian Nz N ν JV) *ᵥ K = B) ↔
      let KV := columnRestriction Nz N ν *ᵥ K
      (γdt⁻¹ • (1 : Matrix _ _ ℝ) - JV) *ᵥ KV = columnRestriction Nz N ν *ᵥ B ∧
        K = γdt • B + columnLift Nz N ν *ᵥ (KV - γdt • (columnRestriction Nz N ν *ᵥ B)) :=
  heviStageSolve_iff_vertical_lift (columnRestriction_mul_columnLift hν) hγdt B K

/-- **Nodal orthogonal momentum splitting**: lifting `K^V` from `(B, ν)` copies
density `K^V e 0 k` and potential-temperature density `K^V e 1 k`, and replaces the vertical
Cartesian momentum component along `ν e k` by `K^V e 2 k • ν e k` while preserving the horizontal
orthogonal complement `γdt • (B_mom - (ν ⬝ᵥ B_mom) • ν)` explicitly. -/
theorem heviStageLift_momentum_orthogonal_split {Nz N : ℕ}
    (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ) (γdt : ℝ)
    (B : (Fin Nz × Fin (N + 1) × Fin 5) → ℝ)
    (KV : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ)
    (K : (Fin Nz × Fin (N + 1) × Fin 5) → ℝ)
    (hK : K = γdt • B + columnLift Nz N ν *ᵥ (KV - γdt • (columnRestriction Nz N ν *ᵥ B)))
    (e : Fin Nz) (k : Fin (N + 1)) :
    let Bk : Fin 5 → ℝ := fun c ↦ B (e, k, c)
    let Kk : Fin 5 → ℝ := fun c ↦ K (e, k, c)
    stateDensity Kk = KV (e, 0, k) ∧
      statePotTempDensity Kk = KV (e, 1, k) ∧
      stateMomentum Kk =
        γdt • ((1 - Matrix.vecMulVec (ν e k) (ν e k)) *ᵥ stateMomentum Bk) +
          KV (e, 2, k) • ν e k := by
  intro Bk Kk
  have hcoord : ∀ c : Fin 5, Kk c =
      γdt * Bk c + (nodalLift (ν e k) *ᵥ fun v ↦
        KV (e, v, k) - γdt * (nodalRestriction (ν e k) *ᵥ Bk) v) c := fun c ↦ by
    have := congrFun hK (e, k, c)
    simpa [Kk, Bk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, columnLift_mulVec,
      columnRestriction_mulVec] using this
  have hR : nodalRestriction (ν e k) *ᵥ Bk =
      ![stateDensity Bk, statePotTempDensity Bk, ν e k ⬝ᵥ stateMomentum Bk] :=
    nodalRestriction_mulVec (ν e k) Bk
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hcoord 0
    simp only [stateDensity_def, hR, nodalLift_mulVec, mkEulerState_zero,
      Matrix.cons_val_zero] at h0
    rw [stateDensity_def]
    linarith
  · have h4 := hcoord 4
    simp only [statePotTempDensity_def, hR, nodalLift_mulVec, mkEulerState_four,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h4
    rw [statePotTempDensity_def]
    linarith
  · ext i
    have hsm_k : stateMomentum Kk i = Kk ⟨i.1 + 1, by omega⟩ := by
      rw [stateMomentum_def]; fin_cases i <;> rfl
    have hsm_b : stateMomentum Bk i = Bk ⟨i.1 + 1, by omega⟩ := by
      rw [stateMomentum_def]; fin_cases i <;> rfl
    have hmk : ∀ (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ),
        mkEulerState a b d ⟨i.1 + 1, by omega⟩ = b i := fun a b d ↦ by
      rw [mkEulerState_def]; fin_cases i <;> rfl
    have hci := hcoord ⟨i.1 + 1, by omega⟩
    rw [hsm_k, hci, hR, nodalLift_mulVec, hmk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, Pi.sub_apply, hsm_b]
    fin_cases i <;> simp <;> ring

end ColumnProjection

end Papers.arxiv_2610_15775
