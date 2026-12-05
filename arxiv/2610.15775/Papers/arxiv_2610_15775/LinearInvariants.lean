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

public import Papers.arxiv_2610_15775.HEVILinearization
public import Papers.arxiv_2610_15775.HEVIProjection
public import Papers.arxiv_2610_15775.RosenbrockWSSP

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of Linear Invariants in HEVI Rosenbrock–W Schemes

Formalization of Appendix B (, lines 1543–1628) of Artiano,
Rueda-Ramírez, Knoth, Ranocha, and Gassner, *GPU-Accelerated Nested Schur-Complement Solvers for
Atmospheric Flow Simulations Using Horizontally-Explicit, Vertically-Implicit Schemes and
Discontinuous Galerkin Methods* (`arXiv:2610.15775`, `main.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Linear invariants and Rosenbrock–W preservation**:
  `Papers.arxiv_2610_15775.IsLinearInvariant`, `Papers.arxiv_2610_15775.HasJacobianInvariant`,
  `hasJacobianInvariant_iff_dotProduct_mulVec`, `rosenbrockW_stages_dotProduct_eq_zero`,
  `rosenbrockW_preserves_linear_invariant`, `sspRosW3Tableau_preserves_linear_invariant`,
  `isLinearInvariant_hasJacobianInvariant_of_hasFDerivAt`.
- **Vertical column linear invariants**:
  `Papers.arxiv_2610_15775.massInvariantVec`, `Papers.arxiv_2610_15775.potTempInvariantVec`,
  `verticalResidual_dot_massInvariant_eq_zero`, `verticalResidual_dot_potTempInvariant_eq_zero`,
  `verticalJacobian_hasJacobianInvariant_mass`, `verticalJacobian_hasJacobianInvariant_potTemp`,
  `verticalJacobian_hasJacobianInvariant_mass_of_linearization`,
  `verticalJacobian_hasJacobianInvariant_potTemp_of_linearization`.
- **Full HEVI conservation corollary**:
  `Papers.arxiv_2610_15775.colFullMassInvariantVec`,
  `Papers.arxiv_2610_15775.colFullPotTempInvariantVec`,
  `colFullMassInvariantVec_vecMul_columnLift`, `colFullPotTempInvariantVec_vecMul_columnLift`,
  `heviApproxJacobian_hasJacobianInvariant_mass`,
  `heviApproxJacobian_hasJacobianInvariant_potTemp`,
  `Papers.arxiv_2610_15775.globalMassInvariantVec`,
  `Papers.arxiv_2610_15775.globalPotTempInvariantVec`,
  `Papers.arxiv_2610_15775.globalHeviApproxJacobian`,
  `globalHeviApproxJacobian_hasJacobianInvariant_mass`,
  `globalHeviApproxJacobian_hasJacobianInvariant_potTemp`,
  `hevi_preserves_linear_invariants`, `sspRosW3Tableau_hevi_preserves_linear_invariants`.
- **Non-vacuity witness**: `verticalJacobian_linearInvariants_witness`.

## Source correspondence

- `main.tex`:
  - Appendix B (, lines 1543–1628):
    - , ,
      : `IsLinearInvariant`, `HasJacobianInvariant`,
      `rosenbrockW_stages_dotProduct_eq_zero`, `rosenbrockW_preserves_linear_invariant`,
      `isLinearInvariant_hasJacobianInvariant_of_hasFDerivAt`.
    - : `massInvariantVec`, `potTempInvariantVec`,
      `verticalResidual_dot_massInvariant_eq_zero`, `verticalResidual_dot_potTempInvariant_eq_zero`,
      `verticalJacobian_hasJacobianInvariant_mass`, `verticalJacobian_hasJacobianInvariant_potTemp`.
    - : `colFullMassInvariantVec`, `colFullPotTempInvariantVec`,
      `colFullMassInvariantVec_vecMul_columnLift`, `colFullPotTempInvariantVec_vecMul_columnLift`,
      `heviApproxJacobian_hasJacobianInvariant_mass`,
      `heviApproxJacobian_hasJacobianInvariant_potTemp`, `globalMassInvariantVec`,
      `globalPotTempInvariantVec`, `globalHeviApproxJacobian`, `hevi_preserves_linear_invariants`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

open NumericalAnalysis NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2610_15775

/-! ### 1. Linear Invariants and Rosenbrock–W Preservation -/

section RosenbrockInvariants

/-- A weight vector `W : n → ℝ` defines a *linear invariant* of the semi-discrete system
`U̇ = R(U)` if `W ⬝ᵥ R U = 0` for all `U : n → ℝ`. -/
def IsLinearInvariant {n : Type*} [Fintype n] (R : (n → ℝ) → n → ℝ) (W : n → ℝ) : Prop :=
  ∀ U : n → ℝ, W ⬝ᵥ R U = 0

/-- Definitional unfolding of `IsLinearInvariant`. -/
lemma isLinearInvariant_def {n : Type*} [Fintype n] (R : (n → ℝ) → n → ℝ) (W : n → ℝ) :
    IsLinearInvariant R W = ∀ U : n → ℝ, W ⬝ᵥ R U = 0 := by rfl

@[simp, grind =] lemma isLinearInvariant_iff {n : Type*} [Fintype n]
    {R : (n → ℝ) → n → ℝ} {W : n → ℝ} :
    IsLinearInvariant R W ↔ ∀ U : n → ℝ, W ⬝ᵥ R U = 0 := by rfl

/-- An approximate Jacobian `J : Matrix n n ℝ` satisfies the *Jacobian linear-invariant condition*
for weight vector `W : n → ℝ` if `W ᵥ* J = 0`. -/
def HasJacobianInvariant {n : Type*} [Fintype n] (J : Matrix n n ℝ) (W : n → ℝ) : Prop :=
  W ᵥ* J = 0

/-- Definitional unfolding of `HasJacobianInvariant`. -/
lemma hasJacobianInvariant_def {n : Type*} [Fintype n] (J : Matrix n n ℝ) (W : n → ℝ) :
    HasJacobianInvariant J W = (W ᵥ* J = 0) := by rfl

@[simp, grind =] lemma hasJacobianInvariant_iff {n : Type*} [Fintype n]
    {J : Matrix n n ℝ} {W : n → ℝ} :
    HasJacobianInvariant J W ↔ W ᵥ* J = 0 := by rfl

/-- Characterization of `HasJacobianInvariant J W` via right-multiplication `W ⬝ᵥ (J *ᵥ v) = 0`
for all `v : n → ℝ`. -/
theorem hasJacobianInvariant_iff_dotProduct_mulVec {n : Type*} [Fintype n]
    {J : Matrix n n ℝ} {W : n → ℝ} :
    HasJacobianInvariant J W ↔ ∀ v : n → ℝ, W ⬝ᵥ (J *ᵥ v) = 0 := by
  rw [hasJacobianInvariant_iff]
  constructor
  · intro hW v
    rw [Matrix.dotProduct_mulVec, hW, zero_dotProduct]
  · intro hv
    have hsq : ∑ j : n, (W ᵥ* J) j * (W ᵥ* J) j = 0 := by
      have h0 := hv (W ᵥ* J)
      rwa [Matrix.dotProduct_mulVec] at h0
    have hnonneg : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ (W ᵥ* J) j * (W ᵥ* J) j :=
      fun j _ ↦ mul_self_nonneg ((W ᵥ* J) j)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq
    ext j
    exact mul_self_eq_zero.mp (hterm j (Finset.mem_univ j))

/-- **Stage-wise linear-invariant annihilation**: if `W` is a linear invariant of `R`,
`W ᵥ* J = 0`, `γ₀ ≠ 0`, and `dt ≠ 0`, then every transformed Rosenbrock–W stage vector `K i`
satisfies `W ⬝ᵥ K i = 0`. -/
theorem rosenbrockW_stages_dotProduct_eq_zero {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {T : RosenbrockWannerTableau s} {γ₀ dt : ℝ} (hγ₀ : γ₀ ≠ 0) (hdt : dt ≠ 0)
    {R : (n → ℝ) → n → ℝ} {J : Matrix n n ℝ} {y₀ : n → ℝ} {K : Fin s → n → ℝ} {W : n → ℝ}
    (hWR : IsLinearInvariant R W) (hWJ : HasJacobianInvariant J W)
    (hK : T.IsTransformedStageSol γ₀ R J dt y₀ K) (i : Fin s) :
    W ⬝ᵥ K i = 0 := by
  rcases i with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let idx : Fin s := ⟨m, hm⟩
    have hstage := (RosenbrockWannerTableau.isTransformedStageSol_iff.mp hK) idx
    have hdot := congrArg (W ⬝ᵥ ·) hstage
    have hJ0 : W ⬝ᵥ (J *ᵥ K idx) = 0 :=
      (hasJacobianInvariant_iff_dotProduct_mulVec.mp hWJ) (K idx)
    have hlhs : W ⬝ᵥ (((γ₀ * dt)⁻¹ • (1 : Matrix n n ℝ) - J) *ᵥ K idx) =
        (γ₀ * dt)⁻¹ * (W ⬝ᵥ K idx) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hJ0, sub_zero]
    have hsum :
        W ⬝ᵥ (∑ j ∈ Finset.univ.filter (· < idx), T.transformedC γ₀ idx j • K j) = 0 := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j.1 < m := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
      have hih_j : ∑ k : n, W k * K j k = 0 := ih j.1 hjlt j.2
      calc
        ∑ k : n, W k * (T.transformedC γ₀ idx j * K j k)
            = T.transformedC γ₀ idx j * ∑ k : n, W k * K j k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [hih_j, mul_zero]
    have hrhs :
        W ⬝ᵥ (R (T.transformedStageState y₀ K idx) +
          dt⁻¹ • ∑ j ∈ Finset.univ.filter (· < idx), T.transformedC γ₀ idx j • K j) = 0 := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hWR _, hsum, mul_zero, add_zero]
    rw [hlhs, hrhs] at hdot
    have hcoeff : (γ₀ * dt)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hγ₀ hdt)
    exact (mul_eq_zero.mp hdot).resolve_left hcoeff

/-- **Linear-invariant preservation of Rosenbrock–W schemes**: if `W` is a linear invariant of `R`
(`W ⬝ᵥ R U = 0` for all `U`) and `W ᵥ* J = 0`, then any exact transformed Rosenbrock–W step
preserves `W ⬝ᵥ y₀`. -/
theorem rosenbrockW_preserves_linear_invariant {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {T : RosenbrockWannerTableau s} {γ₀ dt : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀)
    (hγ₀ : γ₀ ≠ 0) (hdt : dt ≠ 0)
    {R : (n → ℝ) → n → ℝ} {J : Matrix n n ℝ} {y₀ : n → ℝ} {K : Fin s → n → ℝ} {W : n → ℝ}
    (hWR : IsLinearInvariant R W) (hWJ : HasJacobianInvariant J W)
    (hK : T.IsTransformedStageSol γ₀ R J dt y₀ K) :
    W ⬝ᵥ T.transformedUpdate y₀ K = W ⬝ᵥ y₀ :=
  hK.dotProduct_update hα hγ hγ₀ hdt W hWR (hasJacobianInvariant_iff_dotProduct_mulVec.mp hWJ)

/-- Specialization of `rosenbrockW_preserves_linear_invariant` to the three-stage $L$-stable SSP
Rosenbrock–W tableau `sspRosW3Tableau` with diagonal parameter `sspGammaHat`. -/
theorem sspRosW3Tableau_preserves_linear_invariant {n : Type*} [Fintype n] [DecidableEq n]
    {dt : ℝ} (hdt : dt ≠ 0)
    {R : (n → ℝ) → n → ℝ} {J : Matrix n n ℝ} {y₀ : n → ℝ} {K : Fin 3 → n → ℝ} {W : n → ℝ}
    (hWR : IsLinearInvariant R W) (hWJ : HasJacobianInvariant J W)
    (hK : sspRosW3Tableau.IsTransformedStageSol sspGammaHat R J dt y₀ K) :
    W ⬝ᵥ sspRosW3Tableau.transformedUpdate y₀ K = W ⬝ᵥ y₀ :=
  rosenbrockW_preserves_linear_invariant sspRosW3Tableau_isStrictlyLowerAlpha
    sspRosW3Tableau_isLowerGammaWithDiag sspGammaHat_ne_zero hdt hWR hWJ hK

/-- **Exact-Jacobian linear invariant**: if `W` defines a linear invariant of `R`
(`W ⬝ᵥ R U = 0` for all `U`) and `R` has Fréchet derivative `mulVecCLM J` at `U`, then
`HasJacobianInvariant J W` (`W ᵥ* J = 0`). -/
theorem isLinearInvariant_hasJacobianInvariant_of_hasFDerivAt {n : Type*} [Fintype n]
    {R : (n → ℝ) → n → ℝ} {J : Matrix n n ℝ} {U : n → ℝ} {W : n → ℝ}
    (hWR : IsLinearInvariant R W) (hR : HasFDerivAt R (mulVecCLM J) U) :
    HasJacobianInvariant J W := by
  rw [hasJacobianInvariant_iff_dotProduct_mulVec]
  intro v
  let φ : (n → ℝ) →L[ℝ] ℝ :=
    ∑ k : n, W k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) k
  have hφ_apply : ∀ y : n → ℝ, φ y = W ⬝ᵥ y := fun y ↦ by
    simp [φ, dotProduct, smul_eq_mul]
  have hcomp : HasFDerivAt (fun x : n → ℝ ↦ φ (R x)) (φ.comp (mulVecCLM J)) U :=
    φ.hasFDerivAt.comp U hR
  have hzero_fn : (fun x : n → ℝ ↦ φ (R x)) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
    rw [hφ_apply, hWR x]
  have hconst : HasFDerivAt (fun _ : n → ℝ ↦ (0 : ℝ)) (0 : (n → ℝ) →L[ℝ] ℝ) U :=
    hasFDerivAt_const (0 : ℝ) U
  rw [hzero_fn] at hcomp
  have huniq := hcomp.unique hconst
  have hv0 := congrArg (fun L : (n → ℝ) →L[ℝ] ℝ ↦ L v) huniq
  simpa [ContinuousLinearMap.comp_apply, hφ_apply, mulVecCLM_apply] using hv0

end RosenbrockInvariants

/-! ### 2. Vertical Column Linear Invariants -/

section VerticalColumnInvariants

/-- Vertical-column mass invariant vector `W_ϱ`: equals `J^{(e)}_k ω_k` at density degrees of
freedom `(e, 0, k)` and `0` elsewhere. -/
noncomputable def massInvariantVec (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ) :
    (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ :=
  fun idx ↦ if idx.2.1 = 0 then Jvol idx.1 idx.2.2 * gllRefWeights N idx.2.2 else 0

/-- Vertical-column potential-temperature density invariant vector `W_{ϱθ}`: equals
`J^{(e)}_k ω_k` at potential-temperature density degrees of freedom `(e, 1, k)` and `0`
elsewhere. -/
noncomputable def potTempInvariantVec (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ) :
    (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ :=
  fun idx ↦ if idx.2.1 = 1 then Jvol idx.1 idx.2.2 * gllRefWeights N idx.2.2 else 0

lemma massInvariantVec_def (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (idx : Fin Nz × Fin 3 × Fin (N + 1)) :
    massInvariantVec Nz N Jvol idx =
      if idx.2.1 = 0 then Jvol idx.1 idx.2.2 * gllRefWeights N idx.2.2 else 0 := by rfl

lemma potTempInvariantVec_def (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (idx : Fin Nz × Fin 3 × Fin (N + 1)) :
    potTempInvariantVec Nz N Jvol idx =
      if idx.2.1 = 1 then Jvol idx.1 idx.2.2 * gllRefWeights N idx.2.2 else 0 := by rfl

@[simp, grind =] lemma massInvariantVec_zero (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    massInvariantVec Nz N Jvol (e, 0, k) = Jvol e k * gllRefWeights N k := by rfl

@[simp, grind =] lemma massInvariantVec_one (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    massInvariantVec Nz N Jvol (e, 1, k) = 0 := by rfl

@[simp, grind =] lemma massInvariantVec_two (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    massInvariantVec Nz N Jvol (e, 2, k) = 0 := by rfl

@[simp, grind =] lemma potTempInvariantVec_zero (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    potTempInvariantVec Nz N Jvol (e, 0, k) = 0 := by rfl

@[simp, grind =] lemma potTempInvariantVec_one (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    potTempInvariantVec Nz N Jvol (e, 1, k) = Jvol e k * gllRefWeights N k := by rfl

@[simp, grind =] lemma potTempInvariantVec_two (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    potTempInvariantVec Nz N Jvol (e, 2, k) = 0 := by rfl

private lemma fin_zero_ne_last_inv {N : ℕ} (hN : 1 ≤ N) :
    (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private lemma sum_fin_sub_eq_endpoints {Nz : ℕ} (fLow fUp : Fin Nz → ℝ)
    (hmatch : ∀ (e : Fin Nz) (he : e.1 + 1 < Nz), fUp e = fLow ⟨e.1 + 1, he⟩) :
    ∑ e : Fin Nz, (fUp e - fLow e) =
      if h : 0 < Nz then fUp ⟨Nz - 1, Nat.sub_lt h Nat.zero_lt_one⟩ - fLow ⟨0, h⟩ else 0 := by
  induction Nz with
  | zero => simp
  | succ n ih =>
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    rw [Fin.sum_univ_succ]
    have h_ih := ih (fun e ↦ fLow e.succ) (fun e ↦ fUp e.succ)
      (fun e he ↦ hmatch e.succ (Nat.succ_lt_succ he))
    rcases n with _ | m
    · simp
    · simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at h_ih
      rw [h_ih, hmatch 0 (by simp)]
      have h1 : fLow ⟨(0 : Fin (m + 1 + 1)).1 + 1, by simp⟩ =
          fLow (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).succ := rfl
      have h2 : fUp (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ =
          fUp ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
      have h3 : fLow ⟨0, Nat.zero_lt_succ (m + 1)⟩ = fLow (0 : Fin (m + 1 + 1)) := rfl
      rw [h1, h2, h3]
      ring

private lemma sum_nodal_bdy_diff {N : ℕ} (hN : 1 ≤ N) (fLow fUp : ℝ) :
    (∑ k : Fin (N + 1),
        ((if k = Fin.last N then fUp else 0) - (if k = 0 then fLow else 0))) =
      fUp - fLow := by
  have h0N := fin_zero_ne_last_inv hN
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

private lemma verticalResidual_flux_conservation {Nz N : ℕ} (hN : 1 ≤ N)
    (p₀ R γ c₀ : ℝ) (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0) (v : Fin 3)
    (fluxNodal : Fin Nz → Fin (N + 1) → ℝ)
    (hwall0 : ∀ (hNz : 0 < Nz),
      columnLowerNumFlux p₀ R γ c₀ n θ (fun _ _ _ ↦ 0) ⟨0, hNz⟩ v = 0)
    (hwallN : ∀ (hNz : 0 < Nz),
      columnUpperNumFlux p₀ R γ c₀ n θ (fun _ _ _ ↦ 0)
        ⟨Nz - 1, Nat.sub_lt hNz Nat.zero_lt_one⟩ v = 0)
    (U3 : Fin Nz → Fin 3 → Fin (N + 1) → ℝ)
    (hwall0U : ∀ (hNz : 0 < Nz), columnLowerNumFlux p₀ R γ c₀ n θ U3 ⟨0, hNz⟩ v = 0)
    (hwallNU : ∀ (hNz : 0 < Nz),
      columnUpperNumFlux p₀ R γ c₀ n θ U3 ⟨Nz - 1, Nat.sub_lt hNz Nat.zero_lt_one⟩ v = 0) :
    (∑ e : Fin Nz, ∑ k : Fin (N + 1),
        (Jvol e k * gllRefWeights N k) *
          (-(Jvol e k * gllRefWeights N k)⁻¹ *
            (∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m +
              ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
                (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0))))) = 0 := by
  have _ := hwall0
  have _ := hwallN
  have hw_pos : ∀ k, 0 < gllRefWeights N k := fun k ↦ (isFSBPOperator_gll hN).weight_pos k
  have hM_ne : ∀ e k, Jvol e k * gllRefWeights N k ≠ 0 := fun e k ↦
    mul_ne_zero (hJvol e k) (hw_pos k).ne'
  have helem : ∀ e : Fin Nz,
      (∑ k : Fin (N + 1),
          (Jvol e k * gllRefWeights N k) *
            (-(Jvol e k * gllRefWeights N k)⁻¹ *
              (∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m +
                ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
                  (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0))))) =
        -(columnUpperNumFlux p₀ R γ c₀ n θ U3 e v -
          columnLowerNumFlux p₀ R γ c₀ n θ U3 e v) := fun e ↦ by
    have hterm : ∀ k : Fin (N + 1),
        (Jvol e k * gllRefWeights N k) *
            (-(Jvol e k * gllRefWeights N k)⁻¹ *
              (∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m +
                ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
                  (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0)))) =
          -(∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m) -
            ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
              (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0)) := fun k ↦ by
      have hinv : (Jvol e k * gllRefWeights N k) * (Jvol e k * gllRefWeights N k)⁻¹ = 1 :=
        mul_inv_cancel₀ (hM_ne e k)
      calc
        (Jvol e k * gllRefWeights N k) *
            (-(Jvol e k * gllRefWeights N k)⁻¹ *
              (∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m +
                ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
                  (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0))))
            = -(((Jvol e k * gllRefWeights N k) * (Jvol e k * gllRefWeights N k)⁻¹) *
                (∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m +
                  ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
                    (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0)))) := by ring
        _ = -((∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m) +
              ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
                (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0))) := by
              rw [hinv, one_mul]
        _ = -(∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m) -
              ((if k = Fin.last N then columnUpperNumFlux p₀ R γ c₀ n θ U3 e v else 0) -
                (if k = 0 then columnLowerNumFlux p₀ R γ c₀ n θ U3 e v else 0)) := by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, sum_nodal_bdy_diff hN]
    have hvol :
        (∑ k : Fin (N + 1), -(∑ m : Fin (N + 1), gllStrongDiff N k m * fluxNodal e m)) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_comm]
      simp_rw [← Finset.sum_mul, gllStrongDiff_col_sum_eq_zero hN, zero_mul, Finset.sum_const_zero]
    rw [hvol, zero_sub]
  simp_rw [helem, Finset.sum_neg_distrib, neg_eq_zero]
  rw [sum_fin_sub_eq_endpoints]
  · split_ifs with hNz
    · rw [hwall0U hNz, hwallNU hNz, sub_zero]
    · rfl
  · intro e he
    rw [columnUpperNumFlux_lt p₀ R γ c₀ n θ U3 he,
      columnLowerNumFlux_pos p₀ R γ c₀ n θ U3 (show (⟨e.1 + 1, he⟩ : Fin Nz).1 ≠ 0 by simp)]
    rfl

/-- **Vertical column residual conserves total mass**: for `1 ≤ N` and nonzero element Jacobians
`Jvol e k ≠ 0`, `W_ϱ ⬝ᵥ R^V(U) = 0` for all `U`. -/
theorem verticalResidual_dot_massInvariant_eq_zero {Nz N : ℕ} (hN : 1 ≤ N)
    (p₀ R γ c₀ : ℝ) (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0) :
    IsLinearInvariant (verticalResidual Nz N p₀ R γ c₀ Jvol n θ g)
      (massInvariantVec Nz N Jvol) := by
  intro U
  rw [dotProduct, Fintype.sum_prod_type]
  have hcol : ∀ e : Fin Nz,
      (∑ vk : Fin 3 × Fin (N + 1),
          massInvariantVec Nz N Jvol (e, vk) *
            verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, vk)) =
        ∑ k : Fin (N + 1),
          (Jvol e k * gllRefWeights N k) *
            verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, 0, k) := fun e ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [massInvariantVec_zero, massInvariantVec_one, massInvariantVec_two]
  simp_rw [hcol, verticalResidual_zero]
  exact verticalResidual_flux_conservation hN p₀ R γ c₀ Jvol n θ hJvol 0
    (fun e m ↦ n e m * U (e, 2, m))
    (fun _ ↦ by rw [columnLowerNumFlux_zero p₀ R γ c₀ n θ _ rfl, verticalWallFluxBottom_zero])
    (fun _ ↦ by
      rw [columnUpperNumFlux_top p₀ R γ c₀ n θ _ (by simp; omega), verticalWallFluxTop_zero])
    (fun e' v' m' ↦ U (e', v', m'))
    (fun _ ↦ by rw [columnLowerNumFlux_zero p₀ R γ c₀ n θ _ rfl, verticalWallFluxBottom_zero])
    (fun _ ↦ by
      rw [columnUpperNumFlux_top p₀ R γ c₀ n θ _ (by simp; omega), verticalWallFluxTop_zero])

/-- **Vertical column residual conserves total potential-temperature density**: for `1 ≤ N` and
nonzero element Jacobians `Jvol e k ≠ 0`, `W_{ϱθ} ⬝ᵥ R^V(U) = 0` for all `U`. -/
theorem verticalResidual_dot_potTempInvariant_eq_zero {Nz N : ℕ} (hN : 1 ≤ N)
    (p₀ R γ c₀ : ℝ) (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0) :
    IsLinearInvariant (verticalResidual Nz N p₀ R γ c₀ Jvol n θ g)
      (potTempInvariantVec Nz N Jvol) := by
  intro U
  rw [dotProduct, Fintype.sum_prod_type]
  have hcol : ∀ e : Fin Nz,
      (∑ vk : Fin 3 × Fin (N + 1),
          potTempInvariantVec Nz N Jvol (e, vk) *
            verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, vk)) =
        ∑ k : Fin (N + 1),
          (Jvol e k * gllRefWeights N k) *
            verticalResidual Nz N p₀ R γ c₀ Jvol n θ g U (e, 1, k) := fun e ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [potTempInvariantVec_zero, potTempInvariantVec_one, potTempInvariantVec_two]
  simp_rw [hcol, verticalResidual_one]
  exact verticalResidual_flux_conservation hN p₀ R γ c₀ Jvol n θ hJvol 1
    (fun e m ↦ n e m * θ e m * U (e, 2, m))
    (fun _ ↦ by rw [columnLowerNumFlux_zero p₀ R γ c₀ n θ _ rfl, verticalWallFluxBottom_one])
    (fun _ ↦ by
      rw [columnUpperNumFlux_top p₀ R γ c₀ n θ _ (by simp; omega), verticalWallFluxTop_one])
    (fun e' v' m' ↦ U (e', v', m'))
    (fun _ ↦ by rw [columnLowerNumFlux_zero p₀ R γ c₀ n θ _ rfl, verticalWallFluxBottom_one])
    (fun _ ↦ by
      rw [columnUpperNumFlux_top p₀ R γ c₀ n θ _ (by simp; omega), verticalWallFluxTop_one])

private lemma gllSkewMatrix_sub_wallBoundaryOp_col_sum {Nz N : ℕ} (hN : 1 ≤ N)
    (e : Fin Nz) (m : Fin (N + 1)) :
    (∑ k : Fin (N + 1), (gllSkewMatrix N k m - wallBoundaryOp Nz N e k m)) =
      (if m = 0 ∧ e.1 ≠ 0 then (-1 : ℝ) else 0) +
        (if m = Fin.last N ∧ e.1 + 1 < Nz then (1 : ℝ) else 0) := by
  have h0N := fin_zero_ne_last_inv hN
  have hS : ∑ k : Fin (N + 1), gllSkewMatrix N k m = sbpBoundaryOp (N + 1) m m := by
    have hcol : ∀ k : Fin (N + 1),
        gllSkewMatrix N k m = 2 * gllStrongDiff N k m + sbpBoundaryOp (N + 1) k m := fun k ↦ by
      have h := congrFun (congrFun
        (sbpStrongDiff_add_half_boundary (gllRefWeights N) (gllDiffMatrix N)) k) m
      rw [← gllStrongDiff_def, ← gllSkewMatrix_def] at h
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      linarith
    simp_rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum,
      gllStrongDiff_col_sum_eq_zero hN m, mul_zero, zero_add]
    rw [Finset.sum_eq_single m]
    · intro k _ hkm
      exact sbpBoundaryOp_apply_of_ne (by omega) hkm
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hW : ∑ k : Fin (N + 1), wallBoundaryOp Nz N e k m =
      (if m = 0 ∧ e.1 = 0 then (-1 : ℝ) else 0) +
        (if m = Fin.last N ∧ ¬ e.1 + 1 < Nz then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single m]
    · simp [wallBoundaryOp_apply]
    · intro k _ hkm
      simp [wallBoundaryOp_apply, hkm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [Finset.sum_sub_distrib, hS, hW]
  by_cases hm0 : m = 0
  · subst hm0
    have hB0 : sbpBoundaryOp (N + 1) 0 0 = -1 := sbpBoundaryOp_apply_zero_zero (by omega)
    rw [hB0]
    by_cases he0 : e.1 = 0 <;> simp [h0N, he0]
  · by_cases hmN : m = Fin.last N
    · subst hmN
      have hBN : sbpBoundaryOp (N + 1) (Fin.last N) (Fin.last N) = 1 :=
        sbpBoundaryOp_apply_last_last (by omega)
      rw [hBN]
      by_cases heN : e.1 + 1 < Nz <;> simp [h0N.symm, heN]
    · have hm0' : 0 < m.1 := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
      have hmN' : m.1 < (N + 1) - 1 := by
        have hle : m.1 ≤ N := Nat.lt_succ_iff.mp m.2
        have hne : m.1 ≠ N := fun h ↦ hmN (Fin.ext (by simpa using h))
        omega
      rw [sbpBoundaryOp_apply_interior (by omega) hm0' hmN']
      simp [hm0, hmN]

private lemma sum_fin_tridiag_elim {Nz : ℕ} (e' : Fin Nz) (f : Fin Nz → ℝ)
    (hother : ∀ e : Fin Nz, e ≠ e' → e.1 ≠ e'.1 + 1 → e.1 + 1 ≠ e'.1 → f e = 0) :
    ∑ e : Fin Nz, f e =
      f e' +
        (if hsup : e'.1 + 1 < Nz then f ⟨e'.1 + 1, hsup⟩ else 0) +
        (if _hsub : e'.1 ≠ 0 then f ⟨e'.1 - 1, by omega⟩ else 0) := by
  let S : Finset (Fin Nz) :=
    insert e' ((if hsup : e'.1 + 1 < Nz then ({⟨e'.1 + 1, hsup⟩} : Finset (Fin Nz)) else ∅) ∪
      (if hsub : e'.1 ≠ 0 then ({⟨e'.1 - 1, by omega⟩} : Finset (Fin Nz)) else ∅))
  have hsub_univ : ∑ e ∈ S, f e = ∑ e : Fin Nz, f e := by
    refine Finset.sum_subset (Finset.subset_univ S) fun e _ heS ↦ ?_
    refine hother e ?_ ?_ ?_
    · intro hee'; exact heS (Finset.mem_insert.mpr (Or.inl hee'))
    · intro hsup_eq
      have hsup : e'.1 + 1 < Nz := by omega
      have he_eq : e = ⟨e'.1 + 1, hsup⟩ := Fin.ext hsup_eq
      apply heS
      simp [S, hsup, he_eq]
    · intro hsub_eq
      have hsub : e'.1 ≠ 0 := by omega
      have he_eq : e = ⟨e'.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      apply heS
      simp [S, hsub, he_eq]
  rw [← hsub_univ]
  have hnot_mem :
      e' ∉ (if hsup : e'.1 + 1 < Nz then ({⟨e'.1 + 1, hsup⟩} : Finset (Fin Nz)) else ∅) ∪
        (if hsub : e'.1 ≠ 0 then ({⟨e'.1 - 1, by omega⟩} : Finset (Fin Nz)) else ∅) := by
    simp only [Finset.mem_union]
    rintro (h1 | h2)
    · split_ifs at h1 with hsup
      · simp only [Finset.mem_singleton] at h1
        have := congrArg Fin.val h1; simp at this
      · exact absurd h1 (Finset.notMem_empty _)
    · split_ifs at h2 with hsub
      · simp only [Finset.mem_singleton] at h2
        have := congrArg Fin.val h2; simp at this; omega
      · exact absurd h2 (Finset.notMem_empty _)
  have hdisj : Disjoint
      (if hsup : e'.1 + 1 < Nz then ({⟨e'.1 + 1, hsup⟩} : Finset (Fin Nz)) else ∅)
      (if hsub : e'.1 ≠ 0 then ({⟨e'.1 - 1, by omega⟩} : Finset (Fin Nz)) else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx1 hx2 with hsup hsub
    · simp only [Finset.mem_singleton] at hx1 hx2
      rw [hx1] at hx2
      have := congrArg Fin.val hx2; simp at this; omega
    · exact absurd hx2 (Finset.notMem_empty _)
    · exact absurd hx1 (Finset.notMem_empty _)
    · exact absurd hx1 (Finset.notMem_empty _)
  dsimp only [S]
  rw [Finset.sum_insert hnot_mem, Finset.sum_union hdisj, add_assoc]
  congr 1
  · split_ifs with hsup <;> simp

private lemma if_boundary_cancel {N : ℕ} (h0N : (0 : Fin (N + 1)) ≠ Fin.last N)
    (m : Fin (N + 1)) (p0 pN : Prop) [Decidable p0] [Decidable pN]
    (A B : ℝ) (C D : pN → ℝ)
    (h0 : m = 0 → p0 → A + B = 0) (hN_eq : ∀ hN_p : pN, m = Fin.last N → C hN_p + D hN_p = 0) :
    ((if m = 0 ∧ p0 then A else 0) + (if h : m = Fin.last N ∧ pN then C h.2 else 0)) +
      (if h : pN then if m = Fin.last N then D h else 0 else 0) +
      (if p0 then if m = 0 then B else 0 else 0) = 0 := by
  split_ifs <;> simp_all

private lemma verticalJacobian_row_conservation {Nz N : ℕ} (hN : 1 ≤ N)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0)
    (v : Fin 3) (hv01 : v = 0 ∨ v = 1) (e' : Fin Nz) (v' : Fin 3) (m : Fin (N + 1)) :
    (∑ e : Fin Nz, ∑ k : Fin (N + 1),
        (Jvol e k * gllRefWeights N k) *
          verticalJacobian Nz N c₀ Jvol n θ α g (e, v, k) (e', v', m)) = 0 := by
  have _ := hc₀
  have hw_pos : ∀ k, 0 < gllRefWeights N k := fun k ↦ (isFSBPOperator_gll hN).weight_pos k
  have hM_ne : ∀ e k, Jvol e k * gllRefWeights N k ≠ 0 := fun e k ↦
    mul_ne_zero (hJvol e k) (hw_pos k).ne'
  have h0N := fin_zero_ne_last_inv hN
  rw [sum_fin_tridiag_elim e']
  · have hk_diag : ∀ k : Fin (N + 1),
        verticalJacobian Nz N c₀ Jvol n θ α g (e', v, k) (e', v', m) =
          jacBlockDiagSub Nz N c₀ Jvol n θ α g e' v v' k m := fun _ ↦ by
      rw [verticalJacobian_diag, jacBlockDiag_apply]
    have hdiag :
        (∑ k : Fin (N + 1),
            (Jvol e' k * gllRefWeights N k) *
              verticalJacobian Nz N c₀ Jvol n θ α g (e', v, k) (e', v', m)) =
          match v' with
          | 0 => 0
          | 1 =>
              -(1 / (2 * c₀)) *
                ((if v = 0 then bdyNDiag Nz N n e' m else bdyNThetaDiag Nz N n θ e' m) * α e' m)
          | 2 =>
              -(1 / 2 : ℝ) *
                ((if m = 0 ∧ e'.1 ≠ 0 then (-1 : ℝ) else 0) +
                  (if m = Fin.last N ∧ e'.1 + 1 < Nz then (1 : ℝ) else 0)) *
                (if v = 0 then n e' m else n e' m * θ e' m) := by
      simp_rw [hk_diag]
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl
      · rcases hv01 with rfl | rfl <;>
          simp only [jacBlockDiagSub_00, jacBlockDiagSub_10, Matrix.zero_apply, mul_zero,
            Finset.sum_const_zero]
      · rcases hv01 with rfl | rfl
        · simp only [jacBlockDiagSub_01, Matrix.smul_apply, Matrix.mul_diagonal,
            Matrix.diagonal_apply, smul_eq_mul, ↓reduceIte]
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]
            have hinv := mul_inv_cancel₀ (hM_ne e' m)
            linear_combination
              (-(1 / (2 * c₀)) * bdyNDiag Nz N n e' m * α e' m) * hinv
          · intro k _ hkm
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
            ring
          · intro hm; exact absurd (Finset.mem_univ m) hm
        · simp only [jacBlockDiagSub_11, Matrix.smul_apply, Matrix.mul_diagonal,
            Matrix.diagonal_apply, smul_eq_mul, Fin.one_eq_zero_iff]
          rw [ite_eq_right_iff.mpr fun h ↦ by cases h]
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]
            have hinv := mul_inv_cancel₀ (hM_ne e' m)
            linear_combination
              (-(1 / (2 * c₀)) * bdyNThetaDiag Nz N n θ e' m * α e' m) * hinv
          · intro k _ hkm
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
            ring
          · intro hm; exact absurd (Finset.mem_univ m) hm
      · rcases hv01 with rfl | rfl
        · simp only [jacBlockDiagSub_02, Matrix.smul_apply, Matrix.diagonal_mul,
            Matrix.mul_diagonal, Matrix.sub_apply, smul_eq_mul, ↓reduceIte]
          have hterm : ∀ k : Fin (N + 1),
              (Jvol e' k * gllRefWeights N k) *
                  (-(1 / 2 : ℝ) * ((Jvol e' k * gllRefWeights N k)⁻¹ *
                    (gllSkewMatrix N k m - wallBoundaryOp Nz N e' k m) * n e' m)) =
                -(1 / 2 : ℝ) * (gllSkewMatrix N k m - wallBoundaryOp Nz N e' k m) * n e' m :=
            fun k ↦ by
              have hinv := mul_inv_cancel₀ (hM_ne e' k)
              linear_combination
                (-(1 / 2 : ℝ) * (gllSkewMatrix N k m - wallBoundaryOp Nz N e' k m) * n e' m) * hinv
          simp_rw [hterm]
          rw [← Finset.sum_mul, ← Finset.mul_sum,
            gllSkewMatrix_sub_wallBoundaryOp_col_sum hN e' m]
        · have h10 : ((1 : Fin 3) = 0) = False := eq_false (by decide)
          simp only [jacBlockDiagSub_12, Matrix.smul_apply, Matrix.diagonal_mul,
            Matrix.mul_diagonal, Matrix.sub_apply, smul_eq_mul, h10, ↓reduceIte]
          have hterm : ∀ k : Fin (N + 1),
              (Jvol e' k * gllRefWeights N k) *
                  (-(1 / 2 : ℝ) * ((Jvol e' k * gllRefWeights N k)⁻¹ *
                    (gllSkewMatrix N k m - wallBoundaryOp Nz N e' k m) * (n e' m * θ e' m))) =
                -(1 / 2 : ℝ) * (gllSkewMatrix N k m - wallBoundaryOp Nz N e' k m) *
                  (n e' m * θ e' m) := fun k ↦ by
            have hinv := mul_inv_cancel₀ (hM_ne e' k)
            linear_combination
              (-(1 / 2 : ℝ) * (gllSkewMatrix N k m - wallBoundaryOp Nz N e' k m) *
                (n e' m * θ e' m)) * hinv
          simp_rw [hterm]
          rw [← Finset.sum_mul, ← Finset.mul_sum,
            gllSkewMatrix_sub_wallBoundaryOp_col_sum hN e' m]
    have h10 : ((1 : Fin 3) = 0) = False := eq_false (by decide)
    have hvec1 : ∀ a b : ℝ, Matrix.vecHead (Matrix.vecTail ![a, b]) = b := fun _ _ ↦ rfl
    have hsup_term : ∀ hsup : e'.1 + 1 < Nz,
        (∑ k : Fin (N + 1),
            (Jvol ⟨e'.1 + 1, hsup⟩ k * gllRefWeights N k) *
              verticalJacobian Nz N c₀ Jvol n θ α g
                (⟨e'.1 + 1, hsup⟩, v, k) (e', v', m)) =
          if m = Fin.last N then
            match v' with
            | 0 => 0
            | 1 =>
                n e' (Fin.last N) *
                  (if v = 0 then 1 else twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, hsup⟩ 0)) *
                  α e' (Fin.last N) / (2 * c₀)
            | 2 => n e' (Fin.last N) * (if v = 0 then 1 else θ e' (Fin.last N)) / 2
          else 0 := fun hsup ↦ by
      have hk_sub : ∀ k : Fin (N + 1),
          verticalJacobian Nz N c₀ Jvol n θ α g (⟨e'.1 + 1, hsup⟩, v, k) (e', v', m) =
            jacBlockSub N c₀ (n e' (Fin.last N)) (θ e' (Fin.last N))
              (twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, hsup⟩ 0))
              (α e' (Fin.last N)) (Jvol ⟨e'.1 + 1, hsup⟩ 0) (v, k) (v', m) := fun _ ↦
        verticalJacobian_subBlock _ _ _ _ _ _ _ _ rfl _ _
      simp_rw [hk_sub, jacBlockSub_apply]
      rw [Finset.sum_eq_single (0 : Fin (N + 1))]
      · by_cases hmN : m = Fin.last N
        · subst hmN
          simp only [↓reduceIte, and_self]
          rcases hv01 with rfl | rfl <;>
            rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
            simp only [↓reduceIte, h10, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, hvec1, Matrix.cons_val_two, Matrix.cons_val_fin_one, mul_zero]
          all_goals
            field_simp [hc₀, hJvol ⟨e'.1 + 1, hsup⟩ 0]
          · linear_combination
              (n e' (Fin.last N) * α e' (Fin.last N)) * mul_inv_cancel₀ (hw_pos 0).ne'
          · linear_combination (n e' (Fin.last N)) * mul_inv_cancel₀ (hw_pos 0).ne'
          · linear_combination
              (n e' (Fin.last N) * twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, hsup⟩ 0) *
                α e' (Fin.last N)) * mul_inv_cancel₀ (hw_pos 0).ne'
          · linear_combination
              (n e' (Fin.last N) * θ e' (Fin.last N)) * mul_inv_cancel₀ (hw_pos 0).ne'
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmN,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hmN, mul_zero]
      · intro k _ hk0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk0, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ (0 : Fin (N + 1))) hk
    have hsub_term : ∀ hsub : e'.1 ≠ 0,
        (∑ k : Fin (N + 1),
            (Jvol ⟨e'.1 - 1, by omega⟩ k * gllRefWeights N k) *
              verticalJacobian Nz N c₀ Jvol n θ α g
                (⟨e'.1 - 1, by omega⟩, v, k) (e', v', m)) =
          if m = 0 then
            match v' with
            | 0 => 0
            | 1 =>
                n e' 0 *
                  (if v = 0 then 1
                    else twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0)) *
                  α e' 0 / (2 * c₀)
            | 2 => -(n e' 0 * (if v = 0 then 1 else θ e' 0) / 2)
          else 0 := fun hsub ↦ by
      have hlt : (⟨e'.1 - 1, by omega⟩ : Fin Nz).1 + 1 < Nz := by simp; omega
      have he_eq : (⟨(⟨e'.1 - 1, by omega⟩ : Fin Nz).1 + 1, hlt⟩ : Fin Nz) = e' :=
        Fin.ext (by simp; omega)
      have hn_eq : n ⟨e'.1 - 1, by omega⟩ (Fin.last N) = n e' 0 := by
        have h := hn_iface ⟨e'.1 - 1, by omega⟩ hlt
        rwa [he_eq] at h
      have hk_sup : ∀ k : Fin (N + 1),
          verticalJacobian Nz N c₀ Jvol n θ α g (⟨e'.1 - 1, by omega⟩, v, k) (e', v', m) =
            jacBlockSup N c₀ (n ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0)
              (twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0))
              (α e' 0) (Jvol ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (v, k) (v', m) := fun _ ↦
        verticalJacobian_supBlock _ _ _ _ _ _ _ _ (by simp; omega) _ _
      simp_rw [hk_sup, jacBlockSup_apply]
      rw [Finset.sum_eq_single (Fin.last N)]
      · by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte, and_self, hn_eq]
          rcases hv01 with rfl | rfl <;>
            rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl <;>
            simp only [↓reduceIte, h10, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, hvec1, Matrix.cons_val_two, Matrix.cons_val_fin_one, mul_zero]
          all_goals
            field_simp [hc₀, hJvol ⟨e'.1 - 1, by omega⟩ (Fin.last N)]
          · linear_combination (n e' 0 * α e' 0) * mul_inv_cancel₀ (hw_pos (Fin.last N)).ne'
          · linear_combination (-n e' 0) * mul_inv_cancel₀ (hw_pos (Fin.last N)).ne'
          · linear_combination
              (n e' 0 * twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0) * α e' 0) *
                mul_inv_cancel₀ (hw_pos (Fin.last N)).ne'
          · linear_combination (-(n e' 0 * θ e' 0)) * mul_inv_cancel₀ (hw_pos (Fin.last N)).ne'
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hm0, mul_zero]
      · intro k _ hkN
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hkN, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ (Fin.last N)) hk
    rw [hdiag]
    rcases hv01 with rfl | rfl <;>
      rcases (by fin_cases v' <;> simp : v' = 0 ∨ v' = 1 ∨ v' = 2) with rfl | rfl | rfl
    · by_cases h1 : e'.1 + 1 < Nz <;> by_cases h2 : e'.1 ≠ 0
      · simp only [eq_true h1, eq_true h2, ↓reduceDIte, hsup_term h1, hsub_term h2]
        split_ifs <;> ring
      · simp only [eq_true h1, h2, ↓reduceDIte, hsup_term h1]
        split_ifs <;> ring
      · simp only [h1, eq_true h2, ↓reduceDIte, hsub_term h2]
        split_ifs <;> ring
      · simp only [h1, h2, ↓reduceDIte]
        ring
    · rw [bdyNDiag_def]
      simp only [↓reduceIte]
      have hsup' : (if hsup : e'.1 + 1 < Nz then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 + 1, hsup⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 + 1, hsup⟩, 0, k) (e', 1, m)
          else 0) =
          if _ : e'.1 + 1 < Nz then
            if m = Fin.last N then n e' (Fin.last N) * 1 * α e' (Fin.last N) / (2 * c₀) else 0
          else 0 := by
        by_cases h1 : e'.1 + 1 < Nz
        · simp only [h1, ↓reduceDIte, ↓reduceIte, hsup_term h1]
        · simp only [h1, ↓reduceDIte]
      have hsub' : (if hsub : e'.1 ≠ 0 then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 - 1, by omega⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 - 1, by omega⟩, 0, k) (e', 1, m)
          else 0) =
          if e'.1 ≠ 0 then
            if m = 0 then n e' 0 * 1 * α e' 0 / (2 * c₀) else 0
          else 0 := by
        by_cases h2 : e'.1 ≠ 0
        · simp only [eq_true h2, ↓reduceDIte, ↓reduceIte, hsub_term h2]
        · simp only [h2, ↓reduceDIte, ↓reduceIte]
      rw [hsup', hsub']
      have hdist :
          -(1 / (2 * c₀)) *
              (((if m = 0 ∧ e'.1 ≠ 0 then n e' 0 else 0) +
                (if m = Fin.last N ∧ e'.1 + 1 < Nz then n e' (Fin.last N) else 0)) * α e' m) =
            (if m = 0 ∧ e'.1 ≠ 0 then -(1 / (2 * c₀)) * (n e' 0 * α e' m) else 0) +
              (if _ : m = Fin.last N ∧ e'.1 + 1 < Nz then
                -(1 / (2 * c₀)) * (n e' (Fin.last N) * α e' m) else 0) := by
        split_ifs <;> ring
      rw [hdist]
      exact if_boundary_cancel h0N m (e'.1 ≠ 0) (e'.1 + 1 < Nz)
        (-(1 / (2 * c₀)) * (n e' 0 * α e' m))
        (n e' 0 * 1 * α e' 0 / (2 * c₀))
        (fun _ ↦ -(1 / (2 * c₀)) * (n e' (Fin.last N) * α e' m))
        (fun _ ↦ n e' (Fin.last N) * 1 * α e' (Fin.last N) / (2 * c₀))
        (fun hm _ ↦ by subst hm; ring) (fun _ hm ↦ by subst hm; ring)
    · simp only [↓reduceIte]
      have hsup' : (if hsup : e'.1 + 1 < Nz then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 + 1, hsup⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 + 1, hsup⟩, 0, k) (e', 2, m)
          else 0) =
          if _ : e'.1 + 1 < Nz then
            if m = Fin.last N then n e' (Fin.last N) * 1 / 2 else 0
          else 0 := by
        by_cases h1 : e'.1 + 1 < Nz
        · simp only [h1, ↓reduceDIte, ↓reduceIte, hsup_term h1]
        · simp only [h1, ↓reduceDIte]
      have hsub' : (if hsub : e'.1 ≠ 0 then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 - 1, by omega⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 - 1, by omega⟩, 0, k) (e', 2, m)
          else 0) =
          if e'.1 ≠ 0 then
            if m = 0 then -(n e' 0 * 1 / 2) else 0
          else 0 := by
        by_cases h2 : e'.1 ≠ 0
        · simp only [eq_true h2, ↓reduceDIte, ↓reduceIte, hsub_term h2]
        · simp only [h2, ↓reduceDIte, ↓reduceIte]
      rw [hsup', hsub']
      have hdist :
          -(1 / 2 : ℝ) *
              ((if m = 0 ∧ e'.1 ≠ 0 then (-1 : ℝ) else 0) +
                (if m = Fin.last N ∧ e'.1 + 1 < Nz then (1 : ℝ) else 0)) * n e' m =
            (if m = 0 ∧ e'.1 ≠ 0 then -(1 / 2 : ℝ) * (-1 : ℝ) * n e' m else 0) +
              (if _ : m = Fin.last N ∧ e'.1 + 1 < Nz then
                -(1 / 2 : ℝ) * (1 : ℝ) * n e' m else 0) := by
        split_ifs <;> ring
      rw [hdist]
      exact if_boundary_cancel h0N m (e'.1 ≠ 0) (e'.1 + 1 < Nz)
        (-(1 / 2 : ℝ) * (-1 : ℝ) * n e' m)
        (-(n e' 0 * 1 / 2))
        (fun _ ↦ -(1 / 2 : ℝ) * (1 : ℝ) * n e' m)
        (fun _ ↦ n e' (Fin.last N) * 1 / 2)
        (fun hm _ ↦ by subst hm; ring) (fun _ hm ↦ by subst hm; ring)
    · by_cases h1 : e'.1 + 1 < Nz <;> by_cases h2 : e'.1 ≠ 0
      · simp only [eq_true h1, eq_true h2, ↓reduceDIte, hsup_term h1, hsub_term h2]
        split_ifs <;> ring
      · simp only [eq_true h1, h2, ↓reduceDIte, hsup_term h1]
        split_ifs <;> ring
      · simp only [h1, eq_true h2, ↓reduceDIte, hsub_term h2]
        split_ifs <;> ring
      · simp only [h1, h2, ↓reduceDIte]
        ring
    · rw [bdyNThetaDiag_def]
      simp only [h10, ↓reduceIte]
      have hsup' : (if hsup : e'.1 + 1 < Nz then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 + 1, hsup⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 + 1, hsup⟩, 1, k) (e', 1, m)
          else 0) =
          if h : e'.1 + 1 < Nz then
            if m = Fin.last N then
              n e' (Fin.last N) *
                twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, h⟩ 0) *
                α e' (Fin.last N) / (2 * c₀)
            else 0
          else 0 := by
        by_cases h1 : e'.1 + 1 < Nz
        · simp only [eq_true h1, ↓reduceDIte, h10, ↓reduceIte, hsup_term h1]
        · simp only [h1, ↓reduceDIte]
      have hsub' : (if hsub : e'.1 ≠ 0 then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 - 1, by omega⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 - 1, by omega⟩, 1, k) (e', 1, m)
          else 0) =
          if e'.1 ≠ 0 then
            if m = 0 then
              n e' 0 *
                twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0) *
                α e' 0 / (2 * c₀)
            else 0
          else 0 := by
        by_cases h2 : e'.1 ≠ 0
        · simp only [eq_true h2, ↓reduceDIte, h10, ↓reduceIte, hsub_term h2]
        · simp only [h2, ↓reduceDIte, ↓reduceIte]
      rw [hsup', hsub']
      have hdist :
          -(1 / (2 * c₀)) *
              (((if _ : m = 0 ∧ e'.1 ≠ 0 then
                  n e' 0 * twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0)
                else 0) +
                (if h : m = Fin.last N ∧ e'.1 + 1 < Nz then
                  n e' (Fin.last N) * twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, h.2⟩ 0)
                else 0)) * α e' m) =
            (if m = 0 ∧ e'.1 ≠ 0 then
              -(1 / (2 * c₀)) *
                (n e' 0 * twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0) * α e' m)
            else 0) +
              (if h : m = Fin.last N ∧ e'.1 + 1 < Nz then
                -(1 / (2 * c₀)) *
                  (n e' (Fin.last N) *
                    twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, h.2⟩ 0) * α e' m)
              else 0) := by
        split_ifs <;> ring
      rw [hdist]
      exact if_boundary_cancel h0N m (e'.1 ≠ 0) (e'.1 + 1 < Nz)
        (-(1 / (2 * c₀)) *
          (n e' 0 * twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0) * α e' m))
        (n e' 0 * twoPointAvg (θ ⟨e'.1 - 1, by omega⟩ (Fin.last N)) (θ e' 0) * α e' 0 / (2 * c₀))
        (fun h ↦ -(1 / (2 * c₀)) *
          (n e' (Fin.last N) * twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, h⟩ 0) * α e' m))
        (fun h ↦ n e' (Fin.last N) *
          twoPointAvg (θ e' (Fin.last N)) (θ ⟨e'.1 + 1, h⟩ 0) * α e' (Fin.last N) / (2 * c₀))
        (fun hm _ ↦ by subst hm; ring) (fun _ hm ↦ by subst hm; ring)
    · have hsup' : (if hsup : e'.1 + 1 < Nz then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 + 1, hsup⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 + 1, hsup⟩, 1, k) (e', 2, m)
          else 0) =
          if _ : e'.1 + 1 < Nz then
            if m = Fin.last N then n e' (Fin.last N) * θ e' (Fin.last N) / 2 else 0
          else 0 := by
        by_cases h1 : e'.1 + 1 < Nz
        · simp only [eq_true h1, ↓reduceDIte, h10, ↓reduceIte, hsup_term h1]
        · simp only [h1, ↓reduceDIte]
      have hsub' : (if hsub : e'.1 ≠ 0 then
            ∑ k : Fin (N + 1),
              (Jvol ⟨e'.1 - 1, by omega⟩ k * gllRefWeights N k) *
                verticalJacobian Nz N c₀ Jvol n θ α g
                  (⟨e'.1 - 1, by omega⟩, 1, k) (e', 2, m)
          else 0) =
          if e'.1 ≠ 0 then
            if m = 0 then -(n e' 0 * θ e' 0 / 2) else 0
          else 0 := by
        by_cases h2 : e'.1 ≠ 0
        · simp only [eq_true h2, ↓reduceDIte, h10, ↓reduceIte, hsub_term h2]
        · simp only [h2, ↓reduceDIte, ↓reduceIte]
      rw [hsup', hsub']
      simp only [h10, ↓reduceIte]
      have hdist :
          -(1 / 2 : ℝ) *
              ((if m = 0 ∧ e'.1 ≠ 0 then (-1 : ℝ) else 0) +
                (if m = Fin.last N ∧ e'.1 + 1 < Nz then (1 : ℝ) else 0)) *
              (n e' m * θ e' m) =
            (if m = 0 ∧ e'.1 ≠ 0 then -(1 / 2 : ℝ) * (-1 : ℝ) * (n e' m * θ e' m) else 0) +
              (if _ : m = Fin.last N ∧ e'.1 + 1 < Nz then
                -(1 / 2 : ℝ) * (1 : ℝ) * (n e' m * θ e' m) else 0) := by
        split_ifs <;> ring
      rw [hdist]
      exact if_boundary_cancel h0N m (e'.1 ≠ 0) (e'.1 + 1 < Nz)
        (-(1 / 2 : ℝ) * (-1 : ℝ) * (n e' m * θ e' m))
        (-(n e' 0 * θ e' 0 / 2))
        (fun _ ↦ -(1 / 2 : ℝ) * (1 : ℝ) * (n e' m * θ e' m))
        (fun _ ↦ n e' (Fin.last N) * θ e' (Fin.last N) / 2)
        (fun hm _ ↦ by subst hm; ring) (fun _ hm ↦ by subst hm; ring)
  · intro e hee' hsup hsub
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [verticalJacobian_offDiag_eq_zero _ _ _ _ _ _ _ _ hee' hsup hsub, mul_zero]

/-- **Vertical column Jacobian preserves total mass for arbitrary frozen slopes `α`**: for
`1 ≤ N`, `c₀ ≠ 0`, `Jvol e k ≠ 0`, and single-valued interface metrics `n`, `W_ϱ ᵥ* J^V = 0`. -/
theorem verticalJacobian_hasJacobianInvariant_mass {Nz N : ℕ} (hN : 1 ≤ N)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0) :
    HasJacobianInvariant (verticalJacobian Nz N c₀ Jvol n θ α g)
      (massInvariantVec Nz N Jvol) := by
  rw [hasJacobianInvariant_iff]
  ext ⟨e', v', m⟩
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ e : Fin Nz,
      (∑ vk : Fin 3 × Fin (N + 1),
          massInvariantVec Nz N Jvol (e, vk) *
            verticalJacobian Nz N c₀ Jvol n θ α g (e, vk) (e', v', m)) =
        ∑ k : Fin (N + 1),
          (Jvol e k * gllRefWeights N k) *
            verticalJacobian Nz N c₀ Jvol n θ α g (e, 0, k) (e', v', m) := fun e ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [massInvariantVec_zero, massInvariantVec_one, massInvariantVec_two]
  rw [Finset.sum_congr rfl fun e _ ↦ hrow e]
  exact verticalJacobian_row_conservation hN hc₀ Jvol n θ α g hJvol hn_iface 0
    (Or.inl rfl) e' v' m

/-- **Vertical column Jacobian preserves total potential-temperature density for arbitrary
frozen slopes `α`**: for `1 ≤ N`, `c₀ ≠ 0`, `Jvol e k ≠ 0`, and single-valued interface metrics
`n`, `W_{ϱθ} ᵥ* J^V = 0`. -/
theorem verticalJacobian_hasJacobianInvariant_potTemp {Nz N : ℕ} (hN : 1 ≤ N)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0) :
    HasJacobianInvariant (verticalJacobian Nz N c₀ Jvol n θ α g)
      (potTempInvariantVec Nz N Jvol) := by
  rw [hasJacobianInvariant_iff]
  ext ⟨e', v', m⟩
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ e : Fin Nz,
      (∑ vk : Fin 3 × Fin (N + 1),
          potTempInvariantVec Nz N Jvol (e, vk) *
            verticalJacobian Nz N c₀ Jvol n θ α g (e, vk) (e', v', m)) =
        ∑ k : Fin (N + 1),
          (Jvol e k * gllRefWeights N k) *
            verticalJacobian Nz N c₀ Jvol n θ α g (e, 1, k) (e', v', m) := fun e ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [potTempInvariantVec_zero, potTempInvariantVec_one, potTempInvariantVec_two]
  rw [Finset.sum_congr rfl fun e _ ↦ hrow e]
  exact verticalJacobian_row_conservation hN hc₀ Jvol n θ α g hJvol hn_iface 1
    (Or.inr rfl) e' v' m

/-- Deduction of `HasJacobianInvariant` for `massInvariantVec` at the EOS-linearized slope
`α e k = γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)` directly from
`verticalResidual_dot_massInvariant_eq_zero` and `hasFDerivAt_verticalResidual`. -/
theorem verticalJacobian_hasJacobianInvariant_mass_of_linearization {Nz N : ℕ} (hN : 1 ≤ N)
    {p₀ R γ c₀ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R) (hc₀ : c₀ ≠ 0)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ) (hJvol : ∀ e k, Jvol e k ≠ 0)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0)
    {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ} (hρθ : ∀ e k, 0 < U (e, 1, k)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e k ↦
      γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)
    HasJacobianInvariant (verticalJacobian Nz N c₀ Jvol n θ α g)
      (massInvariantVec Nz N Jvol) :=
  isLinearInvariant_hasJacobianInvariant_of_hasFDerivAt
    (verticalResidual_dot_massInvariant_eq_zero hN p₀ R γ c₀ Jvol n θ g hJvol)
    (hasFDerivAt_verticalResidual hN hp₀ hR hc₀ Jvol n θ g hn_iface hρθ)

/-- Deduction of `HasJacobianInvariant` for `potTempInvariantVec` at the EOS-linearized slope
`α e k = γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)` directly from
`verticalResidual_dot_potTempInvariant_eq_zero` and `hasFDerivAt_verticalResidual`. -/
theorem verticalJacobian_hasJacobianInvariant_potTemp_of_linearization {Nz N : ℕ} (hN : 1 ≤ N)
    {p₀ R γ c₀ : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R) (hc₀ : c₀ ≠ 0)
    (Jvol n θ g : Fin Nz → Fin (N + 1) → ℝ) (hJvol : ∀ e k, Jvol e k ≠ 0)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0)
    {U : (Fin Nz × Fin 3 × Fin (N + 1)) → ℝ} (hρθ : ∀ e k, 0 < U (e, 1, k)) :
    let α : Fin Nz → Fin (N + 1) → ℝ := fun e k ↦
      γ * eosPressure p₀ R γ (U (e, 1, k)) / U (e, 1, k)
    HasJacobianInvariant (verticalJacobian Nz N c₀ Jvol n θ α g)
      (potTempInvariantVec Nz N Jvol) :=
  isLinearInvariant_hasJacobianInvariant_of_hasFDerivAt
    (verticalResidual_dot_potTempInvariant_eq_zero hN p₀ R γ c₀ Jvol n θ g hJvol)
    (hasFDerivAt_verticalResidual hN hp₀ hR hc₀ Jvol n θ g hn_iface hρθ)

end VerticalColumnInvariants

/-! ### 3. Full HEVI Conservation Corollary -/

section HEVIConservation

/-- Single-column full-state mass invariant vector on `Fin Nz × Fin (N + 1) × Fin 5`: equals
`J^{(e)}_k ω_k` at the density slot `c = 0` and `0` elsewhere. -/
noncomputable def colFullMassInvariantVec (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ) :
    (Fin Nz × Fin (N + 1) × Fin 5) → ℝ :=
  fun idx ↦ if idx.2.2 = 0 then Jvol idx.1 idx.2.1 * gllRefWeights N idx.2.1 else 0

/-- Single-column full-state potential-temperature density invariant vector on
`Fin Nz × Fin (N + 1) × Fin 5`: equals `J^{(e)}_k ω_k` at the `ϱθ` slot `c = 4` and `0`
elsewhere. -/
noncomputable def colFullPotTempInvariantVec (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) :
    (Fin Nz × Fin (N + 1) × Fin 5) → ℝ :=
  fun idx ↦ if idx.2.2 = 4 then Jvol idx.1 idx.2.1 * gllRefWeights N idx.2.1 else 0

lemma colFullMassInvariantVec_def (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (idx : Fin Nz × Fin (N + 1) × Fin 5) :
    colFullMassInvariantVec Nz N Jvol idx =
      if idx.2.2 = 0 then Jvol idx.1 idx.2.1 * gllRefWeights N idx.2.1 else 0 := by rfl

lemma colFullPotTempInvariantVec_def (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (idx : Fin Nz × Fin (N + 1) × Fin 5) :
    colFullPotTempInvariantVec Nz N Jvol idx =
      if idx.2.2 = 4 then Jvol idx.1 idx.2.1 * gllRefWeights N idx.2.1 else 0 := by rfl

@[simp, grind =] lemma colFullMassInvariantVec_zero (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    colFullMassInvariantVec Nz N Jvol (e, k, 0) = Jvol e k * gllRefWeights N k := by rfl

@[simp, grind =] lemma colFullMassInvariantVec_one (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    colFullMassInvariantVec Nz N Jvol (e, k, 1) = 0 := by rfl

@[simp, grind =] lemma colFullMassInvariantVec_two (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    colFullMassInvariantVec Nz N Jvol (e, k, 2) = 0 := by rfl

@[simp, grind =] lemma colFullMassInvariantVec_three (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    colFullMassInvariantVec Nz N Jvol (e, k, 3) = 0 := by rfl

@[simp, grind =] lemma colFullMassInvariantVec_four (Nz N : ℕ) (Jvol : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    colFullMassInvariantVec Nz N Jvol (e, k, 4) = 0 := by rfl

@[simp, grind =] lemma colFullPotTempInvariantVec_zero (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    colFullPotTempInvariantVec Nz N Jvol (e, k, 0) = 0 := by rfl

@[simp, grind =] lemma colFullPotTempInvariantVec_one (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    colFullPotTempInvariantVec Nz N Jvol (e, k, 1) = 0 := by rfl

@[simp, grind =] lemma colFullPotTempInvariantVec_two (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    colFullPotTempInvariantVec Nz N Jvol (e, k, 2) = 0 := by rfl

@[simp, grind =] lemma colFullPotTempInvariantVec_three (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    colFullPotTempInvariantVec Nz N Jvol (e, k, 3) = 0 := by rfl

@[simp, grind =] lemma colFullPotTempInvariantVec_four (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    colFullPotTempInvariantVec Nz N Jvol (e, k, 4) = Jvol e k * gllRefWeights N k := by rfl

/-- Left-multiplication of `columnLift Nz N ν` by `colFullMassInvariantVec` recovers the vertical
mass invariant `massInvariantVec` (`Wᵀ L = W_Vᵀ`). -/
theorem colFullMassInvariantVec_vecMul_columnLift (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    colFullMassInvariantVec Nz N Jvol ᵥ* columnLift Nz N ν = massInvariantVec Nz N Jvol := by
  ext ⟨e, v, k⟩
  have hdot :
      (colFullMassInvariantVec Nz N Jvol ᵥ* columnLift Nz N ν) (e, v, k) =
        colFullMassInvariantVec Nz N Jvol ⬝ᵥ
          (columnLift Nz N ν *ᵥ Pi.single (e, v, k) (1 : ℝ)) := by
    have h := Matrix.dotProduct_mulVec (colFullMassInvariantVec Nz N Jvol)
      (columnLift Nz N ν) (Pi.single (e, v, k) (1 : ℝ))
    simpa [dotProduct_single] using h.symm
  rw [hdot, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Fin.sum_univ_five]
      simp only [colFullMassInvariantVec_zero, colFullMassInvariantVec_one,
        colFullMassInvariantVec_two, colFullMassInvariantVec_three,
        colFullMassInvariantVec_four, zero_mul, add_zero, columnLift_mulVec,
        nodalLift_mulVec, mkEulerState_zero, Pi.single_apply, Prod.mk.injEq]
      fin_cases v <;> simp [massInvariantVec_zero, massInvariantVec_one, massInvariantVec_two]
    · intro k' _ hkk'
      rw [Fin.sum_univ_five]
      simp [colFullMassInvariantVec_zero, colFullMassInvariantVec_one,
        colFullMassInvariantVec_two, colFullMassInvariantVec_three,
        colFullMassInvariantVec_four, columnLift_mulVec, nodalLift_mulVec,
        Prod.mk.injEq, Ne.symm hkk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro e' _ hee'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    rw [Fin.sum_univ_five]
    simp [colFullMassInvariantVec_zero, colFullMassInvariantVec_one,
      colFullMassInvariantVec_two, colFullMassInvariantVec_three,
      colFullMassInvariantVec_four, columnLift_mulVec, nodalLift_mulVec,
      Prod.mk.injEq, Ne.symm hee']
  · intro he; exact absurd (Finset.mem_univ e) he

/-- Left-multiplication of `columnLift Nz N ν` by `colFullPotTempInvariantVec` recovers the
vertical potential-temperature density invariant `potTempInvariantVec` (`Wᵀ L = W_Vᵀ`). -/
theorem colFullPotTempInvariantVec_vecMul_columnLift (Nz N : ℕ)
    (Jvol : Fin Nz → Fin (N + 1) → ℝ) (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    colFullPotTempInvariantVec Nz N Jvol ᵥ* columnLift Nz N ν =
      potTempInvariantVec Nz N Jvol := by
  ext ⟨e, v, k⟩
  have hdot :
      (colFullPotTempInvariantVec Nz N Jvol ᵥ* columnLift Nz N ν) (e, v, k) =
        colFullPotTempInvariantVec Nz N Jvol ⬝ᵥ
          (columnLift Nz N ν *ᵥ Pi.single (e, v, k) (1 : ℝ)) := by
    have h := Matrix.dotProduct_mulVec (colFullPotTempInvariantVec Nz N Jvol)
      (columnLift Nz N ν) (Pi.single (e, v, k) (1 : ℝ))
    simpa [dotProduct_single] using h.symm
  rw [hdot, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Fin.sum_univ_five]
      simp only [colFullPotTempInvariantVec_zero, colFullPotTempInvariantVec_one,
        colFullPotTempInvariantVec_two, colFullPotTempInvariantVec_three,
        colFullPotTempInvariantVec_four, zero_mul, zero_add, columnLift_mulVec,
        nodalLift_mulVec, mkEulerState_four, Pi.single_apply, Prod.mk.injEq]
      fin_cases v <;>
        simp [potTempInvariantVec_zero, potTempInvariantVec_one, potTempInvariantVec_two]
    · intro k' _ hkk'
      rw [Fin.sum_univ_five]
      simp [colFullPotTempInvariantVec_zero, colFullPotTempInvariantVec_one,
        colFullPotTempInvariantVec_two, colFullPotTempInvariantVec_three,
        colFullPotTempInvariantVec_four, columnLift_mulVec, nodalLift_mulVec,
        Prod.mk.injEq, Ne.symm hkk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro e' _ hee'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    rw [Fin.sum_univ_five]
    simp [colFullPotTempInvariantVec_zero, colFullPotTempInvariantVec_one,
      colFullPotTempInvariantVec_two, colFullPotTempInvariantVec_three,
      colFullPotTempInvariantVec_four, columnLift_mulVec, nodalLift_mulVec,
      Prod.mk.injEq, Ne.symm hee']
  · intro he; exact absurd (Finset.mem_univ e) he

/-- Single-column approximate HEVI Jacobian `J = L * J^V * P` satisfies `W ᵥ* J = 0` for the
column mass invariant vector `colFullMassInvariantVec`. -/
theorem heviApproxJacobian_hasJacobianInvariant_mass {Nz N : ℕ} (hN : 1 ≤ N)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0)
    (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    HasJacobianInvariant
      (heviApproxJacobian Nz N ν (verticalJacobian Nz N c₀ Jvol n θ α g))
      (colFullMassInvariantVec Nz N Jvol) := by
  rw [heviApproxJacobian_def, hasJacobianInvariant_iff, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul, colFullMassInvariantVec_vecMul_columnLift,
    hasJacobianInvariant_iff.mp
      (verticalJacobian_hasJacobianInvariant_mass hN hc₀ Jvol n θ α g hJvol hn_iface),
    Matrix.zero_vecMul]

/-- Single-column approximate HEVI Jacobian `J = L * J^V * P` satisfies `W ᵥ* J = 0` for the
column potential-temperature density invariant vector `colFullPotTempInvariantVec`. -/
theorem heviApproxJacobian_hasJacobianInvariant_potTemp {Nz N : ℕ} (hN : 1 ≤ N)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ e k, Jvol e k ≠ 0)
    (hn_iface : ∀ e : Fin Nz, (he : e.1 + 1 < Nz) → n e (Fin.last N) = n ⟨e.1 + 1, he⟩ 0)
    (ν : Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    HasJacobianInvariant
      (heviApproxJacobian Nz N ν (verticalJacobian Nz N c₀ Jvol n θ α g))
      (colFullPotTempInvariantVec Nz N Jvol) := by
  rw [heviApproxJacobian_def, hasJacobianInvariant_iff, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul, colFullPotTempInvariantVec_vecMul_columnLift,
    hasJacobianInvariant_iff.mp
      (verticalJacobian_hasJacobianInvariant_potTemp hN hc₀ Jvol n θ α g hJvol hn_iface),
    Matrix.zero_vecMul]

/-- Global multi-column mass invariant vector on `ιH × (Fin Nz × Fin (N + 1) × Fin 5)`, scaling
each column's mass weights by its horizontal quadrature weight `ωH h`. -/
noncomputable def globalMassInvariantVec {ιH : Type*} (Nz N : ℕ) (ωH : ιH → ℝ)
    (Jvol : ιH → Fin Nz → Fin (N + 1) → ℝ) :
    (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ :=
  fun idx ↦ ωH idx.1 * colFullMassInvariantVec Nz N (Jvol idx.1) idx.2

/-- Global multi-column potential-temperature density invariant vector on
`ιH × (Fin Nz × Fin (N + 1) × Fin 5)`, scaling each column's `ϱθ` weights by `ωH h`. -/
noncomputable def globalPotTempInvariantVec {ιH : Type*} (Nz N : ℕ) (ωH : ιH → ℝ)
    (Jvol : ιH → Fin Nz → Fin (N + 1) → ℝ) :
    (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ :=
  fun idx ↦ ωH idx.1 * colFullPotTempInvariantVec Nz N (Jvol idx.1) idx.2

lemma globalMassInvariantVec_def {ιH : Type*} (Nz N : ℕ) (ωH : ιH → ℝ)
    (Jvol : ιH → Fin Nz → Fin (N + 1) → ℝ) :
    globalMassInvariantVec Nz N ωH Jvol =
      fun idx ↦ ωH idx.1 * colFullMassInvariantVec Nz N (Jvol idx.1) idx.2 := by rfl

lemma globalPotTempInvariantVec_def {ιH : Type*} (Nz N : ℕ) (ωH : ιH → ℝ)
    (Jvol : ιH → Fin Nz → Fin (N + 1) → ℝ) :
    globalPotTempInvariantVec Nz N ωH Jvol =
      fun idx ↦ ωH idx.1 * colFullPotTempInvariantVec Nz N (Jvol idx.1) idx.2 := by rfl

@[simp, grind =] lemma globalMassInvariantVec_apply {ιH : Type*} (Nz N : ℕ) (ωH : ιH → ℝ)
    (Jvol : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (idx : ιH × (Fin Nz × Fin (N + 1) × Fin 5)) :
    globalMassInvariantVec Nz N ωH Jvol idx =
      ωH idx.1 * colFullMassInvariantVec Nz N (Jvol idx.1) idx.2 := by rfl

@[simp, grind =] lemma globalPotTempInvariantVec_apply {ιH : Type*} (Nz N : ℕ) (ωH : ιH → ℝ)
    (Jvol : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (idx : ιH × (Fin Nz × Fin (N + 1) × Fin 5)) :
    globalPotTempInvariantVec Nz N ωH Jvol idx =
      ωH idx.1 * colFullPotTempInvariantVec Nz N (Jvol idx.1) idx.2 := by rfl

/-- Global block-diagonal approximate HEVI Jacobian `J = diag_{h : ιH} (L_h J^V_h P_h)` across
all horizontal columns `h : ιH`. -/
noncomputable def globalHeviApproxJacobian {ιH : Type*} [DecidableEq ιH]
    (Nz N : ℕ) (c₀ : ℝ) (Jvol n θ α g : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (ν : ιH → Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    Matrix (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) ℝ :=
  Matrix.of fun (h, r) (h', c) ↦
    if h = h' then
      heviApproxJacobian Nz N (ν h)
        (verticalJacobian Nz N c₀ (Jvol h) (n h) (θ h) (α h) (g h)) r c
    else 0

lemma globalHeviApproxJacobian_def {ιH : Type*} [DecidableEq ιH] (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n θ α g : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (ν : ιH → Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    globalHeviApproxJacobian Nz N c₀ Jvol n θ α g ν =
      Matrix.of fun (h, r) (h', c) ↦
        if h = h' then
          heviApproxJacobian Nz N (ν h)
            (verticalJacobian Nz N c₀ (Jvol h) (n h) (θ h) (α h) (g h)) r c
        else 0 := by rfl

@[simp, grind =] lemma globalHeviApproxJacobian_apply {ιH : Type*} [DecidableEq ιH]
    (Nz N : ℕ) (c₀ : ℝ) (Jvol n θ α g : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (ν : ιH → Fin Nz → Fin (N + 1) → Fin 3 → ℝ)
    (h h' : ιH) (r c : Fin Nz × Fin (N + 1) × Fin 5) :
    globalHeviApproxJacobian Nz N c₀ Jvol n θ α g ν (h, r) (h', c) =
      if h = h' then
        heviApproxJacobian Nz N (ν h)
          (verticalJacobian Nz N c₀ (Jvol h) (n h) (θ h) (α h) (g h)) r c
      else 0 := by rfl

/-- Global multi-column approximate HEVI Jacobian satisfies `W_mass ᵥ* J = 0` column by column. -/
theorem globalHeviApproxJacobian_hasJacobianInvariant_mass {ιH : Type*} [Fintype ιH]
    [DecidableEq ιH] {Nz N : ℕ} (hN : 1 ≤ N) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (ωH : ιH → ℝ) (Jvol n θ α g : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ h e k, Jvol h e k ≠ 0)
    (hn_iface : ∀ (h : ιH) (e : Fin Nz), (he : e.1 + 1 < Nz) →
      n h e (Fin.last N) = n h ⟨e.1 + 1, he⟩ 0)
    (ν : ιH → Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    HasJacobianInvariant (globalHeviApproxJacobian Nz N c₀ Jvol n θ α g ν)
      (globalMassInvariantVec Nz N ωH Jvol) := by
  rw [hasJacobianInvariant_iff]
  ext ⟨h', c⟩
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h']
  · simp only [globalMassInvariantVec_apply, globalHeviApproxJacobian_apply, ↓reduceIte,
      mul_assoc, ← Finset.mul_sum]
    have hcol := congrFun (hasJacobianInvariant_iff.mp
      (heviApproxJacobian_hasJacobianInvariant_mass hN hc₀ (Jvol h') (n h') (θ h')
        (α h') (g h') (hJvol h') (hn_iface h') (ν h'))) c
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol
    rw [hcol, mul_zero]
  · intro h _ hhh'
    simp [globalHeviApproxJacobian_apply, hhh']
  · intro hh'; exact absurd (Finset.mem_univ h') hh'

/-- Global multi-column approximate HEVI Jacobian satisfies `W_{ϱθ} ᵥ* J = 0` column by column. -/
theorem globalHeviApproxJacobian_hasJacobianInvariant_potTemp {ιH : Type*} [Fintype ιH]
    [DecidableEq ιH] {Nz N : ℕ} (hN : 1 ≤ N) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (ωH : ιH → ℝ) (Jvol n θ α g : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ h e k, Jvol h e k ≠ 0)
    (hn_iface : ∀ (h : ιH) (e : Fin Nz), (he : e.1 + 1 < Nz) →
      n h e (Fin.last N) = n h ⟨e.1 + 1, he⟩ 0)
    (ν : ιH → Fin Nz → Fin (N + 1) → Fin 3 → ℝ) :
    HasJacobianInvariant (globalHeviApproxJacobian Nz N c₀ Jvol n θ α g ν)
      (globalPotTempInvariantVec Nz N ωH Jvol) := by
  rw [hasJacobianInvariant_iff]
  ext ⟨h', c⟩
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h']
  · simp only [globalPotTempInvariantVec_apply, globalHeviApproxJacobian_apply, ↓reduceIte,
      mul_assoc, ← Finset.mul_sum]
    have hcol := congrFun (hasJacobianInvariant_iff.mp
      (heviApproxJacobian_hasJacobianInvariant_potTemp hN hc₀ (Jvol h') (n h') (θ h')
        (α h') (g h') (hJvol h') (hn_iface h') (ν h'))) c
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol
    rw [hcol, mul_zero]
  · intro h _ hhh'
    simp [globalHeviApproxJacobian_apply, hhh']
  · intro hh'; exact absurd (Finset.mem_univ h') hh'

/-- **Full HEVI Rosenbrock–W conservation of total mass and total potential-temperature density**:
whenever the full semi-discrete spatial operator `R` conserves total mass and total
potential-temperature density, any exact transformed Rosenbrock–W step with the approximate HEVI
Jacobian `globalHeviApproxJacobian` preserves both invariants. -/
theorem hevi_preserves_linear_invariants {s : ℕ} {ιH : Type*} [Fintype ιH] [DecidableEq ιH]
    {Nz N : ℕ} (hN : 1 ≤ N)
    {T : RosenbrockWannerTableau s} {γ₀ dt c₀ : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀)
    (hγ₀ : γ₀ ≠ 0) (hdt : dt ≠ 0) (hc₀ : c₀ ≠ 0)
    (ωH : ιH → ℝ) (Jvol n θ α g : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ h e k, Jvol h e k ≠ 0)
    (hn_iface : ∀ (h : ιH) (e : Fin Nz), (he : e.1 + 1 < Nz) →
      n h e (Fin.last N) = n h ⟨e.1 + 1, he⟩ 0)
    (ν : ιH → Fin Nz → Fin (N + 1) → Fin 3 → ℝ)
    {R : ((ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ) →
      (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ}
    {y₀ : (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ}
    {K : Fin s → (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ}
    (hR_mass : IsLinearInvariant R (globalMassInvariantVec Nz N ωH Jvol))
    (hR_potTemp : IsLinearInvariant R (globalPotTempInvariantVec Nz N ωH Jvol))
    (hK : T.IsTransformedStageSol γ₀ R
      (globalHeviApproxJacobian Nz N c₀ Jvol n θ α g ν) dt y₀ K) :
    globalMassInvariantVec Nz N ωH Jvol ⬝ᵥ T.transformedUpdate y₀ K =
        globalMassInvariantVec Nz N ωH Jvol ⬝ᵥ y₀ ∧
      globalPotTempInvariantVec Nz N ωH Jvol ⬝ᵥ T.transformedUpdate y₀ K =
        globalPotTempInvariantVec Nz N ωH Jvol ⬝ᵥ y₀ :=
  ⟨rosenbrockW_preserves_linear_invariant hα hγ hγ₀ hdt hR_mass
      (globalHeviApproxJacobian_hasJacobianInvariant_mass hN hc₀ ωH Jvol n θ α g hJvol hn_iface ν)
      hK,
    rosenbrockW_preserves_linear_invariant hα hγ hγ₀ hdt hR_potTemp
      (globalHeviApproxJacobian_hasJacobianInvariant_potTemp hN hc₀ ωH Jvol n θ α g hJvol
        hn_iface ν)
      hK⟩

/-- Specialization of `hevi_preserves_linear_invariants` to the three-stage $L$-stable SSP
Rosenbrock–W tableau `sspRosW3Tableau` with diagonal parameter `sspGammaHat`. -/
theorem sspRosW3Tableau_hevi_preserves_linear_invariants {ιH : Type*} [Fintype ιH] [DecidableEq ιH]
    {Nz N : ℕ} (hN : 1 ≤ N) {dt c₀ : ℝ} (hdt : dt ≠ 0) (hc₀ : c₀ ≠ 0)
    (ωH : ιH → ℝ) (Jvol n θ α g : ιH → Fin Nz → Fin (N + 1) → ℝ)
    (hJvol : ∀ h e k, Jvol h e k ≠ 0)
    (hn_iface : ∀ (h : ιH) (e : Fin Nz), (he : e.1 + 1 < Nz) →
      n h e (Fin.last N) = n h ⟨e.1 + 1, he⟩ 0)
    (ν : ιH → Fin Nz → Fin (N + 1) → Fin 3 → ℝ)
    {R : ((ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ) →
      (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ}
    {y₀ : (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ}
    {K : Fin 3 → (ιH × (Fin Nz × Fin (N + 1) × Fin 5)) → ℝ}
    (hR_mass : IsLinearInvariant R (globalMassInvariantVec Nz N ωH Jvol))
    (hR_potTemp : IsLinearInvariant R (globalPotTempInvariantVec Nz N ωH Jvol))
    (hK : sspRosW3Tableau.IsTransformedStageSol sspGammaHat R
      (globalHeviApproxJacobian Nz N c₀ Jvol n θ α g ν) dt y₀ K) :
    globalMassInvariantVec Nz N ωH Jvol ⬝ᵥ sspRosW3Tableau.transformedUpdate y₀ K =
        globalMassInvariantVec Nz N ωH Jvol ⬝ᵥ y₀ ∧
      globalPotTempInvariantVec Nz N ωH Jvol ⬝ᵥ sspRosW3Tableau.transformedUpdate y₀ K =
        globalPotTempInvariantVec Nz N ωH Jvol ⬝ᵥ y₀ :=
  hevi_preserves_linear_invariants hN sspRosW3Tableau_isStrictlyLowerAlpha
    sspRosW3Tableau_isLowerGammaWithDiag sspGammaHat_ne_zero hdt hc₀ ωH Jvol n θ α g hJvol
    hn_iface ν hR_mass hR_potTemp hK

end HEVIConservation

/-! ### 4. Concrete Two-Element Non-Vacuity Witness -/

section Witness

/-- Concrete two-element (`Nz = 2`), linear-degree (`N = 1`) vertical column non-vacuity witness
verifying that `massInvariantVec ≠ 0`, `potTempInvariantVec ≠ 0`, `verticalJacobian ≠ 0`, and
`HasJacobianInvariant` holds for both mass and potential-temperature density. -/
theorem verticalJacobian_linearInvariants_witness :
    let Jvol : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let n : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 300
    let α : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 400
    let g : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 9.81
    let JV := verticalJacobian 2 1 340 Jvol n θ α g
    massInvariantVec 2 1 Jvol ≠ 0 ∧
      potTempInvariantVec 2 1 Jvol ≠ 0 ∧
      HasJacobianInvariant JV (massInvariantVec 2 1 Jvol) ∧
      HasJacobianInvariant JV (potTempInvariantVec 2 1 Jvol) ∧
      JV ≠ 0 := by
  intro Jvol n θ α g JV
  have hw0 : 0 < gllRefWeights 1 0 := (isFSBPOperator_gll (le_refl 1)).weight_pos 0
  have hmass_ne : massInvariantVec 2 1 Jvol ≠ 0 := by
    intro h0
    have hval := congrFun h0 (0, 0, 0)
    simp only [massInvariantVec_zero, Pi.zero_apply, one_mul, Jvol] at hval
    linarith
  have hpot_ne : potTempInvariantVec 2 1 Jvol ≠ 0 := by
    intro h0
    have hval := congrFun h0 (0, 1, 0)
    simp only [potTempInvariantVec_one, Pi.zero_apply, one_mul, Jvol] at hval
    linarith
  have hJ_mass : HasJacobianInvariant JV (massInvariantVec 2 1 Jvol) :=
    verticalJacobian_hasJacobianInvariant_mass (le_refl 1) (by norm_num) Jvol n θ α g
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ rfl)
  have hJ_pot : HasJacobianInvariant JV (potTempInvariantVec 2 1 Jvol) :=
    verticalJacobian_hasJacobianInvariant_potTemp (le_refl 1) (by norm_num) Jvol n θ α g
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ rfl)
  have hJV_ne : JV ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 (0, 2, 0)) (0, 0, 0)
    simp only [JV, verticalJacobian_diag, jacBlockDiag_apply, jacBlockDiagSub_20,
      Matrix.neg_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.zero_apply, g] at hval
    norm_num at hval
  exact ⟨hmass_ne, hpot_ne, hJ_mass, hJ_pot, hJV_ne⟩

end Witness

end Papers.arxiv_2610_15775
