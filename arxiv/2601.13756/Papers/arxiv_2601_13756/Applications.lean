module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "A turnpike property in an
eigenvalue optimization problem", arXiv:2601.13756 (v1), https://arxiv.org/abs/2601.13756.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2601_13756.OptimalityAndSensitivities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Dynamical Applications and Optimal Control Reformulation for the RFM Eigenvalue Problem

Formalizes the two motivating dynamical systems applications from Section 2 and the discrete-time
optimal control reformulation from Section 6 of the paper:

1. **Ribosome Flow Model (RFM)**: the padded boundary state `rfmExtState`, the RFM ODE vector
   field `rfmVectorField`, trajectories `IsRfmTrajectory`, interior equilibria `IsRfmEquilibrium`,
   equal-flow characterization `isRfmEquilibrium_iff_eq_flow`, spectral steady-state formula
   `rfmSteadyState`, existence and direct uniqueness (`existsUnique_isRfmEquilibrium`), the
   production-rate identity `rfmRate_eq_steady_flow` and upper bound `rfmRate_lt_lam`, the
   specializations `rfmSteadyState_tildeLambda` (`1 / 2`) and `n = 1` (`rfmSteadyState_one`,
   `rfmRate_one_eq`), and the optimal steady-state symmetry and ratio identities
   (`optRfmSteadyState_rev`, `optRfmSteadyState_ratio`, `optRfmSteadyState_odd_mid`).
2. **Linear Mass-Spring Chain & Dyson Transformation**: the mass-spring acceleration
   `massSpringAccel`, solutions `IsMassSpringSolution`, Dyson parameters `dysonRates` and
   `dysonLambda`, the skew-symmetric tridiagonal matrix `dysonMatrix`, the Dyson coordinate map
   `dysonState` with ODE equivalence `hasDerivAt_dysonState`, the diagonal unitary similarity
   `dysonUnitary` (`dysonMatrix_conj_eq_rfmMatrix`), spectral and maximal-frequency equivalence
   (`spectrum_dysonMatrix_eq`, `isGreatest_dysonFreq_perronRoot`, `zero_mem_spectrum_dysonMatrix`),
   mechanical constraint equivalence `mechConstraint_iff_sum_dysonLambda`, and the `N = 2`
   two-mass oscillator reduction (`hasDerivAt_massSpring_two_diff`,
   `massSpring_two_freq_eq_perronRoot`).
3. **Discrete-Time Optimal Control Reformulation**: forward and converse equivalence between the
   RFM steady state / rate `(rfmSteadyState n u, rfmRate n u)` and the boundary-value recursion
   `x_{k+1} = 1 - R / (u_k x_k)` with `x_0 = 1`, `x_{n+1} = 0`
   (`rfmSteadyState_discrete_control_eq`, `eq_rfmSteadyState_of_discrete_control`).

## Main declarations

- **Ribosome Flow Model**: `rfmExtState`, `rfmVectorField`, `IsRfmTrajectory`, `IsRfmEquilibrium`,
  `rfmSteadyState`, `isRfmEquilibrium_iff_eq_flow`, `rfmSteadyState_mem_Ioo`,
  `rfmRate_eq_steady_flow`, `rfmRate_eq_last_steady_flow`, `isRfmEquilibrium_rfmSteadyState`,
  `eq_rfmSteadyState_of_isRfmEquilibrium`, `existsUnique_isRfmEquilibrium`, `rfmRate_lt_lam`,
  `rfmSteadyState_tildeLambda`, `rfmSteadyState_one`, `rfmRate_one_eq`, `optRfmSteadyState`,
  `optRfmSteadyState_rev`, `optRfmSteadyState_sub`, `optRfmSteadyState_ratio`,
  `optRfmSteadyState_odd_mid`.
- **Linear Mass-Spring Chain & Dyson Transformation**: `massSpringAccel`, `IsMassSpringSolution`,
  `dysonRates`, `dysonLambda`, `dysonMatrix`, `dysonMatrix_transpose_eq_neg`, `dysonState`,
  `hasDerivAt_dysonState`, `dysonUnitary`, `dysonUnitary_mem_unitaryGroup`,
  `dysonMatrix_conj_eq_rfmMatrix`, `spectrum_dysonMatrix_eq`, `isGreatest_dysonFreq_perronRoot`,
  `sSup_dysonFreq_eq_perronRoot`, `zero_mem_spectrum_dysonMatrix`,
  `mechConstraint_iff_sum_dysonLambda`, `hasDerivAt_massSpring_two_diff`,
  `massSpring_two_freq_eq_perronRoot`.
- **Discrete-Time Optimal Control**: `rfmSteadyState_discrete_control_eq`,
  `eq_rfmSteadyState_of_discrete_control`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.13756v1`):
- `\label{eq:rfmfull}`, `\label{eq:rfmshort}`: `rfmExtState`, `rfmVectorField`, `IsRfmTrajectory`.
- `\label{eq:eq_psati}`, `\label{eq:up_r}`: `IsRfmEquilibrium`,
  `isRfmEquilibrium_iff_eq_flow`, `rfmRate_eq_last_steady_flow`, `rfmRate_lt_lam`.
- `\label{eq:R_spect}`, `\label{eq:e_spet}`: `rfmSteadyState`, `rfmSteadyState_mem_Ioo`,
  `isRfmEquilibrium_rfmSteadyState`, `eq_rfmSteadyState_of_isRfmEquilibrium`,
  `existsUnique_isRfmEquilibrium`, `rfmRate_eq_steady_flow`.
- `\label{exa:n1}`, `\label{eq:eis_nonop}`: `rfmSteadyState_one`, `rfmRate_one_eq`,
  `rfmSteadyState_tildeLambda`.
- `\label{eq:steady_state_symm}`, `\label{eq:ratio}`: `optRfmSteadyState`,
  `optRfmSteadyState_rev`, `optRfmSteadyState_sub`, `optRfmSteadyState_ratio`,
  `optRfmSteadyState_odd_mid`.
- `\label{eq:masses_loc}`, `\label{eq:mech_constraint}`: `massSpringAccel`,
  `IsMassSpringSolution`, `dysonRates`, `dysonLambda`, `dysonMatrix`,
  `dysonMatrix_transpose_eq_neg`, `dysonState`, `hasDerivAt_dysonState`, `dysonUnitary`,
  `dysonMatrix_conj_eq_rfmMatrix`, `spectrum_dysonMatrix_eq`, `isGreatest_dysonFreq_perronRoot`,
  `zero_mem_spectrum_dysonMatrix`, `mechConstraint_iff_sum_dysonLambda`,
  `hasDerivAt_massSpring_two_diff`, `massSpring_two_freq_eq_perronRoot`.
- Section 6 (`main.tex:2419–2426`): `rfmSteadyState_discrete_control_eq`,
  `eq_rfmSteadyState_of_discrete_control`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13756

open scoped BigOperators Matrix ComplexConjugate
open Matrix

/-! ### 1. Ribosome Flow Model (RFM) ODE and Steady-State Spectral Representation -/

section RibosomeFlowModel

/-- Extended RFM state padding `x : Fin n → ℝ` with fixed boundary values `1` at `0` and `0` at
indices `> n`. -/
def rfmExtState (n : ℕ) (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h0 : i = 0 then 1 else if h : i ≤ n then x ⟨i - 1, by omega⟩ else 0

/-- Definitional expansion of `rfmExtState`. -/
theorem rfmExtState_def (n : ℕ) (x : Fin n → ℝ) (i : ℕ) :
    rfmExtState n x i =
      if h0 : i = 0 then 1 else if h : i ≤ n then x ⟨i - 1, by omega⟩ else 0 := rfl

@[simp, grind =] theorem rfmExtState_zero (n : ℕ) (x : Fin n → ℝ) :
    rfmExtState n x 0 = 1 := rfl

@[simp, grind =] theorem rfmExtState_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    rfmExtState n x (i.1 + 1) = x i := by
  rw [rfmExtState_def]; have hle : i.1 + 1 ≤ n := i.isLt; simp [hle]

@[simp, grind =] theorem rfmExtState_last (n : ℕ) (x : Fin n → ℝ) :
    rfmExtState n x (n + 1) = 0 := by
  rw [rfmExtState_def]
  have hnot : ¬ (n + 1 ≤ n) := by omega
  simp [hnot]

/-- For `n < i`, `rfmExtState n x i = 0`. -/
theorem rfmExtState_of_gt {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (hi : n < i) :
    rfmExtState n x i = 0 := by
  rw [rfmExtState_def]
  have hne : i ≠ 0 := by omega
  have hnot : ¬ (i ≤ n) := by omega
  simp [hne, hnot]

/-- RFM ODE vector field at site `i : Fin n`:
`λ_i * rfmExtState n x i * (1 - x_i) - λ_{i+1} * x_i * (1 - rfmExtState n x (i + 2))`. -/
def rfmVectorField (n : ℕ) (lam : Fin (n + 1) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  lam ⟨i.1, by omega⟩ * rfmExtState n x i.1 * (1 - x i) -
    lam ⟨i.1 + 1, by omega⟩ * x i * (1 - rfmExtState n x (i.1 + 2))

/-- Definitional expansion of `rfmVectorField`. -/
theorem rfmVectorField_def (n : ℕ) (lam : Fin (n + 1) → ℝ) (x : Fin n → ℝ) :
    rfmVectorField n lam x = fun i : Fin n ↦
      lam ⟨i.1, by omega⟩ * rfmExtState n x i.1 * (1 - x i) -
        lam ⟨i.1 + 1, by omega⟩ * x i * (1 - rfmExtState n x (i.1 + 2)) := rfl

@[simp, grind =] theorem rfmVectorField_apply (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    rfmVectorField n lam x i =
      lam ⟨i.1, by omega⟩ * rfmExtState n x i.1 * (1 - x i) -
        lam ⟨i.1 + 1, by omega⟩ * x i * (1 - rfmExtState n x (i.1 + 2)) := rfl

/-- Predicate expressing that `x : ℝ → Fin n → ℝ` is a differentiable solution of the RFM ODE
with transition rates `lam`. -/
def IsRfmTrajectory (n : ℕ) (lam : Fin (n + 1) → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (rfmVectorField n lam (x t) i) t

/-- Definitional expansion of `IsRfmTrajectory`. -/
theorem isRfmTrajectory_def (n : ℕ) (lam : Fin (n + 1) → ℝ) (x : ℝ → Fin n → ℝ) :
    IsRfmTrajectory n lam x ↔
      ∀ t : ℝ, ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (rfmVectorField n lam (x t) i) t :=
  Iff.rfl

/-- Interior equilibrium predicate for the RFM: `e ∈ (0, 1)^n` and `rfmVectorField n lam e = 0`. -/
def IsRfmEquilibrium (n : ℕ) (lam : Fin (n + 1) → ℝ) (e : Fin n → ℝ) : Prop :=
  (∀ i, e i ∈ Set.Ioo (0 : ℝ) 1) ∧ rfmVectorField n lam e = 0

/-- Definitional expansion of `IsRfmEquilibrium`. -/
theorem isRfmEquilibrium_def (n : ℕ) (lam : Fin (n + 1) → ℝ) (e : Fin n → ℝ) :
    IsRfmEquilibrium n lam e ↔ (∀ i, e i ∈ Set.Ioo (0 : ℝ) 1) ∧ rfmVectorField n lam e = 0 :=
  Iff.rfl

/-- Spectral representation of the RFM steady state:
`e_i = v_{i+2} / (√(λ_{i+1}) * σ * v_{i+1})`. -/
noncomputable def rfmSteadyState (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 2, by omega⟩ /
    (Real.sqrt (lam i.succ) * Matrix.perronRoot (rfmMatrix n lam) *
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩)

/-- Definitional expansion of `rfmSteadyState`. -/
theorem rfmSteadyState_def (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    rfmSteadyState n lam = fun i : Fin n ↦
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 2, by omega⟩ /
        (Real.sqrt (lam i.succ) * Matrix.perronRoot (rfmMatrix n lam) *
          Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩) := rfl

@[simp, grind =] theorem rfmSteadyState_apply (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : Fin n) :
    rfmSteadyState n lam i =
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 2, by omega⟩ /
        (Real.sqrt (lam i.succ) * Matrix.perronRoot (rfmMatrix n lam) *
          Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩) := rfl

/-- Characterization of an interior RFM equilibrium by equality of all chain flows
`λ_k * e_k * (1 - e_{k+1})`. -/
theorem isRfmEquilibrium_iff_eq_flow {n : ℕ} {lam : Fin (n + 1) → ℝ} {e : Fin n → ℝ} :
    IsRfmEquilibrium n lam e ↔
      (∀ i, e i ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ i j : Fin (n + 1),
          lam i * rfmExtState n e i.1 * (1 - rfmExtState n e (i.1 + 1)) =
            lam j * rfmExtState n e j.1 * (1 - rfmExtState n e (j.1 + 1)) := by
  let flow : Fin (n + 1) → ℝ :=
    fun k ↦ lam k * rfmExtState n e k.1 * (1 - rfmExtState n e (k.1 + 1))
  have hvec : ∀ i : Fin n, rfmVectorField n lam e i = flow i.castSucc - flow i.succ := fun i ↦ by
    rw [rfmVectorField_apply]
    have hs : rfmExtState n e (i.1 + 1) = e i := rfmExtState_succ e i
    change lam i.castSucc * rfmExtState n e i.1 * (1 - e i) -
        lam i.succ * e i * (1 - rfmExtState n e (i.1 + 2)) =
      lam i.castSucc * rfmExtState n e i.castSucc.1 * (1 - rfmExtState n e (i.castSucc.1 + 1)) -
        lam i.succ * rfmExtState n e i.succ.1 * (1 - rfmExtState n e (i.succ.1 + 1))
    simp only [Fin.val_castSucc, Fin.val_succ, hs]
  rw [isRfmEquilibrium_def]; refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hvf
    have hstep : ∀ i : Fin n, flow i.castSucc = flow i.succ := fun i ↦ by
      have hi := congrFun hvf i; rw [Pi.zero_apply, hvec i, sub_eq_zero] at hi; exact hi
    have hconst : ∀ m : ℕ, ∀ hm : m < n + 1, flow ⟨m, hm⟩ = flow 0 := by
      intro m
      induction m with
      | zero => intro hm; rfl
      | succ m ih =>
        intro hm
        have hm0 : m < n := by omega
        have heq := hstep ⟨m, hm0⟩
        rw [show (⟨m, hm0⟩ : Fin n).succ = ⟨m + 1, hm⟩ from Fin.ext rfl,
          show (⟨m, hm0⟩ : Fin n).castSucc = ⟨m, by omega⟩ from Fin.ext rfl] at heq
        exact heq.symm.trans (ih (by omega))
    intro i j; exact (hconst i.1 i.2).trans (hconst j.1 j.2).symm
  · intro hflow
    ext i
    rw [Pi.zero_apply, hvec i]
    have heq := hflow i.castSucc i.succ
    change flow i.castSucc = flow i.succ at heq
    rw [heq, sub_self]

private lemma rfmMatrix_mulVec_apply_of_pos {n : ℕ} {lam : Fin (n + 1) → ℝ} (v : Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) :
    (rfmMatrix n lam *ᵥ v) i =
      (if h : 0 < i.1 then (Real.sqrt (lam ⟨i.1 - 1, by omega⟩))⁻¹ * v ⟨i.1 - 1, by omega⟩
        else 0) +
      (if h : i.1 + 1 < n + 2 then (Real.sqrt (lam ⟨i.1, by omega⟩))⁻¹ * v ⟨i.1 + 1, h⟩
        else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin (n + 2), rfmMatrix n lam i j * v j =
      (∑ j : Fin (n + 2), if j.1 + 1 = i.1 then rfmMatrix n lam i j * v j else 0) +
      (∑ j : Fin (n + 2), if i.1 + 1 = j.1 then rfmMatrix n lam i j * v j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.1 + 1 = i.1
    · simp [h1, show i.1 + 1 ≠ j.1 by omega]
    · by_cases h2 : i.1 + 1 = j.1
      · simp [h1, h2]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [h1, h2, rfmMatrix_eq_zero_of_dist_gt_one n lam hij h2 h1]
  rw [hsplit]
  congr 1
  · split_ifs with hi0
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have hp := rfmMatrix_pred n lam ⟨i.1 - 1, by omega⟩
        rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = i from Fin.ext (by dsimp; omega)] at hp
        rw [hp, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]
      · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · split_ifs with hi1
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi1⟩]
      · have hs := rfmMatrix_succ n lam ⟨i.1, by omega⟩
        rw [show (⟨i.1, by omega⟩ : Fin (n + 2)) = i from rfl] at hs
        simp [hs]
      · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma mulVec_perronVec_rfmMatrix_zero {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    (Real.sqrt (lam 0))⁻¹ * Matrix.perronVec (rfmMatrix n lam) ⟨1, by omega⟩ =
      Matrix.perronRoot (rfmMatrix n lam) * Matrix.perronVec (rfmMatrix n lam) 0 := by
  have hrow := congrFun (Matrix.mulVec_perronVec (isIrreducible_rfmMatrix hlam)) 0
  rw [rfmMatrix_mulVec_apply_of_pos, Pi.smul_apply, smul_eq_mul] at hrow
  simpa using hrow

private lemma mulVec_perronVec_rfmMatrix_interior {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (i : Fin n) :
    (Real.sqrt (lam i.castSucc))⁻¹ * Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ +
      (Real.sqrt (lam i.succ))⁻¹ * Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 2, by omega⟩ =
      Matrix.perronRoot (rfmMatrix n lam) *
        Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩ := by
  have hrow := congrFun (Matrix.mulVec_perronVec (isIrreducible_rfmMatrix hlam)) ⟨i.1 + 1, by omega⟩
  rw [rfmMatrix_mulVec_apply_of_pos, Pi.smul_apply, smul_eq_mul] at hrow
  have h0 : 0 < (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).1 := by dsimp; omega
  have h1 : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).1 + 1 < n + 2 := by dsimp; omega
  simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel] at hrow
  have hcs : (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext rfl
  have hs : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
  have h2 : (⟨i.1 + 1 + 1, h1⟩ : Fin (n + 2)) = ⟨i.1 + 2, by omega⟩ := Fin.ext rfl
  rw [hcs, hs, h2] at hrow
  exact hrow

private lemma mulVec_perronVec_rfmMatrix_last {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    (Real.sqrt (lam ⟨n, Nat.lt_succ_self n⟩))⁻¹ * Matrix.perronVec (rfmMatrix n lam) ⟨n, by omega⟩ =
      Matrix.perronRoot (rfmMatrix n lam) *
        Matrix.perronVec (rfmMatrix n lam) ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
  have hrow := congrFun (Matrix.mulVec_perronVec (isIrreducible_rfmMatrix hlam))
    ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  rw [rfmMatrix_mulVec_apply_of_pos, Pi.smul_apply, smul_eq_mul] at hrow
  have h0 : 0 < (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 := by dsimp; omega
  have hnot : ¬ ((⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 + 1 < n + 2) := by
    dsimp; omega
  simpa [h0, hnot] using hrow

private lemma one_sub_rfmSteadyState_eq {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (i : Fin n) :
    1 - rfmSteadyState n lam i =
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ /
        (Real.sqrt (lam i.castSucc) * Matrix.perronRoot (rfmMatrix n lam) *
          Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩) := by
  have hirr := isIrreducible_rfmMatrix hlam
  have hσ : 0 < Matrix.perronRoot (rfmMatrix n lam) := perronRoot_rfmMatrix_pos hlam
  have hv1 : 0 < Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩ :=
    Matrix.perronVec_pos hirr _
  have hs0 : Real.sqrt (lam i.castSucc) ≠ 0 := (Real.sqrt_pos.mpr (hlam i.castSucc)).ne'
  have hs1 : Real.sqrt (lam i.succ) ≠ 0 := (Real.sqrt_pos.mpr (hlam i.succ)).ne'
  have hspec := mulVec_perronVec_rfmMatrix_interior hlam i
  rw [rfmSteadyState_apply]
  field_simp [hs0, hs1, hσ.ne', hv1.ne']
  have hspec' : (Real.sqrt (lam i.castSucc))⁻¹ *
        Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
        (Real.sqrt (lam i.castSucc) * Real.sqrt (lam i.succ)) +
      (Real.sqrt (lam i.succ))⁻¹ *
        Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 2, by omega⟩ *
        (Real.sqrt (lam i.castSucc) * Real.sqrt (lam i.succ)) =
      Matrix.perronRoot (rfmMatrix n lam) *
        Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩ *
        (Real.sqrt (lam i.castSucc) * Real.sqrt (lam i.succ)) := by
    linarith [congrArg (· * (Real.sqrt (lam i.castSucc) * Real.sqrt (lam i.succ))) hspec]
  have h1 : (Real.sqrt (lam i.castSucc))⁻¹ * Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
      (Real.sqrt (lam i.castSucc) * Real.sqrt (lam i.succ)) =
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ * Real.sqrt (lam i.succ) := by
    field_simp [hs0]
  have h2 : (Real.sqrt (lam i.succ))⁻¹ * Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 2, by omega⟩ *
      (Real.sqrt (lam i.castSucc) * Real.sqrt (lam i.succ)) =
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 2, by omega⟩ * Real.sqrt (lam i.castSucc) := by
    field_simp [hs1]
  linarith [hspec', h1, h2]

/-- Every coordinate of `rfmSteadyState n lam` lies in `(0, 1)` when `∀ i, 0 < lam i`. -/
theorem rfmSteadyState_mem_Ioo {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i)
    (i : Fin n) : rfmSteadyState n lam i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hirr := isIrreducible_rfmMatrix hlam
  have hσ : 0 < Matrix.perronRoot (rfmMatrix n lam) := perronRoot_rfmMatrix_pos hlam
  have hv_pos : ∀ j : Fin (n + 2), 0 < Matrix.perronVec (rfmMatrix n lam) j :=
    Matrix.perronVec_pos hirr
  refine ⟨?_, ?_⟩
  · rw [rfmSteadyState_apply]
    exact div_pos (hv_pos _) (mul_pos (mul_pos (Real.sqrt_pos.mpr (hlam _)) hσ) (hv_pos _))
  · rw [← sub_pos, one_sub_rfmSteadyState_eq hlam i]
    exact div_pos (hv_pos _) (mul_pos (mul_pos (Real.sqrt_pos.mpr (hlam _)) hσ) (hv_pos _))

/-- Spectral steady-state flow identity: for `1 ≤ n` and `0 < lam`, every chain flow of
`rfmSteadyState n lam` equals `rfmRate n lam = (perronRoot (rfmMatrix n lam)) ^ (-2 : ℤ)`. -/
theorem rfmRate_eq_steady_flow {n : ℕ} (hn : 1 ≤ n) {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (i : Fin (n + 1)) :
    rfmRate n lam =
      lam i * rfmExtState n (rfmSteadyState n lam) i.1 *
        (1 - rfmExtState n (rfmSteadyState n lam) (i.1 + 1)) := by
  have hirr := isIrreducible_rfmMatrix hlam
  have hσ : 0 < Matrix.perronRoot (rfmMatrix n lam) := perronRoot_rfmMatrix_pos hlam
  have hv_pos : ∀ j : Fin (n + 2), 0 < Matrix.perronVec (rfmMatrix n lam) j :=
    Matrix.perronVec_pos hirr
  have hr_eq : rfmRate n lam = (Matrix.perronRoot (rfmMatrix n lam) ^ 2)⁻¹ := by
    rw [rfmRate_def, _root_.zpow_neg, zpow_two, _root_.inv_inj, sq]
  rw [hr_eq]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have h0n : rfmExtState n (rfmSteadyState n lam) 1 = rfmSteadyState n lam ⟨0, hn⟩ :=
      rfmExtState_succ (rfmSteadyState n lam) ⟨0, hn⟩
    rw [Fin.val_zero, rfmExtState_zero, mul_one, zero_add, h0n,
      one_sub_rfmSteadyState_eq hlam ⟨0, hn⟩]
    have hrow0 := mulVec_perronVec_rfmMatrix_zero hlam
    have hs0 : Real.sqrt (lam 0) ≠ 0 := (Real.sqrt_pos.mpr (hlam 0)).ne'
    have hv0 : Matrix.perronVec (rfmMatrix n lam) 0 ≠ 0 := (hv_pos 0).ne'
    have hsq0 : Real.sqrt (lam 0) ^ 2 = lam 0 := Real.sq_sqrt (hlam 0).le
    have hcast : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
    have hval1 : (⟨(⟨0, hn⟩ : Fin n).1 + 1, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := rfl
    have hval0 : (⟨(⟨0, hn⟩ : Fin n).1, by omega⟩ : Fin (n + 2)) = 0 := rfl
    rw [hcast, hval1, hval0]
    have hrel : Matrix.perronVec (rfmMatrix n lam) ⟨1, by omega⟩ =
        Real.sqrt (lam 0) * Matrix.perronRoot (rfmMatrix n lam) *
          Matrix.perronVec (rfmMatrix n lam) 0 := by
      have h1 := congrArg (· * Real.sqrt (lam 0)) hrow0
      field_simp [hs0] at h1
      linarith
    rw [hrel]
    field_simp [hs0, hσ.ne', hv0]
    rw [hsq0]
  · by_cases hin : i.1 = n
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
      subst hi_eq
      have he_n : rfmExtState n (rfmSteadyState n lam) n =
          rfmSteadyState n lam ⟨n - 1, by omega⟩ := by
        have h := rfmExtState_succ (rfmSteadyState n lam) ⟨n - 1, by omega⟩
        rwa [show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega] at h
      have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by simp; omega)
      rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = n from rfl, he_n, rfmExtState_last,
        sub_zero, mul_one, rfmSteadyState_apply, hsucc]
      have hrown := mulVec_perronVec_rfmMatrix_last hlam
      have hsn : Real.sqrt (lam ⟨n, Nat.lt_succ_self n⟩) ≠ 0 :=
        (Real.sqrt_pos.mpr (hlam ⟨n, Nat.lt_succ_self n⟩)).ne'
      have hvnp : Matrix.perronVec (rfmMatrix n lam) ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ≠ 0 :=
        (hv_pos _).ne'
      have hsqn : Real.sqrt (lam ⟨n, Nat.lt_succ_self n⟩) ^ 2 = lam ⟨n, Nat.lt_succ_self n⟩ :=
        Real.sq_sqrt (hlam ⟨n, Nat.lt_succ_self n⟩).le
      have hvaln1 : (⟨(⟨n - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ : Fin (n + 2)) =
          ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
      have hvaln2 : (⟨(⟨n - 1, by omega⟩ : Fin n).1 + 2, by omega⟩ : Fin (n + 2)) =
          ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext (by dsimp; omega)
      rw [hvaln1, hvaln2]
      have hrel : Matrix.perronVec (rfmMatrix n lam) ⟨n, by omega⟩ =
          Real.sqrt (lam ⟨n, Nat.lt_succ_self n⟩) * Matrix.perronRoot (rfmMatrix n lam) *
            Matrix.perronVec (rfmMatrix n lam) ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        have h1 := congrArg (· * Real.sqrt (lam ⟨n, Nat.lt_succ_self n⟩)) hrown
        field_simp [hsn] at h1
        linarith
      rw [hrel]
      field_simp [hsn, hσ.ne', hvnp]
      rw [hsqn]
    · have hi1 : 1 ≤ i.1 := by omega
      have hi_lt : i.1 < n := by omega
      let j1 : Fin n := ⟨i.1 - 1, by omega⟩
      let j2 : Fin n := ⟨i.1, hi_lt⟩
      have hj1_succ : j1.1 + 1 = i.1 := by dsimp [j1]; omega
      have hj1_s : j1.succ = i := Fin.ext hj1_succ
      have hj2_cs : j2.castSucc = i := Fin.ext rfl
      have hs1 : rfmExtState n (rfmSteadyState n lam) i.1 = rfmSteadyState n lam j1 := by
        have h := rfmExtState_succ (rfmSteadyState n lam) j1
        rwa [hj1_succ] at h
      have hs2 : rfmExtState n (rfmSteadyState n lam) (i.1 + 1) = rfmSteadyState n lam j2 :=
        rfmExtState_succ (rfmSteadyState n lam) j2
      rw [hs1, hs2, rfmSteadyState_apply, one_sub_rfmSteadyState_eq hlam j2, hj1_s, hj2_cs]
      have hsi : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
      have hsqi : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam i).le
      have hv_a : Matrix.perronVec (rfmMatrix n lam) ⟨j1.1 + 1, by omega⟩ ≠ 0 := (hv_pos _).ne'
      have hv_b : Matrix.perronVec (rfmMatrix n lam) ⟨j1.1 + 2, by omega⟩ ≠ 0 := (hv_pos _).ne'
      have hidx1 : (⟨j2.1, by omega⟩ : Fin (n + 2)) = ⟨j1.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [j1, j2]; omega)
      have hidx2 : (⟨j2.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨j1.1 + 2, by omega⟩ :=
        Fin.ext (by dsimp [j1, j2]; omega)
      rw [hidx1, hidx2]
      field_simp [hsi, hσ.ne', hv_a, hv_b]
      rw [hsqi]

/-- Steady-state production rate formula `R(λ) = λ_n * e_{n-1}` (1-based `λ_n * e_n`) for
`1 ≤ n` and `0 < λ`. -/
theorem rfmRate_eq_last_steady_flow {n : ℕ} (hn : 1 ≤ n) {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    rfmRate n lam = lam ⟨n, Nat.lt_succ_self n⟩ * rfmSteadyState n lam ⟨n - 1, by omega⟩ := by
  have h := rfmRate_eq_steady_flow hn hlam ⟨n, Nat.lt_succ_self n⟩
  have he_n : rfmExtState n (rfmSteadyState n lam) n =
      rfmSteadyState n lam ⟨n - 1, by omega⟩ := by
    have hs := rfmExtState_succ (rfmSteadyState n lam) ⟨n - 1, by omega⟩
    rwa [show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega] at hs
  rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = n from rfl, he_n, rfmExtState_last,
    sub_zero, mul_one] at h
  exact h

/-- For strictly positive transition rates `lam`, `rfmSteadyState n lam` is an interior
equilibrium of the RFM. -/
theorem isRfmEquilibrium_rfmSteadyState {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) : IsRfmEquilibrium n lam (rfmSteadyState n lam) := by
  rw [isRfmEquilibrium_iff_eq_flow]
  refine ⟨rfmSteadyState_mem_Ioo hlam, fun i j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    rw [hi, hj]
  · rw [← rfmRate_eq_steady_flow hn hlam i, ← rfmRate_eq_steady_flow hn hlam j]

/-- Direct uniqueness of the interior RFM equilibrium by telescoping monotonicity: any
`IsRfmEquilibrium n lam e` equals `rfmSteadyState n lam`. -/
theorem eq_rfmSteadyState_of_isRfmEquilibrium {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) {e : Fin n → ℝ} (he : IsRfmEquilibrium n lam e) :
    e = rfmSteadyState n lam := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · let e' := rfmSteadyState n lam
    have he' : IsRfmEquilibrium n lam e' := isRfmEquilibrium_rfmSteadyState hlam
    obtain ⟨he_oo, he_flow⟩ := isRfmEquilibrium_iff_eq_flow.mp he
    obtain ⟨he'_oo, he'_flow⟩ := isRfmEquilibrium_iff_eq_flow.mp he'
    let R : ℝ := lam ⟨n, Nat.lt_succ_self n⟩ * e ⟨n - 1, by omega⟩
    let R' : ℝ := lam ⟨n, Nat.lt_succ_self n⟩ * e' ⟨n - 1, by omega⟩
    have hR_eq : ∀ k : Fin (n + 1),
        lam k * rfmExtState n e k.1 * (1 - rfmExtState n e (k.1 + 1)) = R := fun k ↦ by
      have h := he_flow k ⟨n, Nat.lt_succ_self n⟩
      have he_n : rfmExtState n e n = e ⟨n - 1, by omega⟩ := by
        have hs := rfmExtState_succ e ⟨n - 1, by omega⟩
        rwa [show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega] at hs
      rwa [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = n from rfl, he_n,
        rfmExtState_last, sub_zero, mul_one] at h
    have hR'_eq : ∀ k : Fin (n + 1),
        lam k * rfmExtState n e' k.1 * (1 - rfmExtState n e' (k.1 + 1)) = R' := fun k ↦ by
      have h := he'_flow k ⟨n, Nat.lt_succ_self n⟩
      have he_n : rfmExtState n e' n = e' ⟨n - 1, by omega⟩ := by
        have hs := rfmExtState_succ e' ⟨n - 1, by omega⟩
        rwa [show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega] at hs
      rwa [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = n from rfl, he_n,
        rfmExtState_last, sub_zero, mul_one] at h
    have hmono : ∀ {a b : Fin n → ℝ},
        (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) → (∀ i, b i ∈ Set.Ioo (0 : ℝ) 1) →
        ∀ Ra Rb : ℝ,
          (∀ k : Fin (n + 1),
            lam k * rfmExtState n a k.1 * (1 - rfmExtState n a (k.1 + 1)) = Ra) →
          (∀ k : Fin (n + 1),
            lam k * rfmExtState n b k.1 * (1 - rfmExtState n b (k.1 + 1)) = Rb) →
          Ra ≤ Rb → ∀ i : Fin n, b i ≤ a i := by
      intro a b ha_oo hb_oo Ra Rb hRa hRb hRab i
      suffices h : ∀ m : ℕ, ∀ hm : m < n, b ⟨m, hm⟩ ≤ a ⟨m, hm⟩ from h i.1 i.2
      intro m
      induction m with
      | zero =>
        intro hm
        have ha0 := hRa 0
        have hb0 := hRb 0
        have ha_s : rfmExtState n a 1 = a ⟨0, hm⟩ := rfmExtState_succ a ⟨0, hm⟩
        have hb_s : rfmExtState n b 1 = b ⟨0, hm⟩ := rfmExtState_succ b ⟨0, hm⟩
        rw [Fin.val_zero, rfmExtState_zero, mul_one, zero_add, ha_s] at ha0
        rw [Fin.val_zero, rfmExtState_zero, mul_one, zero_add, hb_s] at hb0
        have hlam0 := hlam 0
        nlinarith
      | succ m ih =>
        intro hm
        have hm0 : m < n := by omega
        have hprev : b ⟨m, hm0⟩ ≤ a ⟨m, hm0⟩ := ih hm0
        let k : Fin (n + 1) := ⟨m + 1, by omega⟩
        have hak := hRa k
        have hbk := hRb k
        have hkm : k.1 = (⟨m, hm0⟩ : Fin n).1 + 1 := rfl
        have hkmp : k.1 + 1 = (⟨m + 1, hm⟩ : Fin n).1 + 1 := rfl
        rw [hkm, rfmExtState_succ, show (⟨m, hm0⟩ : Fin n).1 + 1 + 1 =
          (⟨m + 1, hm⟩ : Fin n).1 + 1 from rfl, rfmExtState_succ] at hak hbk
        have hlamk : 0 < lam k := hlam k
        have hb_pos : 0 < b ⟨m, hm0⟩ := (hb_oo ⟨m, hm0⟩).1
        have ha_lt1 : a ⟨m + 1, hm⟩ < 1 := (ha_oo ⟨m + 1, hm⟩).2
        have hstep1 : lam k * b ⟨m, hm0⟩ * (1 - a ⟨m + 1, hm⟩) ≤
            lam k * a ⟨m, hm0⟩ * (1 - a ⟨m + 1, hm⟩) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprev hlamk.le) (by linarith)
        have hstep2 : lam k * b ⟨m, hm0⟩ * (1 - a ⟨m + 1, hm⟩) ≤
            lam k * b ⟨m, hm0⟩ * (1 - b ⟨m + 1, hm⟩) := by linarith
        have hpos_coeff : 0 < lam k * b ⟨m, hm0⟩ := mul_pos hlamk hb_pos
        linarith [le_of_mul_le_mul_left hstep2 hpos_coeff]
    have hRR' : R = R' := by
      rcases le_total R R' with hle | hle
      · have hle_n : e' ⟨n - 1, by omega⟩ ≤ e ⟨n - 1, by omega⟩ :=
          hmono he_oo he'_oo R R' hR_eq hR'_eq hle ⟨n - 1, by omega⟩
        have hR'_le_R : R' ≤ R :=
          mul_le_mul_of_nonneg_left hle_n (hlam ⟨n, Nat.lt_succ_self n⟩).le
        exact le_antisymm hle hR'_le_R
      · have hle_n : e ⟨n - 1, by omega⟩ ≤ e' ⟨n - 1, by omega⟩ :=
          hmono he'_oo he_oo R' R hR'_eq hR_eq hle ⟨n - 1, by omega⟩
        have hR_le_R' : R ≤ R' :=
          mul_le_mul_of_nonneg_left hle_n (hlam ⟨n, Nat.lt_succ_self n⟩).le
        exact le_antisymm hR_le_R' hle
    ext i
    exact le_antisymm
      (hmono he'_oo he_oo R' R hR'_eq hR_eq hRR'.symm.le i)
      (hmono he_oo he'_oo R R' hR_eq hR'_eq hRR'.le i)

/-- Existence and uniqueness of the interior RFM equilibrium for positive transition rates. -/
theorem existsUnique_isRfmEquilibrium {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∃! e, IsRfmEquilibrium n lam e :=
  ⟨rfmSteadyState n lam, isRfmEquilibrium_rfmSteadyState hlam,
    fun _ he ↦ eq_rfmSteadyState_of_isRfmEquilibrium hlam he⟩

/-- Upper bound `R(λ) < λ_i` for every `i : Fin (n + 1)` when `1 ≤ n` and `0 < λ`. -/
theorem rfmRate_lt_lam {n : ℕ} (hn : 1 ≤ n) {lam : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i)
    (i : Fin (n + 1)) : rfmRate n lam < lam i := by
  have hoo := rfmSteadyState_mem_Ioo hlam
  rw [rfmRate_eq_steady_flow hn hlam i]
  by_cases hi0 : i.1 = 0
  · rw [hi0, rfmExtState_zero, mul_one, zero_add,
      show (1 : ℕ) = (⟨0, hn⟩ : Fin n).1 + 1 from rfl, rfmExtState_succ]
    have hlt1 : 1 - rfmSteadyState n lam ⟨0, hn⟩ < 1 := by linarith [(hoo ⟨0, hn⟩).1]
    exact mul_lt_of_lt_one_right (hlam i) hlt1
  · by_cases hin : i.1 = n
    · have he_n : rfmExtState n (rfmSteadyState n lam) n =
          rfmSteadyState n lam ⟨n - 1, by omega⟩ := by
        have hs := rfmExtState_succ (rfmSteadyState n lam) ⟨n - 1, by omega⟩
        rwa [show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega] at hs
      rw [hin, he_n, rfmExtState_last, sub_zero, mul_one]
      exact mul_lt_of_lt_one_right (hlam i) (hoo ⟨n - 1, by omega⟩).2
    · have hi1 : 1 ≤ i.1 := by omega
      have hilt : i.1 < n := by omega
      let j1 : Fin n := ⟨i.1 - 1, by omega⟩
      let j2 : Fin n := ⟨i.1, hilt⟩
      rw [show i.1 = j1.1 + 1 by dsimp [j1]; omega, rfmExtState_succ,
        show j1.1 + 1 + 1 = j2.1 + 1 by dsimp [j1, j2]; omega, rfmExtState_succ]
      have hj1 : rfmSteadyState n lam j1 < 1 := (hoo j1).2
      have hj2_pos : 0 < 1 - rfmSteadyState n lam j2 := by linarith [(hoo j2).2]
      have hj2_lt1 : 1 - rfmSteadyState n lam j2 < 1 := by linarith [(hoo j2).1]
      have hprod_lt : rfmSteadyState n lam j1 * (1 - rfmSteadyState n lam j2) < 1 :=
        calc rfmSteadyState n lam j1 * (1 - rfmSteadyState n lam j2)
            < 1 * (1 - rfmSteadyState n lam j2) := mul_lt_mul_of_pos_right hj1 hj2_pos
          _ = 1 - rfmSteadyState n lam j2 := one_mul _
          _ < 1 := hj2_lt1
      rw [mul_assoc]
      exact mul_lt_of_lt_one_right (hlam i) hprod_lt

/-- For the boundary-halved vector `tildeLambda n` (`1 ≤ n`), the steady-state RFM density is
identically `1 / 2`. -/
theorem rfmSteadyState_tildeLambda {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    rfmSteadyState n (tildeLambda n) i = 1 / 2 := by
  have heq : IsRfmEquilibrium n (tildeLambda n) (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [isRfmEquilibrium_iff_eq_flow]; refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    have hflow : ∀ k : Fin (n + 1),
        tildeLambda n k * rfmExtState n (fun _ ↦ (1 / 2 : ℝ)) k.1 *
          (1 - rfmExtState n (fun _ ↦ (1 / 2 : ℝ)) (k.1 + 1)) =
          ((n : ℝ) + 1) / (4 * n) := fun k ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      by_cases hk0 : k.1 = 0
      · rw [tildeLambda_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hk0) h, hk0,
          rfmExtState_zero, show (0 : ℕ) + 1 = (⟨0, hn⟩ : Fin n).1 + 1 from rfl, rfmExtState_succ]
        field_simp; ring
      · by_cases hkn : k.1 = n
        · have he_n : rfmExtState n (fun _ ↦ (1 / 2 : ℝ)) n = 1 / 2 := by
            have hs := rfmExtState_succ (fun _ : Fin n ↦ (1 / 2 : ℝ)) ⟨n - 1, by omega⟩
            rwa [show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega] at hs
          rw [tildeLambda_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hkn) h, hkn, he_n,
            rfmExtState_last]
          field_simp; ring
        · let j1 : Fin n := ⟨k.1 - 1, by omega⟩; let j2 : Fin n := ⟨k.1, by omega⟩
          rw [tildeLambda_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk0, hkn⟩),
            show k.1 = j1.1 + 1 by dsimp [j1]; omega, rfmExtState_succ,
            show j1.1 + 1 + 1 = j2.1 + 1 by dsimp [j1, j2]; omega, rfmExtState_succ]
          field_simp; ring
    intro a b; rw [hflow a, hflow b]
  exact congrFun (eq_rfmSteadyState_of_isRfmEquilibrium (tildeLambda_pos hn) heq).symm i

/-- Exact `n = 1` steady-state density `e_0 = λ_0 / (λ_0 + λ_1)`. -/
theorem rfmSteadyState_one {lam : Fin 2 → ℝ} (hlam : ∀ i, 0 < lam i) :
    rfmSteadyState 1 lam 0 = lam 0 / (lam 0 + lam 1) := by
  have h0 : 0 < lam 0 := hlam 0; have h1 : 0 < lam 1 := hlam 1
  have heq : IsRfmEquilibrium 1 lam (fun _ ↦ lam 0 / (lam 0 + lam 1)) := by
    rw [isRfmEquilibrium_def]
    refine ⟨fun _ ↦ ⟨div_pos h0 (add_pos h0 h1), div_lt_one (add_pos h0 h1) |>.mpr (by linarith)⟩,
      ?_⟩
    ext i; fin_cases i
    rw [Pi.zero_apply, rfmVectorField_apply, rfmExtState_zero, rfmExtState_of_gt _ (by omega)]
    change lam 0 * 1 * (1 - lam 0 / (lam 0 + lam 1)) -
      lam 1 * (lam 0 / (lam 0 + lam 1)) * (1 - 0) = 0
    have hsum : lam 0 + lam 1 ≠ 0 := (add_pos h0 h1).ne'; field_simp; ring
  exact congrFun (eq_rfmSteadyState_of_isRfmEquilibrium hlam heq).symm 0

/-- Exact `n = 1` steady-state production rate `R(λ) = λ_0 * λ_1 / (λ_0 + λ_1)`. -/
theorem rfmRate_one_eq {lam : Fin 2 → ℝ} (hlam : ∀ i, 0 < lam i) :
    rfmRate 1 lam = lam 0 * lam 1 / (lam 0 + lam 1) := by
  rw [rfmRate_eq_last_steady_flow (le_refl 1) hlam,
    show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = 1 from rfl,
    show (⟨1 - 1, by omega⟩ : Fin 1) = 0 from rfl, rfmSteadyState_one hlam]; ring

/-- The steady-state RFM density vector `ē(n) := rfmSteadyState n (optLambda n)` associated with
the unique optimal transition rates `optLambda n`. -/
noncomputable def optRfmSteadyState (n : ℕ) : Fin n → ℝ :=
  rfmSteadyState n (optLambda n)

/-- Definitional expansion of `optRfmSteadyState`. -/
theorem optRfmSteadyState_def (n : ℕ) :
    optRfmSteadyState n = rfmSteadyState n (optLambda n) := rfl

@[simp, grind =] theorem optRfmSteadyState_apply (n : ℕ) (i : Fin n) :
    optRfmSteadyState n i = rfmSteadyState n (optLambda n) i := rfl

/-- Reflection symmetry of the optimal RFM steady-state densities:
`optRfmSteadyState n i = 1 - optRfmSteadyState n i.rev`. -/
theorem optRfmSteadyState_rev {n : ℕ} (i : Fin n) :
    optRfmSteadyState n i = 1 - optRfmSteadyState n i.rev := by
  rw [optRfmSteadyState_apply, optRfmSteadyState_apply, rfmSteadyState_apply,
    one_sub_rfmSteadyState_eq (optLambda_pos n) i.rev]
  have hlam_eq : optLambda n i.rev.castSucc = optLambda n i.succ := by
    have hrev : i.rev.castSucc = i.succ.rev := Fin.ext (by simp [Fin.val_rev])
    rw [hrev, optLambda_rev]
  have hv1 : Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨i.rev.1, by omega⟩ =
      Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨i.1 + 2, by omega⟩ := by
    have h := optPerronVec_rev n ⟨i.1 + 2, by omega⟩
    have hrev : (⟨i.1 + 2, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev])
    rw [optPerronVec_def, hrev] at h; exact h
  have hv2 : Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨i.rev.1 + 1, by omega⟩ =
      Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨i.1 + 1, by omega⟩ := by
    have h := optPerronVec_rev n ⟨i.1 + 1, by omega⟩
    have hrev : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.1 + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [optPerronVec_def, hrev] at h; exact h
  rw [hlam_eq, hv1, hv2]

/-- Index-subtraction form of reflection symmetry for optimal RFM steady-state densities:
`optRfmSteadyState n i = 1 - optRfmSteadyState n ⟨n - 1 - i.1, _⟩`. -/
theorem optRfmSteadyState_sub {n : ℕ} (i : Fin n) :
    optRfmSteadyState n i = 1 - optRfmSteadyState n ⟨n - 1 - i.1, by omega⟩ := by
  have hrev : (⟨n - 1 - i.1, by omega⟩ : Fin n) = i.rev :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [hrev]; exact optRfmSteadyState_rev i

/-- Ratio identity at the optimal solution:
`ē_i / (1 - ē_i) = λ̄_{i+1} / λ̄_i` (in 0-based indexing). -/
theorem optRfmSteadyState_ratio {n : ℕ} (i : Fin n) :
    optRfmSteadyState n i / (1 - optRfmSteadyState n i) =
      optLambda n i.succ / optLambda n i.castSucc := by
  have hpos := optLambda_pos n
  have hσ : 0 < optSigma n := optSigma_pos n
  have hR_pos : 0 < rfmRate n (optLambda n) := rfmRate_pos hpos
  have hv_pos : ∀ j : Fin (n + 2), 0 < optPerronVec n j := optPerronVec_pos n
  have hlam0_pos : 0 < optLambda n i.castSucc := hpos i.castSucc
  have hlam1_pos : 0 < optLambda n i.succ := hpos i.succ
  have hlag := rfmRateSensitivity_optLambda_eq n i.castSucc i.succ
  rw [rfmRateSensitivity_def, rfmRateSensitivity_def] at hlag
  have hidx0 : (⟨i.castSucc.1, by omega⟩ : Fin (n + 2)) = ⟨i.1, by omega⟩ := rfl
  have hidx1 : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨i.1 + 1, by omega⟩ := rfl
  have hidx1' : (⟨i.succ.1, by omega⟩ : Fin (n + 2)) = ⟨i.1 + 1, by omega⟩ := rfl
  have hidx2 : (⟨i.succ.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨i.1 + 2, by omega⟩ := rfl
  rw [← optPerronVec_def, hidx0, hidx1, hidx1', hidx2] at hlag
  have hcommon : 0 < 2 * (rfmRate n (optLambda n)) ^ ((3 : ℝ) / 2) *
      optPerronVec n ⟨i.1 + 1, by omega⟩ :=
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hR_pos _)) (hv_pos _)
  have hpow_eq : optPerronVec n ⟨i.1, by omega⟩ * (optLambda n i.castSucc) ^ (-(3 / 2 : ℝ)) =
      optPerronVec n ⟨i.1 + 2, by omega⟩ * (optLambda n i.succ) ^ (-(3 / 2 : ℝ)) :=
    mul_left_cancel₀ hcommon.ne' (by linarith)
  have hrpow_id : ∀ {x : ℝ}, 0 < x → x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := fun hx ↦ by
    rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow_id hlam0_pos, hrpow_id hlam1_pos] at hpow_eq
  rw [optRfmSteadyState_apply, one_sub_rfmSteadyState_eq hpos i, rfmSteadyState_apply,
    ← optSigma_def, ← optPerronVec_def]
  have hs0 : Real.sqrt (optLambda n i.castSucc) ≠ 0 := (Real.sqrt_pos.mpr hlam0_pos).ne'
  have hs1 : Real.sqrt (optLambda n i.succ) ≠ 0 := (Real.sqrt_pos.mpr hlam1_pos).ne'
  have hv0 : optPerronVec n ⟨i.1, by omega⟩ ≠ 0 := (hv_pos _).ne'
  have hv1 : optPerronVec n ⟨i.1 + 1, by omega⟩ ≠ 0 := (hv_pos _).ne'
  have hcross : optPerronVec n ⟨i.1 + 2, by omega⟩ * (optLambda n i.castSucc *
        Real.sqrt (optLambda n i.castSucc)) =
      optPerronVec n ⟨i.1, by omega⟩ * (optLambda n i.succ * Real.sqrt (optLambda n i.succ)) := by
    have hmul := congrArg (· * (optLambda n i.castSucc * Real.sqrt (optLambda n i.castSucc) *
      (optLambda n i.succ * Real.sqrt (optLambda n i.succ)))) hpow_eq
    field_simp [hlam0_pos.ne', hlam1_pos.ne', hs0, hs1] at hmul; linarith
  field_simp [hlam0_pos.ne', hlam1_pos.ne', hs0, hs1, hσ.ne', hv0, hv1]
  linarith [congrArg (· * Real.sqrt (optLambda n i.castSucc)) hcross]

/-- For odd chain length `2 * k + 1`, the middle optimal steady-state density equals `1 / 2`. -/
theorem optRfmSteadyState_odd_mid (k : ℕ) :
    optRfmSteadyState (2 * k + 1) ⟨k, by omega⟩ = 1 / 2 := by
  have h := optRfmSteadyState_rev (n := 2 * k + 1) ⟨k, by omega⟩
  have hrev : (⟨k, by omega⟩ : Fin (2 * k + 1)).rev = ⟨k, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [hrev] at h; linarith

end RibosomeFlowModel

/-! ### 2. Linear Mass-Spring Chain and Dyson Transformation -/

section MassSpringAndDyson

/-- Acceleration `(K_j (x_{j+1} - x_j) + K_{j-1} (x_{j-1} - x_j)) / m_j` of the `j`-th mass in a
linear mass-spring chain with free boundaries (`K_{-1} = K_{N-1} = 0`). -/
noncomputable def massSpringAccel (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  ((if h : j.1 + 1 < N then K ⟨j.1, by omega⟩ * (x ⟨j.1 + 1, h⟩ - x j) else 0) +
   (if h : 0 < j.1 then K ⟨j.1 - 1, by omega⟩ * (x ⟨j.1 - 1, by omega⟩ - x j) else 0)) / m j

/-- Definitional expansion of `massSpringAccel`. -/
theorem massSpringAccel_def (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x : Fin N → ℝ) :
    massSpringAccel N m K x = fun j : Fin N ↦
      ((if h : j.1 + 1 < N then K ⟨j.1, by omega⟩ * (x ⟨j.1 + 1, h⟩ - x j) else 0) +
       (if h : 0 < j.1 then K ⟨j.1 - 1, by omega⟩ * (x ⟨j.1 - 1, by omega⟩ - x j) else 0)) /
        m j := rfl

@[simp, grind =] theorem massSpringAccel_apply (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x : Fin N → ℝ) (j : Fin N) :
    massSpringAccel N m K x j =
      ((if h : j.1 + 1 < N then K ⟨j.1, by omega⟩ * (x ⟨j.1 + 1, h⟩ - x j) else 0) +
       (if h : 0 < j.1 then K ⟨j.1 - 1, by omega⟩ * (x ⟨j.1 - 1, by omega⟩ - x j) else 0)) /
        m j := rfl

/-- Predicate expressing that `(x, v)` solves the first-order mass-spring ODE system
`x' = v`, `v' = massSpringAccel N m K x`. -/
def IsMassSpringSolution (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x v : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ j : Fin N,
    HasDerivAt (fun s ↦ x s j) (v t j) t ∧
      HasDerivAt (fun s ↦ v s j) (massSpringAccel N m K (x t) j) t

/-- Definitional expansion of `IsMassSpringSolution`. -/
theorem isMassSpringSolution_def (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x v : ℝ → Fin N → ℝ) :
    IsMassSpringSolution N m K x v ↔
      ∀ t : ℝ, ∀ j : Fin N,
        HasDerivAt (fun s ↦ x s j) (v t j) t ∧
          HasDerivAt (fun s ↦ v s j) (massSpringAccel N m K (x t) j) t := Iff.rfl

/-- Dyson stiffness-to-mass ratios `p_k`: `p_{2j} = K_j / m_j` and `p_{2j+1} = K_j / m_{j+1}`. -/
noncomputable def dysonRates (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (k : Fin (2 * (N - 1))) : ℝ :=
  if k.1 % 2 = 0 then K ⟨k.1 / 2, by omega⟩ / m ⟨k.1 / 2, by omega⟩
  else K ⟨k.1 / 2, by omega⟩ / m ⟨k.1 / 2 + 1, by omega⟩

/-- Definitional expansion of `dysonRates`. -/
theorem dysonRates_def (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ) :
    dysonRates N m K = fun k : Fin (2 * (N - 1)) ↦
      if k.1 % 2 = 0 then K ⟨k.1 / 2, by omega⟩ / m ⟨k.1 / 2, by omega⟩
      else K ⟨k.1 / 2, by omega⟩ / m ⟨k.1 / 2 + 1, by omega⟩ := rfl

@[simp, grind =] theorem dysonRates_apply (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (k : Fin (2 * (N - 1))) :
    dysonRates N m K k =
      if k.1 % 2 = 0 then K ⟨k.1 / 2, by omega⟩ / m ⟨k.1 / 2, by omega⟩
      else K ⟨k.1 / 2, by omega⟩ / m ⟨k.1 / 2 + 1, by omega⟩ := rfl

/-- Even-indexed Dyson ratio `p_{2j} = K_j / m_j`. -/
theorem dysonRates_two_mul {N : ℕ} (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    dysonRates N m K ⟨2 * j.1, by omega⟩ = K j / m ⟨j.1, by omega⟩ := by
  rw [dysonRates_apply]
  have hmod : (2 * j.1) % 2 = 0 := by omega
  have hdiv : (2 * j.1) / 2 = j.1 := by omega
  simp [hmod, hdiv]

/-- Odd-indexed Dyson ratio `p_{2j+1} = K_j / m_{j+1}`. -/
theorem dysonRates_two_mul_add_one {N : ℕ} (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (j : Fin (N - 1)) :
    dysonRates N m K ⟨2 * j.1 + 1, by omega⟩ = K j / m ⟨j.1 + 1, by omega⟩ := by
  rw [dysonRates_apply]
  have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
  simp [hdiv]

/-- Strict positivity of `dysonRates N m K k` when masses and spring constants are positive. -/
theorem dysonRates_pos {N : ℕ} {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) {K : Fin (N - 1) → ℝ}
    (hK : ∀ j, 0 < K j) (k : Fin (2 * (N - 1))) : 0 < dysonRates N m K k := by
  rw [dysonRates_apply]; split_ifs <;> exact div_pos (hK _) (hm _)

/-- Reciprocal Dyson rates `λ_k = p_k⁻¹` matching the RFM optimization parameters. -/
noncomputable def dysonLambda (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ) :
    Fin (2 * (N - 1)) → ℝ := fun k ↦ (dysonRates N m K k)⁻¹

/-- Definitional expansion of `dysonLambda`. -/
theorem dysonLambda_def (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ) :
    dysonLambda N m K = fun k ↦ (dysonRates N m K k)⁻¹ := rfl

@[simp, grind =] theorem dysonLambda_apply (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (k : Fin (2 * (N - 1))) : dysonLambda N m K k = (dysonRates N m K k)⁻¹ := rfl

/-- Strict positivity of `dysonLambda N m K k` when masses and spring constants are positive. -/
theorem dysonLambda_pos {N : ℕ} {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) {K : Fin (N - 1) → ℝ}
    (hK : ∀ j, 0 < K j) (k : Fin (2 * (N - 1))) : 0 < dysonLambda N m K k :=
  inv_pos.mpr (dysonRates_pos hm hK k)

/-- Dyson skew-symmetric tridiagonal matrix `S` of order `2 * N - 1` with superdiagonal entries
`+√(p_k)` and subdiagonal entries `-√(p_k)`. -/
noncomputable def dysonMatrix (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ) :
    Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ :=
  Matrix.of fun i j ↦
    if h₁ : i.1 + 1 = j.1 then Real.sqrt (dysonRates N m K ⟨i.1, by omega⟩)
    else if h₂ : j.1 + 1 = i.1 then -Real.sqrt (dysonRates N m K ⟨j.1, by omega⟩)
    else 0

/-- Definitional expansion of `dysonMatrix`. -/
theorem dysonMatrix_def (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ) :
    dysonMatrix N m K = Matrix.of fun i j ↦
      if h₁ : i.1 + 1 = j.1 then Real.sqrt (dysonRates N m K ⟨i.1, by omega⟩)
      else if h₂ : j.1 + 1 = i.1 then -Real.sqrt (dysonRates N m K ⟨j.1, by omega⟩)
      else 0 := rfl

@[simp, grind =] theorem dysonMatrix_apply_self (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (i : Fin (2 * N - 1)) : dysonMatrix N m K i i = 0 := by
  rw [dysonMatrix_def, Matrix.of_apply, dite_eq_right_iff.mpr (by omega),
    dite_eq_right_iff.mpr (by omega)]

@[simp, grind =] theorem dysonMatrix_succ (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (k : Fin (2 * (N - 1))) :
    dysonMatrix N m K ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ = Real.sqrt (dysonRates N m K k) := by
  rw [dysonMatrix_def, Matrix.of_apply]; simp

@[simp, grind =] theorem dysonMatrix_pred (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (k : Fin (2 * (N - 1))) :
    dysonMatrix N m K ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ = -Real.sqrt (dysonRates N m K k) := by
  have h1 : ¬ ((⟨k.1 + 1, by omega⟩ : Fin (2 * N - 1)).1 + 1 =
      (⟨k.1, by omega⟩ : Fin (2 * N - 1)).1) := by dsimp; omega
  have h2 : (⟨k.1, by omega⟩ : Fin (2 * N - 1)).1 + 1 =
      (⟨k.1 + 1, by omega⟩ : Fin (2 * N - 1)).1 := rfl
  rw [dysonMatrix_def, Matrix.of_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  exact (dite_eq_left_iff.mpr (fun h ↦ absurd h2 h) :
    (if h₂ : (⟨k.1, by omega⟩ : Fin (2 * N - 1)).1 + 1 =
        (⟨k.1 + 1, by omega⟩ : Fin (2 * N - 1)).1
      then -Real.sqrt (dysonRates N m K k) else 0) = -Real.sqrt (dysonRates N m K k))

/-- Entries of `dysonMatrix N m K` off the main and adjacent off-diagonals vanish. -/
theorem dysonMatrix_eq_zero_of_dist_gt_one (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    {i j : Fin (2 * N - 1)} (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    dysonMatrix N m K i j = 0 := by
  rw [dysonMatrix_def, Matrix.of_apply]
  simp only [h1, h2, ↓reduceDIte]

/-- `dysonMatrix N m K` is skew-symmetric: `Sᵀ = -S`. -/
theorem dysonMatrix_transpose_eq_neg (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ) :
    (dysonMatrix N m K)ᵀ = -dysonMatrix N m K := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, dysonMatrix_def, Matrix.of_apply, Matrix.of_apply]
  by_cases h1 : i.1 + 1 = j.1
  · have h2 : ¬ (j.1 + 1 = i.1) := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : j.1 + 1 = i.1
    · simp only [h1, h2, ↓reduceDIte, neg_neg]
    · simp only [h1, h2, ↓reduceDIte, neg_zero]

private lemma dysonMatrix_mulVec_apply (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (u : Fin (2 * N - 1) → ℝ) (k : Fin (2 * N - 1)) :
    (dysonMatrix N m K *ᵥ u) k =
      (if h : 0 < k.1 then
        -Real.sqrt (dysonRates N m K ⟨k.1 - 1, by omega⟩) * u ⟨k.1 - 1, by omega⟩ else 0) +
      (if h : k.1 + 1 < 2 * N - 1 then
        Real.sqrt (dysonRates N m K ⟨k.1, by omega⟩) * u ⟨k.1 + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin (2 * N - 1), dysonMatrix N m K k j * u j =
      (∑ j : Fin (2 * N - 1), if j.1 + 1 = k.1 then dysonMatrix N m K k j * u j else 0) +
      (∑ j : Fin (2 * N - 1), if k.1 + 1 = j.1 then dysonMatrix N m K k j * u j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.1 + 1 = k.1
    · simp [h1, show k.1 + 1 ≠ j.1 by omega]
    · by_cases h2 : k.1 + 1 = j.1
      · simp [h1, h2]
      · simp [h1, h2, dysonMatrix_eq_zero_of_dist_gt_one N m K h2 h1]
  rw [hsplit]; congr 1
  · split_ifs with hk0
    · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · have hp := dysonMatrix_pred N m K ⟨k.1 - 1, by omega⟩
        rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * N - 1)) = k from Fin.ext (by dsimp; omega)]
          at hp
        rw [hp]; simp [show (k.1 - 1) + 1 = k.1 by omega]
      · intro j _ hj; simp [show j.1 + 1 ≠ k.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · split_ifs with hk1
    · rw [Finset.sum_eq_single ⟨k.1 + 1, hk1⟩]
      · have hs := dysonMatrix_succ N m K ⟨k.1, by omega⟩
        rw [show (⟨k.1, by omega⟩ : Fin (2 * N - 1)) = k from rfl] at hs; simp [hs]
      · intro j _ hj; simp [show k.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Dyson coordinate transformation `u` of `(x, v)`: `u_{2j} = √(m_j) * v_j` and
`u_{2j+1} = √(K_j) * (x_{j+1} - x_j)`. -/
noncomputable def dysonState (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x v : ℝ → Fin N → ℝ) (t : ℝ) (k : Fin (2 * N - 1)) : ℝ :=
  if h : k.1 % 2 = 0 then Real.sqrt (m ⟨k.1 / 2, by omega⟩) * v t ⟨k.1 / 2, by omega⟩
  else Real.sqrt (K ⟨k.1 / 2, by omega⟩) *
    (x t ⟨k.1 / 2 + 1, by omega⟩ - x t ⟨k.1 / 2, by omega⟩)

/-- Definitional expansion of `dysonState`. -/
theorem dysonState_def (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x v : ℝ → Fin N → ℝ) (t : ℝ) :
    dysonState N m K x v t = fun k : Fin (2 * N - 1) ↦
      if h : k.1 % 2 = 0 then Real.sqrt (m ⟨k.1 / 2, by omega⟩) * v t ⟨k.1 / 2, by omega⟩
      else Real.sqrt (K ⟨k.1 / 2, by omega⟩) *
        (x t ⟨k.1 / 2 + 1, by omega⟩ - x t ⟨k.1 / 2, by omega⟩) := rfl

@[simp, grind =] theorem dysonState_apply (N : ℕ) (m : Fin N → ℝ) (K : Fin (N - 1) → ℝ)
    (x v : ℝ → Fin N → ℝ) (t : ℝ) (k : Fin (2 * N - 1)) :
    dysonState N m K x v t k =
      if h : k.1 % 2 = 0 then Real.sqrt (m ⟨k.1 / 2, by omega⟩) * v t ⟨k.1 / 2, by omega⟩
      else Real.sqrt (K ⟨k.1 / 2, by omega⟩) *
        (x t ⟨k.1 / 2 + 1, by omega⟩ - x t ⟨k.1 / 2, by omega⟩) := rfl

/-- Dyson ODE equivalence: if `(x, v)` solves the mass-spring chain with positive `m, K`, then
`u = dysonState N m K x v` solves `u' = dysonMatrix N m K *ᵥ u`. -/
theorem hasDerivAt_dysonState {N : ℕ} {m : Fin N → ℝ} (hm : ∀ j, 0 < m j)
    {K : Fin (N - 1) → ℝ} (hK : ∀ j, 0 < K j) {x v : ℝ → Fin N → ℝ}
    (hsol : IsMassSpringSolution N m K x v) (t : ℝ) (k : Fin (2 * N - 1)) :
    HasDerivAt (fun s ↦ dysonState N m K x v s k)
      ((dysonMatrix N m K *ᵥ dysonState N m K x v t) k) t := by
  rw [dysonMatrix_mulVec_apply]
  by_cases hpar : k.1 % 2 = 0
  · let j : Fin N := ⟨k.1 / 2, by omega⟩
    have hfun : (fun s ↦ dysonState N m K x v s k) = fun s ↦ Real.sqrt (m j) * v s j := by
      ext s; simp [dysonState_apply, hpar, j]
    rw [hfun]; have hderiv := ((hsol t j).2).const_mul (Real.sqrt (m j))
    have hm_pos : 0 < m j := hm j
    have hsm_ne : Real.sqrt (m j) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsq_m : Real.sqrt (m j) ^ 2 = m j := Real.sq_sqrt hm_pos.le
    have hR_eq : (if h : k.1 + 1 < 2 * N - 1 then
          Real.sqrt (dysonRates N m K ⟨k.1, by omega⟩) *
            dysonState N m K x v t ⟨k.1 + 1, h⟩ else 0) =
        if h : j.1 + 1 < N then
          Real.sqrt (m j) * (K ⟨j.1, by omega⟩ * (x t ⟨j.1 + 1, h⟩ - x t j)) / m j else 0 := by
      have hiff : k.1 + 1 < 2 * N - 1 ↔ j.1 + 1 < N := by dsimp [j]; omega
      by_cases h1 : k.1 + 1 < 2 * N - 1
      · have h2 : j.1 + 1 < N := hiff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        rw [dysonState_apply]
        have hodd : (k.1 + 1) % 2 ≠ 0 := by omega
        have hdiv : (k.1 + 1) / 2 = j.1 := by dsimp [j]; omega
        simp only [hodd, ↓reduceDIte]
        let j' : Fin (N - 1) := ⟨j.1, by omega⟩
        have heq_rate : (⟨k.1, by omega⟩ : Fin (2 * (N - 1))) = ⟨2 * j'.1, by omega⟩ :=
          Fin.ext (by dsimp [j, j']; omega)
        rw [heq_rate, dysonRates_two_mul, Real.sqrt_div (hK j').le]
        have h1K : (⟨(k.1 + 1) / 2, by omega⟩ : Fin (N - 1)) = j' := Fin.ext hdiv
        have h1x : (⟨(k.1 + 1) / 2 + 1, by omega⟩ : Fin N) = ⟨j.1 + 1, h2⟩ :=
          Fin.ext (by dsimp [j]; omega)
        have h2x : (⟨(k.1 + 1) / 2, by omega⟩ : Fin N) = j := Fin.ext hdiv
        have h3m : (⟨j'.1, by omega⟩ : Fin N) = j := Fin.ext rfl
        have h4K : (⟨j.1, by omega⟩ : Fin (N - 1)) = j' := Fin.ext rfl
        rw [h1K, h1x, h2x, h3m, h4K]
        have hsq_K : Real.sqrt (K j') ^ 2 = K j' := Real.sq_sqrt (hK j').le
        field_simp [hsm_ne, hm_pos.ne']; rw [hsq_K, hsq_m]; ring
      · have h2 : ¬ (j.1 + 1 < N) := fun h ↦ h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceDIte]
    have hL_eq : (if h : 0 < k.1 then
          -Real.sqrt (dysonRates N m K ⟨k.1 - 1, by omega⟩) *
            dysonState N m K x v t ⟨k.1 - 1, by omega⟩ else 0) =
        if h : 0 < j.1 then
          Real.sqrt (m j) * (K ⟨j.1 - 1, by omega⟩ * (x t ⟨j.1 - 1, by omega⟩ - x t j)) / m j
        else 0 := by
      have hiff : 0 < k.1 ↔ 0 < j.1 := by dsimp [j]; omega
      by_cases h1 : 0 < k.1
      · have h2 : 0 < j.1 := hiff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        rw [dysonState_apply]
        have hodd : (k.1 - 1) % 2 ≠ 0 := by omega
        have hdiv : (k.1 - 1) / 2 = j.1 - 1 := by dsimp [j]; omega
        simp only [hodd, ↓reduceDIte]
        let j' : Fin (N - 1) := ⟨j.1 - 1, by omega⟩
        have heq_rate : (⟨k.1 - 1, by omega⟩ : Fin (2 * (N - 1))) = ⟨2 * j'.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [j, j']; omega)
        rw [heq_rate, dysonRates_two_mul_add_one,
          show (⟨j'.1 + 1, by omega⟩ : Fin N) = j from Fin.ext (by dsimp [j']; omega),
          Real.sqrt_div (hK j').le]
        have h1K : (⟨(k.1 - 1) / 2, by omega⟩ : Fin (N - 1)) = j' := Fin.ext hdiv
        have h1x : (⟨(k.1 - 1) / 2 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [j]; omega)
        have h2x : (⟨(k.1 - 1) / 2, by omega⟩ : Fin N) = ⟨j.1 - 1, by omega⟩ := Fin.ext hdiv
        have h4K : (⟨j.1 - 1, by omega⟩ : Fin (N - 1)) = j' := Fin.ext rfl
        rw [h1K, h1x, h2x, h4K]
        have hsq_K : Real.sqrt (K j') ^ 2 = K j' := Real.sq_sqrt (hK j').le
        field_simp [hsm_ne, hm_pos.ne']; rw [hsq_K, hsq_m]; ring
      · have h2 : ¬ (0 < j.1) := fun h ↦ h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceDIte]
    have hrhs : Real.sqrt (m j) * massSpringAccel N m K (x t) j =
        (if h : 0 < k.1 then
          -Real.sqrt (dysonRates N m K ⟨k.1 - 1, by omega⟩) *
            dysonState N m K x v t ⟨k.1 - 1, by omega⟩ else 0) +
        (if h : k.1 + 1 < 2 * N - 1 then
          Real.sqrt (dysonRates N m K ⟨k.1, by omega⟩) *
            dysonState N m K x v t ⟨k.1 + 1, h⟩ else 0) := by
      rw [hL_eq, hR_eq, massSpringAccel_apply, add_div, add_comm]
      by_cases hj0 : 0 < j.1 <;> by_cases hj1 : j.1 + 1 < N <;> simp [hj0, hj1] <;> ring
    rwa [hrhs] at hderiv
  · let j : Fin (N - 1) := ⟨k.1 / 2, by omega⟩
    let j0 : Fin N := ⟨j.1, by omega⟩
    let j1 : Fin N := ⟨j.1 + 1, by omega⟩
    have hfun : (fun s ↦ dysonState N m K x v s k) =
        fun s ↦ Real.sqrt (K j) * (x s j1 - x s j0) := by
      ext s; simp [dysonState_apply, hpar, j, j0, j1]
    rw [hfun]
    have hderiv := (((hsol t j1).1).sub ((hsol t j0).1)).const_mul (Real.sqrt (K j))
    have hk0 : 0 < k.1 := by omega
    have hk1 : k.1 + 1 < 2 * N - 1 := by omega
    simp only [hk0, hk1, ↓reduceDIte]
    have hL : -Real.sqrt (dysonRates N m K ⟨k.1 - 1, by omega⟩) *
        dysonState N m K x v t ⟨k.1 - 1, by omega⟩ = -(Real.sqrt (K j) * v t j0) := by
      have heven : (k.1 - 1) % 2 = 0 := by omega
      have hdiv : (k.1 - 1) / 2 = j.1 := by dsimp [j]; omega
      rw [dysonState_apply]; simp only [heven, ↓reduceDIte]
      have heq_rate : (⟨k.1 - 1, by omega⟩ : Fin (2 * (N - 1))) = ⟨2 * j.1, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [heq_rate, dysonRates_two_mul, Real.sqrt_div (hK j).le,
        show (⟨(k.1 - 1) / 2, by omega⟩ : Fin N) = j0 from Fin.ext hdiv,
        show (⟨j.1, by omega⟩ : Fin N) = j0 from rfl]
      field_simp [(Real.sqrt_pos.mpr (hm j0)).ne']
    have hR : Real.sqrt (dysonRates N m K ⟨k.1, by omega⟩) *
        dysonState N m K x v t ⟨k.1 + 1, hk1⟩ = Real.sqrt (K j) * v t j1 := by
      have heven : (k.1 + 1) % 2 = 0 := by omega
      have hdiv : (k.1 + 1) / 2 = j.1 + 1 := by dsimp [j]; omega
      rw [dysonState_apply]; simp only [heven, ↓reduceDIte]
      have heq_rate : (⟨k.1, by omega⟩ : Fin (2 * (N - 1))) = ⟨2 * j.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [heq_rate, dysonRates_two_mul_add_one, Real.sqrt_div (hK j).le,
        show (⟨(k.1 + 1) / 2, by omega⟩ : Fin N) = j1 from Fin.ext hdiv,
        show (⟨j.1 + 1, by omega⟩ : Fin N) = j1 from rfl]
      field_simp [(Real.sqrt_pos.mpr (hm j1)).ne']
    have hrhs : Real.sqrt (K j) * (v t j1 - v t j0) =
        -Real.sqrt (dysonRates N m K ⟨k.1 - 1, by omega⟩) *
          dysonState N m K x v t ⟨k.1 - 1, by omega⟩ +
        Real.sqrt (dysonRates N m K ⟨k.1, by omega⟩) *
          dysonState N m K x v t ⟨k.1 + 1, hk1⟩ := by rw [hL, hR]; ring
    rwa [hrhs] at hderiv

/-- Diagonal unitary matrix `U = diag(i^k)` transforming `dysonMatrix N m K` into
`(-i) • B(dysonLambda N m K)`. -/
def dysonUnitary (N : ℕ) : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℂ :=
  Matrix.diagonal (fun k ↦ Complex.I ^ k.1)

/-- Definitional expansion of `dysonUnitary`. -/
theorem dysonUnitary_def (N : ℕ) :
    dysonUnitary N = Matrix.diagonal (fun k : Fin (2 * N - 1) ↦ Complex.I ^ k.1) := rfl

@[simp, grind =] theorem dysonUnitary_apply (N : ℕ) (i j : Fin (2 * N - 1)) :
    dysonUnitary N i j = if i = j then Complex.I ^ i.1 else 0 := by
  rw [dysonUnitary_def, Matrix.diagonal_apply]

/-- `dysonUnitary N` belongs to `Matrix.unitaryGroup (Fin (2 * N - 1)) ℂ`. -/
theorem dysonUnitary_mem_unitaryGroup (N : ℕ) :
    dysonUnitary N ∈ Matrix.unitaryGroup (Fin (2 * N - 1)) ℂ := by
  rw [dysonUnitary_def, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  have hI : Complex.I ∈ unitary ℂ := by
    rw [Unitary.mem_iff, Complex.star_def, Complex.conj_I]
    norm_num [Complex.I_sq]
  constructor <;> ext k <;> simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply]
  · exact (Submonoid.pow_mem (unitary ℂ) hI k.1).1
  · exact (Submonoid.pow_mem (unitary ℂ) hI k.1).2

/-- Unitary similarity between `dysonMatrix N m K` and `rfmMatrix (2 * N - 3) (dysonLambda N m K)`:
`U * S_ℂ * Uᴴ = (-i) • B_ℂ`. -/
theorem dysonMatrix_conj_eq_rfmMatrix {N : ℕ} (hN : 2 ≤ N) (m : Fin N → ℝ)
    (K : Fin (N - 1) → ℝ) :
    let e₁ : Fin ((2 * N - 3) + 2) ≃ Fin (2 * N - 1) := finCongr (by omega)
    let e₂ : Fin ((2 * N - 3) + 1) ≃ Fin (2 * (N - 1)) := finCongr (by omega)
    dysonUnitary N * (dysonMatrix N m K).map Complex.ofReal * (dysonUnitary N)ᴴ =
      (-Complex.I) •
        ((rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂)).reindex e₁ e₁).map Complex.ofReal := by
  intro e₁ e₂
  ext a b
  rw [dysonUnitary_def, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul, Pi.star_apply, star_pow,
    Complex.star_def, Complex.conj_I]
  have hpow_canc : ∀ r : ℕ, Complex.I ^ r * (-Complex.I) ^ r = 1 := fun r ↦ by
    rw [← mul_pow, show Complex.I * (-Complex.I) = 1 by simp, one_pow]
  by_cases h1 : a.1 + 1 = b.1
  · have ha_lt : a.1 < 2 * (N - 1) := by omega
    have hs_S : dysonMatrix N m K a b = Real.sqrt (dysonRates N m K ⟨a.1, ha_lt⟩) := by
      have hs := dysonMatrix_succ N m K ⟨a.1, ha_lt⟩
      rwa [show (⟨a.1, by omega⟩ : Fin (2 * N - 1)) = a from rfl,
        show (⟨a.1 + 1, by omega⟩ : Fin (2 * N - 1)) = b from Fin.ext h1] at hs
    have hs_B : rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂) (e₁.symm a) (e₁.symm b) =
        (Real.sqrt (dysonLambda N m K ⟨a.1, ha_lt⟩))⁻¹ := by
      have hs := rfmMatrix_succ (2 * N - 3) (dysonLambda N m K ∘ e₂) ⟨a.1, by omega⟩
      have ha_eq : (⟨a.1, by omega⟩ : Fin ((2 * N - 3) + 2)) = e₁.symm a := Fin.ext rfl
      have hb_eq : (⟨a.1 + 1, by omega⟩ : Fin ((2 * N - 3) + 2)) = e₁.symm b :=
        Fin.ext (by simp [e₁, h1])
      have hk_eq : e₂ ⟨a.1, by omega⟩ = ⟨a.1, ha_lt⟩ := Fin.ext rfl
      rw [ha_eq, hb_eq, Function.comp_apply, hk_eq] at hs
      exact hs
    have hsqrt_eq : Real.sqrt (dysonRates N m K ⟨a.1, ha_lt⟩) =
        (Real.sqrt (dysonLambda N m K ⟨a.1, ha_lt⟩))⁻¹ := by
      rw [dysonLambda_apply, Real.sqrt_inv, inv_inv]
    rw [hs_S, hs_B, ← hsqrt_eq, ← h1, pow_succ']
    calc Complex.I ^ a.1 * (Real.sqrt (dysonRates N m K ⟨a.1, ha_lt⟩) : ℂ) *
          (-Complex.I * (-Complex.I) ^ a.1)
        = -Complex.I * (Complex.I ^ a.1 * (-Complex.I) ^ a.1) *
            (Real.sqrt (dysonRates N m K ⟨a.1, ha_lt⟩) : ℂ) := by ring
      _ = -Complex.I * (Real.sqrt (dysonRates N m K ⟨a.1, ha_lt⟩) : ℂ) := by
          rw [hpow_canc a.1, mul_one]
  · by_cases h2 : b.1 + 1 = a.1
    · have hb_lt : b.1 < 2 * (N - 1) := by omega
      have hp_S : dysonMatrix N m K a b = -Real.sqrt (dysonRates N m K ⟨b.1, hb_lt⟩) := by
        have hp := dysonMatrix_pred N m K ⟨b.1, hb_lt⟩
        rwa [show (⟨b.1 + 1, by omega⟩ : Fin (2 * N - 1)) = a from Fin.ext h2,
          show (⟨b.1, by omega⟩ : Fin (2 * N - 1)) = b from rfl] at hp
      have hp_B : rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂) (e₁.symm a) (e₁.symm b) =
          (Real.sqrt (dysonLambda N m K ⟨b.1, hb_lt⟩))⁻¹ := by
        have hp := rfmMatrix_pred (2 * N - 3) (dysonLambda N m K ∘ e₂) ⟨b.1, by omega⟩
        have ha_eq : (⟨b.1 + 1, by omega⟩ : Fin ((2 * N - 3) + 2)) = e₁.symm a :=
          Fin.ext (by simp [e₁, h2])
        have hb_eq : (⟨b.1, by omega⟩ : Fin ((2 * N - 3) + 2)) = e₁.symm b := Fin.ext rfl
        have hk_eq : e₂ ⟨b.1, by omega⟩ = ⟨b.1, hb_lt⟩ := Fin.ext rfl
        rw [ha_eq, hb_eq, Function.comp_apply, hk_eq] at hp
        exact hp
      have hsqrt_eq : Real.sqrt (dysonRates N m K ⟨b.1, hb_lt⟩) =
          (Real.sqrt (dysonLambda N m K ⟨b.1, hb_lt⟩))⁻¹ := by
        rw [dysonLambda_apply, Real.sqrt_inv, inv_inv]
      rw [hp_S, hp_B, ← hsqrt_eq, ← h2, pow_succ, Complex.ofReal_neg]
      calc Complex.I ^ b.1 * Complex.I * -(Real.sqrt (dysonRates N m K ⟨b.1, hb_lt⟩) : ℂ) *
            (-Complex.I) ^ b.1
          = -Complex.I * (Complex.I ^ b.1 * (-Complex.I) ^ b.1) *
              (Real.sqrt (dysonRates N m K ⟨b.1, hb_lt⟩) : ℂ) := by ring
        _ = -Complex.I * (Real.sqrt (dysonRates N m K ⟨b.1, hb_lt⟩) : ℂ) := by
            rw [hpow_canc b.1, mul_one]
    · by_cases hab : a = b
      · subst hab
        rw [dysonMatrix_apply_self, Complex.ofReal_zero, mul_zero, zero_mul, rfmMatrix_apply_self,
          Complex.ofReal_zero, mul_zero]
      · have hS0 : dysonMatrix N m K a b = 0 := dysonMatrix_eq_zero_of_dist_gt_one N m K h1 h2
        have hne : e₁.symm a ≠ e₁.symm b := fun h ↦ hab (e₁.symm.injective h)
        have h1' : (e₁.symm a).1 + 1 ≠ (e₁.symm b).1 := by simpa [e₁] using h1
        have h2' : (e₁.symm b).1 + 1 ≠ (e₁.symm a).1 := by simpa [e₁] using h2
        rw [hS0, Complex.ofReal_zero, mul_zero, zero_mul,
          rfmMatrix_eq_zero_of_dist_gt_one _ _ hne h1' h2', Complex.ofReal_zero, mul_zero]

private lemma mem_spectrum_complex_map_ofReal_iff_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {z : ℂ} :
    z ∈ spectrum ℂ (B.map Complex.ofReal) ↔ ∃ r ∈ spectrum ℝ B, (r : ℂ) = z := by
  have hBmap : B.map Complex.ofReal = B.map Complex.ofRealHom := rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hBmap, Matrix.charpoly_map, hB.charpoly_eq,
    Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    hB.spectrum_real_eq_range_eigenvalues, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨hB.eigenvalues i, ⟨i, rfl⟩, hi.symm⟩
  · rintro ⟨r, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

private lemma star_mem_spectrum_complex_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ (A.map Complex.ofReal)) :
    star z ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨star ∘ v, ?_, ?_⟩
  · intro h0; apply hv_ne; ext i; simpa using congrArg star (congrFun h0 i)
  · ext i
    have hi := congrArg star (congrFun hv_eig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal] at hi ⊢
    exact hi

/-- Spectral correspondence between the Dyson matrix `dysonMatrix N m K` and `rfmMatrix`:
the complex spectrum of `S` consists precisely of `i * r` for `r ∈ spectrum ℝ B`. -/
theorem spectrum_dysonMatrix_eq {N : ℕ} (hN : 2 ≤ N) (m : Fin N → ℝ)
    (K : Fin (N - 1) → ℝ) :
    let e₂ : Fin ((2 * N - 3) + 1) ≃ Fin (2 * (N - 1)) := finCongr (by omega)
    spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal) =
      (fun r : ℝ ↦ Complex.I * (r : ℂ)) ''
        spectrum ℝ (rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂)) := by
  intro e₂
  let e₁ : Fin ((2 * N - 3) + 2) ≃ Fin (2 * N - 1) := finCongr (by omega)
  let B := rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂)
  have hB : B.IsHermitian := isHermitian_rfmMatrix _ _
  have hU_mem : dysonUnitary N ∈ unitary (Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℂ) :=
    dysonUnitary_mem_unitaryGroup N
  let u := Unitary.toUnits ⟨dysonUnitary N, hU_mem⟩
  have hu_conj : spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal) =
      spectrum ℂ (dysonUnitary N * (dysonMatrix N m K).map Complex.ofReal *
        (dysonUnitary N)ᴴ) := by
    have h := spectrum.units_conjugate (R := ℂ) (a := (dysonMatrix N m K).map Complex.ofReal)
      (u := u)
    simpa [u, Matrix.star_eq_conjTranspose] using h.symm
  have hre_map : (B.reindex e₁ e₁).map Complex.ofReal =
      Matrix.reindexAlgEquiv ℂ ℂ e₁ (B.map Complex.ofReal) := by
    ext i j; simp [Matrix.coe_reindexAlgEquiv]
  have hB_nonempty : (spectrum ℂ ((B.reindex e₁ e₁).map Complex.ofReal)).Nonempty := by
    rw [hre_map, AlgEquiv.spectrum_eq]
    have h0 := hB.eigenvalues_mem_spectrum_real (0 : Fin ((2 * N - 3) + 2))
    exact ⟨(hB.eigenvalues 0 : ℂ), (mem_spectrum_complex_map_ofReal_iff_real hB).mpr ⟨_, h0, rfl⟩⟩
  have hnt : Nontrivial (Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℂ) := by
    let idx0 : Fin (2 * N - 1) := ⟨0, by omega⟩
    exact ⟨⟨0, 1, fun h ↦ by have h00 := congrFun (congrFun h idx0) idx0; simp at h00⟩⟩
  have hspec_negI : spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal) =
      (fun r : ℝ ↦ (-Complex.I) * (r : ℂ)) '' spectrum ℝ B := by
    rw [hu_conj, dysonMatrix_conj_eq_rfmMatrix hN m K,
      spectrum.smul_eq_smul (-Complex.I) _ hB_nonempty, hre_map, AlgEquiv.spectrum_eq]
    ext z
    simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨r, hr, rfl⟩ := (mem_spectrum_complex_map_ofReal_iff_real hB).mp hw
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(r : ℂ), (mem_spectrum_complex_map_ofReal_iff_real hB).mpr ⟨r, hr, rfl⟩, rfl⟩
  ext z
  simp only [Set.mem_image]
  constructor
  · intro hz
    have hsz : star z ∈ spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal) :=
      star_mem_spectrum_complex_map_ofReal (dysonMatrix N m K) hz
    rw [hspec_negI] at hsz
    obtain ⟨r, hr, hreq⟩ := hsz
    refine ⟨r, hr, ?_⟩
    have hstar := congrArg star hreq
    simpa [Complex.star_def, Complex.conj_I, Complex.conj_ofReal] using hstar
  · rintro ⟨r, hr, rfl⟩
    have hmem : (-Complex.I) * (r : ℂ) ∈ spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal) := by
      rw [hspec_negI]
      exact ⟨r, hr, rfl⟩
    have hstar := star_mem_spectrum_complex_map_ofReal (dysonMatrix N m K) hmem
    simpa [Complex.star_def, Complex.conj_I, Complex.conj_ofReal] using hstar

/-- Maximal characteristic frequency characterization: for `2 ≤ N`, the Perron root of
`rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂)` is the greatest real `ω` such that
`i * ω ∈ spectrum ℂ ((dysonMatrix N m K).map ofReal)`. -/
theorem isGreatest_dysonFreq_perronRoot {N : ℕ} (hN : 2 ≤ N) (m : Fin N → ℝ)
    (K : Fin (N - 1) → ℝ) :
    let e₂ : Fin ((2 * N - 3) + 1) ≃ Fin (2 * (N - 1)) := finCongr (by omega)
    IsGreatest
      {ω : ℝ | Complex.I * (ω : ℂ) ∈ spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal)}
      (Matrix.perronRoot (rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂))) := by
  intro e₂
  let B := rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂)
  have hB : B.IsHermitian := isHermitian_rfmMatrix _ _
  have hset : {ω : ℝ | Complex.I * (ω : ℂ) ∈ spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal)} =
      spectrum ℝ B := by
    ext ω
    rw [Set.mem_ofPred_eq, spectrum_dysonMatrix_eq hN m K]
    constructor
    · rintro ⟨r, hr, heq⟩
      have hof : (r : ℂ) = (ω : ℂ) := mul_left_cancel₀ Complex.I_ne_zero heq
      rwa [← Complex.ofReal_injective hof]
    · intro hω
      exact ⟨ω, hω, rfl⟩
  rw [hset, ← maxEigenvalue_rfmMatrix_eq_perronRoot, hB.spectrum_real_eq_range_eigenvalues]
  exact hB.isGreatest_range_eigenvalues_maxEigenvalue

/-- Equality of the supremum characteristic frequency `sSup {ω | i * ω ∈ spec(S)}` and the
Perron root of `rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂)`. -/
theorem sSup_dysonFreq_eq_perronRoot {N : ℕ} (hN : 2 ≤ N) (m : Fin N → ℝ)
    (K : Fin (N - 1) → ℝ) :
    let e₂ : Fin ((2 * N - 3) + 1) ≃ Fin (2 * (N - 1)) := finCongr (by omega)
    sSup {ω : ℝ | Complex.I * (ω : ℂ) ∈ spectrum ℂ ((dysonMatrix N m K).map Complex.ofReal)} =
      Matrix.perronRoot (rfmMatrix (2 * N - 3) (dysonLambda N m K ∘ e₂)) :=
  (isGreatest_dysonFreq_perronRoot hN m K).csSup_eq

/-- Zero is an eigenvalue of `dysonMatrix N m K` for every `1 ≤ N` (since a skew-symmetric matrix
of odd dimension `2 * N - 1` has zero determinant). -/
theorem zero_mem_spectrum_dysonMatrix {N : ℕ} (hN : 1 ≤ N) (m : Fin N → ℝ)
    (K : Fin (N - 1) → ℝ) : (0 : ℝ) ∈ spectrum ℝ (dysonMatrix N m K) := by
  have hdet_eq : (dysonMatrix N m K).det = -(dysonMatrix N m K).det := calc
    (dysonMatrix N m K).det = (dysonMatrix N m K)ᵀ.det := (Matrix.det_transpose _).symm
    _ = (-dysonMatrix N m K).det := by rw [dysonMatrix_transpose_eq_neg]
    _ = (-1 : ℝ) ^ (2 * N - 1) * (dysonMatrix N m K).det := by
      rw [Matrix.det_neg, Fintype.card_fin]
    _ = -(dysonMatrix N m K).det := by
      have hodd : Odd (2 * N - 1) := ⟨N - 1, by omega⟩
      rw [hodd.neg_one_pow, neg_one_mul]
  have hdet0 : (dysonMatrix N m K).det = 0 := by linarith
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hsub : (0 : ℝ) • (1 : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ) - dysonMatrix N m K =
      -dysonMatrix N m K := by simp
  simpa using (congrArg Matrix.det hsub).trans (by rw [Matrix.det_neg, Fintype.card_fin, hdet0,
    mul_zero])

/-- Equivalence between the mechanical equivalent-mass constraint
`∑ i, (m_i + m_{i+1}) / K_i ≤ N - 1` and RFM feasibility `IsFeasibleLambda (2 * N - 3)` of
`2 * dysonLambda N m K`. -/
theorem mechConstraint_iff_sum_dysonLambda {N : ℕ} (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) {K : Fin (N - 1) → ℝ} (hK : ∀ j, 0 < K j) :
    (∑ i : Fin (N - 1), (m ⟨i.1, by omega⟩ + m ⟨i.1 + 1, by omega⟩) / K i) ≤ (N : ℝ) - 1 ↔
      IsFeasibleLambda (2 * N - 3) (fun k ↦ 2 * dysonLambda N m K (finCongr (by omega) k)) := by
  let e₂ : Fin ((2 * N - 3) + 1) ≃ Fin (2 * (N - 1)) := finCongr (by omega)
  have hpos : ∀ k : Fin ((2 * N - 3) + 1), 0 < 2 * dysonLambda N m K (e₂ k) := fun k ↦
    mul_pos two_pos (dysonLambda_pos hm hK (e₂ k))
  have hsum_eq : ∑ k : Fin ((2 * N - 3) + 1), 2 * dysonLambda N m K (e₂ k) =
      2 * ∑ i : Fin (N - 1), (m ⟨i.1, by omega⟩ + m ⟨i.1 + 1, by omega⟩) / K i := by
    rw [← Finset.mul_sum, Equiv.sum_comp e₂ (fun k ↦ dysonLambda N m K k)]
    let ep : Fin (N - 1) × Fin 2 ≃ Fin (2 * (N - 1)) :=
      finProdFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp ep (fun k ↦ dysonLambda N m K k), Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : ep (i, 0) = ⟨2 * i.1, by omega⟩ := Fin.ext (by simp [ep, mul_comm])
    have h1 : ep (i, 1) = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by simp [ep]; ring)
    rw [h0, h1, dysonLambda_apply, dysonLambda_apply, dysonRates_two_mul,
      dysonRates_two_mul_add_one, inv_div, inv_div, add_div]
  rw [isFeasibleLambda_def, and_iff_right hpos, hsum_eq]
  have hden_eq : ((2 * N - 3 : ℕ) : ℝ) + 1 = 2 * ((N : ℝ) - 1) := by
    have hcast : ((2 * N - 3 : ℕ) : ℝ) = 2 * (N : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; ring
  have hden_pos : (0 : ℝ) < 2 * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [hden_eq, one_div, inv_mul_le_iff₀ hden_pos, mul_one]
  constructor <;> intro h <;> linarith

/-- Two-mass (`N = 2`) reduction: the relative displacement `δx = x_1 - x_0` satisfies
`(δx)'' = -K_0 (m_0⁻¹ + m_1⁻¹) δx`. -/
theorem hasDerivAt_massSpring_two_diff {m : Fin 2 → ℝ} {K : Fin 1 → ℝ} {x v : ℝ → Fin 2 → ℝ}
    (hsol : IsMassSpringSolution 2 m K x v) (t : ℝ) :
    HasDerivAt (fun s ↦ x s 1 - x s 0) (v t 1 - v t 0) t ∧
      HasDerivAt (fun s ↦ v s 1 - v s 0) (-(K 0 * ((m 0)⁻¹ + (m 1)⁻¹)) * (x t 1 - x t 0)) t := by
  refine ⟨((hsol t 1).1).sub ((hsol t 0).1), ?_⟩
  have hd := ((hsol t 1).2).sub ((hsol t 0).2)
  have hacc : massSpringAccel 2 m K (x t) 1 - massSpringAccel 2 m K (x t) 0 =
      -(K 0 * ((m 0)⁻¹ + (m 1)⁻¹)) * (x t 1 - x t 0) := by
    rw [massSpringAccel_apply, massSpringAccel_apply]
    simp only [Fin.val_one, Fin.val_zero]; norm_num; ring
  rwa [hacc] at hd

/-- Two-mass (`N = 2`) characteristic frequency identity:
`√(K_0 * (m_0⁻¹ + m_1⁻¹)) = perronRoot (rfmMatrix 1 (dysonLambda 2 m K))`. -/
theorem massSpring_two_freq_eq_perronRoot {m : Fin 2 → ℝ} (hm : ∀ j, 0 < m j)
    {K : Fin 1 → ℝ} (hK : ∀ j, 0 < K j) :
    Real.sqrt (K 0 * ((m 0)⁻¹ + (m 1)⁻¹)) =
      Matrix.perronRoot (rfmMatrix 1 (dysonLambda 2 m K)) := by
  rw [perronRoot_rfmMatrix_one (dysonLambda_pos hm hK)]
  have h0 : dysonLambda 2 m K 0 = (K 0 / m 0)⁻¹ := by
    have h := dysonRates_two_mul m K 0
    rw [show (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl] at h
    rw [dysonLambda_apply, h]; rfl
  have h1 : dysonLambda 2 m K 1 = (K 0 / m 1)⁻¹ := by
    have h := dysonRates_two_mul_add_one m K 0
    rw [show (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl] at h
    rw [dysonLambda_apply, h]; rfl
  rw [h0, h1, inv_inv, inv_inv]; congr 1; ring

end MassSpringAndDyson

/-! ### 3. Discrete-Time Optimal Control Reformulation -/

section DiscreteControl

/-- Forward discrete-time control trajectory for the RFM steady state: for `1 ≤ n` and `u > 0`,
`x_k := rfmExtState n (rfmSteadyState n u) k` satisfies `x_0 = 1`, `x_{n+1} = 0`, interior
membership `x_i ∈ (0, 1)`, and `x_{k+1} = 1 - rfmRate n u / (u_k * x_k)`. -/
theorem rfmSteadyState_discrete_control_eq {n : ℕ} (hn : 1 ≤ n) {u : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 < u k) :
    let x : Fin (n + 2) → ℝ := fun k ↦ rfmExtState n (rfmSteadyState n u) k.1
    x 0 = 1 ∧ x ⟨n + 1, by omega⟩ = 0 ∧
      (∀ i : Fin n, x i.castSucc.succ ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ k : Fin (n + 1), x k.succ = 1 - rfmRate n u / (u k * x k.castSucc) := by
  intro x
  have hoo := rfmSteadyState_mem_Ioo hu
  refine ⟨rfmExtState_zero n _, rfmExtState_last n _, fun i ↦ ?_, fun k ↦ ?_⟩
  · simpa [x] using hoo i
  · have hflow := rfmRate_eq_steady_flow hn hu k
    have hx_pos : 0 < x k.castSucc := by
      change 0 < rfmExtState n (rfmSteadyState n u) k.1
      by_cases hk0 : k.1 = 0
      · rw [hk0, rfmExtState_zero]; exact zero_lt_one
      · have hk_eq : k.1 = (⟨k.1 - 1, by omega⟩ : Fin n).1 + 1 := by dsimp; omega
        rw [hk_eq, rfmExtState_succ]; exact (hoo _).1
    have hden : u k * x k.castSucc ≠ 0 := (mul_pos (hu k) hx_pos).ne'
    have hflow' : rfmRate n u = u k * x k.castSucc * (1 - x k.succ) := by simpa [x] using hflow
    have hsub : 1 - x k.succ = rfmRate n u / (u k * x k.castSucc) :=
      eq_div_of_mul_eq hden (by linarith)
    linarith

/-- Converse discrete-time optimal control characterization: any `(R, u > 0, x)` solving
`x_0 = 1`, `x_{n+1} = 0`, `x_i ∈ (0, 1)`, and `x_{k+1} = 1 - R / (u_k * x_k)` satisfies
`R = rfmRate n u` and `x_{i+1} = rfmSteadyState n u i`. -/
theorem eq_rfmSteadyState_of_discrete_control {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {u : Fin (n + 1) → ℝ} (hu : ∀ k, 0 < u k) {x : Fin (n + 2) → ℝ}
    (hx0 : x 0 = 1) (hxl : x ⟨n + 1, by omega⟩ = 0)
    (hx_int : ∀ i : Fin n, x i.castSucc.succ ∈ Set.Ioo (0 : ℝ) 1)
    (hx_eq : ∀ k : Fin (n + 1), x k.succ = 1 - R / (u k * x k.castSucc)) :
    R = rfmRate n u ∧ ∀ i : Fin n, x i.castSucc.succ = rfmSteadyState n u i := by
  let e : Fin n → ℝ := fun i ↦ x i.castSucc.succ
  have hext : ∀ k : Fin (n + 2), rfmExtState n e k.1 = x k := fun k ↦ by
    by_cases hk0 : k.1 = 0
    · have hk : k = 0 := Fin.ext hk0; subst hk; rw [Fin.val_zero, rfmExtState_zero, hx0]
    · by_cases hkl : k.1 = n + 1
      · have hk : k = ⟨n + 1, by omega⟩ := Fin.ext hkl
        rw [hk, show (⟨n + 1, by omega⟩ : Fin (n + 2)).1 = n + 1 from rfl, rfmExtState_last, hxl]
      · let i : Fin n := ⟨k.1 - 1, by omega⟩
        have hk_eq : k.1 = i.1 + 1 := by dsimp [i]; omega
        have hk_fin : k = i.castSucc.succ := Fin.ext (by simp [i]; omega)
        rw [hk_eq, rfmExtState_succ, hk_fin]
  have hflow : ∀ k : Fin (n + 1),
      u k * rfmExtState n e k.1 * (1 - rfmExtState n e (k.1 + 1)) = R := fun k ↦ by
    have hk_cs : rfmExtState n e k.1 = x k.castSucc := by
      simpa [Fin.val_castSucc] using hext k.castSucc
    have hk_s : rfmExtState n e (k.1 + 1) = x k.succ := by
      simpa [Fin.val_succ] using hext k.succ
    have hx_pos : 0 < x k.castSucc := by
      by_cases hk0 : k.1 = 0
      · have hkc : k.castSucc = 0 := Fin.ext (by simp [hk0]); rw [hkc, hx0]; exact zero_lt_one
      · have hk_eq : k.castSucc = (⟨k.1 - 1, by omega⟩ : Fin n).castSucc.succ :=
          Fin.ext (by simp; omega)
        rw [hk_eq]; exact (hx_int _).1
    have hden : u k * x k.castSucc ≠ 0 := (mul_pos (hu k) hx_pos).ne'
    rw [hk_cs, hk_s]
    have hR' : R = u k * x k.castSucc * (1 - x k.succ) := by
      have hsub : 1 - x k.succ = R / (u k * x k.castSucc) := by linarith [hx_eq k]
      rw [hsub, mul_div_cancel₀ _ hden]
    exact hR'.symm
  have heq_eq : IsRfmEquilibrium n u e := by
    rw [isRfmEquilibrium_iff_eq_flow]
    refine ⟨hx_int, fun i j ↦ (hflow i).trans (hflow j).symm⟩
  have he_eq : e = rfmSteadyState n u := eq_rfmSteadyState_of_isRfmEquilibrium hu heq_eq
  have hR_eq : R = rfmRate n u := by
    have hlast := hflow ⟨n, Nat.lt_succ_self n⟩
    have he_n : rfmExtState n e n = e ⟨n - 1, by omega⟩ := by
      have hs := rfmExtState_succ e ⟨n - 1, by omega⟩
      rwa [show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega] at hs
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = n from rfl, he_n, rfmExtState_last,
      sub_zero, mul_one, he_eq, ← rfmRate_eq_last_steady_flow hn hu] at hlast
    exact hlast.symm
  exact ⟨hR_eq, fun i ↦ congrFun he_eq i⟩

end DiscreteControl

end Papers.arxiv_2601_13756
