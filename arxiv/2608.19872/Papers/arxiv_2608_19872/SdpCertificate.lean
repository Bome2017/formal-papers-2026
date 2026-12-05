module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19872.CoveringBounds
public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Semidefinite Dual Certificates, Exact $LDL^{\mathsf T}$ Verification, and LP Relaxation

Formalizes the block-diagonalized semidefinite program (`\label{eq:sdp}`), dual certificate weak
duality and dyadic scaling (`\label{lem:cert}`), exact rational $L D L^{\mathsf T}$ positive
semidefiniteness verification, and the fractional covering linear program specialization from
Márk Marosi, *New upper and lower bounds on covering codes $K_q(n,R)$ for alphabets of size
$5 \le q \le 21$* (`arXiv:2608.19872v3`, Section 6 and Appendix `app:sdp`), verified under standard
Lean axioms.

## Main declarations
- `CoveringSdp`, `CoveringSdp.IsPrimalFeasible`, `CoveringSdp.objective`: block-diagonalized
  semidefinite minimization program with nonnegativity, linear, and symmetric linear matrix
  inequality constraints.
- `SdpDualCertificate`, `SdpDualCertificate.dVec`, `SdpDualCertificate.dZero`,
  `SdpDualCertificate.scale`, `SdpDualCertificate.trace_mul_eq_sum_mul`: dual multipliers $(y, Y)$,
  Frobenius inner product identity, and dual linear functionals $d_v, d_0$.
- `objective_add_dZero_eq`, `sdp_weak_duality_bound`, `sdp_scaled_weak_duality_bound`: algebraic
  complementarity identity, weak duality, and dyadic scaling bound (`\label{lem:cert}`).
- `posSemidef_of_ldl_rat`, `posSemidef_of_eq_ldl_rat`: exact rational $L D L^{\mathsf T}$
  positive-semidefiniteness certificate verification.
- `fractionalCoveringSdp`, `fractionalCoveringSdp_uniform_feasible_and_attains`,
  `fractionalCoveringSdp_weak_duality_sphere_bound`: fractional covering LP as a `CoveringSdp`.
- `concreteLmiSdp`, `concreteLmiDual`, `concreteLmi_dual_certified_bound`: concrete $2 \times 2$
  LMI instantiation and rescaling check.

## Source correspondence
- `main.tex` (`\label{sec:lb}`, `\label{sec:lb:cert}`,
  `\label{sec:lb:limits}`, `\label{app:sdp}`, `\label{eq:sdp}`, `\label{lem:cert}`).
-/

public section

namespace Papers.arxiv_2608_19872

open Finset Function Matrix Set TauCeti

/-! ### Semidefinite program (`eq:sdp`) -/

section SdpProgram

/-- A semidefinite minimization program with `N` nonnegative variables, `m` linear inequality
constraints, and `B` symmetric linear matrix inequality blocks of sizes `s b`. -/
@[ext] structure CoveringSdp (N m B : ℕ) (s : Fin B → ℕ) where
  /-- Objective vector `c : Fin N → ℝ`. -/
  c : Fin N → ℝ
  /-- Linear constraint coefficient vectors `l_k`. -/
  linCoeff : Fin m → Fin N → ℝ
  /-- Linear constraint constant terms `l_k^0`. -/
  linConst : Fin m → ℝ
  /-- Constant symmetric matrices `C_b` of the LMI blocks. -/
  blockConst : ∀ b : Fin B, Matrix (Fin (s b)) (Fin (s b)) ℝ
  /-- Linear symmetric matrix coefficients `A_b^v` of the LMI blocks. -/
  blockCoeff : ∀ b : Fin B, Fin N → Matrix (Fin (s b)) (Fin (s b)) ℝ
  /-- Symmetry of each constant block `C_b`. -/
  blockConst_isSymm : ∀ b, (blockConst b).IsSymm
  /-- Symmetry of each coefficient block `A_b^v`. -/
  blockCoeff_isSymm : ∀ b v, (blockCoeff b v).IsSymm

variable {N m B : ℕ} {s : Fin B → ℕ}

/-- Primal feasibility of `x : Fin N → ℝ` for the semidefinite program `P`. -/
def CoveringSdp.IsPrimalFeasible (P : CoveringSdp N m B s) (x : Fin N → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧
    (∀ k, 0 ≤ (∑ v, P.linCoeff k v * x v) + P.linConst k) ∧
    (∀ b, (P.blockConst b + ∑ v, x v • P.blockCoeff b v).PosSemidef)

/-- Definitional expansion of `CoveringSdp.IsPrimalFeasible`. -/
theorem CoveringSdp.isPrimalFeasible_def (P : CoveringSdp N m B s) :
    P.IsPrimalFeasible = fun x ↦
      (∀ v, 0 ≤ x v) ∧
        (∀ k, 0 ≤ (∑ v, P.linCoeff k v * x v) + P.linConst k) ∧
        (∀ b, (P.blockConst b + ∑ v, x v • P.blockCoeff b v).PosSemidef) := by
  unfold IsPrimalFeasible; rfl

/-- Characterization of primal feasibility for `CoveringSdp`. -/
@[simp, grind =] theorem CoveringSdp.isPrimalFeasible_iff (P : CoveringSdp N m B s)
    (x : Fin N → ℝ) :
    P.IsPrimalFeasible x ↔
      (∀ v, 0 ≤ x v) ∧
        (∀ k, 0 ≤ (∑ v, P.linCoeff k v * x v) + P.linConst k) ∧
        (∀ b, (P.blockConst b + ∑ v, x v • P.blockCoeff b v).PosSemidef) := by
  rw [isPrimalFeasible_def]

/-- Linear objective value `cᵀ x` of `CoveringSdp`. -/
def CoveringSdp.objective (P : CoveringSdp N m B s) (x : Fin N → ℝ) : ℝ :=
  ∑ v, P.c v * x v

/-- Definitional expansion of `CoveringSdp.objective`. -/
theorem CoveringSdp.objective_def (P : CoveringSdp N m B s) :
    P.objective = fun x ↦ ∑ v, P.c v * x v := by unfold objective; rfl

/-- Evaluation of `CoveringSdp.objective`. -/
@[simp, grind =] theorem CoveringSdp.objective_apply (P : CoveringSdp N m B s) (x : Fin N → ℝ) :
    P.objective x = ∑ v, P.c v * x v := by rw [objective_def]

/-- Every affine block matrix `C_b + ∑ v, x_v A_b^v` of a `CoveringSdp` is symmetric. -/
theorem CoveringSdp.blockMatrix_isSymm (P : CoveringSdp N m B s) (x : Fin N → ℝ) (b : Fin B) :
    (P.blockConst b + ∑ v, x v • P.blockCoeff b v).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sum]
  refine congrArg₂ (· + ·) (P.blockConst_isSymm b) (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [Matrix.transpose_smul, P.blockCoeff_isSymm b v]

end SdpProgram

/-! ### Dual certificate, Frobenius inner product, and scaling (`sec:lb:cert`, `app:sdp`) -/

section DualCertificate

/-- A dual certificate `(y, Y)` for a semidefinite program `CoveringSdp N m B s`, consisting of
nonnegative linear multipliers `y_k ≥ 0` and positive semidefinite block matrices `Y_b`. -/
@[ext] structure SdpDualCertificate (N m B : ℕ) (s : Fin B → ℕ) where
  /-- Nonnegative multipliers for the linear inequality constraints. -/
  y : Fin m → ℝ
  /-- Positive semidefinite dual block matrices. -/
  Y : ∀ b : Fin B, Matrix (Fin (s b)) (Fin (s b)) ℝ
  /-- Nonnegativity of linear dual multipliers. -/
  y_nonneg : ∀ k, 0 ≤ y k
  /-- Positive semidefiniteness of dual block matrices. -/
  Y_posSemidef : ∀ b, (Y b).PosSemidef

variable {N m B : ℕ} {s : Fin B → ℕ}

/-- Every positive semidefinite real dual block `cert.Y b` is symmetric, so `trace (cert.Y b * M)`
equals the Frobenius inner product `∑ i, ∑ j, cert.Y b i j * M i j`. -/
theorem SdpDualCertificate.trace_mul_eq_sum_mul (cert : SdpDualCertificate N m B s) (b : Fin B)
    (M : Matrix (Fin (s b)) (Fin (s b)) ℝ) :
    Matrix.trace (cert.Y b * M) = ∑ i, ∑ j, cert.Y b i j * M i j := by
  have hsymm : ∀ i j, cert.Y b i j = cert.Y b j i := fun i j ↦ by
    have h := congrFun (congrFun (cert.Y_posSemidef b).isHermitian j) i
    simpa using h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j i]

/-- Dual coefficient functional `d_v = ∑ k, y_k l_k[v] + ∑ b, tr(Y_b A_b^v)`. -/
def SdpDualCertificate.dVec (cert : SdpDualCertificate N m B s)
    (P : CoveringSdp N m B s) (v : Fin N) : ℝ :=
  (∑ k, cert.y k * P.linCoeff k v) + ∑ b, Matrix.trace (cert.Y b * P.blockCoeff b v)

/-- Definitional expansion of `SdpDualCertificate.dVec`. -/
theorem SdpDualCertificate.dVec_def (cert : SdpDualCertificate N m B s)
    (P : CoveringSdp N m B s) :
    cert.dVec P = fun v ↦
      (∑ k, cert.y k * P.linCoeff k v) + ∑ b, Matrix.trace (cert.Y b * P.blockCoeff b v) := by
  unfold dVec; rfl

/-- Evaluation of `SdpDualCertificate.dVec`. -/
@[simp, grind =] theorem SdpDualCertificate.dVec_apply (cert : SdpDualCertificate N m B s)
    (P : CoveringSdp N m B s) (v : Fin N) :
    cert.dVec P v =
      (∑ k, cert.y k * P.linCoeff k v) + ∑ b, Matrix.trace (cert.Y b * P.blockCoeff b v) := by
  rw [dVec_def]

/-- Dual constant functional `d_0 = ∑ k, y_k l_k^0 + ∑ b, tr(Y_b C_b)`. -/
def SdpDualCertificate.dZero (cert : SdpDualCertificate N m B s)
    (P : CoveringSdp N m B s) : ℝ :=
  (∑ k, cert.y k * P.linConst k) + ∑ b, Matrix.trace (cert.Y b * P.blockConst b)

/-- Definitional expansion of `SdpDualCertificate.dZero`. -/
theorem SdpDualCertificate.dZero_def (cert : SdpDualCertificate N m B s) :
    cert.dZero = fun P ↦
      (∑ k, cert.y k * P.linConst k) + ∑ b, Matrix.trace (cert.Y b * P.blockConst b) := by
  unfold dZero; rfl

/-- Evaluation of `SdpDualCertificate.dZero`. -/
@[simp, grind =] theorem SdpDualCertificate.dZero_apply (cert : SdpDualCertificate N m B s)
    (P : CoveringSdp N m B s) :
    cert.dZero P =
      (∑ k, cert.y k * P.linConst k) + ∑ b, Matrix.trace (cert.Y b * P.blockConst b) := by
  rw [dZero_def]

/-- Scaling a dual certificate by a nonnegative scalar `θ ≥ 0`. -/
def SdpDualCertificate.scale (cert : SdpDualCertificate N m B s) (θ : ℝ) (hθ : 0 ≤ θ) :
    SdpDualCertificate N m B s where
  y k := θ * cert.y k
  Y b := θ • cert.Y b
  y_nonneg k := mul_nonneg hθ (cert.y_nonneg k)
  Y_posSemidef b := (cert.Y_posSemidef b).smul hθ

/-- Definitional expansion of `SdpDualCertificate.scale`. -/
theorem SdpDualCertificate.scale_def (cert : SdpDualCertificate N m B s) (θ : ℝ) (hθ : 0 ≤ θ) :
    (cert.scale θ hθ).y = (fun k ↦ θ * cert.y k) ∧
      (cert.scale θ hθ).Y = (fun b ↦ θ • cert.Y b) :=
  ⟨rfl, rfl⟩

/-- Scaling a dual certificate scales `dVec` by `θ`. -/
theorem SdpDualCertificate.dVec_scale (cert : SdpDualCertificate N m B s)
    (P : CoveringSdp N m B s) (θ : ℝ) (hθ : 0 ≤ θ) (v : Fin N) :
    (cert.scale θ hθ).dVec P v = θ * cert.dVec P v := by
  simp only [dVec_apply, (cert.scale_def θ hθ).1, (cert.scale_def θ hθ).2, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]

/-- Scaling a dual certificate scales `dZero` by `θ`. -/
theorem SdpDualCertificate.dZero_scale (cert : SdpDualCertificate N m B s)
    (P : CoveringSdp N m B s) (θ : ℝ) (hθ : 0 ≤ θ) :
    (cert.scale θ hθ).dZero P = θ * cert.dZero P := by
  simp only [dZero_apply, (cert.scale_def θ hθ).1, (cert.scale_def θ hθ).2, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]

end DualCertificate

/-! ### Weak duality and dyadic scaling (`lem:cert`) -/

section WeakDuality

variable {N m B : ℕ} {s : Fin B → ℕ}

/-- Exact algebraic complementarity identity relating the primal objective and dual functional
`d_0` for any vector `x`. -/
theorem objective_add_dZero_eq (P : CoveringSdp N m B s) (cert : SdpDualCertificate N m B s)
    (x : Fin N → ℝ) :
    P.objective x + cert.dZero P =
      (∑ v, (P.c v - cert.dVec P v) * x v) +
        (∑ k, cert.y k * ((∑ v, P.linCoeff k v * x v) + P.linConst k)) +
        ∑ b, Matrix.trace (cert.Y b * (P.blockConst b + ∑ v, x v • P.blockCoeff b v)) := by
  have hterm : ∀ b,
      Matrix.trace (cert.Y b * (P.blockConst b + ∑ v, x v • P.blockCoeff b v)) =
        Matrix.trace (cert.Y b * P.blockConst b) +
          ∑ v, Matrix.trace (cert.Y b * P.blockCoeff b v) * x v := fun b ↦ by
    rw [Matrix.mul_add, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum]
    refine congrArg (Matrix.trace (cert.Y b * P.blockConst b) + ·) ?_
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hblk :
      ∑ b, Matrix.trace (cert.Y b * (P.blockConst b + ∑ v, x v • P.blockCoeff b v)) =
        (∑ b, Matrix.trace (cert.Y b * P.blockConst b)) +
          ∑ v, (∑ b, Matrix.trace (cert.Y b * P.blockCoeff b v)) * x v := by
    simp_rw [hterm, Finset.sum_add_distrib]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
  have hlin :
      ∑ k, cert.y k * ((∑ v, P.linCoeff k v * x v) + P.linConst k) =
        (∑ k, cert.y k * P.linConst k) + ∑ v, (∑ k, cert.y k * P.linCoeff k v) * x v := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hobj :
      ∑ v, (P.c v - cert.dVec P v) * x v =
        P.objective x -
          ((∑ v, (∑ k, cert.y k * P.linCoeff k v) * x v) +
            ∑ v, (∑ b, Matrix.trace (cert.Y b * P.blockCoeff b v)) * x v) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, SdpDualCertificate.dVec_apply, add_mul,
      Finset.sum_add_distrib, CoveringSdp.objective_apply]
  rw [hblk, hlin, hobj, SdpDualCertificate.dZero_apply]
  ring

/-- SDP weak duality: if `d_v ≤ c_v` for all `v`, then every primal feasible point `x` satisfies
`-d_0 ≤ cᵀ x`. -/
theorem sdp_weak_duality_bound (P : CoveringSdp N m B s) (cert : SdpDualCertificate N m B s)
    (hd : ∀ v, cert.dVec P v ≤ P.c v) {x : Fin N → ℝ} (hx : P.IsPrimalFeasible x) :
    -cert.dZero P ≤ P.objective x := by
  rw [CoveringSdp.isPrimalFeasible_iff] at hx
  have h1 : 0 ≤ ∑ v, (P.c v - cert.dVec P v) * x v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sub_nonneg.mpr (hd v)) (hx.1 v)
  have h2 : 0 ≤ ∑ k, cert.y k * ((∑ v, P.linCoeff k v * x v) + P.linConst k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (cert.y_nonneg k) (hx.2.1 k)
  have h3 : 0 ≤ ∑ b, Matrix.trace (cert.Y b * (P.blockConst b + ∑ v, x v • P.blockCoeff b v)) :=
    Finset.sum_nonneg fun b _ ↦ (cert.Y_posSemidef b).trace_mul_nonneg (hx.2.2 b)
  have hsum : 0 ≤ P.objective x + cert.dZero P := by
    rw [objective_add_dZero_eq P cert x]
    exact add_nonneg (add_nonneg h1 h2) h3
  linarith

/-- Scaled SDP weak duality: scaling the dual certificate by `θ ≥ 0` so that `θ d_v ≤ c_v`
yields `-(θ d_0) ≤ cᵀ x` for every primal feasible point `x`. -/
theorem sdp_scaled_weak_duality_bound (P : CoveringSdp N m B s)
    (cert : SdpDualCertificate N m B s) {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : ∀ v, θ * cert.dVec P v ≤ P.c v) {x : Fin N → ℝ} (hx : P.IsPrimalFeasible x) :
    -(θ * cert.dZero P) ≤ P.objective x := by
  have hd' : ∀ v, (cert.scale θ hθ).dVec P v ≤ P.c v := fun v ↦ by
    rw [SdpDualCertificate.dVec_scale]; exact hd v
  have hwd := sdp_weak_duality_bound P (cert.scale θ hθ) hd' hx
  rwa [SdpDualCertificate.dZero_scale] at hwd

end WeakDuality

/-! ### Exact rational $L D L^{\mathsf T}$ verification (`app:sdp`) -/

section LdlVerification

/-- Any rational factorization `L * diagonal D * Lᵀ` with `0 ≤ D i` casts to a real positive
semidefinite matrix. -/
theorem posSemidef_of_ldl_rat {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℚ) (D : n → ℚ) (hD : ∀ i, 0 ≤ D i) :
    ((L * Matrix.diagonal D * Lᵀ).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  let L_R : Matrix n n ℝ := L.map (Rat.cast : ℚ → ℝ)
  let D_R : n → ℝ := fun i ↦ (D i : ℝ)
  have hEq :
      (L * Matrix.diagonal D * Lᵀ).map (Rat.cast : ℚ → ℝ) = L_R * Matrix.diagonal D_R * L_Rᴴ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial, L_R, D_R]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * (L j k : ℝ)) ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp
  rw [hEq]
  exact (Matrix.PosSemidef.diagonal fun i ↦ Rat.cast_nonneg.mpr (hD i)).mul_mul_conjTranspose_same
    L_R

/-- Convenience wrapper for checking `Y_rat.PosSemidef` via an explicit equality
`Y_rat = L * diagonal D * Lᵀ` over `ℚ`. -/
theorem posSemidef_of_eq_ldl_rat {n : Type*} [Fintype n] [DecidableEq n]
    {Y_rat : Matrix n n ℚ} (L : Matrix n n ℚ) (D : n → ℚ)
    (hD : ∀ i, 0 ≤ D i) (hEq : Y_rat = L * Matrix.diagonal D * Lᵀ) :
    (Y_rat.map (Rat.cast : ℚ → ℝ)).PosSemidef :=
  hEq ▸ posSemidef_of_ldl_rat L D hD

end LdlVerification

/-! ### Fractional covering LP and concrete $2 \times 2$ LMI instantiation -/

section FractionalAndConcrete

/-- Equivalence indexing all `q ^ n` words of `Fin n → Fin q`. -/
noncomputable def wordIndexEquiv (q n : ℕ) : Fin (q ^ n) ≃ (Fin n → Fin q) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])).symm

/-- Fractional covering linear program over `Fin n → Fin q` represented as a `CoveringSdp`
with `B = 0` semidefinite blocks. -/
noncomputable def fractionalCoveringSdp (q n R : ℕ) :
    CoveringSdp (q ^ n) (q ^ n) 0 Fin.elim0 where
  c _ := 1
  linCoeff k v :=
    if wordIndexEquiv q n v ∈ TauCeti.hammingBall (wordIndexEquiv q n k) R then 1 else 0
  linConst _ := -1
  blockConst b := Fin.elim0 b
  blockCoeff b := Fin.elim0 b
  blockConst_isSymm b := Fin.elim0 b
  blockCoeff_isSymm b := Fin.elim0 b

/-- Indicator vector `x_C : Fin (q ^ n) → ℝ` of a code `C ⊆ Fin n → Fin q`. -/
noncomputable def codeIndicator (q n : ℕ) (C : Set (Fin n → Fin q)) : Fin (q ^ n) → ℝ := by
  classical
  exact fun v ↦ if wordIndexEquiv q n v ∈ C then 1 else 0

/-- Every nonempty covering code `C` of covering radius at most `R` yields a primal feasible
indicator vector of `fractionalCoveringSdp q n R` with objective value `Nat.card C`. -/
theorem fractionalCoveringSdp_isPrimalFeasible_codeIndicator {q n R : ℕ}
    {C : Set (Fin n → Fin q)} (hC : C.Nonempty) (hcov : TauCeti.coveringRadius C ≤ R) :
    (fractionalCoveringSdp q n R).IsPrimalFeasible (codeIndicator q n C) ∧
      (fractionalCoveringSdp q n R).objective (codeIndicator q n C) = (Nat.card C : ℝ) := by
  classical
  let e := wordIndexEquiv q n
  refine ⟨?_, ?_⟩
  · rw [CoveringSdp.isPrimalFeasible_iff]
    refine ⟨fun v ↦ ?_, fun k ↦ ?_, fun b ↦ Fin.elim0 b⟩
    · dsimp [codeIndicator]; split_ifs <;> norm_num
    · obtain ⟨c, hcC, hball⟩ := (TauCeti.coveringRadius_le_iff hC).mp hcov (e k)
      let v₀ : Fin (q ^ n) := e.symm c
      have hterm_nn : ∀ v, 0 ≤
          (fractionalCoveringSdp q n R).linCoeff k v * codeIndicator q n C v := fun v ↦ by
        dsimp [fractionalCoveringSdp, codeIndicator]; split_ifs <;> norm_num
      have hv₀_mem : e v₀ ∈ TauCeti.hammingBall (e k) R := by
        simpa [v₀, e, TauCeti.mem_hammingBall, hammingDist_comm] using hball
      have hv₀_C : e v₀ ∈ C := by simpa [v₀, e] using hcC
      have hv₀_one :
          (fractionalCoveringSdp q n R).linCoeff k v₀ * codeIndicator q n C v₀ = 1 := by
        dsimp [fractionalCoveringSdp, codeIndicator]; dsimp only [e] at hv₀_mem hv₀_C
        simp [hv₀_mem, hv₀_C]
      have hsum_ge :
          1 ≤ ∑ v, (fractionalCoveringSdp q n R).linCoeff k v * codeIndicator q n C v :=
        hv₀_one ▸ Finset.single_le_sum (fun v _ ↦ hterm_nn v) (Finset.mem_univ v₀)
      have hconst : (fractionalCoveringSdp q n R).linConst k = -1 := rfl
      linarith
  · rw [CoveringSdp.objective_apply]
    have hc : ∀ v, (fractionalCoveringSdp q n R).c v = 1 := fun _ ↦ rfl
    simp_rw [hc, one_mul]
    have hsplit : ∀ v : Fin (q ^ n), codeIndicator q n C v = if e v ∈ C then (1 : ℝ) else 0 :=
      fun _ ↦ by dsimp [codeIndicator]
    simp_rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbij :
        (Finset.univ.filter fun v : Fin (q ^ n) ↦ e v ∈ C).card =
          (Finset.univ.filter fun w : Fin n → Fin q ↦ w ∈ C).card :=
      Finset.card_bij (fun v _ ↦ e v)
        (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun w hw ↦ ⟨e.symm w, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simpa [e] using hw, by simp [e]⟩)
    have hfilter : Finset.univ.filter (fun w : Fin n → Fin q ↦ w ∈ C) = C.toFinset := by
      ext w; simp
    exact_mod_cast hbij.trans (by rw [hfilter, Set.toFinset_card, Nat.card_eq_fintype_card])

/-- Uniform dual certificate `y_k = 1 / |B_R|` for `fractionalCoveringSdp q n R`. -/
noncomputable def fractionalCoveringDualCert (q n R : ℕ) :
    SdpDualCertificate (q ^ n) (q ^ n) 0 Fin.elim0 where
  y _ := (TauCeti.hammingBallVolume q n R : ℝ)⁻¹
  Y b := Fin.elim0 b
  y_nonneg _ := by positivity
  Y_posSemidef b := Fin.elim0 b

private lemma card_filter_wordIndexEquiv_hammingBall (q n R : ℕ) (w : Fin n → Fin q) :
    (Finset.univ.filter fun v : Fin (q ^ n) ↦
        wordIndexEquiv q n v ∈ TauCeti.hammingBall w R).card =
      TauCeti.hammingBallVolume q n R := by
  let e := wordIndexEquiv q n
  have hcard :
      (Finset.univ.filter fun v : Fin (q ^ n) ↦ e v ∈ TauCeti.hammingBall w R).card =
        (TauCeti.hammingBall w R).card :=
    Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ by simpa using hv)
      (fun _ _ _ _ h ↦ e.injective h) (fun y hy ↦ ⟨e.symm y, by simpa [e] using hy, by simp [e]⟩)
  rw [hcard, TauCeti.card_hammingBall]; simp only [Fintype.card_fin]

/-- Uniform vector `1 / |B_R|` is primal feasible for `fractionalCoveringSdp q n R` and attains
objective value `q ^ n / |B_R|`. -/
theorem fractionalCoveringSdp_uniform_feasible_and_attains (q n R : ℕ) :
    let x : Fin (q ^ n) → ℝ := fun _ ↦ (TauCeti.hammingBallVolume q n R : ℝ)⁻¹
    (fractionalCoveringSdp q n R).IsPrimalFeasible x ∧
      (fractionalCoveringSdp q n R).objective x =
        (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ) := by
  intro x
  have hV_pos : (0 : ℝ) < TauCeti.hammingBallVolume q n R :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n R)
  refine ⟨?_, ?_⟩
  · rw [CoveringSdp.isPrimalFeasible_iff]
    refine ⟨fun _ ↦ by positivity, fun k ↦ ?_, fun b ↦ Fin.elim0 b⟩
    have hcoeff : ∀ v, (fractionalCoveringSdp q n R).linCoeff k v =
        if wordIndexEquiv q n v ∈ TauCeti.hammingBall (wordIndexEquiv q n k) R
        then (1 : ℝ) else 0 := fun _ ↦ rfl
    have hx_val : ∀ v, x v = (TauCeti.hammingBallVolume q n R : ℝ)⁻¹ := fun _ ↦ rfl
    simp_rw [hcoeff, hx_val, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, card_filter_wordIndexEquiv_hammingBall, mul_inv_cancel₀ hV_pos.ne']
    have hconst : (fractionalCoveringSdp q n R).linConst k = -1 := rfl
    linarith
  · rw [CoveringSdp.objective_apply]
    have hc : ∀ v, (fractionalCoveringSdp q n R).c v = 1 := fun _ ↦ rfl
    dsimp only [x]
    simp_rw [hc, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    push_cast; rfl

/-- Weak duality for `fractionalCoveringSdp` with the uniform dual certificate certifies the
sphere-covering lower bound `q ^ n / |B_R| ≤ |C|` for every nonempty covering code `C`. -/
theorem fractionalCoveringSdp_weak_duality_sphere_bound {q n R : ℕ}
    {C : Set (Fin n → Fin q)} (hC : C.Nonempty) (hcov : TauCeti.coveringRadius C ≤ R) :
    (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ) ≤ (Nat.card C : ℝ) := by
  let P := fractionalCoveringSdp q n R
  let cert := fractionalCoveringDualCert q n R
  have hV_pos : (0 : ℝ) < TauCeti.hammingBallVolume q n R :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n R)
  have hd : ∀ v, cert.dVec P v ≤ P.c v := fun v ↦ by
    rw [SdpDualCertificate.dVec_apply,
      show ∑ b : Fin 0, Matrix.trace (cert.Y b * P.blockCoeff b v) = 0 from Finset.sum_empty,
      add_zero]
    have hy : ∀ k, cert.y k = (TauCeti.hammingBallVolume q n R : ℝ)⁻¹ := fun _ ↦ rfl
    have hcoeff : ∀ k, P.linCoeff k v =
        if wordIndexEquiv q n k ∈ TauCeti.hammingBall (wordIndexEquiv q n v) R
        then (1 : ℝ) else 0 := fun k ↦ by
      simp [P, fractionalCoveringSdp, TauCeti.mem_hammingBall, hammingDist_comm]
    simp_rw [hy, hcoeff, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, card_filter_wordIndexEquiv_hammingBall, inv_mul_cancel₀ hV_pos.ne']
    exact le_rfl
  have hd0 : cert.dZero P = -((q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ)) := by
    rw [SdpDualCertificate.dZero_apply,
      show ∑ b : Fin 0, Matrix.trace (cert.Y b * P.blockConst b) = 0 from Finset.sum_empty,
      add_zero]
    have hy : ∀ k, cert.y k * P.linConst k = -(TauCeti.hammingBallVolume q n R : ℝ)⁻¹ :=
      fun _ ↦ by dsimp [cert, P, fractionalCoveringDualCert, fractionalCoveringSdp]; ring
    simp_rw [hy, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    push_cast; ring
  obtain ⟨hfeas, hobj⟩ := fractionalCoveringSdp_isPrimalFeasible_codeIndicator hC hcov
  have hwd := sdp_weak_duality_bound P cert hd hfeas
  linarith

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Concrete nontrivial `2 × 2` LMI semidefinite program (`N = 2`, `m = 1`, `B = 1`, `s 0 = 2`)
with non-diagonal symmetric block matrices and a nontrivial linear constraint. -/
noncomputable def concreteLmiSdp : CoveringSdp 2 1 1 (fun _ ↦ 2) where
  c := ![9, 13]
  linCoeff _ := ![1, 1]
  linConst _ := -2
  blockConst _ := mat2 (-2) 0 0 1
  blockCoeff _ v := if v = 0 then mat2 1 0 0 1 else mat2 1 1 1 1
  blockConst_isSymm _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  blockCoeff_isSymm _ v := by
    fin_cases v <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]

/-- Rational symmetric `2 × 2` matrix with entries `(4, 2; 2, 4)` used in `concreteLmiDual`. -/
def concreteLmiDualYRat : Matrix (Fin 2) (Fin 2) ℚ := mat2 4 2 2 4

/-- Exact rational `L D Lᵀ` witness for `concreteLmiDualYRat`. -/
theorem concreteLmiDualYRat_posSemidef :
    (concreteLmiDualYRat.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  refine posSemidef_of_eq_ldl_rat (mat2 1 0 (1 / 2) 1) ![4, 3]
    (fun i ↦ by fin_cases i <;> norm_num) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [concreteLmiDualYRat, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete nontrivial dual certificate for `concreteLmiSdp` with `y 0 = 1 / 2` and
positive-definite non-diagonal `Y 0`. -/
noncomputable def concreteLmiDual : SdpDualCertificate 2 1 1 (fun _ ↦ 2) where
  y _ := 1 / 2
  Y _ := concreteLmiDualYRat.map (Rat.cast : ℚ → ℝ)
  y_nonneg _ := by norm_num
  Y_posSemidef _ := concreteLmiDualYRat_posSemidef

/-- Concrete primal feasible point `![3, 1]` for `concreteLmiSdp` with objective `40`. -/
theorem concreteLmi_primal_feasible_and_objective :
    concreteLmiSdp.IsPrimalFeasible ![3, 1] ∧ concreteLmiSdp.objective ![3, 1] = 40 := by
  refine ⟨?_, ?_⟩
  · rw [CoveringSdp.isPrimalFeasible_iff]
    refine ⟨fun v ↦ by fin_cases v <;> norm_num, fun k ↦ ?_, fun b ↦ ?_⟩
    · fin_cases k; simp [concreteLmiSdp, Fin.sum_univ_two]; norm_num
    · obtain rfl : b = 0 := Fin.eq_zero b
      have hM :
          concreteLmiSdp.blockConst 0 +
              ∑ v, (![3, 1] : Fin 2 → ℝ) v • concreteLmiSdp.blockCoeff 0 v =
            (mat2 2 1 1 5 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.cast : ℚ → ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [concreteLmiSdp, mat2, Fin.sum_univ_two] <;> norm_num
      have hpsd : ((mat2 2 1 1 5 : Matrix (Fin 2) (Fin 2) ℚ).map
          (Rat.cast : ℚ → ℝ)).PosSemidef := by
        refine posSemidef_of_eq_ldl_rat (mat2 1 0 (1 / 2) 1) ![2, 9 / 2]
          (fun i ↦ by fin_cases i <;> norm_num) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      rwa [hM]
  · simp [CoveringSdp.objective_apply, concreteLmiSdp, Fin.sum_univ_two]; norm_num

/-- Verification of dual feasibility `dVec ≤ c`, exact value `dZero = -5`, certified weak duality
bound `5 ≤ objective ![3, 1] = 40`, and dyadic rescaling of an infeasible dual certificate
(`2 • concreteLmiDual`) by `θ = 1 / 2`. -/
theorem concreteLmi_dual_certified_bound :
    (∀ v, concreteLmiDual.dVec concreteLmiSdp v ≤ concreteLmiSdp.c v) ∧
      concreteLmiDual.dZero concreteLmiSdp = -5 ∧
      (5 : ℝ) ≤ concreteLmiSdp.objective ![3, 1] ∧
      ¬ (∀ v, (concreteLmiDual.scale 2 zero_le_two).dVec concreteLmiSdp v ≤
        concreteLmiSdp.c v) := by
  have hd : ∀ v, concreteLmiDual.dVec concreteLmiSdp v ≤ concreteLmiSdp.c v := fun v ↦ by
    fin_cases v <;>
      simp [SdpDualCertificate.dVec_apply, concreteLmiDual, concreteLmiSdp, concreteLmiDualYRat,
        mat2, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two] <;> norm_num
  have hd0 : concreteLmiDual.dZero concreteLmiSdp = -5 := by
    simp [SdpDualCertificate.dZero_apply, concreteLmiDual, concreteLmiSdp, concreteLmiDualYRat,
      mat2, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hfeas := concreteLmi_primal_feasible_and_objective.1
  have hwd := sdp_weak_duality_bound concreteLmiSdp concreteLmiDual hd hfeas
  have hscaled_hd : ∀ v,
      (1 / 2 : ℝ) * (concreteLmiDual.scale 2 zero_le_two).dVec concreteLmiSdp v ≤
        concreteLmiSdp.c v := fun v ↦ by
    rw [SdpDualCertificate.dVec_scale]; linarith [hd v]
  have hscaled := sdp_scaled_weak_duality_bound concreteLmiSdp
    (concreteLmiDual.scale 2 zero_le_two) (θ := 1 / 2) (by norm_num) hscaled_hd hfeas
  refine ⟨hd, hd0, by linarith, fun hbad ↦ ?_⟩
  have h0 := hbad 0
  rw [SdpDualCertificate.dVec_scale] at h0
  have hd0_val : concreteLmiDual.dVec concreteLmiSdp 0 = 17 / 2 := by
    simp [SdpDualCertificate.dVec_apply, concreteLmiDual, concreteLmiSdp, concreteLmiDualYRat,
      mat2, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hc0 : concreteLmiSdp.c 0 = 9 := rfl
  linarith

end FractionalAndConcrete

end Papers.arxiv_2608_19872
