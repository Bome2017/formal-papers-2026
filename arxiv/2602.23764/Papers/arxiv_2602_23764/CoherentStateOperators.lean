module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.CoherentStates
public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ladder Operators, DOOT Identities, and Resolution of Unity for Coherent States

This module formalizes the ladder operators, diagonal ordering operation technique (DOOT)
identities, polar-coordinate resolution of unity, and special-case reductions from Section 2
and Remarks 1–2 of Bera, Das, and Banerjee (`arXiv:2602.23764v1`), under standard Lean axioms:

- Annihilation and creation operators $\mathcal{A}_-, \mathcal{A}_+$, linearity, formal adjoint
  relation, Fock-state actions, and deformed commutation relations.
- Un-squared product identity $\prod_{s=0}^{k-1} f^{(p,q)}(s) = \sqrt{\rho^{(p,q)}(k)}$,
  eigenstate relation $\mathcal{A}_- |z\rangle = z |z\rangle$, Fock generation
  $(\mathcal{A}_+)^k |0\rangle = \sqrt{\rho^{(p,q)}(k)} |k\rangle$, and DOOT identities.
- Mellin power-moment formula and polar-coordinate resolution of unity on Fock matrix elements
  $\langle m | \cdot | n \rangle$ given a moment density $w$.
- Generalized hypergeometric (`Hypergeometric.generalized`, ${}_pF_q$) and two-parameter
  Mittag–Leffler (`Complex.mittagLeffler`, $E_{B_1, b_1}$) specializations (Remarks 1 and 2).

## Source correspondence

- `main.tex`: Section 2 and Remarks 1–2
  (`\label{rm1}`, lines 281–303).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23764

open Complex Real Set MeasureTheory
open scoped BigOperators Nat

private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by simpa using hx), Complex.ofReal_re]

private lemma gamma_ofReal_ne_zero {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'

private lemma prod_gamma_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, Complex.Gamma (z i) ≠ 0) :
    (∏ i : Fin n, Complex.Gamma (z i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz i

private abbrev toComplexVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (v i : ℂ)

private lemma rho_sqrt_spec {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r) (k : ℕ) :
    ∃ rk : ℝ, 0 < rk ∧
      foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k = (rk : ℂ) ∧
      Complex.sqrt (foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) =
        (Real.sqrt rk : ℂ) ∧
      (Real.sqrt rk : ℂ) * (Real.sqrt rk : ℂ) =
        foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k := by
  obtain ⟨rk, hrk_pos, hrk⟩ := foxWrightParamRho_real_pos ha hb hA hB k
  exact ⟨rk, hrk_pos, hrk, by rw [hrk, complex_sqrt_ofReal_nonneg hrk_pos.le],
    by rw [hrk, ← ofReal_mul, Real.mul_self_sqrt hrk_pos.le]⟩

private lemma normFactor_sqrt_spec {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hsum : Summable fun k : ℕ ↦
      foxWrightTerm (toComplexVec a) A (toComplexVec b) B (ζ : ℂ) k) :
    ∃ Nz : ℝ, 0 < Nz ∧
      foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (ζ : ℂ) = (Nz : ℂ) ∧
      Complex.sqrt (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (ζ : ℂ)) =
        (Real.sqrt Nz : ℂ) := by
  obtain ⟨Nz, hNz_pos, hNz⟩ := foxWrightNormFactor_real_pos ha hb hA hB hζ hsum
  exact ⟨Nz, hNz_pos, hNz, by rw [hNz, complex_sqrt_ofReal_nonneg hNz_pos.le]⟩

/-! ### Ladder Operators, Eigenstate Property, and DOOT Identities -/

/-- Sequence-level annihilation operator $(\mathcal{A}_- x)_k = f^{(p,q)}(k) x_{k+1}$. -/
@[expose] noncomputable def annihilationSeqOp {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  foxWrightLadderCoeff a A b B (k : ℝ) * x (k + 1)
/-- Unfolding formula for `annihilationSeqOp`. -/
theorem annihilationSeqOp_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    annihilationSeqOp a A b B x k = foxWrightLadderCoeff a A b B (k : ℝ) * x (k + 1) := rfl
/-- Sequence-level creation operator $(\mathcal{A}_+ x)_0 = 0$,
$(\mathcal{A}_+ x)_{k+1} = f^{(p,q)}(k) x_k$. -/
@[expose] noncomputable def creationSeqOp {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => foxWrightLadderCoeff a A b B (k : ℝ) * x k
/-- Evaluation of `creationSeqOp` at index `0`. -/
@[simp] theorem creationSeqOp_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (x : ℕ → ℂ) : creationSeqOp a A b B x 0 = 0 := rfl
/-- Evaluation of `creationSeqOp` at successor index `k + 1`. -/
@[simp] theorem creationSeqOp_succ {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    creationSeqOp a A b B x (k + 1) = foxWrightLadderCoeff a A b B (k : ℝ) * x k := rfl
/-- Action of $\mathcal{A}_-$ on `FockSpace` (returning `0` outside its $\ell^2$ domain). -/
@[expose] noncomputable def annihilationApply {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ψ : FockSpace) : FockSpace :=
  ofSeq (annihilationSeqOp a A b B ψ)
/-- Unfolding formula for `annihilationApply`. -/
theorem annihilationApply_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ψ : FockSpace) :
    annihilationApply a A b B ψ = ofSeq (annihilationSeqOp a A b B ψ) := rfl
/-- Action of $\mathcal{A}_+$ on `FockSpace` (returning `0` outside its $\ell^2$ domain). -/
@[expose] noncomputable def creationApply {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ψ : FockSpace) : FockSpace :=
  ofSeq (creationSeqOp a A b B ψ)
/-- Unfolding formula for `creationApply`. -/
theorem creationApply_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ψ : FockSpace) :
    creationApply a A b B ψ = ofSeq (creationSeqOp a A b B ψ) := rfl
private lemma memℓp_smul_iff {c : ℂ} (hc : c ≠ 0) (x : ℕ → ℂ) :
    Memℓp (c • x) 2 ↔ Memℓp x 2 :=
  ⟨fun h ↦ (show x = c⁻¹ • (c • x) from funext fun k ↦ by
    simp [smul_eq_mul, inv_mul_cancel_left₀ hc]) ▸ h.const_smul c⁻¹, fun h ↦ h.const_smul c⟩
private lemma ofSeq_smul {c : ℂ} (hc : c ≠ 0) (x : ℕ → ℂ) : ofSeq (c • x) = c • ofSeq x := by
  by_cases h : Memℓp x 2
  · have h' := (memℓp_smul_iff hc x).mpr h
    ext k; simp only [ofSeq_apply h' k, ofSeq_apply h k, lp.coeFn_smul, Pi.smul_apply]
  · have h' : ¬ Memℓp (c • x) 2 := fun hh ↦ h ((memℓp_smul_iff hc x).mp hh)
    rw [ofSeq_eq_zero h', ofSeq_eq_zero h, smul_zero]
/-- Annihilation maps the zero Fock vector to zero. -/
@[simp] theorem annihilationApply_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) : annihilationApply a A b B 0 = 0 :=
  ofSeq_eq_of_mem (funext fun k ↦ by simp [annihilationSeqOp])
/-- Creation maps the zero Fock vector to zero. -/
@[simp] theorem creationApply_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) : creationApply a A b B 0 = 0 :=
  ofSeq_eq_of_mem (funext fun k ↦ by cases k <;> simp [creationSeqOp])

/-- Scalar homogeneity of `annihilationApply`. -/
theorem annihilationApply_smul {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℂ) (ψ : FockSpace) :
    annihilationApply a A b B (c • ψ) = c • annihilationApply a A b B ψ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [annihilationApply_def, annihilationApply_def, ← ofSeq_smul hc]
    congr 1; ext k; simp only [annihilationSeqOp_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
/-- Scalar homogeneity of `creationApply`. -/
theorem creationApply_smul {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (c : ℂ) (ψ : FockSpace) :
    creationApply a A b B (c • ψ) = c • creationApply a A b B ψ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [creationApply_def, creationApply_def, ← ofSeq_smul hc]
    congr 1; ext k; cases k with
    | zero => simp
    | succ k => simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Formal adjoint relation $\mathcal{A}_+ = \mathcal{A}_-^\dagger$ (`main.tex` line 163):
$\langle \mathcal{A}_- \phi | \psi \rangle = \langle \phi | \mathcal{A}_+ \psi \rangle$ on the
operator domains when $a_l, b_r, A_l, B_r > 0$. -/
theorem inner_annihilationApply_eq_creationApply {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {phi psi : FockSpace}
    (hphi : Memℓp (annihilationSeqOp (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B phi) 2)
    (hpsi : Memℓp (creationSeqOp (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B psi) 2) :
    inner ℂ (annihilationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B phi) psi =
      inner ℂ phi (creationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B psi) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable fun k : ℕ ↦
      inner ℂ (phi k) ((creationApply (toComplexVec a) A (toComplexVec b) B psi) k) :=
    lp.summable_inner phi (creationApply (toComplexVec a) A (toComplexVec b) B psi)
  rw [hsum.tsum_eq_zero_add,
    show inner ℂ (phi 0) ((creationApply (toComplexVec a) A (toComplexVec b) B psi) 0) = 0 from by
      rw [creationApply_def, ofSeq_apply hpsi 0]; simp, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [annihilationApply_def, creationApply_def, ofSeq_apply hphi k, ofSeq_apply hpsi (k + 1),
    RCLike.inner_apply', RCLike.inner_apply']
  obtain ⟨uk, _, huk⟩ := foxWrightLadderCoeff_real_pos ha hb hA hB (Nat.cast_nonneg k)
  simp only [annihilationSeqOp_def, creationSeqOp_succ, huk, map_mul, Complex.conj_ofReal]; ring
private lemma annihilationSeqOp_fockState_succ_eq {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (m : ℕ) :
    annihilationSeqOp a A b B (fockState (m + 1)) =
      ((foxWrightLadderCoeff a A b B (m : ℝ) • fockState m : FockSpace) : ℕ → ℂ) :=
  funext fun k ↦ by
    simp only [annihilationSeqOp_def, fockState_def, lp.single_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    by_cases h : m = k <;> simp [h]
private lemma creationSeqOp_fockState_eq {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (n : ℕ) :
    creationSeqOp a A b B (fockState n) =
      ((foxWrightLadderCoeff a A b B (n : ℝ) • fockState (n + 1) : FockSpace) : ℕ → ℂ) :=
  funext fun k ↦ by
    cases k with
    | zero => simp [fockState_def, lp.single_apply]
    | succ k =>
      simp only [creationSeqOp_succ, fockState_def, lp.single_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]
      by_cases h : n = k <;> simp [h]
/-- Formal adjoint relation $\langle \mathcal{A}_- | m \rangle, | n \rangle\rangle =
\langle | m \rangle, \mathcal{A}_+ | n \rangle\rangle$ on Fock basis states (`main.tex` line
163). -/
theorem inner_annihilationApply_fockState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (m n : ℕ) :
    inner ℂ (annihilationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (fockState m))
        (fockState n) =
      inner ℂ (fockState m)
        (creationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (fockState n)) := by
  refine inner_annihilationApply_eq_creationApply ha hb hA hB ?_ ?_
  · cases m with
    | zero =>
      exact (show annihilationSeqOp (toComplexVec a) A (toComplexVec b) B (fockState 0) =
        (0 : FockSpace) from funext fun k ↦ by
          simp [annihilationSeqOp_def, fockState_def, lp.single_apply]) ▸ (0 : FockSpace).2
    | succ m =>
      rw [annihilationSeqOp_fockState_succ_eq]
      exact (foxWrightLadderCoeff (toComplexVec a) A (toComplexVec b) B (m : ℝ) •
        fockState m).2
  · rw [creationSeqOp_fockState_eq]
    exact (foxWrightLadderCoeff (toComplexVec a) A (toComplexVec b) B (n : ℝ) •
      fockState (n + 1)).2
/-- Ground-state annihilation $\mathcal{A}_- |0\rangle = 0$. -/
@[simp] theorem annihilation_fockState_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) : annihilationApply a A b B (fockState 0) = 0 :=
  ofSeq_eq_of_mem (funext fun k ↦ by simp [annihilationSeqOp_def, fockState_def, lp.single_apply])
/-- Annihilation on excited Fock states: $\mathcal{A}_- |k+1\rangle = f^{(p,q)}(k) |k\rangle$. -/
theorem annihilation_fockState_succ {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) :
    annihilationApply a A b B (fockState (k + 1)) =
      foxWrightLadderCoeff a A b B (k : ℝ) • fockState k :=
  ofSeq_eq_of_mem (annihilationSeqOp_fockState_succ_eq a A b B k)
/-- Creation on Fock states: $\mathcal{A}_+ |k\rangle = f^{(p,q)}(k) |k+1\rangle$. -/
theorem creation_fockState {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) :
    creationApply a A b B (fockState k) =
      foxWrightLadderCoeff a A b B (k : ℝ) • fockState (k + 1) :=
  ofSeq_eq_of_mem (creationSeqOp_fockState_eq a A b B k)

/-- Diagonal expectation $\langle k | \mathcal{A}_- \mathcal{A}_+ | k \rangle =
(f^{(p,q)}(k))^2$. -/
theorem inner_fockState_annihilation_creation {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) :
    inner ℂ (fockState k) (annihilationApply a A b B (creationApply a A b B (fockState k))) =
      (foxWrightLadderCoeff a A b B (k : ℝ)) ^ 2 := by
  rw [creation_fockState, annihilationApply_smul, annihilation_fockState_succ, smul_smul,
    inner_smul_right, inner_fockState]; simp [sq]

/-- Diagonal expectation $\langle k+1 | \mathcal{A}_+ \mathcal{A}_- | k+1 \rangle =
(f^{(p,q)}(k))^2$. -/
theorem inner_fockState_creation_annihilation_succ {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) :
    inner ℂ (fockState (k + 1))
        (creationApply a A b B (annihilationApply a A b B (fockState (k + 1)))) =
      (foxWrightLadderCoeff a A b B (k : ℝ)) ^ 2 := by
  rw [annihilation_fockState_succ, creationApply_smul, creation_fockState, smul_smul,
    inner_smul_right, inner_fockState]; simp [sq]

/-- Ground-state expectation $\langle 0 | \mathcal{A}_+ \mathcal{A}_- | 0 \rangle = 0$. -/
theorem inner_fockState_creation_annihilation_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) :
    inner ℂ (fockState 0)
        (creationApply a A b B (annihilationApply a A b B (fockState 0))) = 0 := by simp

/-- Deformed commutator $[\mathcal{A}_-, \mathcal{A}_+]$ acting on excited Fock states. -/
theorem commutator_annihilation_creation_fockState_succ {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) :
    annihilationApply a A b B (creationApply a A b B (fockState (k + 1))) -
        creationApply a A b B (annihilationApply a A b B (fockState (k + 1))) =
      ((foxWrightLadderCoeff a A b B ((k + 1 : ℕ) : ℝ)) ^ 2 -
        (foxWrightLadderCoeff a A b B (k : ℝ)) ^ 2) • fockState (k + 1) := by
  rw [creation_fockState, annihilationApply_smul, annihilation_fockState_succ,
    annihilation_fockState_succ, creationApply_smul, creation_fockState, smul_smul, smul_smul,
    sub_smul, sq, sq]

/-- Ground-state commutator $[\mathcal{A}_-, \mathcal{A}_+] |0\rangle = (f^{(p,q)}(0))^2
|0\rangle$. -/
theorem commutator_annihilation_creation_fockState_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) :
    annihilationApply a A b B (creationApply a A b B (fockState 0)) -
        creationApply a A b B (annihilationApply a A b B (fockState 0)) =
      (foxWrightLadderCoeff a A b B 0) ^ 2 • fockState 0 := by
  rw [creation_fockState, annihilationApply_smul, annihilation_fockState_succ,
    annihilation_fockState_zero, creationApply_zero, sub_zero, smul_smul, sq]; simp

private lemma sqrt_foxWrightParamRho_succ_of_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (k : ℕ) :
    Complex.sqrt (foxWrightParamRho (toComplexVec a) A (toComplexVec b) B (k + 1)) =
      Complex.sqrt (foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) *
        foxWrightLadderCoeff (toComplexVec a) A (toComplexVec b) B (k : ℝ) := by
  obtain ⟨rk, hrk_pos, hrk, _⟩ := rho_sqrt_spec ha hb hA hB k
  obtain ⟨uk, huk_pos, huk⟩ := foxWrightLadderCoeff_real_pos ha hb hA hB (Nat.cast_nonneg k)
  rw [foxWrightParamRho_succ (foxWrightNumerNonPole_of_pos ha hA)
      (foxWrightDenomNonPole_of_pos hb hB) k, hrk, huk, ← ofReal_pow, ← ofReal_mul,
    complex_sqrt_ofReal_nonneg (by positivity), complex_sqrt_ofReal_nonneg hrk_pos.le,
    Real.sqrt_mul hrk_pos.le, Real.sqrt_sq huk_pos.le, ofReal_mul]

/-- Un-squared finite product identity
$\prod_{s=0}^{k-1} f^{(p,q)}(s) = \sqrt{\rho^{(p,q)}(k)}$ (`\label{eq:vt2}`, line 142) for positive
parameters $a_l, b_r, A_l, B_r > 0$. -/
theorem prod_foxWrightLadderCoeff_eq_sqrt_rho {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (k : ℕ) :
    (∏ s ∈ Finset.range k,
        foxWrightLadderCoeff (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (s : ℝ)) =
      Complex.sqrt (foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k) := by
  induction k with
  | zero =>
    simp [foxWrightParamRho_zero (fun l ↦ gamma_ofReal_ne_zero (ha l))
      (fun r ↦ gamma_ofReal_ne_zero (hb r))]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, sqrt_foxWrightParamRho_succ_of_pos ha hb hA hB k]

/-- Eigenstate theorem: Fox–Wright coherent states are eigenstates of the annihilation operator
with eigenvalue $z$, $\mathcal{A}_- |z\rangle = z |z\rangle$ (`main.tex` lines 178–182). -/
theorem annihilation_foxWrightCoherentState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (z : ℂ)
    (hmem : Memℓp (foxWrightCoherentSeq (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) 2) :
    annihilationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
        (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) =
      z • foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z := by
  refine ofSeq_eq_of_mem (funext fun k ↦ ?_)
  obtain ⟨rk, hrk_pos, _, hsqrt_rk, _⟩ := rho_sqrt_spec ha hb hA hB k
  obtain ⟨uk, huk_pos, huk⟩ := foxWrightLadderCoeff_real_pos ha hb hA hB (Nat.cast_nonneg k)
  have hsqrt_rk1 := sqrt_foxWrightParamRho_succ_of_pos ha hb hA hB k
  have huk_ne : (uk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huk_pos.ne'
  have hsqrt_ne : (Real.sqrt rk : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrk_pos).ne'
  simp only [annihilationSeqOp_def, foxWrightCoherentState_apply hmem, foxWrightCoherentSeq_def,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hsqrt_rk1, huk, hsqrt_rk, pow_succ']
  field_simp [huk_ne, hsqrt_ne]

/-- Generation of Fock states from the ground state via powers of $\mathcal{A}_+$:
$(\mathcal{A}_+)^k |0\rangle = \sqrt{\rho^{(p,q)}(k)} |k\rangle$. -/
theorem creation_iter_fockState_zero {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (k : ℕ) :
    (creationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B)^[k] (fockState 0) =
      Complex.sqrt (foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k) •
        fockState k := by
  induction k with
  | zero =>
    simp [foxWrightParamRho_zero (fun l ↦ gamma_ofReal_ne_zero (ha l))
      (fun r ↦ gamma_ofReal_ne_zero (hb r))]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, creationApply_smul, creation_fockState, smul_smul,
      sqrt_foxWrightParamRho_succ_of_pos ha hb hA hB k]

/-- DOOT ground-state projector identity $\mathcal{N}^{(p,q)}(\mathcal{A}_+ \mathcal{A}_-) |0\rangle
= |0\rangle$. -/
theorem doot_groundState_normFactor {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (ha : ∀ l : Fin p, Complex.Gamma (a l) ≠ 0)
    (hb : ∀ r : Fin q, Complex.Gamma (b r) ≠ 0) :
    ∑' k : ℕ, (1 / foxWrightParamRho a A b B k) •
        ((creationApply a A b B ∘ annihilationApply a A b B)^[k] (fockState 0)) =
      fockState 0 := by
  rw [tsum_eq_single 0]
  · simp [foxWrightParamRho_zero ha hb]
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hiter0 : ∀ n : ℕ, (creationApply a A b B ∘ annihilationApply a A b B)^[n] 0 = 0 := by
      intro n; induction n <;> simp_all [Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply, Function.comp_apply, annihilation_fockState_zero,
      creationApply_zero, hiter0, smul_zero]

private lemma annihilationSeqOp_iter_zero {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (k : ℕ) (x : ℕ → ℂ) :
    ((annihilationSeqOp (toComplexVec a) A (toComplexVec b) B)^[k] x) 0 =
      Complex.sqrt (foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) * x k := by
  induction k generalizing x with
  | zero =>
    simp [foxWrightParamRho_zero (fun l ↦ gamma_ofReal_ne_zero (ha l))
      (fun r ↦ gamma_ofReal_ne_zero (hb r))]
  | succ k ih =>
    simp [Function.iterate_succ_apply, ih, annihilationSeqOp_def,
      sqrt_foxWrightParamRho_succ_of_pos ha hb hA hB k, mul_assoc]

/-- Bra Fock-state identity
$\langle k | \psi \rangle = (\rho^{(p,q)}(k))^{-1/2} ((\mathcal{A}_-)^k \psi)_0$
(`\label{eq:csb7}`, line 197) for positive parameters. -/
theorem groundBra_annihilationIter_eq {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (k : ℕ) (ψ : FockSpace) :
    inner ℂ (fockState k) ψ =
      (1 / Complex.sqrt (foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k)) *
        ((annihilationSeqOp (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B)^[k] ψ) 0 := by
  obtain ⟨rk, hrk_pos, _, hsqrt_rk, _⟩ := rho_sqrt_spec ha hb hA hB k
  have hsqrt_ne : (Real.sqrt rk : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrk_pos).ne'
  rw [fockState_def, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul,
    annihilationSeqOp_iter_zero ha hb hA hB k ψ, hsqrt_rk]
  field_simp [hsqrt_ne]

/-- DOOT Fock completeness expansion `\label{eq:cz9k}`:
$\sum_{k=0}^\infty \frac{1}{\rho^{(p,q)}(k)} \langle \phi | (\mathcal{A}_+)^k | 0 \rangle
((\mathcal{A}_-)^k \psi)_0 = \langle \phi | \psi \rangle$. -/
theorem doot_fock_completeness {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (phi psi : FockSpace) :
    ∑' k : ℕ, (1 / foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k) *
        inner ℂ phi ((creationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B)^[k]
          (fockState 0)) *
        ((annihilationSeqOp (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B)^[k] psi) 0 =
      inner ℂ phi psi := by
  rw [lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
  rw [creation_iter_fockState_zero ha hb hA hB k, annihilationSeqOp_iter_zero ha hb hA hB k psi,
    inner_smul_right, fockState_def, lp.inner_single_right]
  simp only [RCLike.inner_apply', mul_one]
  obtain ⟨rk, hrk_pos, hrk, hsqrt_rk, hsq_rk⟩ := rho_sqrt_spec ha hb hA hB k
  have hrho_ne : foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k ≠ 0 := by
    rw [hrk]; exact Complex.ofReal_ne_zero.mpr hrk_pos.ne'
  rw [hsqrt_rk, show (1 / foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) *
      ((Real.sqrt rk : ℂ) * (starRingEnd ℂ) (phi k)) * ((Real.sqrt rk : ℂ) * psi k) =
      (((Real.sqrt rk : ℂ) * (Real.sqrt rk : ℂ)) /
        foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) *
        ((starRingEnd ℂ) (phi k) * psi k) from by ring, hsq_rk, div_self hrho_ne, one_mul]

/-- DOOT coherent-state ket and bra expansions:
$|z\rangle = \frac{1}{\sqrt{\mathcal{N}^{(p,q)}(|z|^2)}} \sum_{k=0}^\infty
\frac{(z \mathcal{A}_+)^k}{\rho^{(p,q)}(k)} |0\rangle$ and its conjugate bra expansion. -/
theorem doot_coherentState_ket_bra {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (z : ℂ)
    (hsum : Summable fun k : ℕ ↦
      foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B ((‖z‖ ^ 2 : ℝ) : ℂ) k)
    (psi : FockSpace) :
    HasSum (fun k : ℕ ↦
      (1 / Complex.sqrt (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
        ((‖z‖ ^ 2 : ℝ) : ℂ))) •
        ((1 / foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k) •
          ((fun phi ↦ z • creationApply (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B phi)^[k]
            (fockState 0))))
      (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) ∧
    HasSum (fun k : ℕ ↦
      (1 / Complex.sqrt (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
        ((‖z‖ ^ 2 : ℝ) : ℂ))) *
        (1 / foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k) *
        ((starRingEnd ℂ z) ^ k) *
        ((annihilationSeqOp (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B)^[k] psi) 0)
      (inner ℂ (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) psi) := by
  have hnum := foxWrightNumerNonPole_of_pos ha hA; have hden := foxWrightDenomNonPole_of_pos hb hB
  have hket_base := hasSum_foxWrightCoherentState (memℓp_foxWrightCoherentSeq hnum hden z hsum.norm)
  obtain ⟨Nz, _, _, hsqrt_Nz⟩ := normFactor_sqrt_spec ha hb hA hB (sq_nonneg ‖z‖) hsum
  have hiter_z (k : ℕ) :
      (fun phi ↦ z • creationApply (toComplexVec a) A (toComplexVec b) B phi)^[k] (fockState 0) =
        z ^ k • ((creationApply (toComplexVec a) A (toComplexVec b) B)^[k] (fockState 0)) := by
    induction k with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih, creationApply_smul, smul_smul, ← pow_succ',
        Function.iterate_succ_apply']
  have hket : HasSum (fun k : ℕ ↦
        (1 / Complex.sqrt (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B
          ((‖z‖ ^ 2 : ℝ) : ℂ))) •
          ((1 / foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) •
            ((fun phi ↦ z • creationApply (toComplexVec a) A (toComplexVec b) B phi)^[k]
              (fockState 0))))
      (foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B z) := by
    refine hket_base.congr_fun fun k ↦ ?_
    obtain ⟨rk, hrk_pos, _, hsqrt_rk, hsq_rk⟩ := rho_sqrt_spec ha hb hA hB k
    have hsqrt_rk_ne : (Real.sqrt rk : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrk_pos).ne'
    rw [hiter_z k, creation_iter_fockState_zero ha hb hA hB k, smul_smul, smul_smul, smul_smul]
    congr 1; rw [hsqrt_rk, ← hsq_rk]; field_simp [hsqrt_rk_ne]
  have hbra_adj : HasSum (fun k : ℕ ↦
        inner ℂ
          (((Complex.sqrt (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B
            ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
            (z ^ k / Complex.sqrt (foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k))) •
            fockState k)
          psi)
      (inner ℂ (foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B z) psi) := by
    have h1 := Complex.conjCLE.toContinuousLinearMap.hasSum ((innerSL ℂ psi).hasSum hket_base)
    change HasSum (fun k : ℕ ↦ (starRingEnd ℂ) (inner ℂ psi _))
      ((starRingEnd ℂ) (inner ℂ psi (foxWrightCoherentState (toComplexVec a) A
        (toComplexVec b) B z))) at h1
    simp_rw [inner_conj_symm] at h1; exact h1
  refine ⟨hket, hbra_adj.congr_fun fun k ↦ ?_⟩
  obtain ⟨rk, hrk_pos, _, hsqrt_rk, hsq_rk⟩ := rho_sqrt_spec ha hb hA hB k
  have hsqrt_rk_ne : (Real.sqrt rk : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrk_pos).ne'
  rw [inner_smul_left, groundBra_annihilationIter_eq ha hb hA hB k psi, hsqrt_Nz, hsqrt_rk]
  simp only [map_mul, map_inv₀, map_div₀, map_pow, Complex.conj_ofReal, ← hsq_rk]
  field_simp [hsqrt_rk_ne]

/-! ### Mellin Moment and Resolution of Unity (Property (c)) -/

/-- Polar parametrization $z(r, \theta) = \sqrt{r} e^{i\theta}$ for $r > 0$. -/
@[expose] noncomputable def polarComplex (r θ : ℝ) : ℂ :=
  (Real.sqrt r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Unfolding formula for `polarComplex`. -/
theorem polarComplex_def (r θ : ℝ) :
    polarComplex r θ = (Real.sqrt r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl

/-- Connection between Mathlib's `mellin` at $s = k + 1$ and the $k$-th power moment. -/
theorem mellin_nat_add_one_eq (w : ℝ → ℝ) (k : ℕ) :
    mellin (fun r : ℝ ↦ (w r : ℂ)) ((k : ℂ) + 1) =
      ∫ r : ℝ in Set.Ioi 0, (w r : ℂ) * (r : ℂ) ^ k := by
  rw [mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul, mul_comm]

/-- Resolution of unity on Fock matrix elements $\langle m | \cdot | n \rangle$: integrating
$\langle m | \sqrt{r}e^{i\theta} \rangle
\langle \sqrt{r}e^{i\theta} | n \rangle \frac{1}{2\pi} W(r)$ with $W(r) = \mathcal{N}^{(p,q)}(r)
w(r)$ over $\theta \in (0, 2\pi)$ and $r \in (0, \infty)$ yields $\delta_{mn}$. -/
theorem resolution_of_unity_fock {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B)
    (w : ℝ → ℝ)
    (hw : ∀ k : ℕ, ∫ r : ℝ in Set.Ioi 0, (w r : ℂ) * (r : ℂ) ^ k =
      foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k)
    (m n : ℕ) :
    ∫ r : ℝ in Set.Ioi 0,
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        inner ℂ (fockState m)
          (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
            (polarComplex r θ)) *
        inner ℂ
          (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
            (polarComplex r θ))
          (fockState n) *
        ((1 / (2 * Real.pi : ℂ)) *
          (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (r : ℂ) *
            (w r : ℂ))) =
      if m = n then 1 else 0 := by
  have hnum := foxWrightNumerNonPole_of_pos ha hA; have hden := foxWrightDenomNonPole_of_pos hb hB
  obtain ⟨rm, hrm_pos, hrm, hsqrt_rm, _⟩ := rho_sqrt_spec ha hb hA hB m
  obtain ⟨rn, _, hrn, hsqrt_rn, _⟩ := rho_sqrt_spec ha hb hA hB n
  let F : ℝ → ℝ → ℂ := fun r θ ↦
    inner ℂ (fockState m)
      (foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B (polarComplex r θ)) *
    inner ℂ
      (foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B (polarComplex r θ))
      (fockState n) *
    ((1 / (2 * Real.pi : ℂ)) *
      (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (r : ℂ) * (w r : ℂ)))
  have hθ_int : ∀ r : ℝ, r ∈ Set.Ioi (0 : ℝ) →
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), F r θ) =
      if m = n then ((w r : ℂ) * (r : ℂ) ^ m) /
        foxWrightParamRho (toComplexVec a) A (toComplexVec b) B m else 0 := by
    intro r hr; have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    have hnorm_sq_θ : ∀ θ : ℝ, ((‖polarComplex r θ‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) := fun θ ↦ by
      rw [show ‖polarComplex r θ‖ = Real.sqrt r by simp [polarComplex_def,
        abs_of_nonneg (Real.sqrt_nonneg r), Complex.norm_exp_ofReal_mul_I], Real.sq_sqrt hr_pos.le]
    have hsum_r := (summable_norm_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ (r : ℂ)).of_norm
    obtain ⟨Nr, hNr_pos, hNr, hsqrt_Nr⟩ := normFactor_sqrt_spec ha hb hA hB hr_pos.le hsum_r
    have hNr_cancel : ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) *
        foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (r : ℂ) = 1 := by
      rw [hNr, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt hNr_pos.le]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hNr_pos.ne')
    have hintegrand : ∀ θ : ℝ, F r θ = ((1 / (2 * Real.pi : ℂ)) *
        ((w r : ℂ) * ((Real.sqrt r : ℂ) ^ (m + n)) /
          ((Real.sqrt rm : ℂ) * (Real.sqrt rn : ℂ)))) *
        Complex.exp ((((m : ℂ) - (n : ℂ)) * Complex.I) * (θ : ℂ)) := fun θ ↦ by
      have hmem := memℓp_foxWrightCoherentSeq_of_delta_pos hA hB hnum hden hΔ (polarComplex r θ)
      dsimp only [F]
      rw [inner_fockState_foxWrightCoherentState hmem m, ← inner_conj_symm,
        inner_fockState_foxWrightCoherentState hmem n]
      simp only [foxWrightCoherentSeq_def, hnorm_sq_θ, hsqrt_Nr, hsqrt_rm, hsqrt_rn,
        map_mul, map_inv₀, map_div₀, map_pow, Complex.conj_ofReal]
      have hexp_conj : (starRingEnd ℂ) (polarComplex r θ) =
          (Real.sqrt r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
        simp [polarComplex_def, ← Complex.exp_conj]
      rw [hexp_conj, polarComplex_def, mul_pow, mul_pow, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul, pow_add]
      have hexp_comb : Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * -((θ : ℂ) * Complex.I)) =
          Complex.exp ((((m : ℂ) - (n : ℂ)) * Complex.I) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc ((Real.sqrt Nr : ℂ)⁻¹ *
            ((Real.sqrt r : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) /
              (Real.sqrt rm : ℂ))) *
          ((Real.sqrt Nr : ℂ)⁻¹ *
            ((Real.sqrt r : ℂ) ^ n * Complex.exp ((n : ℂ) * -((θ : ℂ) * Complex.I)) /
              (Real.sqrt rn : ℂ))) *
          ((1 / (2 * Real.pi : ℂ)) *
            (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (r : ℂ) * (w r : ℂ)))
          = (((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) *
              foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (r : ℂ)) *
            (((1 / (2 * Real.pi : ℂ)) *
              ((w r : ℂ) * ((Real.sqrt r : ℂ) ^ m * (Real.sqrt r : ℂ) ^ n) /
                ((Real.sqrt rm : ℂ) * (Real.sqrt rn : ℂ)))) *
              (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp ((n : ℂ) * -((θ : ℂ) * Complex.I)))) := by ring
        _ = _ := by rw [hNr_cancel, one_mul, hexp_comb]
    simp_rw [hintegrand, intervalIntegral.integral_const_mul]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, sub_self, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, real_smul, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hsq_r : (Real.sqrt r : ℂ) ^ (m + m) = (r : ℂ) ^ m := by
        rw [← two_mul, pow_mul, ← ofReal_pow, Real.sq_sqrt hr_pos.le]
      have hsq_rm : (Real.sqrt rm : ℂ) * (Real.sqrt rn : ℂ) =
          foxWrightParamRho (toComplexVec a) A (toComplexVec b) B m := by
        rw [Complex.ofReal_inj.mp (hrn.symm.trans hrm), hrm, ← ofReal_mul,
          Real.mul_self_sqrt hrm_pos.le]
      rw [hsq_r, hsq_rm]; field_simp [h2pi]
    · simp only [hmn, ↓reduceIte]
      have hc : (((m : ℂ) - (n : ℂ)) * Complex.I) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hmn)) Complex.I_ne_zero
      rw [integral_exp_mul_complex hc, show Complex.exp ((((m : ℂ) - (n : ℂ)) * Complex.I) *
          ((2 * Real.pi : ℝ) : ℂ)) = 1 from by
        rw [show (((m : ℂ) - (n : ℂ)) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (((m : ℤ) - (n : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) from by push_cast; ring,
          ← Int.cast_sub]; exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - (n : ℤ)),
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]
  change ∫ r : ℝ in Set.Ioi 0, ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), F r θ = _
  rw [setIntegral_congr_fun measurableSet_Ioi hθ_int]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, integral_div, hw m]
    exact div_self (by rw [hrm]; exact Complex.ofReal_ne_zero.mpr hrm_pos.ne')
  · simp [hmn]

/-! ### Special-Case Reductions (Remarks 1 and 2) -/

/-- Remark 1: setting $A_l = B_r = 1$ reduces $\mathcal{N}^{(p,q)}(\zeta)$ to the
generalized hypergeometric series `Hypergeometric.generalized a b ζ` (${}_pF_q$). -/
theorem foxWrightNormFactor_eq_hypergeometric_of_one {p q : ℕ} {a : Fin p → ℂ} {b : Fin q → ℂ}
    (ha : ∀ (l : Fin p) (m : ℕ), a l ≠ -(m : ℂ))
    (hb : ∀ (r : Fin q) (m : ℕ), b r ≠ -(m : ℂ)) (ζ : ℂ) :
    foxWrightNormFactor a (fun _ ↦ 1) b (fun _ ↦ 1) ζ = Hypergeometric.generalized a b ζ := by
  rw [foxWrightNormFactor_def, foxWright_eq_hypergeometric_of_one ha hb ζ]
  field_simp [prod_gamma_ne_zero fun l ↦ Complex.Gamma_ne_zero (ha l),
    prod_gamma_ne_zero fun r ↦ Complex.Gamma_ne_zero (hb r)]

/-- Remark 2 (`main.tex` lines 294–303): setting $p = q = 1$ and $a_1 = A_1 = 1$ reduces
$\mathcal{N}^{(1,1)}(\zeta)$ to $\Gamma(b_1) E_{B_1, b_1}(\zeta)$. -/
theorem foxWrightNormFactor_one_one_eq_mittagLeffler (b : Fin 1 → ℂ) (B : Fin 1 → ℝ) (ζ : ℂ) :
    foxWrightNormFactor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) b B ζ =
      Complex.Gamma (b 0) * Complex.mittagLeffler (B 0 : ℂ) (b 0) ζ := by
  rw [foxWrightNormFactor_def, foxWright_one_one_eq_mittagLeffler]; simp
end Papers.arxiv_2602_23764
