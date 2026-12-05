module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17548.MotzkinGroundStates
public import Papers.arxiv_2608_17548.ThreeLocalWitness
public import PaperLib.LinearAlgebra.QuantumInformation.LocalConserved

import Mathlib.Tactic

/-!
# Area-Weighted Periodic Motzkin Chain: Decomposition, Weight Zero, and Assumptions (A) & (B)

Formalizes Appendix C.1--C.3 of Shunsuke Sengoku and Haruki Watanabe, *Absence of nontrivial
local conserved quantities in a class of $U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`)
under standard Lean axioms.

## Main declarations

- `motzkinParamE0`..`motzkinParamMu2`, `motzkinH2`, `motzkinH1`: spin-$1$ basis parameterization
  of the area-weighted periodic Motzkin Hamiltonian.
- `motzkinLocal_eq_bond_decomp`, `motzkinHamiltonian_eq_sum_h2_add_h1_add_const`: exact bond
  telescoping identity and translation-sum decomposition.
- `commutator_totalSz_motzkinH2`, `commutator_totalSz_motzkinH1`,
  `commutator_totalSz_motzkinHamiltonian`: $U(1)$ weight-$0$ conservation.
- `isLocallyCommutatorInjective_motzkinH2`: Hokkyo Assumption `(A)`.
- `motzkinConstraintMatrix`, `motzkinPolyR`, `det_motzkinConstraintMatrix`, `motzkinPolyR_t`,
  `motzkinZeroModeMatrix`, and its four `3 × 3` minor identities.
- `motzkin_commutatorBoundedSubmodule_two`: Hokkyo Assumption `(B)`
  proved via discrete Fourier decomposition over `ZMod N`.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`), Appendix C:
  - `\label{eq:H-split}`--`\label{eq:t-params}` (`lines 1274-1310`)
  - `\label{lem:H-weight-zero}` (`lines 1312-1343`)
  - `\label{sssec:motzkin-inj}` (`lines 1360-1467`)
  - `\label{sssec:motzkin-lemB}` (`lines 1469-1744`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section ParametersAndHamiltonian

/-- Dipolar longitudinal coupling $e_0 = -1/4$. -/
noncomputable def motzkinParamE0 (_t : ℝ) : ℂ := -1 / 4
/-- Quadrupolar diagonal coupling $f_0 = -1/12$. -/
noncomputable def motzkinParamF0 (_t : ℝ) : ℂ := -1 / 12
/-- Cross coupling $\sigma = (2t^2 - 1)/12$ on $E_0 \otimes F_0$. -/
noncomputable def motzkinParamSigma (t : ℝ) : ℂ := (2 * (t : ℂ) ^ 2 - 1) / 12
/-- Cross coupling $\tau = (1 - 2t^2)/12$ on $F_0 \otimes E_0$. -/
noncomputable def motzkinParamTau (t : ℝ) : ℂ := (1 - 2 * (t : ℂ) ^ 2) / 12
/-- Dipolar transverse coupling $e_1 = -3t/4$. -/
noncomputable def motzkinParamE1 (t : ℝ) : ℂ := -3 * (t : ℂ) / 4
/-- Quadrupolar weight-$1$ coupling $f_1 = -t/4$. -/
noncomputable def motzkinParamF1 (t : ℝ) : ℂ := -(t : ℂ) / 4
/-- Cross coupling $\mu_1 = +t/4$ on $E_{\pm 1} \otimes F_{\mp 1}$. -/
noncomputable def motzkinParamMu1 (t : ℝ) : ℂ := (t : ℂ) / 4
/-- Cross coupling $\mu_2 = -t/4$ on $F_{\pm 1} \otimes E_{\mp 1}$. -/
noncomputable def motzkinParamMu2 (t : ℝ) : ℂ := -(t : ℂ) / 4

@[simp] theorem motzkinParamE0_apply (t : ℝ) : motzkinParamE0 t = -1 / 4 := by rfl
@[simp] theorem motzkinParamF0_apply (t : ℝ) : motzkinParamF0 t = -1 / 12 := by rfl
@[simp] theorem motzkinParamSigma_apply (t : ℝ) :
    motzkinParamSigma t = (2 * (t : ℂ) ^ 2 - 1) / 12 := by rfl
@[simp] theorem motzkinParamTau_apply (t : ℝ) :
    motzkinParamTau t = (1 - 2 * (t : ℂ) ^ 2) / 12 := by rfl
@[simp] theorem motzkinParamE1_apply (t : ℝ) : motzkinParamE1 t = -3 * (t : ℂ) / 4 := by rfl
@[simp] theorem motzkinParamF1_apply (t : ℝ) : motzkinParamF1 t = -(t : ℂ) / 4 := by rfl
@[simp] theorem motzkinParamMu1_apply (t : ℝ) : motzkinParamMu1 t = (t : ℂ) / 4 := by rfl
@[simp] theorem motzkinParamMu2_apply (t : ℝ) : motzkinParamMu2 t = -(t : ℂ) / 4 := by rfl

/-- Two-body coupling table $c_{ab}$ of $\tilde{h}^{(2)}_i$ on `Spin1Tag × Spin1Tag`. -/
noncomputable def motzkinBondCoeff (t : ℝ) : Spin1Tag → Spin1Tag → ℂ
  | .e0, .e0 => motzkinParamE0 t | .f0, .f0 => motzkinParamF0 t
  | .e0, .f0 => motzkinParamSigma t | .f0, .e0 => motzkinParamTau t
  | .ep1, .em1 | .em1, .ep1 => motzkinParamE1 t
  | .fp1, .fm1 | .fm1, .fp1 => motzkinParamF1 t
  | .ep1, .fm1 | .em1, .fp1 => motzkinParamMu1 t
  | .fp1, .em1 | .fm1, .ep1 => motzkinParamMu2 t
  | _, _ => 0

theorem motzkinBondCoeff_def (t : ℝ) (a b : Spin1Tag) :
    motzkinBondCoeff t a b = match a, b with
      | .e0, .e0 => motzkinParamE0 t | .f0, .f0 => motzkinParamF0 t
      | .e0, .f0 => motzkinParamSigma t | .f0, .e0 => motzkinParamTau t
      | .ep1, .em1 | .em1, .ep1 => motzkinParamE1 t
      | .fp1, .fm1 | .fm1, .fp1 => motzkinParamF1 t
      | .ep1, .fm1 | .em1, .fp1 => motzkinParamMu1 t
      | .fp1, .em1 | .fm1, .ep1 => motzkinParamMu2 t
      | _, _ => 0 := by rfl

/-- Nearest-neighbor two-body interaction $\tilde{h}^{(2)}_i$ of the area-weighted Motzkin
chain on sites `i, i + 1`. -/
noncomputable def motzkinH2 (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  motzkinParamE0 t • bondOp i (i + 1) opE0 opE0 +
    motzkinParamF0 t • bondOp i (i + 1) opF0 opF0 +
    motzkinParamSigma t • bondOp i (i + 1) opE0 opF0 +
    motzkinParamTau t • bondOp i (i + 1) opF0 opE0 +
    motzkinParamE1 t • (bondOp i (i + 1) opEp1 opEm1 + bondOp i (i + 1) opEm1 opEp1) +
    motzkinParamF1 t • (bondOp i (i + 1) opFp1 opFm1 + bondOp i (i + 1) opFm1 opFp1) +
    motzkinParamMu1 t • (bondOp i (i + 1) opEp1 opFm1 + bondOp i (i + 1) opEm1 opFp1) +
    motzkinParamMu2 t • (bondOp i (i + 1) opFp1 opEm1 + bondOp i (i + 1) opFm1 opEp1)

theorem motzkinH2_def (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinH2 N t i =
      motzkinParamE0 t • bondOp i (i + 1) opE0 opE0 +
        motzkinParamF0 t • bondOp i (i + 1) opF0 opF0 +
        motzkinParamSigma t • bondOp i (i + 1) opE0 opF0 +
        motzkinParamTau t • bondOp i (i + 1) opF0 opE0 +
        motzkinParamE1 t • (bondOp i (i + 1) opEp1 opEm1 + bondOp i (i + 1) opEm1 opEp1) +
        motzkinParamF1 t • (bondOp i (i + 1) opFp1 opFm1 + bondOp i (i + 1) opFm1 opFp1) +
        motzkinParamMu1 t • (bondOp i (i + 1) opEp1 opFm1 + bondOp i (i + 1) opEm1 opFp1) +
        motzkinParamMu2 t • (bondOp i (i + 1) opFp1 opEm1 + bondOp i (i + 1) opFm1 opEp1) := by rfl

/-- On-site quadrupolar term $H^{(1)}_i = -(t^2/3) F_{0,i}$. -/
noncomputable def motzkinH1 (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  (-((t : ℂ) ^ 2 / 3)) • Matrix.subsystemLift i opF0

theorem motzkinH1_def (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinH1 N t i = (-((t : ℂ) ^ 2 / 3)) • Matrix.subsystemLift i opF0 := by rfl

private lemma sum_spin1Tag' {M : Type*} [AddCommMonoid M] (f : Spin1Tag → M) :
    ∑ a : Spin1Tag, f a =
      f .ep1 + f .e0 + f .em1 + f .fp2 + f .fp1 + f .f0 + f .fm1 + f .fm2 := by
  have huniv : (Finset.univ : Finset Spin1Tag) =
      {.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2} := rfl
  rw [huniv]; simp [add_assoc]

/-- Sum expansion of `motzkinH2 N t i` over all pairs `a, b : Spin1Tag`. -/
theorem motzkinH2_eq_sum (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinH2 N t i = ∑ a : Spin1Tag, ∑ b : Spin1Tag,
      motzkinBondCoeff t a b • bondOp i (i + 1) (spin1TagMatrix a) (spin1TagMatrix b) := by
  rw [motzkinH2_def, sum_spin1Tag']; simp_rw [sum_spin1Tag']
  simp only [motzkinBondCoeff, zero_smul, add_zero, zero_add, spin1TagMatrix_ep1,
    spin1TagMatrix_e0, spin1TagMatrix_em1, spin1TagMatrix_fp1, spin1TagMatrix_f0,
    spin1TagMatrix_fm1, smul_add]
  abel

private lemma single00_eq : Matrix.single (0 : Fin 3) 0 (1 : ℂ) =
    ((1 : ℂ) / 3) • 1 + ((1 : ℂ) / 2) • opE0 + ((1 : ℂ) / 6) • opF0 := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [opE0_def, opF0_def]); all_goals norm_num

private lemma single11_eq : Matrix.single (1 : Fin 3) 1 (1 : ℂ) =
    ((1 : ℂ) / 3) • 1 - ((1 : ℂ) / 3) • opF0 := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [opF0_def]); norm_num

private lemma single22_eq : Matrix.single (2 : Fin 3) 2 (1 : ℂ) =
    ((1 : ℂ) / 3) • 1 - ((1 : ℂ) / 2) • opE0 + ((1 : ℂ) / 6) • opF0 := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [opE0_def, opF0_def]); all_goals norm_num

private lemma single01_eq : Matrix.single (0 : Fin 3) 1 (1 : ℂ) =
    ((1 : ℂ) / 2) • (opEp1 + opFp1) := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [opEp1_def, opFp1_def]); norm_num

private lemma single12_eq : Matrix.single (1 : Fin 3) 2 (1 : ℂ) =
    ((1 : ℂ) / 2) • (opEp1 - opFp1) := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [opEp1_def, opFp1_def]); norm_num

private lemma single10_eq : Matrix.single (1 : Fin 3) 0 (1 : ℂ) =
    ((1 : ℂ) / 2) • (opEm1 + opFm1) := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [opEm1_def, opFm1_def]); norm_num

private lemma single21_eq : Matrix.single (2 : Fin 3) 1 (1 : ℂ) =
    ((1 : ℂ) / 2) • (opEm1 - opFm1) := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [opEm1_def, opFm1_def]); norm_num

/-- Exact single-bond decomposition of `motzkinLocal N t i` into `motzkinH2 N t i`,
`motzkinH1 N t i`, the constant identity shift `(t^2 + 1) / 3`, and telescoping single-site
terms. -/
theorem motzkinLocal_eq_bond_decomp (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinLocal N t i =
      motzkinH2 N t i + motzkinH1 N t i + (((t : ℂ) ^ 2 + 1) / 3) • 1 +
        (((2 - (t : ℂ) ^ 2) / 6) •
            (Matrix.subsystemLift i opE0 - Matrix.subsystemLift (i + 1) opE0) +
          ((t : ℂ) ^ 2 / 6) •
            (Matrix.subsystemLift i opF0 - Matrix.subsystemLift (i + 1) opF0)) := by
  rw [motzkinLocal_def, motzkinProjU_eq_bondOp, motzkinProjD_eq_bondOp, motzkinProjF_eq_bondOp,
    motzkinH2_def, motzkinH1_def]
  simp only [single00_eq, single11_eq, single22_eq, single01_eq, single12_eq, single10_eq,
    single21_eq, bondOp_def, Matrix.subsystemLift_add, Matrix.subsystemLift_sub,
    Matrix.subsystemLift_smul, Matrix.subsystemLift_one, add_mul, sub_mul, mul_add, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, motzkinParamE0_apply, motzkinParamF0_apply,
    motzkinParamSigma_apply, motzkinParamTau_apply, motzkinParamE1_apply, motzkinParamF1_apply,
    motzkinParamMu1_apply, motzkinParamMu2_apply]
  ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Translation-sum decomposition of the area-weighted periodic Motzkin Hamiltonian (`2 ≤ N`):
`H^{(t)} = ∑ i, (h̃^{(2)}_i + H^{(1)}_i) + N(t^2 + 1)/3 • I`. -/
theorem motzkinHamiltonian_eq_sum_h2_add_h1_add_const {N : ℕ} [NeZero N] (_hN : 2 ≤ N)
    (t : ℝ) :
    motzkinHamiltonian N t =
      (∑ i : ZMod N, (motzkinH2 N t i + motzkinH1 N t i)) +
        ((N : ℂ) * ((t : ℂ) ^ 2 + 1) / 3) • 1 := by
  rw [motzkinHamiltonian_def]
  simp_rw [motzkinLocal_eq_bond_decomp, Finset.sum_add_distrib, ← Finset.smul_sum,
    Finset.sum_sub_distrib]
  have hshift (M : Matrix (Fin 3) (Fin 3) ℂ) :
      (∑ i : ZMod N, Matrix.subsystemLift (α := fun _ ↦ Fin 3) i M) -
        ∑ i : ZMod N, Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) M = 0 := by
    rw [Fintype.sum_equiv (Equiv.addRight 1)
      (fun i ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) M)
      (fun i ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 3) i M) (fun _ ↦ rfl), sub_self]
  have hI : (∑ _i : ZMod N, (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ)) = (N : ℂ) • 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [hshift opE0, hshift opF0, hI, smul_zero, add_zero, smul_smul]
  rw [add_right_inj]; congr 1; ring

/-- Since `motzkinHamiltonian N t` differs from `∑ i, (motzkinH2 N t i + motzkinH1 N t i)` by a
scalar multiple of the identity, commutators with `motzkinHamiltonian N t` agree identically. -/
theorem commutator_motzkinHamiltonian_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) (t : ℝ)
    (X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ⁅X, motzkinHamiltonian N t⁆ =
      ⁅X, ∑ i : ZMod N, (motzkinH2 N t i + motzkinH1 N t i)⁆ := by
  rw [motzkinHamiltonian_eq_sum_h2_add_h1_add_const hN t, lie_add]
  have h1 : ⁅X, (((N : ℂ) * ((t : ℂ) ^ 2 + 1) / 3) •
      (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ))⁆ = 0 := by simp [Ring.lie_def]
  rw [h1, add_zero]

/-- Each local interaction `motzkinH2 N t i` lies in `strictlyLocalAtSubmodule spin1Basis 2 i`
when `2 ≤ N`. -/
theorem motzkinH2_mem_strictlyLocalAtSubmodule {N : ℕ} [NeZero N] (hN : 2 ≤ N) (t : ℝ)
    (i : ZMod N) : motzkinH2 N t i ∈ strictlyLocalAtSubmodule spin1Basis 2 i := by
  rw [motzkinH2_eq_sum]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _
    (bondOp_mem_strictlyLocalAtSubmodule_two spin1Basis spin1Basis_none spin1Basis_trace_some
      hN i (spin1TagMatrix_trace a) (spin1TagMatrix_trace b))

/-- Each on-site term `motzkinH1 N t i` lies in `supportSubmodule spin1Basis {i}`. -/
theorem motzkinH1_mem_supportSubmodule {N : ℕ} [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinH1 N t i ∈ supportSubmodule spin1Basis {i} := by
  rw [motzkinH1_def]
  exact Submodule.smul_mem _ _
    (subsystemLift_mem_supportSubmodule spin1Basis spin1Basis_none i opF0)

private lemma site_ne_succ' {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using h)
  omega

/-- Hermiticity of each nearest-neighbor interaction `motzkinH2 N t i` when `2 ≤ N`. -/
theorem motzkinH2_conjTranspose {N : ℕ} [NeZero N] (hN : 2 ≤ N) (t : ℝ) (i : ZMod N) :
    (motzkinH2 N t i)ᴴ = motzkinH2 N t i := by
  have hij := site_ne_succ' hN i
  rw [motzkinH2_def]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, bondOp_conjTranspose hij,
    opE0_conjTranspose, opF0_conjTranspose, opEp1_conjTranspose, opEm1_conjTranspose,
    opFp1_conjTranspose, opFm1_conjTranspose, motzkinParamE0_apply, motzkinParamF0_apply,
    motzkinParamSigma_apply, motzkinParamTau_apply, motzkinParamE1_apply, motzkinParamF1_apply,
    motzkinParamMu1_apply, motzkinParamMu2_apply]
  have hs : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  have hs2 : star ((t : ℂ) ^ 2) = (t : ℂ) ^ 2 := by simp [hs]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_div₀, star_sub, star_mul,
    star_neg, star_one, star_ofNat, hs, hs2]
  ring

@[simp] theorem motzkinH1_conjTranspose (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    (motzkinH1 N t i)ᴴ = motzkinH1 N t i := by
  rw [motzkinH1_def, Matrix.conjTranspose_smul, ← Matrix.subsystemLift_conjTranspose,
    opF0_conjTranspose]
  have hs : star (-((t : ℂ) ^ 2 / 3)) = -((t : ℂ) ^ 2 / 3) := by simp [Complex.conj_ofReal]
  rw [hs]

/-- Translation covariance of `motzkinH2 N t i`. -/
@[simp] theorem translateOp_motzkinH2 (N : ℕ) [NeZero N] (t : ℝ) (r i : ZMod N) :
    translateOp r (motzkinH2 N t i) = motzkinH2 N t (i + r) := by
  rw [motzkinH2_def, motzkinH2_def]
  simp only [← translateAlgEquiv_apply N, map_add, map_smul]
  simp_rw [translateAlgEquiv_apply N, translateOp_bondOp, add_right_comm]

/-- Translation covariance of `motzkinH1 N t i`. -/
@[simp] theorem translateOp_motzkinH1 (N : ℕ) [NeZero N] (t : ℝ) (r i : ZMod N) :
    translateOp r (motzkinH1 N t i) = motzkinH1 N t (i + r) := by
  rw [motzkinH1_def, motzkinH1_def, ← translateAlgEquiv_apply N, map_smul,
    translateAlgEquiv_apply N, translateOp_subsystemLift]

end ParametersAndHamiltonian

section WeightZeroSymmetry

/-- Each nearest-neighbor Motzkin bond term `motzkinH2 N t i` has weight `0`
(`[totalSz N, motzkinH2 N t i] = 0`). -/
@[simp] theorem commutator_totalSz_motzkinH2 (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    ⁅totalSz N, motzkinH2 N t i⁆ = 0 := by
  rw [motzkinH2_eq_sum, lie_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [lie_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_; rw [lie_smul, commutator_totalSz_bondOp]
  cases a <;> cases b <;> simp [motzkinBondCoeff]

/-- Each on-site term `motzkinH1 N t i` has weight `0` (`[totalSz N, motzkinH1 N t i] = 0`). -/
@[simp] theorem commutator_totalSz_motzkinH1 (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    ⁅totalSz N, motzkinH1 N t i⁆ = 0 := by
  rw [motzkinH1_def, lie_smul, ← spin1TagMatrix_f0, commutator_totalSz_subsystemLift]; simp

/-- Lemma: `[totalSz N, motzkinHamiltonian N t] = 0` for all
`N ≥ 1` and `t : ℝ`. -/
@[simp] theorem commutator_totalSz_motzkinHamiltonian (N : ℕ) [NeZero N] (t : ℝ) :
    ⁅totalSz N, motzkinHamiltonian N t⁆ = 0 := by
  rw [motzkinHamiltonian_def, lie_sum]
  exact Finset.sum_eq_zero fun i _ ↦ commutator_totalSz_motzkinLocal N t i

end WeightZeroSymmetry

section AssumptionA

private lemma repr_sum_apply' {N : ℕ} [NeZero N] {β : Type*} (s : Finset β)
    (f : β → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x) α =
      ∑ x ∈ s, (piKroneckerBasis spin1Basis).repr (f x) α := by
  change (Finsupp.lapply α (R := ℂ)) ((piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x)) = _
  rw [map_sum, map_sum]; rfl

private lemma spin1_repr_sum_apply {β : Type*} (s : Finset β)
    (f : β → Matrix (Fin 3) (Fin 3) ℂ) (x : Option Spin1Tag) :
    spin1Basis.repr (∑ i ∈ s, f i) x = ∑ i ∈ s, spin1Basis.repr (f i) x := by
  change (Finsupp.lapply x (R := ℂ)) (spin1Basis.repr (∑ i ∈ s, f i)) = _
  rw [map_sum, map_sum]; rfl

private lemma lie_subsystemLift_right_bondOp' {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : ZMod N)
    (A P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) (j + 1) A, bondOp j (j + 1) P Q⁆ =
      bondOp j (j + 1) P ⁅A, Q⁆ := by
  have hij := (site_ne_succ' hN j).symm
  rw [bondOp_def, bondOp_def, Ring.lie_def, Ring.lie_def, Matrix.subsystemLift_sub, mul_sub]
  congr 1
  · rw [← mul_assoc, (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hij A P).eq,
      mul_assoc, ← Matrix.subsystemLift_mul]
  · rw [mul_assoc, ← Matrix.subsystemLift_mul]

private lemma lie_subsystemLift_left_bondOp' {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : ZMod N)
    (A P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) j A, bondOp j (j + 1) P Q⁆ =
      bondOp j (j + 1) ⁅A, P⁆ Q := by
  have hij := site_ne_succ' hN j
  rw [bondOp_def, bondOp_def, Ring.lie_def, Ring.lie_def, Matrix.subsystemLift_sub, sub_mul]
  congr 1
  · rw [← mul_assoc, ← Matrix.subsystemLift_mul]
  · rw [mul_assoc, (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hij.symm Q A).eq,
      ← mul_assoc, ← Matrix.subsystemLift_mul]

private lemma repr_bondOp_twoSiteKey {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : ZMod N)
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (a b : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (bondOp j (j + 1) P Q) (twoSiteKey j a b) =
      spin1Basis.repr P (some a) * spin1Basis.repr Q (some b) := by
  have hne := site_ne_succ' hN j
  have hpi : bondOp j (j + 1) P Q =
      Matrix.piKronecker (fun k ↦ if k = j then P else if k = j + 1 then Q else 1) := by
    rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
      Matrix.piKronecker_mul]
    congr 1; funext k
    by_cases hkj : k = j
    · subst hkj; simp [hne]
    · by_cases hk1 : k = j + 1; · subst hk1; simp [hne.symm]
      · simp [hkj, hk1]
  rw [hpi, piKroneckerBasis_repr_piKronecker,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have hrest : (∏ k ∈ (Finset.univ.erase j).erase (j + 1),
      spin1Basis.repr (if k = j then P else if k = j + 1 then Q else 1)
        (twoSiteKey j a b k)) = 1 := Finset.prod_eq_one fun k hk ↦ by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.2, ite_eq_right_iff.mpr fun h ↦ absurd h hk.1,
      twoSiteKey_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk.2,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk.1, ← spin1Basis_none, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  rw [hrest, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    twoSiteKey_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    twoSiteKey_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma site_matrix_eq_zero_of_comm_e0_ep1 (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hAtr : A.trace = 0) (h0 : ⁅A, opE0⁆ = 0) (hp : ⁅A, opEp1⁆ = 0) : A = 0 := by
  have htr : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using hAtr
  have hc (i j : Fin 3) : ⁅A, opE0⁆ i j = 0 := congrFun (congrFun h0 i) j
  have h01 := hc 0 1; have h02 := hc 0 2; have h10 := hc 1 0
  have h12 := hc 1 2; have h20 := hc 2 0; have h21 := hc 2 1
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, opE0_def,
    Matrix.of_apply, Fin.isValue] at h01 h02 h10 h12 h20 h21
  norm_num at h01 h02 h10 h12 h20 h21
  have ha02 : A 0 2 = 0 := by linear_combination -h02 / 2
  have h1 := congrFun (congrFun hp 0) 1; have h2 := congrFun (congrFun hp 1) 2
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, opEp1_def,
    Matrix.of_apply, Fin.isValue] at h1 h2
  norm_num at h1 h2
  have ha11 : A 1 1 = 0 := by linear_combination (htr - h1 + h2) / 3
  have ha00 : A 0 0 = 0 := by linear_combination h1 + ha11
  have ha22 : A 2 2 = 0 := by linear_combination ha11 - h2
  ext r s; fin_cases r <;> fin_cases s <;> assumption

private lemma comm_right_slice_motzkin {N : ℕ} [NeZero N] (hN : 2 ≤ N) (t : ℝ) (j : ZMod N)
    (A : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) (j + 1) A, motzkinH2 N t j⁆ = 0)
    (a : Spin1Tag) :
    ⁅A, ∑ b : Spin1Tag, motzkinBondCoeff t a b • spin1TagMatrix b⁆ = 0 := by
  apply spin1Basis.repr.injective; ext x; simp only [map_zero, Finsupp.zero_apply]
  rcases x with _ | d
  · exact repr_commutator_none_eq_zero spin1Basis spin1Basis_none spin1Basis_trace_some A _
  · have hr := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteKey j a d)) h
    rw [map_zero, Finsupp.zero_apply, motzkinH2_eq_sum] at hr
    simp_rw [lie_sum, lie_smul, lie_subsystemLift_right_bondOp' hN j, repr_sum_apply', map_smul,
      Finsupp.smul_apply, smul_eq_mul, repr_bondOp_twoSiteKey hN j] at hr
    rw [Finset.sum_eq_single a
      (fun c _ hca ↦ Finset.sum_eq_zero fun b _ ↦ by
        rw [← spin1Basis_some c, Module.Basis.repr_self, Finsupp.single_apply]; simp [hca])
      (by simp), ← spin1Basis_some a, Module.Basis.repr_self, Finsupp.single_eq_same] at hr
    simp only [one_mul] at hr
    simpa [lie_sum, lie_smul, spin1_repr_sum_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul] using hr

private lemma comm_left_slice_motzkin {N : ℕ} [NeZero N] (hN : 2 ≤ N) (t : ℝ) (j : ZMod N)
    (A : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) j A, motzkinH2 N t j⁆ = 0)
    (b : Spin1Tag) :
    ⁅A, ∑ a : Spin1Tag, motzkinBondCoeff t a b • spin1TagMatrix a⁆ = 0 := by
  apply spin1Basis.repr.injective; ext x; simp only [map_zero, Finsupp.zero_apply]
  rcases x with _ | d
  · exact repr_commutator_none_eq_zero spin1Basis spin1Basis_none spin1Basis_trace_some A _
  · have hr := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteKey j d b)) h
    rw [map_zero, Finsupp.zero_apply, motzkinH2_eq_sum] at hr
    simp_rw [lie_sum, lie_smul, lie_subsystemLift_left_bondOp' hN j, repr_sum_apply', map_smul,
      Finsupp.smul_apply, smul_eq_mul, repr_bondOp_twoSiteKey hN j] at hr
    rw [Finset.sum_comm, Finset.sum_eq_single b
      (fun c _ hcb ↦ Finset.sum_eq_zero fun a _ ↦ by
        rw [← spin1Basis_some c, Module.Basis.repr_self, Finsupp.single_apply]; simp [hcb])
      (by simp), ← spin1Basis_some b, Module.Basis.repr_self, Finsupp.single_eq_same] at hr
    simp only [mul_one] at hr
    simpa [lie_sum, lie_smul, spin1_repr_sum_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul] using hr

private lemma comm_e0_of_comm_ep1_em1 (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hp : ⁅A, opEp1⁆ = 0) (hm : ⁅A, opEm1⁆ = 0) : ⁅A, opE0⁆ = 0 := by
  have he0 : opE0 = ⁅opEp1, opEm1⁆ := by
    have hc := (commutator_spin1TagMatrix .ep1 .em1).symm
    rw [spin1Comm_eq_int, show spin1CommInt .ep1 .em1 = (1, .e0) from rfl] at hc
    simpa using hc
  rw [he0]; simp only [Ring.lie_def] at hp hm ⊢
  have hp' := sub_eq_zero.mp hp; have hm' := sub_eq_zero.mp hm
  calc A * (opEp1 * opEm1 - opEm1 * opEp1) - (opEp1 * opEm1 - opEm1 * opEp1) * A
      = (A * opEp1) * opEm1 - (A * opEm1) * opEp1 - opEp1 * (opEm1 * A) +
          opEm1 * (opEp1 * A) := by noncomm_ring
    _ = (opEp1 * A) * opEm1 - (opEm1 * A) * opEp1 - opEp1 * (A * opEm1) +
          opEm1 * (A * opEp1) := by rw [hp', hm']
    _ = 0 := by noncomm_ring

private lemma mat_elim_first {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ}
    {c₁₁ c₁₂ c₂₁ c₂₂ : ℂ} (hdet : c₁₁ * c₂₂ - c₁₂ * c₂₁ ≠ 0)
    (h1 : c₁₁ • M₁ + c₁₂ • M₂ = 0) (h2 : c₂₁ • M₁ + c₂₂ • M₂ = 0) : M₁ = 0 := by
  have hc : (c₁₁ * c₂₂ - c₁₂ * c₂₁) • M₁ = 0 := by
    have hl : c₂₂ • (c₁₁ • M₁ + c₁₂ • M₂) - c₁₂ • (c₂₁ • M₁ + c₂₂ • M₂) = 0 := by
      rw [h1, h2]; simp
    rw [← hl]; ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact (smul_eq_zero.mp hc).resolve_left hdet

/-- Hokkyo Assumption `(A)` for the area-weighted Motzkin interaction
`motzkinH2 N t` whenever `2 ≤ N` and `t ≠ 0`. -/
theorem isLocallyCommutatorInjective_motzkinH2 {N : ℕ} [NeZero N] (hN : 2 ≤ N) {t : ℝ}
    (ht : t ≠ 0) : IsLocallyCommutatorInjective (motzkinH2 N t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hdet1 : (-3 * (t : ℂ) / 4) * (-(t : ℂ) / 4) - ((t : ℂ) / 4) * (-(t : ℂ) / 4) ≠ 0 := by
    rw [show (-3 * (t : ℂ) / 4) * (-(t : ℂ) / 4) - ((t : ℂ) / 4) * (-(t : ℂ) / 4) =
      (t : ℂ) ^ 2 / 4 by ring]
    exact div_ne_zero (pow_ne_zero 2 ht0) (by norm_num)
  have hdet2 : (-3 * (t : ℂ) / 4) * (-(t : ℂ) / 4) - (-(t : ℂ) / 4) * ((t : ℂ) / 4) ≠ 0 := by
    rw [show (-3 * (t : ℂ) / 4) * (-(t : ℂ) / 4) - (-(t : ℂ) / 4) * ((t : ℂ) / 4) =
      (t : ℂ) ^ 2 / 4 by ring]
    exact div_ne_zero (pow_ne_zero 2 ht0) (by norm_num)
  rw [isLocallyCommutatorInjective_def]; intro j A hAtr; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm1 := comm_right_slice_motzkin hN t j A h .ep1
    have hm2 := comm_right_slice_motzkin hN t j A h .fp1
    have hp1 := comm_right_slice_motzkin hN t j A h .em1
    have hp2 := comm_right_slice_motzkin hN t j A h .fm1
    simp only [sum_spin1Tag', motzkinBondCoeff, zero_smul, add_zero, zero_add,
      spin1TagMatrix_em1, spin1TagMatrix_fm1, spin1TagMatrix_ep1, spin1TagMatrix_fp1,
      motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
      motzkinParamMu2_apply, lie_add, lie_smul] at hm1 hm2 hp1 hp2
    have hm := mat_elim_first hdet1 hm1 hm2
    have hp := mat_elim_first hdet1 hp1 hp2
    exact site_matrix_eq_zero_of_comm_e0_ep1 A hAtr (comm_e0_of_comm_ep1_em1 A hp hm) hp
  · have hm1 := comm_left_slice_motzkin hN t j A h .ep1
    have hm2 := comm_left_slice_motzkin hN t j A h .fp1
    have hp1 := comm_left_slice_motzkin hN t j A h .em1
    have hp2 := comm_left_slice_motzkin hN t j A h .fm1
    simp only [sum_spin1Tag', motzkinBondCoeff, zero_smul, add_zero, zero_add,
      spin1TagMatrix_em1, spin1TagMatrix_fm1, spin1TagMatrix_ep1, spin1TagMatrix_fp1,
      motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
      motzkinParamMu2_apply, lie_add, lie_smul] at hm1 hm2 hp1 hp2
    have hm := mat_elim_first hdet2 hm1 hm2
    have hp := mat_elim_first hdet2 hp1 hp2
    exact site_matrix_eq_zero_of_comm_e0_ep1 A hAtr (comm_e0_of_comm_ep1_em1 A hp hm) hp

end AssumptionA

section ConstraintMatricesAndMinors

/-- Momentum-sector `4 × 4` constraint matrix $\bm A^{(B)}(\omega)$. -/
def motzkinConstraintMatrix (ω e1 f1 μ1 μ2 : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![e1 * (ω - 1), -μ2, ω * μ1, 0;
     0, ω * f1, -f1, ω * μ2 - μ1;
     ω * f1, 0, μ2 * (ω - 1), -e1;
     0, ω * μ2, -μ1, f1 * (ω - 1)]

theorem motzkinConstraintMatrix_def (ω e1 f1 μ1 μ2 : ℂ) :
    motzkinConstraintMatrix ω e1 f1 μ1 μ2 =
      !![e1 * (ω - 1), -μ2, ω * μ1, 0;
         0, ω * f1, -f1, ω * μ2 - μ1;
         ω * f1, 0, μ2 * (ω - 1), -e1;
         0, ω * μ2, -μ1, f1 * (ω - 1)] := by rfl

/-- Quadratic polynomial $R(\omega) = c_2 \omega^2 + c_1 \omega + c_0$ in the determinant of
`motzkinConstraintMatrix`. -/
def motzkinPolyR (ω e1 f1 μ1 μ2 : ℂ) : ℂ :=
  let c2 := -(f1 - μ2) * (f1 + μ2) * (e1 * μ2 - f1 * μ1)
  let c1 := μ2 * (2 * e1 * f1 ^ 2 - e1 * μ1 * μ2 - e1 * μ2 ^ 2 + f1 * μ1 ^ 2 - f1 * μ1 * μ2)
  let c0 := e1 ^ 2 * f1 * μ1 - e1 ^ 2 * f1 * μ2 - e1 * f1 ^ 2 * μ2 + e1 * μ1 * μ2 ^ 2 -
    f1 ^ 3 * μ2 + f1 * μ1 ^ 2 * μ2
  c2 * ω ^ 2 + c1 * ω + c0

theorem motzkinPolyR_def (ω e1 f1 μ1 μ2 : ℂ) :
    motzkinPolyR ω e1 f1 μ1 μ2 =
      -(f1 - μ2) * (f1 + μ2) * (e1 * μ2 - f1 * μ1) * ω ^ 2 +
        μ2 * (2 * e1 * f1 ^ 2 - e1 * μ1 * μ2 - e1 * μ2 ^ 2 + f1 * μ1 ^ 2 - f1 * μ1 * μ2) * ω +
        (e1 ^ 2 * f1 * μ1 - e1 ^ 2 * f1 * μ2 - e1 * f1 ^ 2 * μ2 + e1 * μ1 * μ2 ^ 2 -
          f1 ^ 3 * μ2 + f1 * μ1 ^ 2 * μ2) := by rfl

private lemma fin4_succ_2 : Fin.succ (2 : Fin 3) = 3 := rfl
private lemma fin4_succAbove_1 :
    (Fin.succAbove (1 : Fin 4) : Fin 3 → Fin 4) = ![0, 2, 3] := by decide
private lemma fin4_succAbove_2 :
    (Fin.succAbove (2 : Fin 4) : Fin 3 → Fin 4) = ![0, 1, 3] := by decide
private lemma fin4_succAbove_3 :
    (Fin.succAbove (3 : Fin 4) : Fin 3 → Fin 4) = ![0, 1, 2] := by decide

/-- Determinant factorization $\det \bm A^{(B)}(\omega) = -\omega(\omega - 1) R(\omega)$. -/
theorem det_motzkinConstraintMatrix (ω e1 f1 μ1 μ2 : ℂ) :
    (motzkinConstraintMatrix ω e1 f1 μ1 μ2).det =
      -ω * (ω - 1) * motzkinPolyR ω e1 f1 μ1 μ2 := by
  rw [motzkinConstraintMatrix_def, motzkinPolyR_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, fin4_succ_2, fin4_succAbove_1,
    fin4_succAbove_2, fin4_succAbove_3]
  ring

/-- Specialization $R^{(t)}(\omega) = \frac{t^4}{32} (\omega - 3)$. -/
theorem motzkinPolyR_t (ω : ℂ) (t : ℝ) :
    motzkinPolyR ω (motzkinParamE1 t) (motzkinParamF1 t) (motzkinParamMu1 t)
        (motzkinParamMu2 t) =
      ((t : ℂ) ^ 4 / 32) * (ω - 3) := by
  simp only [motzkinPolyR_def, motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
    motzkinParamMu2_apply]
  ring

/-- Zero-mode `3 × 4` constraint matrix $\bm A^{(B)}_0$. -/
def motzkinZeroModeMatrix (e1 f1 μ1 μ2 : ℂ) : Matrix (Fin 3) (Fin 4) ℂ :=
  !![0, -μ2, μ1, 0;
     0, f1, -f1, μ2 - μ1;
     f1, 0, 0, -e1]

theorem motzkinZeroModeMatrix_def (e1 f1 μ1 μ2 : ℂ) :
    motzkinZeroModeMatrix e1 f1 μ1 μ2 =
      !![0, -μ2, μ1, 0; 0, f1, -f1, μ2 - μ1; f1, 0, 0, -e1] := by rfl

/-- Minor of `motzkinZeroModeMatrix` dropping column `0`. -/
theorem det_motzkinZeroModeMatrix_drop0 (e1 f1 μ1 μ2 : ℂ) :
    ((motzkinZeroModeMatrix e1 f1 μ1 μ2).submatrix id (Fin.succAbove 0)).det =
      e1 * f1 * (μ1 - μ2) := by
  rw [motzkinZeroModeMatrix_def, Matrix.det_fin_three]; simp; ring

/-- Minor of `motzkinZeroModeMatrix` dropping column `1`. -/
theorem det_motzkinZeroModeMatrix_drop1 (e1 f1 μ1 μ2 : ℂ) :
    ((motzkinZeroModeMatrix e1 f1 μ1 μ2).submatrix id (Fin.succAbove 1)).det =
      -f1 * μ1 * (μ1 - μ2) := by
  rw [motzkinZeroModeMatrix_def, Matrix.det_fin_three]; simp [fin4_succAbove_1]; ring

/-- Minor of `motzkinZeroModeMatrix` dropping column `2`. -/
theorem det_motzkinZeroModeMatrix_drop2 (e1 f1 μ1 μ2 : ℂ) :
    ((motzkinZeroModeMatrix e1 f1 μ1 μ2).submatrix id (Fin.succAbove 2)).det =
      f1 * μ2 * (μ1 - μ2) := by
  rw [motzkinZeroModeMatrix_def, Matrix.det_fin_three]; simp [fin4_succAbove_2]; ring

/-- Minor of `motzkinZeroModeMatrix` dropping column `3`. -/
theorem det_motzkinZeroModeMatrix_drop3 (e1 f1 μ1 μ2 : ℂ) :
    ((motzkinZeroModeMatrix e1 f1 μ1 μ2).submatrix id (Fin.succAbove 3)).det =
      -f1 ^ 2 * (μ1 - μ2) := by
  rw [motzkinZeroModeMatrix_def, Matrix.det_fin_three]; simp [fin4_succAbove_3]; ring

end ConstraintMatricesAndMinors

section AssumptionB

private lemma site_ne_add_two' {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i ≠ i + 2 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 2) (by omega) (by omega) (by simpa using h)
  omega

private lemma site_succ_ne_add_two' {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i + 1 ≠ i + 2 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 1) (r₂ := 2) (by omega) (by omega) (by simpa using h)
  omega

private lemma tripleKey_inj {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) {a₁ b₁ c₁ a₂ b₂ c₂ : Spin1Tag} :
    tripleKey i a₁ b₁ c₁ = tripleKey i a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h01 := (site_ne_succ' (by omega) i).symm
  have h02 := (site_ne_add_two' hN i).symm
  have h12 := (site_succ_ne_add_two' hN i).symm
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h0 := congrFun h i; have h1 := congrFun h (i + 1); have h2 := congrFun h (i + 2)
  simp only [tripleKey_apply, ↓reduceIte, h01, h02, h12, Option.some.injEq] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private lemma piKroneckerBasis_tripleKey {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : ZMod N)
    (a b c : Spin1Tag) :
    piKroneckerBasis spin1Basis (tripleKey i a b c) =
      Matrix.subsystemLift i (spin1TagMatrix a) *
        Matrix.subsystemLift (i + 1) (spin1TagMatrix b) *
        Matrix.subsystemLift (i + 2) (spin1TagMatrix c) := by
  have h01 := site_ne_succ' (by omega) i; have h02 := site_ne_add_two' hN i
  have h12 := site_succ_ne_add_two' hN i
  rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    subsystemLift_eq_piKronecker_update, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
    piKroneckerBasis_apply]
  congr 1; funext k
  by_cases hk0 : k = i; · subst hk0; simp [tripleKey_apply, h01, h02]
  · by_cases hk1 : k = i + 1; · subst hk1; simp [tripleKey_apply, h01.symm, h12]
    · by_cases hk2 : k = i + 2; · subst hk2; simp [tripleKey_apply, h02.symm, h12.symm]
      · simp [tripleKey_apply, hk0, hk1, hk2]

/-- Expansion of `localPartAt spin1Basis 2 i X` in spin-$1$ two-site bond operators with
coefficients `qCoeffAt X i a b`. -/
theorem localPartAt_two_expand_motzkin {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (i : ZMod N) :
    localPartAt spin1Basis 2 i X = ∑ a : Spin1Tag, ∑ b : Spin1Tag,
      qCoeffAt X i a b • bondOp i (i + 1) (spin1TagMatrix a) (spin1TagMatrix b) := by
  have h01 := site_ne_succ' hN i
  have hbond : ∀ p q : Spin1Tag, bondOp i (i + 1) (spin1TagMatrix p) (spin1TagMatrix q) =
      piKroneckerBasis spin1Basis (twoSiteKey i p q) := fun p q ↦ by
    rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
      Matrix.piKronecker_mul, piKroneckerBasis_apply]
    congr 1; funext z
    by_cases hz0 : z = i; · subst hz0; simp [twoSiteKey_apply, h01]
    · by_cases hz1 : z = i + 1; · subst hz1; simp [twoSiteKey_apply, h01.symm]
      · simp [twoSiteKey_apply, hz0, hz1, spin1Basis_none]
  have hinj : ∀ {p₁ q₁ p₂ q₂ : Spin1Tag},
      twoSiteKey i p₁ q₁ = twoSiteKey i p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := fun {p₁ q₁ p₂ q₂} ↦ by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
    · simpa [twoSiteKey_apply] using congrFun h i
    · simpa [twoSiteKey_apply, h01.symm] using congrFun h (i + 1)
  have hstr_key : ∀ p q : Spin1Tag, IsStringAt N 2 i (twoSiteKey i p q) := fun p q ↦ by
    refine (isStringAt_def ..).mpr ⟨by omega, fun z hz ↦ ?_, by simp [twoSiteKey_apply],
      by simp [twoSiteKey_apply, h01.symm]⟩
    rw [mem_stringSupport_iff, twoSiteKey_apply] at hz
    by_cases hz0 : z = i
    · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp [hz0]⟩
    · by_cases hz1 : z = i + 1
      · exact mem_periodicArc_iff.mpr ⟨1, by omega, by simp [hz1]⟩
      · simp [hz0, hz1] at hz
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α; rw [repr_sum_apply']
  simp_rw [repr_sum_apply', map_smul, Finsupp.smul_apply, hbond, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hstr : IsStringAt N 2 i α
  · rw [repr_localPartAt_of_isStringAt _ _ _ _ hstr]
    have hst := (isStringAt_def ..).mp hstr
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hst.2.2.1
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (by simpa using hst.2.2.2)
    have hαeq : α = twoSiteKey i p q := funext fun z ↦ by
      rw [twoSiteKey_apply]
      by_cases hz0 : z = i; · subst hz0; simp [hp]
      · by_cases hz1 : z = i + 1; · subst hz1; simp [h01.symm, hq]
        · have hnone : α z = none := by
            by_contra hne
            obtain ⟨r, hr, hrz⟩ :=
              mem_periodicArc_iff.mp (hst.2.1 ((mem_stringSupport_iff α z).mpr hne))
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
              simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hrz
            · exact hz0 hrz.symm
            · exact hz1 hrz.symm
          simp [hz0, hz1, hnone]
    subst hαeq
    simp only [hinj, ite_and, mul_ite, mul_one, mul_zero, qCoeffAt_def]; symm
    rw [Finset.sum_eq_single p (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])
      (by simp), Finset.sum_eq_single q (fun _ _ hy ↦ by simp [hy]) (by simp)]; simp
  · rw [repr_localPartAt_of_not_isStringAt _ _ _ _ hstr]; symm
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : twoSiteKey i p q ≠ α := by rintro rfl; exact hstr (hstr_key p q)
    simp [hne]

private lemma neg_lie_subsystemLift_mid' {N : ℕ} [NeZero N] (i : ZMod N)
    (A B C D : Matrix (Fin 3) (Fin 3) ℂ) :
    -(Matrix.subsystemLift (α := fun _ ↦ Fin 3) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) ⁅B, C⁆ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) D) =
      Matrix.subsystemLift (α := fun _ ↦ Fin 3) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) ⁅C, B⁆ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) D := by
  rw [← neg_mul, ← mul_neg, ← Matrix.subsystemLift_neg, lie_skew C B]

private lemma motzkin_boundary_eq_coord {N : ℕ} [NeZero N] (hN : 4 ≤ N) (t : ℝ)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : opLen spin1Basis ⁅X, motzkinHamiltonian N t⁆ ≤ 2)
    (i : ZMod N) (x y z : Spin1Tag) :
    (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p z *
        (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
        qCoeffAt X i x b) +
      (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t x p *
        (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
        qCoeffAt X (i + 1) b z) = 0 := by
  have h2 : 2 ≤ N := by omega
  have h3 : 3 ≤ N := by omega
  rw [commutator_motzkinHamiltonian_eq h2 t X] at hXH
  have hbd := (opLen_commutator_le_iff_boundary spin1Basis spin1Basis_none spin1Basis_trace_some
    (motzkinH2_mem_strictlyLocalAtSubmodule h2 t) (motzkinH1_mem_supportSubmodule t)
    (l := 2) le_rfl hN hX).mp hXH i
  simp only [Nat.reduceSub, Nat.cast_one] at hbd
  have hrepr : (piKroneckerBasis spin1Basis).repr
      (⁅localPartAt spin1Basis 2 i X, motzkinH2 N t (i + 1)⁆ +
        ⁅localPartAt spin1Basis 2 (i + 1) X, motzkinH2 N t i⁆) (tripleKey i x y z) = 0 := by
    rw [hbd, map_zero, Finsupp.zero_apply]
  have h01 := site_ne_succ' h2 i; have h12 := site_succ_ne_add_two' h3 i
  have h02 := site_ne_add_two' h3 i
  have hL : (piKroneckerBasis spin1Basis).repr
      ⁅localPartAt spin1Basis 2 i X, motzkinH2 N t (i + 1)⁆ (tripleKey i x y z) =
      ∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p z *
        (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
        qCoeffAt X i x b := by
    rw [localPartAt_two_expand_motzkin h2 X i, motzkinH2_eq_sum]
    simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, repr_sum_apply', map_smul, Finsupp.smul_apply,
      smul_eq_mul, add_assoc, one_add_one_eq_two, commutator_bondOp_right_overlap h01 h12 h02,
      commutator_spin1TagMatrix, spin1Comm_eq_int, Matrix.subsystemLift_smul, mul_smul_comm,
      smul_mul_assoc, ← piKroneckerBasis_tripleKey h3, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, tripleKey_inj h3 i]
    rw [Finset.sum_eq_single x
      (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single z
      (fun s _ hsz ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsz]) (by simp)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [true_and, and_true]; split_ifs <;> ring
  have hR : (piKroneckerBasis spin1Basis).repr
      ⁅localPartAt spin1Basis 2 (i + 1) X, motzkinH2 N t i⁆ (tripleKey i x y z) =
      ∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t x p *
        (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
        qCoeffAt X (i + 1) b z := by
    rw [localPartAt_two_expand_motzkin h2 X (i + 1), motzkinH2_eq_sum]
    simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, repr_sum_apply', map_smul, Finsupp.smul_apply,
      smul_eq_mul, add_assoc, one_add_one_eq_two, commutator_bondOp_left_overlap h01 h12 h02,
      neg_lie_subsystemLift_mid', commutator_spin1TagMatrix, spin1Comm_eq_int,
      Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc, ← piKroneckerBasis_tripleKey h3,
      map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      tripleKey_inj h3 i]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z
      (fun c _ hcz ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hcz]) (by simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single x (fun r _ hrx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hrx])
      (by simp)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [true_and, and_true]; split_ifs <;> ring
  rw [map_add, Finsupp.add_apply, hL, hR] at hrepr; exact hrepr

private lemma comm_inner_zero_of_coord_zero (A : Matrix (Fin 3) (Fin 3) ℂ) (f : Spin1Tag → ℂ)
    (c : Spin1Tag → ℂ)
    (hcoord : ∀ d : Spin1Tag, (∑ b : Spin1Tag, ∑ p : Spin1Tag, c p *
      (if (spin1CommInt b p).2 = d then ((spin1CommInt b p).1 : ℂ) else 0) * f b) = 0)
    (hA : A = ∑ b : Spin1Tag, f b • spin1TagMatrix b) :
    ⁅A, ∑ p : Spin1Tag, c p • spin1TagMatrix p⁆ = 0 := by
  apply spin1Basis.repr.injective; ext y; simp only [map_zero, Finsupp.zero_apply]
  rcases y with _ | d
  · exact repr_commutator_none_eq_zero spin1Basis spin1Basis_none spin1Basis_trace_some A _
  · have hexp : ⁅A, ∑ p : Spin1Tag, c p • spin1TagMatrix p⁆ =
        ∑ b : Spin1Tag, ∑ p : Spin1Tag,
          (c p * ((spin1CommInt b p).1 : ℂ) * f b) • spin1Basis (some (spin1CommInt b p).2) := by
      rw [hA, sum_lie]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [lie_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_lie, lie_smul, commutator_spin1TagMatrix, spin1Comm_eq_int, smul_smul, smul_smul,
        spin1Basis_some]
      congr 1; ring
    rw [hexp, spin1_repr_sum_apply]
    simp_rw [spin1_repr_sum_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    convert hcoord d using 2 with b _; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : (spin1CommInt b p).2 = d <;> simp [h]

private lemma motzkin_q_fp2_fm2_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) {t : ℝ} (ht : t ≠ 0)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : opLen spin1Basis ⁅X, motzkinHamiltonian N t⁆ ≤ 2) (i : ZMod N) :
    (∀ b : Spin1Tag, qCoeffAt X i .fp2 b = 0 ∧ qCoeffAt X i .fm2 b = 0) ∧
      (∀ a : Spin1Tag, qCoeffAt X i a .fp2 = 0 ∧ qCoeffAt X i a .fm2 = 0) := by
  have h2 : 2 ≤ N := by omega
  have hInj := (isLocallyCommutatorInjective_def (motzkinH2 N t)).mp
    (isLocallyCommutatorInjective_motzkinH2 h2 ht)
  have hleft : ∀ x : Spin1Tag, (∀ p, motzkinBondCoeff t x p = 0) →
      ∀ b : Spin1Tag, qCoeffAt X i x b = 0 := fun x hx ↦ by
    let A : Matrix (Fin 3) (Fin 3) ℂ := ∑ b : Spin1Tag, qCoeffAt X i x b • spin1TagMatrix b
    have hAtr : A.trace = 0 := by simp [A, Matrix.trace_sum, Matrix.trace_smul]
    have hcomm :
        ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) A, motzkinH2 N t (i + 1)⁆ = 0 := by
      rw [motzkinH2_eq_sum, Finset.sum_comm, lie_sum]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hinner := comm_inner_zero_of_coord_zero A (fun b ↦ qCoeffAt X i x b)
        (fun p ↦ motzkinBondCoeff t p z) (fun d ↦ by
          simpa [hx] using motzkin_boundary_eq_coord hN t hX hXH i x d z) rfl
      have heq : (∑ p : Spin1Tag, motzkinBondCoeff t p z •
          bondOp (i + 1) (i + 1 + 1) (spin1TagMatrix p) (spin1TagMatrix z)) =
          bondOp (i + 1) (i + 1 + 1)
            (∑ p : Spin1Tag, motzkinBondCoeff t p z • spin1TagMatrix p) (spin1TagMatrix z) := by
        simp_rw [bondOp_def, ← subsystemLiftAlgHom_apply (α := fun _ ↦ Fin 3)]
        rw [map_sum, Finset.sum_mul]; simp_rw [map_smul, smul_mul_assoc]
      rw [heq, lie_subsystemLift_left_bondOp' h2 (i + 1), hinner, bondOp_def,
        Matrix.subsystemLift_zero, zero_mul]
    have hA0 : A = 0 := (hInj (i + 1) A hAtr).2 hcomm
    intro b
    have hr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ spin1Basis.repr M (some b)) hA0
    rw [map_zero, Finsupp.zero_apply] at hr; dsimp only [A] at hr
    rw [spin1_repr_sum_apply, Finset.sum_eq_single b] at hr
    · simpa [← spin1Basis_some] using hr
    · intro c _ hcb
      rw [map_smul, Finsupp.smul_apply, ← spin1Basis_some c, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]; simp [hcb]
    · simp
  have hright : ∀ z : Spin1Tag, (∀ p, motzkinBondCoeff t p z = 0) →
      ∀ a : Spin1Tag, qCoeffAt X i a z = 0 := fun z hz ↦ by
    let B : Matrix (Fin 3) (Fin 3) ℂ := ∑ b : Spin1Tag, qCoeffAt X i b z • spin1TagMatrix b
    have hBtr : B.trace = 0 := by simp [B, Matrix.trace_sum, Matrix.trace_smul]
    have hcomm :
        ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i - 1 + 1) B, motzkinH2 N t (i - 1)⁆ = 0 := by
      rw [motzkinH2_eq_sum, lie_sum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hinner := comm_inner_zero_of_coord_zero B (fun b ↦ qCoeffAt X i b z)
        (fun p ↦ motzkinBondCoeff t x p) (fun d ↦ by
          simpa [hz, sub_add_cancel] using motzkin_boundary_eq_coord hN t hX hXH (i - 1) x d z) rfl
      have heq : (∑ p : Spin1Tag, motzkinBondCoeff t x p •
          bondOp (i - 1) (i - 1 + 1) (spin1TagMatrix x) (spin1TagMatrix p)) =
          bondOp (i - 1) (i - 1 + 1) (spin1TagMatrix x)
            (∑ p : Spin1Tag, motzkinBondCoeff t x p • spin1TagMatrix p) := by
        simp_rw [bondOp_def, ← subsystemLiftAlgHom_apply (α := fun _ ↦ Fin 3)]
        rw [map_sum, Finset.mul_sum]; simp_rw [map_smul, mul_smul_comm]
      rw [heq, lie_subsystemLift_right_bondOp' h2 (i - 1), hinner, bondOp_def,
        Matrix.subsystemLift_zero, mul_zero]
    have hB0 : B = 0 := (hInj (i - 1) B hBtr).1 hcomm
    intro a
    have hr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ spin1Basis.repr M (some a)) hB0
    rw [map_zero, Finsupp.zero_apply] at hr; dsimp only [B] at hr
    rw [spin1_repr_sum_apply, Finset.sum_eq_single a] at hr
    · simpa [← spin1Basis_some] using hr
    · intro c _ hca
      rw [map_smul, Finsupp.smul_apply, ← spin1Basis_some c, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]; simp [hca]
    · simp
  exact ⟨fun b ↦ ⟨hleft .fp2 (fun p ↦ by cases p <;> rfl) b,
      hleft .fm2 (fun p ↦ by cases p <;> rfl) b⟩,
    fun a ↦ ⟨hright .fp2 (fun p ↦ by cases p <;> rfl) a,
      hright .fm2 (fun p ↦ by cases p <;> rfl) a⟩⟩

private def motzkinCoeffNonzero : Spin1Tag → Spin1Tag → Bool
  | .e0, .e0 | .f0, .f0 | .e0, .f0 | .f0, .e0
  | .ep1, .em1 | .em1, .ep1 | .fp1, .fm1 | .fm1, .fp1
  | .ep1, .fm1 | .em1, .fp1 | .fp1, .em1 | .fm1, .ep1 => true
  | _, _ => false

private lemma motzkinBondCoeff_eq_zero_of_false {t : ℝ} {a b : Spin1Tag}
    (h : motzkinCoeffNonzero a b = false) : motzkinBondCoeff t a b = 0 := by
  cases a <;> cases b <;> simp_all [motzkinCoeffNonzero, motzkinBondCoeff]

private lemma motzkin_no_fp2_right : ∀ x p b : Spin1Tag,
    0 ≤ x.weight → motzkinCoeffNonzero x p = true → b ≠ .fp2 →
      (spin1CommInt b p).2 ≠ .fp2 := by decide

private lemma motzkin_no_fp2_left : ∀ z p b : Spin1Tag,
    z.weight = 0 → motzkinCoeffNonzero p z = true → b ≠ .fp2 →
      (spin1CommInt b p).2 ≠ .fp2 := by decide

private lemma motzkin_no_fm2_right : ∀ x p b : Spin1Tag,
    x.weight ≤ 0 → motzkinCoeffNonzero x p = true → b ≠ .fm2 →
      (spin1CommInt b p).2 ≠ .fm2 := by decide

private lemma motzkin_no_fm2_left : ∀ z p b : Spin1Tag,
    z.weight = 0 → motzkinCoeffNonzero p z = true → b ≠ .fm2 →
      (spin1CommInt b p).2 ≠ .fm2 := by decide

private lemma motzkin_right_coord_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) (t : ℝ)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : opLen spin1Basis ⁅X, motzkinHamiltonian N t⁆ ≤ 2)
    (i : ZMod N) (x y z : Spin1Tag) (h0 : qCoeffAt X (i + 1) y z = 0)
    (hno : ∀ p b, motzkinCoeffNonzero x p = true → b ≠ y → (spin1CommInt b p).2 ≠ y) :
    (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p z *
      (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
      qCoeffAt X i x b) = 0 := by
  have hbd := motzkin_boundary_eq_coord hN t hX hXH i x y z
  have hR0 : (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t x p *
      (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
      qCoeffAt X (i + 1) b z) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      by_cases hb : b = y; · subst hb; simp [h0]
      · by_cases hbc : motzkinCoeffNonzero x p = false
        · simp [motzkinBondCoeff_eq_zero_of_false hbc]
        · simp [hno p b (Bool.eq_true_of_not_eq_false hbc) hb]
  rwa [hR0, add_zero] at hbd

private lemma motzkin_left_coord_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) (t : ℝ)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : opLen spin1Basis ⁅X, motzkinHamiltonian N t⁆ ≤ 2)
    (i : ZMod N) (x y z : Spin1Tag) (h0 : qCoeffAt X (i - 1) x y = 0)
    (hno : ∀ p b, motzkinCoeffNonzero p z = true → b ≠ y → (spin1CommInt b p).2 ≠ y) :
    (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t x p *
      (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
      qCoeffAt X i b z) = 0 := by
  have hbd := motzkin_boundary_eq_coord hN t hX hXH (i - 1) x y z
  have hL0 : (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p z *
      (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) *
      qCoeffAt X (i - 1) x b) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      by_cases hb : b = y; · subst hb; simp [h0]
      · by_cases hbc : motzkinCoeffNonzero p z = false
        · simp [motzkinBondCoeff_eq_zero_of_false hbc]
        · simp [hno p b (Bool.eq_true_of_not_eq_false hbc) hb]
  rw [hL0, zero_add, sub_add_cancel] at hbd; exact hbd

private def fp2CoeffZ : Spin1Tag → Spin1Tag → ℤ
  | .ep1, .fp1 => -2 | .fp1, .ep1 => 2 | .e0, .fp2 => 2 | .fp2, .e0 => -2 | _, _ => 0

private def fm2CoeffZ : Spin1Tag → Spin1Tag → ℤ
  | .e0, .fm2 => -2 | .em1, .fm1 => 2 | .fm1, .em1 => -2 | .fm2, .e0 => 2 | _, _ => 0

private lemma spin1CommInt_fp2_eq (b p : Spin1Tag) :
    (if (spin1CommInt b p).2 = .fp2 then ((spin1CommInt b p).1 : ℂ) else 0) =
      (fp2CoeffZ b p : ℂ) := by
  have h : (if (spin1CommInt b p).2 = .fp2 then (spin1CommInt b p).1 else 0) =
      fp2CoeffZ b p := by cases b <;> cases p <;> decide
  simpa only [apply_ite (Int.cast (R := ℂ)), Int.cast_zero] using congrArg (Int.cast (R := ℂ)) h

private lemma spin1CommInt_fm2_eq (b p : Spin1Tag) :
    (if (spin1CommInt b p).2 = .fm2 then ((spin1CommInt b p).1 : ℂ) else 0) =
      (fm2CoeffZ b p : ℂ) := by
  have h : (if (spin1CommInt b p).2 = .fm2 then (spin1CommInt b p).1 else 0) =
      fm2CoeffZ b p := by cases b <;> cases p <;> decide
  simpa only [apply_ite (Int.cast (R := ℂ)), Int.cast_zero] using congrArg (Int.cast (R := ℂ)) h

private lemma motzkin_q_nonzero_weight_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) {t : ℝ} (ht : t ≠ 0)
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : opLen spin1Basis ⁅X, motzkinHamiltonian N t⁆ ≤ 2) :
    ∀ (i : ZMod N) (a b : Spin1Tag), a.weight + b.weight ≠ 0 → qCoeffAt X i a b = 0 := by
  have ht2 : 2 * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht)
  have elim2t {z : ℂ} (hz : 2 * (t : ℂ) * z = 0) : z = 0 := (mul_eq_zero.mp hz).resolve_left ht2
  have h2 := motzkin_q_fp2_fm2_zero hN ht hX hXH
  have hw1_right : ∀ (i : ZMod N) (x : Spin1Tag), 0 ≤ x.weight →
      qCoeffAt X i x .ep1 = 0 ∧ qCoeffAt X i x .fp1 = 0 := fun i x hx ↦ by
    have heq : ∀ z, _ := fun z ↦ motzkin_right_coord_zero hN t hX hXH i x .fp2 z
      ((h2 (i + 1)).1 z).1 (fun p b hp hb ↦ motzkin_no_fp2_right x p b hx hp hb)
    have h1 := heq .em1; have h2' := heq .fm1
    simp only [sum_spin1Tag', motzkinBondCoeff, spin1CommInt_fp2_eq, fp2CoeffZ,
      motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
      motzkinParamMu2_apply] at h1 h2'
    norm_num at h1 h2'
    exact ⟨elim2t (by linear_combination h1 + 3 * h2'),
      elim2t (by linear_combination h2' - h1)⟩
  have hw1_left : ∀ (i : ZMod N) (z : Spin1Tag), z.weight = 0 →
      qCoeffAt X i .ep1 z = 0 ∧ qCoeffAt X i .fp1 z = 0 := fun i z hz ↦ by
    have heq : ∀ x, _ := fun x ↦ motzkin_left_coord_zero hN t hX hXH i x .fp2 z
      ((h2 (i - 1)).2 x).1 (fun p b hp hb ↦ motzkin_no_fp2_left z p b hz hp hb)
    have h1 := heq .em1; have h2' := heq .fm1
    simp only [sum_spin1Tag', motzkinBondCoeff, spin1CommInt_fp2_eq, fp2CoeffZ,
      motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
      motzkinParamMu2_apply] at h1 h2'
    norm_num at h1 h2'
    exact ⟨elim2t (by linear_combination 3 * h2' - h1),
      elim2t (by linear_combination -h1 - h2')⟩
  have hwn1_right : ∀ (i : ZMod N) (x : Spin1Tag), x.weight ≤ 0 →
      qCoeffAt X i x .em1 = 0 ∧ qCoeffAt X i x .fm1 = 0 := fun i x hx ↦ by
    have heq : ∀ z, _ := fun z ↦ motzkin_right_coord_zero hN t hX hXH i x .fm2 z
      ((h2 (i + 1)).1 z).2 (fun p b hp hb ↦ motzkin_no_fm2_right x p b hx hp hb)
    have h1 := heq .ep1; have h2' := heq .fp1
    simp only [sum_spin1Tag', motzkinBondCoeff, spin1CommInt_fm2_eq, fm2CoeffZ,
      motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
      motzkinParamMu2_apply] at h1 h2'
    norm_num at h1 h2'
    exact ⟨elim2t (by linear_combination -(h1 + 3 * h2')),
      elim2t (by linear_combination h1 - h2')⟩
  have hwn1_left : ∀ (i : ZMod N) (z : Spin1Tag), z.weight = 0 →
      qCoeffAt X i .em1 z = 0 ∧ qCoeffAt X i .fm1 z = 0 := fun i z hz ↦ by
    have heq : ∀ x, _ := fun x ↦ motzkin_left_coord_zero hN t hX hXH i x .fm2 z
      ((h2 (i - 1)).2 x).2 (fun p b hp hb ↦ motzkin_no_fm2_left z p b hz hp hb)
    have h1 := heq .ep1; have h2' := heq .fp1
    simp only [sum_spin1Tag', motzkinBondCoeff, spin1CommInt_fm2_eq, fm2CoeffZ,
      motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
      motzkinParamMu2_apply] at h1 h2'
    norm_num at h1 h2'
    exact ⟨elim2t (by linear_combination h1 - 3 * h2'),
      elim2t (by linear_combination h1 + h2')⟩
  intro i a b hw
  cases a <;> cases b <;> first
    | contradiction
    | exact ((h2 i).1 _).1 | exact ((h2 i).1 _).2
    | exact ((h2 i).2 _).1 | exact ((h2 i).2 _).2
    | exact (hw1_right i _ (by decide)).1 | exact (hw1_right i _ (by decide)).2
    | exact (hw1_left i _ (by decide)).1 | exact (hw1_left i _ (by decide)).2
    | exact (hwn1_right i _ (by decide)).1 | exact (hwn1_right i _ (by decide)).2
    | exact (hwn1_left i _ (by decide)).1 | exact (hwn1_left i _ (by decide)).2

private def allTags' : List Spin1Tag := [.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2]

private lemma sum_allTags' {M : Type*} [AddCommMonoid M] (f : Spin1Tag → M) :
    (∑ a : Spin1Tag, f a) = (allTags'.map f).sum := by
  rw [sum_spin1Tag']; simp [allTags', add_assoc]

private lemma list_sum_filter_ne_zero {α : Type*} (L : List (ℤ × α)) (f : ℤ × α → ℂ)
    (hf0 : ∀ u, f (0, u) = 0) : ((L.filter (·.1 ≠ 0)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, ne_eq, decide_not] at ih ⊢
    by_cases h : hd.1 = 0
    · simp [h, ih, show f hd = f (0, hd.2) from by rw [← h], hf0]
    · simp [h, ih]

private lemma list_sum_flatMap {α β : Type*} (L : List α) (g : α → List β) (f : β → ℂ) :
    ((L.flatMap g).map f).sum = (L.map fun x ↦ ((g x).map f).sum).sum := by
  induction L with | nil => rfl | cons _ _ ih => simp [List.map_append, ih]

private def motzkinLeftTerms (y z : Spin1Tag) : List (ℤ × Spin1Tag × Spin1Tag) :=
  (allTags'.flatMap fun b ↦ allTags'.map fun p ↦
    (if motzkinCoeffNonzero p z && decide ((spin1CommInt b p).2 = y)
      then (spin1CommInt b p).1 else 0, b, p)).filter (·.1 ≠ 0)

private def motzkinRightTerms (x y : Spin1Tag) : List (ℤ × Spin1Tag × Spin1Tag) :=
  (allTags'.flatMap fun b ↦ allTags'.map fun p ↦
    (if motzkinCoeffNonzero x p && decide ((spin1CommInt b p).2 = y)
      then (spin1CommInt b p).1 else 0, b, p)).filter (·.1 ≠ 0)

private noncomputable def evalMotzkinLeft (t : ℝ) (z : Spin1Tag) (f : Spin1Tag → ℂ)
    (L : List (ℤ × Spin1Tag × Spin1Tag)) : ℂ :=
  (L.map fun u ↦ (u.1 : ℂ) * motzkinBondCoeff t u.2.2 z * f u.2.1).sum

private noncomputable def evalMotzkinRight (t : ℝ) (x : Spin1Tag) (f : Spin1Tag → ℂ)
    (L : List (ℤ × Spin1Tag × Spin1Tag)) : ℂ :=
  (L.map fun u ↦ (u.1 : ℂ) * motzkinBondCoeff t x u.2.2 * f u.2.1).sum

private lemma sum_motzkinLeft (t : ℝ) (y z : Spin1Tag) (f : Spin1Tag → ℂ) :
    (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t p z *
        (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) * f b) =
      evalMotzkinLeft t z f (motzkinLeftTerms y z) := by
  rw [motzkinLeftTerms, evalMotzkinLeft, list_sum_filter_ne_zero _ _ (by simp), list_sum_flatMap]
  simp_rw [sum_allTags', List.map_map]; congr 1
  refine List.map_congr_left fun b _ ↦ ?_; congr 1; refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases hnz : motzkinCoeffNonzero p z = false
  · simp [hnz, motzkinBondCoeff_eq_zero_of_false hnz]
  · rw [Bool.eq_true_of_not_eq_false hnz, Bool.true_and]
    by_cases he : (spin1CommInt b p).2 = y
    · simp only [he, decide_true, ↓reduceIte]; ring
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero,
        zero_mul]

private lemma sum_motzkinRight (t : ℝ) (x y : Spin1Tag) (f : Spin1Tag → ℂ) :
    (∑ b : Spin1Tag, ∑ p : Spin1Tag, motzkinBondCoeff t x p *
        (if (spin1CommInt b p).2 = y then ((spin1CommInt b p).1 : ℂ) else 0) * f b) =
      evalMotzkinRight t x f (motzkinRightTerms x y) := by
  rw [motzkinRightTerms, evalMotzkinRight, list_sum_filter_ne_zero _ _ (by simp),
    list_sum_flatMap]
  simp_rw [sum_allTags', List.map_map]; congr 1
  refine List.map_congr_left fun b _ ↦ ?_; congr 1; refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases hnz : motzkinCoeffNonzero x p = false
  · simp [hnz, motzkinBondCoeff_eq_zero_of_false hnz]
  · rw [Bool.eq_true_of_not_eq_false hnz, Bool.true_and]
    by_cases he : (spin1CommInt b p).2 = y
    · simp only [he, decide_true, ↓reduceIte]; ring
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero,
        zero_mul]

private lemma motzkin_weight_zero_relns {N : ℕ} [NeZero N] (hN : 4 ≤ N) {t : ℝ}
    {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ strictlyLocalSubmodule spin1Basis 2)
    (hXH : opLen spin1Basis ⁅X, motzkinHamiltonian N t⁆ ≤ 2) :
    let e0 := motzkinParamE0 t; let f0 := motzkinParamF0 t
    let σ := motzkinParamSigma t; let τ := motzkinParamTau t
    let e1 := motzkinParamE1 t; let f1 := motzkinParamF1 t
    let μ1 := motzkinParamMu1 t; let μ2 := motzkinParamMu2 t
    (∀ i : ZMod N,
      e0 * qCoeffAt X i .ep1 .em1 + 3 * τ * qCoeffAt X i .ep1 .fm1 =
        e1 * qCoeffAt X (i + 1) .e0 .e0 + 3 * μ1 * qCoeffAt X (i + 1) .f0 .e0 ∧
      σ * qCoeffAt X i .ep1 .em1 + 3 * f0 * qCoeffAt X i .ep1 .fm1 =
        e1 * qCoeffAt X (i + 1) .e0 .f0 + 3 * μ1 * qCoeffAt X (i + 1) .f0 .f0 ∧
      e0 * qCoeffAt X i .fp1 .em1 + 3 * τ * qCoeffAt X i .fp1 .fm1 =
        μ2 * qCoeffAt X (i + 1) .e0 .e0 + 3 * f1 * qCoeffAt X (i + 1) .f0 .e0 ∧
      σ * qCoeffAt X i .fp1 .em1 + 3 * f0 * qCoeffAt X i .fp1 .fm1 =
        μ2 * qCoeffAt X (i + 1) .e0 .f0 + 3 * f1 * qCoeffAt X (i + 1) .f0 .f0) ∧
    (∀ i : ZMod N,
      qCoeffAt X i .em1 .ep1 = qCoeffAt X i .ep1 .em1 ∧
      qCoeffAt X i .em1 .fp1 = qCoeffAt X i .ep1 .fm1 ∧
      qCoeffAt X i .fm1 .ep1 = qCoeffAt X i .fp1 .em1 ∧
      qCoeffAt X i .fm1 .fp1 = qCoeffAt X i .fp1 .fm1) ∧
    (∀ i : ZMod N,
      e1 * (qCoeffAt X (i + 1) .ep1 .em1 - qCoeffAt X i .ep1 .em1) +
          μ1 * qCoeffAt X (i + 1) .fp1 .em1 - μ2 * qCoeffAt X i .ep1 .fm1 = 0 ∧
      f1 * (qCoeffAt X (i + 1) .ep1 .fm1 - qCoeffAt X i .fp1 .em1) +
          (μ2 * qCoeffAt X (i + 1) .fp1 .fm1 - μ1 * qCoeffAt X i .fp1 .fm1) = 0 ∧
      f1 * qCoeffAt X (i + 1) .ep1 .em1 +
          μ2 * (qCoeffAt X (i + 1) .fp1 .em1 - qCoeffAt X i .fp1 .em1) -
          e1 * qCoeffAt X i .fp1 .fm1 = 0 ∧
      μ2 * qCoeffAt X (i + 1) .ep1 .fm1 - μ1 * qCoeffAt X i .fp1 .em1 +
          f1 * (qCoeffAt X (i + 1) .fp1 .fm1 - qCoeffAt X i .fp1 .fm1) = 0) := by
  dsimp only
  have hbd : ∀ (i : ZMod N) (x y z : Spin1Tag),
      evalMotzkinLeft t z (qCoeffAt X i x) (motzkinLeftTerms y z) +
        evalMotzkinRight t x (fun b ↦ qCoeffAt X (i + 1) b z) (motzkinRightTerms x y) = 0 :=
    fun i x y z ↦ by
      have h := motzkin_boundary_eq_coord hN t hX hXH i x y z
      rwa [← sum_motzkinLeft t y z (qCoeffAt X i x),
        ← sum_motzkinRight t x y (fun b ↦ qCoeffAt X (i + 1) b z)]
  have hL :
      motzkinLeftTerms .em1 .e0 = [(1, .em1, .e0), (3, .fm1, .f0)] ∧
      motzkinLeftTerms .em1 .f0 = [(1, .em1, .e0), (3, .fm1, .f0)] ∧
      motzkinLeftTerms .ep1 .e0 = [(-1, .ep1, .e0), (-3, .fp1, .f0)] ∧
      motzkinLeftTerms .ep1 .f0 = [(-1, .ep1, .e0), (-3, .fp1, .f0)] ∧
      motzkinLeftTerms .e0 .em1 = [(-1, .em1, .ep1), (-1, .fm1, .fp1)] ∧
      motzkinLeftTerms .f0 .fm1 = [(-1, .em1, .fp1), (-1, .fm1, .ep1)] ∧
      motzkinLeftTerms .f0 .em1 = [(-1, .em1, .fp1), (-1, .fm1, .ep1)] ∧
      motzkinLeftTerms .e0 .fm1 = [(-1, .em1, .ep1), (-1, .fm1, .fp1)] := by decide
  have hR :
      motzkinRightTerms .ep1 .em1 = [(-1, .e0, .em1), (-3, .f0, .fm1)] ∧
      motzkinRightTerms .fp1 .em1 = [(-1, .e0, .em1), (-3, .f0, .fm1)] ∧
      motzkinRightTerms .em1 .ep1 = [(1, .e0, .ep1), (3, .f0, .fp1)] ∧
      motzkinRightTerms .fm1 .ep1 = [(1, .e0, .ep1), (3, .f0, .fp1)] ∧
      motzkinRightTerms .ep1 .e0 = [(1, .ep1, .em1), (1, .fp1, .fm1)] ∧
      motzkinRightTerms .fp1 .f0 = [(1, .ep1, .fm1), (1, .fp1, .em1)] ∧
      motzkinRightTerms .fp1 .e0 = [(1, .ep1, .em1), (1, .fp1, .fm1)] := by decide
  have hM1 : (motzkinParamE0 t * motzkinParamF0 t - motzkinParamSigma t * motzkinParamTau t) ≠
      0 := by
    simp only [motzkinParamE0_apply, motzkinParamF0_apply, motzkinParamSigma_apply,
      motzkinParamTau_apply]
    rw [show (-1 / 4 : ℂ) * (-1 / 12) - ((2 * (t : ℂ) ^ 2 - 1) / 12) *
        ((1 - 2 * (t : ℂ) ^ 2) / 12) = (3 + (2 * (t : ℂ) ^ 2 - 1) ^ 2) / 144 by ring]
    exact div_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 3 + (2 * t ^ 2 - 1) ^ 2).ne')
      (by norm_num)
  have h1 : ∀ i : ZMod N,
      motzkinParamE0 t * qCoeffAt X i .ep1 .em1 +
          3 * motzkinParamTau t * qCoeffAt X i .ep1 .fm1 =
        motzkinParamE1 t * qCoeffAt X (i + 1) .e0 .e0 +
          3 * motzkinParamMu1 t * qCoeffAt X (i + 1) .f0 .e0 ∧
      motzkinParamSigma t * qCoeffAt X i .ep1 .em1 +
          3 * motzkinParamF0 t * qCoeffAt X i .ep1 .fm1 =
        motzkinParamE1 t * qCoeffAt X (i + 1) .e0 .f0 +
          3 * motzkinParamMu1 t * qCoeffAt X (i + 1) .f0 .f0 ∧
      motzkinParamE0 t * qCoeffAt X i .fp1 .em1 +
          3 * motzkinParamTau t * qCoeffAt X i .fp1 .fm1 =
        motzkinParamMu2 t * qCoeffAt X (i + 1) .e0 .e0 +
          3 * motzkinParamF1 t * qCoeffAt X (i + 1) .f0 .e0 ∧
      motzkinParamSigma t * qCoeffAt X i .fp1 .em1 +
          3 * motzkinParamF0 t * qCoeffAt X i .fp1 .fm1 =
        motzkinParamMu2 t * qCoeffAt X (i + 1) .e0 .f0 +
          3 * motzkinParamF1 t * qCoeffAt X (i + 1) .f0 .f0 := fun i ↦ by
    have e1 := hbd i .ep1 .em1 .e0; have e2 := hbd i .ep1 .em1 .f0
    have e3 := hbd i .fp1 .em1 .e0; have e4 := hbd i .fp1 .em1 .f0
    simp only [hL, hR, evalMotzkinLeft, evalMotzkinRight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, motzkinBondCoeff, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat] at e1 e2 e3 e4
    exact ⟨by linear_combination e1, by linear_combination e2,
      by linear_combination e3, by linear_combination e4⟩
  refine ⟨h1, fun i ↦ ?_, fun i ↦ ?_⟩
  · have e1 := hbd i .em1 .ep1 .e0; have e2 := hbd i .em1 .ep1 .f0
    have e3 := hbd i .fm1 .ep1 .e0; have e4 := hbd i .fm1 .ep1 .f0
    simp only [hL, hR, evalMotzkinLeft, evalMotzkinRight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, motzkinBondCoeff, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat] at e1 e2 e3 e4
    obtain ⟨b1, b2, b3, b4⟩ := h1 i
    have elimM1 {A B : ℂ} (h : 3 * (motzkinParamE0 t * motzkinParamF0 t -
        motzkinParamSigma t * motzkinParamTau t) * (A - B) = 0) : A = B :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hM1))
    refine ⟨elimM1 (by linear_combination -3 * motzkinParamF0 t * (e1 + b1) +
        3 * motzkinParamTau t * (e2 + b2)),
      elimM1 (by linear_combination motzkinParamSigma t * (e1 + b1) -
        motzkinParamE0 t * (e2 + b2)),
      elimM1 (by linear_combination -3 * motzkinParamF0 t * (e3 + b3) +
        3 * motzkinParamTau t * (e4 + b4)),
      elimM1 (by linear_combination motzkinParamSigma t * (e3 + b3) -
        motzkinParamE0 t * (e4 + b4))⟩
  · have e1 := hbd i .ep1 .e0 .em1; have e2 := hbd i .fp1 .f0 .fm1
    have e3 := hbd i .fp1 .f0 .em1; have e4 := hbd i .fp1 .e0 .fm1
    simp only [hL, hR, evalMotzkinLeft, evalMotzkinRight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, motzkinBondCoeff, Int.cast_neg,
      Int.cast_one] at e1 e2 e3 e4
    exact ⟨by linear_combination e1, by linear_combination e2,
      by linear_combination e3, by linear_combination e4⟩

private lemma exp_two_pi_I_mul_div_ne_one {N m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmN : m < N) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) ≠ 1 := by
  rw [ne_eq, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq : (m : ℂ) / (N : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi
    (by rw [div_mul_eq_mul_div, mul_comm (m : ℂ), hn])
  have hm_eq : (m : ℂ) = (n : ℂ) * (N : ℂ) := mul_left_cancel₀ (inv_ne_zero hN0)
    (by rw [← div_eq_inv_mul, hq, ← div_eq_inv_mul, mul_div_cancel_right₀ _ hN0])
  have hre' : (m : ℤ) = n * (N : ℤ) := by exact_mod_cast congrArg Complex.re hm_eq
  have : 1 ≤ n := by nlinarith
  nlinarith

private lemma fourier_const_of_modes {N : ℕ} [NeZero N] (b : ZMod N → ℂ)
    (hb : ∀ k : Fin N, k.1 ≠ 0 →
      (∑ i : ZMod N, Complex.exp (-(2 * Real.pi * Complex.I * (k.1 : ℂ) * (i.val : ℂ) / N)) *
        b i) = 0) :
    ∀ i : ZMod N, b i = b 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : 0 < N := NeZero.pos N
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN0]; norm_num]
    exact Complex.exp_eq_one_iff.mpr ⟨1, rfl⟩
  have hζ_zmod : ∀ x y : ZMod N, ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := fun x y ↦ by
    rw [ZMod.val_add]
    calc ζ ^ ((x.val + y.val) % N)
        = (ζ ^ N) ^ ((x.val + y.val) / N) * ζ ^ ((x.val + y.val) % N) := by
            rw [hζN, one_pow, one_mul]
      _ = ζ ^ (N * ((x.val + y.val) / N) + (x.val + y.val) % N) := by rw [← pow_mul, ← pow_add]
      _ = ζ ^ (x.val + y.val) := by rw [Nat.div_add_mod]
      _ = ζ ^ x.val * ζ ^ y.val := pow_add _ _ _
  have hζ_pow : ∀ k : ℕ, ∀ x : ZMod N,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / N)) =
        (ζ ^ (-x).val) ^ k := fun k x ↦ by
    have hinv : (ζ ^ (-x).val) ^ k * (ζ ^ x.val) ^ k = 1 := by
      rw [← mul_pow, ← hζ_zmod, neg_add_cancel, ZMod.val_zero, pow_zero, one_pow]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / N)) *
        (ζ ^ x.val) ^ k = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show -(2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / (N : ℂ)) +
          (k : ℂ) * ((x.val : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))) = 0 by ring,
        Complex.exp_zero]
    exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _)))
      (hexp.trans hinv.symm)
  have hsum_orth : ∀ i j : ZMod N,
      (∑ k : Fin N, (ζ ^ i.val) ^ k.1 * (ζ ^ (-j).val) ^ k.1) =
        if i = j then (N : ℂ) else 0 := fun i j ↦ by
    have hterm : ∀ k : Fin N, (ζ ^ i.val) ^ k.1 * (ζ ^ (-j).val) ^ k.1 =
        (ζ ^ (i - j).val) ^ k.1 := fun k ↦ by rw [← mul_pow, ← hζ_zmod, sub_eq_add_neg]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij; simp [sub_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      let r := ζ ^ (i - j).val
      have hrN : r ^ N = 1 := by dsimp only [r]; rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
      have hr1 : r ≠ 1 := by
        dsimp only [r, ζ]; rw [← Complex.exp_nat_mul]
        have hpos : 0 < (i - j).val := Nat.pos_of_ne_zero fun h0 ↦
          hij (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))
        rw [show ((i - j).val : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
            2 * Real.pi * Complex.I * ((i - j).val : ℂ) / (N : ℂ) by ring]
        exact exp_two_pi_I_mul_div_ne_one hNpos hpos (ZMod.val_lt (i - j))
      have hgeom : (r - 1) * ∑ k : Fin N, r ^ k.1 = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k), mul_comm, geom_sum_mul r N, hrN, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hr1)
  have hconst : ∀ i : ZMod N, (N : ℂ) * b i = ∑ j : ZMod N, b j := fun i ↦ by
    calc (N : ℂ) * b i
        = ∑ j : ZMod N, (if i = j then (N : ℂ) else 0) * b j := by simp
      _ = ∑ j : ZMod N, (∑ k : Fin N, (ζ ^ i.val) ^ k.1 * (ζ ^ (-j).val) ^ k.1) * b j := by
          simp_rw [hsum_orth]
      _ = ∑ k : Fin N, (ζ ^ i.val) ^ k.1 * (∑ j : ZMod N, (ζ ^ (-j).val) ^ k.1 * b j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (ζ ^ i.val) ^ 0 * (∑ j : ZMod N, (ζ ^ (-j).val) ^ 0 * b j) := by
          rw [Finset.sum_eq_single ⟨0, hNpos⟩]
          · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
            have hbk := hb k hk0; simp_rw [hζ_pow] at hbk; rw [hbk, mul_zero]
          · simp
      _ = ∑ j : ZMod N, b j := by simp
  intro i; exact mul_left_cancel₀ hN0 ((hconst i).trans (hconst 0).symm)

/-- Hokkyo Assumption `(B)`: for `4 ≤ N` and `t ≠ 0`, every
operator `X ∈ commutatorBoundedSubmodule spin1Basis (motzkinHamiltonian N t) 2` is a scalar
multiple of `∑ i : ZMod N, motzkinH2 N t i`. -/
theorem motzkin_commutatorBoundedSubmodule_two {N : ℕ} [NeZero N] (hN : 4 ≤ N) {t : ℝ}
    (ht : t ≠ 0) {X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hX : X ∈ commutatorBoundedSubmodule spin1Basis (motzkinHamiltonian N t) 2) :
    ∃ q2 : ℂ, X = q2 • ∑ i : ZMod N, motzkinH2 N t i := by
  obtain ⟨hX_mem, hXH⟩ := (mem_commutatorBoundedSubmodule_iff spin1Basis _ 2 X).mp hX
  have h2 : 2 ≤ N := by omega
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hw0 := motzkin_q_nonzero_weight_zero hN ht hX_mem hXH
  obtain ⟨hrel1, hrel2, hrel3⟩ := motzkin_weight_zero_relns hN hX_mem hXH
  let b1 : ZMod N → ℂ := fun i ↦ qCoeffAt X i .ep1 .em1
  let b2 : ZMod N → ℂ := fun i ↦ qCoeffAt X i .ep1 .fm1
  let b3 : ZMod N → ℂ := fun i ↦ qCoeffAt X i .fp1 .em1
  let b4 : ZMod N → ℂ := fun i ↦ qCoeffAt X i .fp1 .fm1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let phase (k : Fin N) (i : ZMod N) : ℂ :=
    Complex.exp (-(2 * Real.pi * Complex.I * (k.1 : ℂ) * (i.val : ℂ) / (N : ℂ)))
  have hphase_shift : ∀ (k : Fin N) (i : ZMod N), phase k i =
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) * phase k (i + 1) := fun k i ↦ by
    dsimp only [phase]; rw [← Complex.exp_add]
    have hmod : (i + 1).val = (i.val + 1) % N := by
      rw [ZMod.val_add, ← Nat.cast_one (R := ZMod N), ZMod.val_natCast_of_lt (by omega)]
    let q := (i.val + 1) / N
    have hval : ((i + 1).val : ℂ) = (i.val : ℂ) + 1 - (N : ℂ) * (q : ℂ) := by
      have hcast : (i.val : ℂ) + 1 = (N : ℂ) * (q : ℂ) + (((i + 1).val : ℕ) : ℂ) := by
        rw [hmod]; exact_mod_cast (Nat.div_add_mod (i.val + 1) N).symm
      linear_combination -hcast
    rw [show 2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ) +
        -(2 * Real.pi * Complex.I * (k.1 : ℂ) * ((i + 1).val : ℂ) / (N : ℂ)) =
        -(2 * Real.pi * Complex.I * (k.1 : ℂ) * (i.val : ℂ) / (N : ℂ)) +
          ((k.1 * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        rw [hval]; push_cast; field_simp [hN0]; ring,
      Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k.1 * q, rfl⟩, mul_one]
  have hsum_shift : ∀ (k : Fin N) (f : ZMod N → ℂ), (∑ i : ZMod N, phase k i * f (i + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) *
        ∑ i : ZMod N, phase k i * f i := fun k f ↦ by
    calc ∑ i : ZMod N, phase k i * f (i + 1)
        = ∑ i : ZMod N, Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) *
            (phase k (i + 1) * f (i + 1)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hphase_shift k i, mul_assoc]
      _ = Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) *
            ∑ i : ZMod N, phase k (i + 1) * f (i + 1) := (Finset.mul_sum ..).symm
      _ = _ := by congr 1; exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have hmode_zero : ∀ k : Fin N, k.1 ≠ 0 →
      (∑ i : ZMod N, phase k i * b1 i) = 0 ∧ (∑ i : ZMod N, phase k i * b2 i) = 0 ∧
      (∑ i : ZMod N, phase k i * b3 i) = 0 ∧ (∑ i : ZMod N, phase k i * b4 i) = 0 := fun k hk0 ↦ by
    let ω := Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ))
    let v : Fin 4 → ℂ := ![∑ i : ZMod N, phase k i * b1 i, ∑ i : ZMod N, phase k i * b2 i,
      ∑ i : ZMod N, phase k i * b3 i, ∑ i : ZMod N, phase k i * b4 i]
    have hmul : (motzkinConstraintMatrix ω (motzkinParamE1 t) (motzkinParamF1 t)
        (motzkinParamMu1 t) (motzkinParamMu2 t)).mulVec v = 0 := by
      have he1 : ∑ i : ZMod N, phase k i * (motzkinParamE1 t * (b1 (i + 1) - b1 i) +
          motzkinParamMu1 t * b3 (i + 1) - motzkinParamMu2 t * b2 i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hrel3 i).1, mul_zero]
      have he2 : ∑ i : ZMod N, phase k i * (motzkinParamF1 t * (b2 (i + 1) - b3 i) +
          (motzkinParamMu2 t * b4 (i + 1) - motzkinParamMu1 t * b4 i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hrel3 i).2.1, mul_zero]
      have he3 : ∑ i : ZMod N, phase k i * (motzkinParamF1 t * b1 (i + 1) +
          motzkinParamMu2 t * (b3 (i + 1) - b3 i) - motzkinParamE1 t * b4 i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hrel3 i).2.2.1, mul_zero]
      have he4 : ∑ i : ZMod N, phase k i * (motzkinParamMu2 t * b2 (i + 1) -
          motzkinParamMu1 t * b3 i + motzkinParamF1 t * (b4 (i + 1) - b4 i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hrel3 i).2.2.2, mul_zero]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        at he1 he2 he3 he4
      have hpull : ∀ (c : ℂ) (f : ZMod N → ℂ),
          (∑ i : ZMod N, phase k i * (c * f i)) = c * ∑ i : ZMod N, phase k i * f i :=
        fun c f ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hω_eq : Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) = ω := rfl
      simp_rw [hpull, hsum_shift k, hω_eq, motzkinParamE1_apply, motzkinParamF1_apply,
        motzkinParamMu1_apply, motzkinParamMu2_apply] at he1 he2 he3 he4
      ext r; simp only [Pi.zero_apply]; fin_cases r <;>
        (simp only [motzkinConstraintMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, v,
           Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
           Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, zero_mul, add_zero, zero_add, motzkinParamE1_apply, neg_mul,
           motzkinParamF1_apply, motzkinParamMu1_apply, motzkinParamMu2_apply]
         first | linear_combination he1 | linear_combination he2 |
           linear_combination he3 | linear_combination he4)
    have hnorm : ‖ω‖ = 1 := by
      have har : 2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ) =
          (((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      dsimp only [ω]; rw [har]; exact Complex.norm_exp_ofReal_mul_I _
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    have hω3 : ω ≠ 3 := fun h ↦ by have h3 := congrArg norm h; rw [hnorm] at h3; norm_num at h3
    have hω1 : ω ≠ 1 :=
      exp_two_pi_I_mul_div_ne_one (NeZero.pos N) (Nat.pos_of_ne_zero hk0) k.isLt
    have hdet : (motzkinConstraintMatrix ω (motzkinParamE1 t) (motzkinParamF1 t)
        (motzkinParamMu1 t) (motzkinParamMu2 t)).det ≠ 0 := by
      rw [det_motzkinConstraintMatrix, motzkinPolyR_t]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hω0) (sub_ne_zero.mpr hω1))
        (mul_ne_zero (div_ne_zero (pow_ne_zero 4 ht0) (by norm_num)) (sub_ne_zero.mpr hω3))
    have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    exact ⟨congrFun hv0 0, congrFun hv0 1, congrFun hv0 2, congrFun hv0 3⟩
  have hb1_c : ∀ i, b1 i = b1 0 := fourier_const_of_modes b1 fun k hk ↦ (hmode_zero k hk).1
  have hb2_c : ∀ i, b2 i = b2 0 := fourier_const_of_modes b2 fun k hk ↦ (hmode_zero k hk).2.1
  have hb3_c : ∀ i, b3 i = b3 0 := fourier_const_of_modes b3 fun k hk ↦ (hmode_zero k hk).2.2.1
  have hb4_c : ∀ i, b4 i = b4 0 := fourier_const_of_modes b4 fun k hk ↦ (hmode_zero k hk).2.2.2
  let q2 : ℂ := b4 0 / motzkinParamF1 t
  have hf1_ne : motzkinParamF1 t ≠ 0 := by simp [motzkinParamF1_apply, ht0]
  have hμ_ne : motzkinParamMu1 t - motzkinParamMu2 t ≠ 0 := by
    simp only [motzkinParamMu1_apply, motzkinParamMu2_apply]
    rw [show (t : ℂ) / 4 - (-(t : ℂ) / 4) = (t : ℂ) / 2 by ring]
    exact div_ne_zero ht0 (by norm_num)
  have hb0_sol : b1 0 = q2 * motzkinParamE1 t ∧ b2 0 = q2 * motzkinParamMu1 t ∧
      b3 0 = q2 * motzkinParamMu2 t ∧ b4 0 = q2 * motzkinParamF1 t := by
    obtain ⟨_, hz2, hz3, hz4⟩ := hrel3 0; simp only [zero_add] at hz2 hz3 hz4
    change motzkinParamF1 t * (b2 1 - b3 0) +
      (motzkinParamMu2 t * b4 1 - motzkinParamMu1 t * b4 0) = 0 at hz2
    change motzkinParamF1 t * b1 1 + motzkinParamMu2 t * (b3 1 - b3 0) -
      motzkinParamE1 t * b4 0 = 0 at hz3
    change motzkinParamMu2 t * b2 1 - motzkinParamMu1 t * b3 0 +
      motzkinParamF1 t * (b4 1 - b4 0) = 0 at hz4
    rw [hb2_c 1, hb4_c 1] at hz2 hz4; rw [hb1_c 1, hb3_c 1] at hz3
    have elimF1 {z : ℂ} (hz : motzkinParamF1 t * z = 0) : z = 0 :=
      (mul_eq_zero.mp hz).resolve_left hf1_ne
    have hb4_eq : b4 0 = q2 * motzkinParamF1 t := (div_mul_cancel₀ (b4 0) hf1_ne).symm
    have hb1_eq : b1 0 = q2 * motzkinParamE1 t := sub_eq_zero.mp (elimF1 (by
      rw [hb4_eq] at hz3; linear_combination hz3))
    have hdiff : b2 0 - b3 0 = q2 * (motzkinParamMu1 t - motzkinParamMu2 t) :=
      sub_eq_zero.mp (elimF1 (by rw [hb4_eq] at hz2; linear_combination hz2))
    have hb2_eq : b2 0 = q2 * motzkinParamMu1 t := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination motzkinParamMu1 t * hdiff - hz4 :
        (motzkinParamMu1 t - motzkinParamMu2 t) * (b2 0 - q2 * motzkinParamMu1 t) =
          0)).resolve_left hμ_ne)
    exact ⟨hb1_eq, hb2_eq, by linear_combination -hdiff + hb2_eq, hb4_eq⟩
  have hb_all : ∀ i, b1 i = q2 * motzkinParamE1 t ∧ b2 i = q2 * motzkinParamMu1 t ∧
      b3 i = q2 * motzkinParamMu2 t ∧ b4 i = q2 * motzkinParamF1 t := fun i ↦
    ⟨(hb1_c i).trans hb0_sol.1, (hb2_c i).trans hb0_sol.2.1,
     (hb3_c i).trans hb0_sol.2.2.1, (hb4_c i).trans hb0_sol.2.2.2⟩
  have hM3 : 3 * (motzkinParamE1 t * motzkinParamF1 t -
      motzkinParamMu1 t * motzkinParamMu2 t) ≠ 0 := by
    simp only [motzkinParamE1_apply, motzkinParamF1_apply, motzkinParamMu1_apply,
      motzkinParamMu2_apply]
    rw [show 3 * ((-3 * (t : ℂ) / 4) * (-(t : ℂ) / 4) - ((t : ℂ) / 4) * (-(t : ℂ) / 4)) =
      3 * (t : ℂ) ^ 2 / 4 by ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0)) (by norm_num)
  have elimM3 : ∀ {A B : ℂ}, 3 * (motzkinParamE1 t * motzkinParamF1 t -
      motzkinParamMu1 t * motzkinParamMu2 t) * (A - B) = 0 → A = B :=
    fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hM3)
  have ha_all : ∀ i : ZMod N,
      qCoeffAt X i .e0 .e0 = q2 * motzkinParamE0 t ∧
      qCoeffAt X i .e0 .f0 = q2 * motzkinParamSigma t ∧
      qCoeffAt X i .f0 .e0 = q2 * motzkinParamTau t ∧
      qCoeffAt X i .f0 .f0 = q2 * motzkinParamF0 t := fun i ↦ by
    obtain ⟨r1, r2, r3, r4⟩ := hrel1 (i - 1); obtain ⟨hb1j, hb2j, hb3j, hb4j⟩ := hb_all (i - 1)
    simp only [sub_add_cancel] at r1 r2 r3 r4
    change motzkinParamE0 t * b1 (i - 1) + 3 * motzkinParamTau t * b2 (i - 1) = _ at r1
    change motzkinParamSigma t * b1 (i - 1) + 3 * motzkinParamF0 t * b2 (i - 1) = _ at r2
    change motzkinParamE0 t * b3 (i - 1) + 3 * motzkinParamTau t * b4 (i - 1) = _ at r3
    change motzkinParamSigma t * b3 (i - 1) + 3 * motzkinParamF0 t * b4 (i - 1) = _ at r4
    rw [hb1j, hb2j] at r1 r2; rw [hb3j, hb4j] at r3 r4
    exact ⟨elimM3 (by linear_combination -3 * motzkinParamF1 t * r1 + 3 * motzkinParamMu1 t * r3),
      elimM3 (by linear_combination -3 * motzkinParamF1 t * r2 + 3 * motzkinParamMu1 t * r4),
      elimM3 (by linear_combination motzkinParamMu2 t * r1 - motzkinParamE1 t * r3),
      elimM3 (by linear_combination motzkinParamMu2 t * r2 - motzkinParamE1 t * r4)⟩
  have hcoeff_all : ∀ (i : ZMod N) (a b : Spin1Tag),
      qCoeffAt X i a b = q2 * motzkinBondCoeff t a b := fun i a b ↦ by
    by_cases hw : a.weight + b.weight = 0
    · obtain ⟨hb1i, hb2i, hb3i, hb4i⟩ := hb_all i; obtain ⟨hc1i, hc2i, hc3i, hc4i⟩ := hrel2 i
      obtain ⟨ha1i, ha2i, ha3i, ha4i⟩ := ha_all i
      cases a <;> cases b <;> simp at hw <;> first
        | exact hb1i | exact hb2i | exact ha1i | exact ha2i
        | exact hc1i.trans hb1i | exact hc2i.trans hb2i
        | exact hb3i | exact hb4i | exact ha3i | exact ha4i
        | exact hc3i.trans hb3i | exact hc4i.trans hb4i
        | (rw [((motzkin_q_fp2_fm2_zero hN ht hX_mem hXH i).1 .fm2).1]; simp [motzkinBondCoeff])
        | (rw [((motzkin_q_fp2_fm2_zero hN ht hX_mem hXH i).1 .fp2).2]; simp [motzkinBondCoeff])
    · rw [hw0 i a b hw]
      have h0 : motzkinBondCoeff t a b = 0 := by
        cases a <;> cases b <;> simp at hw <;> simp [motzkinBondCoeff]
      rw [h0, mul_zero]
  refine ⟨q2, ?_⟩
  rw [← sum_localPartAt_eq_self spin1Basis (k := 2) (by omega) hN hX_mem, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localPartAt_two_expand_motzkin h2 X i, motzkinH2_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hcoeff_all i a b, smul_smul]

end AssumptionB

end Papers.arxiv_2608_17548

end
