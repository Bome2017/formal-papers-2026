module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyoon Ragavan, "Efficient Unclonable
   Encryption from Pauli Eigenstates", arXiv:2607.21811, https://arxiv.org/abs/2607.21811.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_21811.Security
public import TauCeti.Topology.Algebra.UnitaryGroup
import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Clifford Transitivity and the Haar Unclonable Encryption Scheme (Section 7)

Formalization of Section 7 ("An Alternate Proof for the Haar Scheme") of *Efficient Unclonable
Encryption from Pauli Eigenstates* (`arXiv:2607.21811`).

## Main definitions

* `Papers.arxiv_2607_21811.cliffordSubgroup`: the `n`-qubit Clifford subgroup of
  `Matrix.unitaryGroup (Fin n → Bool) ℂ` normalizing the Pauli group.
* `Papers.arxiv_2607_21811.haarEncState` and `Papers.arxiv_2607_21811.haarDecPOVM`:
  Construction 2 (`con:haar`), encrypting bit `a` under key `U` as
  `U (|a⟩⟨a| ⊗ (2/d) I_{d/2}) U*` and decrypting by applying `U*` and measuring the first qubit.
* `Papers.arxiv_2607_21811.haarCloningWinProbAt` and `haarCloningWinProb`: key-conditional
  and Haar-averaged cloning winning probability against Construction 2.

## Main results

* `Papers.arxiv_2607_21811.exists_clifford_conj_pauliZ0_eq`: transitivity of the `n`-qubit
  Clifford group on the `4^n - 1` non-identity Hermitian Paulis.
* `Papers.arxiv_2607_21811.pauli_eq_haar_of_clifford`: Lemma 7.1 — every Pauli key `θ ∈ Θ_n`
  coincides with Construction 2 at an explicit `n`-qubit Clifford `U_θ`.
* `Papers.arxiv_2607_21811.haar_unclonable_security`: Theorem 7.2 (`thm:haarmain`) — for any
  compact subgroup `U ≤ U(2^n)` containing the `n`-qubit Clifford group and its normalized Haar
  probability measure `μ`, every measurable splitting attack achieves winning probability at most
  `1/2 + (1/2) √(2^n / (4^n - 1))`.
* `Papers.arxiv_2607_21811.full_unitary_haar_unclonable_security`: specialization of
  Theorem 7.2 to the entire unitary group `U(2^n)`.
-/

public section

namespace Papers.arxiv_2607_21811

open Matrix Cslib.BitString Cslib.Quantum MeasureTheory
open scoped ComplexOrder Kronecker

/-! ### The `n`-Qubit Clifford Group and Transitivity on Non-Identity Paulis -/

section CliffordGroup

/-- The `n`-qubit Clifford group: the subgroup of `U(2^n)` whose conjugation maps every
phase-free Hermitian Pauli `P_v` to `± P_w` (equivalently, the normalizer of the `n`-qubit
Pauli group `{i^k P_v}`). -/
def cliffordSubgroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := { U | ∀ v : PauliLabel n, ∃ (s : Bool) (w : PauliLabel n),
    (U : Matrix _ _ ℂ) * pauliOp v * (U : Matrix _ _ ℂ)ᴴ = (signVal s : ℂ) • pauliOp w }
  one_mem' v := ⟨false, v, by simp [signVal_false]⟩
  mul_mem' {U V} hU hV v := by
    rcases hV v with ⟨s₁, w, hVw⟩
    rcases hU w with ⟨s₂, u, hUu⟩
    refine ⟨s₁ ^^ s₂, u, ?_⟩
    have hmul : ((U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = U.1 * V.1 := rfl
    rw [hmul, Matrix.conjTranspose_mul]
    calc U.1 * V.1 * pauliOp v * (V.1ᴴ * U.1ᴴ)
        = U.1 * (V.1 * pauliOp v * V.1ᴴ) * U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * ((signVal s₁ : ℂ) • pauliOp w) * U.1ᴴ := by rw [hVw]
      _ = (signVal s₁ : ℂ) • (U.1 * pauliOp w * U.1ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (signVal s₁ : ℂ) • ((signVal s₂ : ℂ) • pauliOp u) := by rw [hUu]
      _ = (signVal (s₁ ^^ s₂) : ℂ) • pauliOp u := by
          rw [smul_smul, signVal_xor]; push_cast; rfl
  inv_mem' {U} hU := by
    -- The induced map f : PauliLabel n → PauliLabel n is injective by Pauli trace orthogonality.
    classical
    let f : PauliLabel n → PauliLabel n := fun v => (hU v).choose_spec.choose
    have hf_spec : ∀ v, U.1 * pauliOp v * U.1ᴴ =
        (signVal (hU v).choose : ℂ) • pauliOp (f v) :=
      fun v => (hU v).choose_spec.choose_spec
    have hU_left : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hU_right : U.1 * U.1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hf_inj : Function.Injective f := by
      intro v₁ v₂ heq
      by_contra hne
      have hprod : (U : Matrix _ _ ℂ) * (pauliOp v₁ * pauliOp v₂) * (U : Matrix _ _ ℂ)ᴴ =
          ((signVal (hU v₁).choose : ℂ) * (signVal (hU v₂).choose : ℂ)) • 1 := by
        calc (U : Matrix _ _ ℂ) * (pauliOp v₁ * pauliOp v₂) * (U : Matrix _ _ ℂ)ᴴ
            = ((U : Matrix _ _ ℂ) * pauliOp v₁ * (U : Matrix _ _ ℂ)ᴴ) *
                ((U : Matrix _ _ ℂ) * pauliOp v₂ * (U : Matrix _ _ ℂ)ᴴ) := by
              calc _ = (U : Matrix _ _ ℂ) * pauliOp v₁ * 1 * pauliOp v₂ * (U : Matrix _ _ ℂ)ᴴ := by
                    simp only [Matrix.mul_one, Matrix.mul_assoc]
                _ = (U : Matrix _ _ ℂ) * pauliOp v₁ * ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) *
                      pauliOp v₂ * (U : Matrix _ _ ℂ)ᴴ := by rw [hU_left]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = ((signVal (hU v₁).choose : ℂ) • pauliOp (f v₁)) *
                ((signVal (hU v₂).choose : ℂ) • pauliOp (f v₂)) :=
              congrArg₂ (· * ·) (hf_spec v₁) (hf_spec v₂)
          _ = ((signVal (hU v₁).choose : ℂ) * (signVal (hU v₂).choose : ℂ)) •
                (pauliOp (f v₁) * pauliOp (f v₂)) := smul_mul_smul_comm _ _ _ _
          _ = ((signVal (hU v₁).choose : ℂ) * (signVal (hU v₂).choose : ℂ)) • 1 := by
              rw [heq, pauliOp_mul_self]
      have htr_lhs : ((U : Matrix _ _ ℂ) * (pauliOp v₁ * pauliOp v₂) * (U : Matrix _ _ ℂ)ᴴ).trace =
          0 := by
        rw [Matrix.trace_mul_cycle, hU_left, Matrix.one_mul, trace_pauliOp_mul,
          ite_eq_right_iff.mpr (fun h => (hne h).elim)]
      have htr_rhs : (((signVal (hU v₁).choose : ℂ) * (signVal (hU v₂).choose : ℂ)) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace ≠ 0 := by
        rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        have hs1 : (signVal (hU v₁).choose : ℂ) ≠ 0 := by
          cases (hU v₁).choose <;> simp [signVal_false, signVal_true]
        have hs2 : (signVal (hU v₂).choose : ℂ) ≠ 0 := by
          cases (hU v₂).choose <;> simp [signVal_false, signVal_true]
        exact mul_ne_zero (mul_ne_zero hs1 hs2) (by norm_cast; positivity)
      exact htr_rhs (hprod ▸ htr_lhs)
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    intro w
    rcases hf_surj w with ⟨v, hv⟩
    refine ⟨(hU v).choose, v, ?_⟩
    have hinv_val : ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = U.1ᴴ := by
      change star U.1 = U.1ᴴ
      exact Matrix.star_eq_conjTranspose U.1
    have hs_sq : (signVal (hU v).choose : ℂ) * (signVal (hU v).choose : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (hU v).choose
    rw [hinv_val, Matrix.conjTranspose_conjTranspose]
    have hstep := hf_spec v
    rw [hv] at hstep
    calc (U : Matrix _ _ ℂ)ᴴ * pauliOp w * (U : Matrix _ _ ℂ)
        = (signVal (hU v).choose : ℂ) •
            ((U : Matrix _ _ ℂ)ᴴ * ((signVal (hU v).choose : ℂ) • pauliOp w) *
              (U : Matrix _ _ ℂ)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs_sq, one_smul]
      _ = (signVal (hU v).choose : ℂ) •
            ((U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * pauliOp v * (U : Matrix _ _ ℂ)ᴴ) *
              (U : Matrix _ _ ℂ)) := by rw [← hstep]
      _ = (signVal (hU v).choose : ℂ) • pauliOp v := by
          calc (signVal (hU v).choose : ℂ) •
                ((U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * pauliOp v * (U : Matrix _ _ ℂ)ᴴ) *
                  (U : Matrix _ _ ℂ))
              = (signVal (hU v).choose : ℂ) •
                  (((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * pauliOp v *
                    ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ))) := by
                simp only [Matrix.mul_assoc]
            _ = (signVal (hU v).choose : ℂ) • pauliOp v := by
                rw [hU_left, Matrix.one_mul, Matrix.mul_one]

/-- Single-qubit phase gate `S = diag(1, i)`. -/
private def gateS : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.I else 1

private theorem gateS_mem_unitaryGroup : gateS ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [gateS, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Single-qubit `SH` gate mapping `Z ↦ Y` under conjugation. -/
private noncomputable def gateSH : Matrix Bool Bool ℂ :=
  gateS * Gate.hadamardMatrix

private theorem gateSH_mem_unitaryGroup : gateSH ∈ Matrix.unitaryGroup Bool ℂ :=
  Submonoid.mul_mem _ gateS_mem_unitaryGroup Gate.hadamardMatrix_mem_unitaryGroup

/-- Single-qubit Clifford predicate: conjugation preserves `{±I, ±X, ±Y, ±Z}`. -/
private def IsSingleQubitClifford (W : Matrix Bool Bool ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup Bool ℂ ∧
    ∀ x z : Bool, ∃ s x' z' : Bool,
      W * singleQubitPauli x z * Wᴴ = (signVal s : ℂ) • singleQubitPauli x' z'

private theorem isSingleQubitClifford_one : IsSingleQubitClifford 1 :=
  ⟨(1 : Matrix.unitaryGroup Bool ℂ).2, fun x z => ⟨false, x, z, by simp [signVal_false]⟩⟩

private theorem hadamard_conj_pauli (x z : Bool) :
    Gate.hadamardMatrix * singleQubitPauli x z * Gate.hadamardMatrixᴴ =
      (signVal (x && z) : ℂ) • singleQubitPauli z x := by
  have hsqrt2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    push_cast; rfl
  ext b c
  cases x <;> cases z <;> cases b <;> cases c <;>
    simp only [singleQubitPauli_false_false, singleQubitPauli_false_true,
      singleQubitPauli_true_false, singleQubitPauli_true_true,
      Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, pauliX_apply, pauliZ_apply, pauliY_apply,
      Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul, signVal_false, signVal_true,
      Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.star_def, map_mul, map_neg, map_one, Complex.conj_ofReal,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Bool.not_true,
      Bool.not_false] <;>
    ring_nf <;>
    (rw [hsqrt2]; ring)

private theorem isSingleQubitClifford_hadamard : IsSingleQubitClifford Gate.hadamardMatrix :=
  ⟨Gate.hadamardMatrix_mem_unitaryGroup, fun x z => ⟨x && z, z, x, hadamard_conj_pauli x z⟩⟩

private theorem gateS_conj_pauli (x z : Bool) :
    gateS * singleQubitPauli x z * gateSᴴ =
      (signVal (x && z) : ℂ) • singleQubitPauli x (x ^^ z) := by
  ext b c
  cases x <;> cases z <;> cases b <;> cases c <;>
    simp [gateS, singleQubitPauli_false_false, singleQubitPauli_false_true,
      singleQubitPauli_true_false, singleQubitPauli_true_true,
      pauliX_apply, pauliZ_apply, pauliY_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, signVal_false, signVal_true]

private theorem isSingleQubitClifford_gateSH : IsSingleQubitClifford gateSH := by
  refine ⟨gateSH_mem_unitaryGroup, fun x z => ?_⟩
  refine ⟨(x && z) ^^ (z && x), z, z ^^ x, ?_⟩
  rw [gateSH, Matrix.conjTranspose_mul]
  calc gateS * Gate.hadamardMatrix * singleQubitPauli x z * (Gate.hadamardMatrixᴴ * gateSᴴ)
      = gateS * (Gate.hadamardMatrix * singleQubitPauli x z * Gate.hadamardMatrixᴴ) * gateSᴴ := by
        simp only [Matrix.mul_assoc]
    _ = gateS * ((signVal (x && z) : ℂ) • singleQubitPauli z x) * gateSᴴ := by
        rw [hadamard_conj_pauli]
    _ = (signVal (x && z) : ℂ) • (gateS * singleQubitPauli z x * gateSᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = (signVal (x && z) : ℂ) • ((signVal (z && x) : ℂ) • singleQubitPauli z (z ^^ x)) := by
        rw [gateS_conj_pauli]
    _ = (signVal ((x && z) ^^ (z && x)) : ℂ) • singleQubitPauli z (z ^^ x) := by
        rw [smul_smul, signVal_xor]; push_cast; rfl

/-- Tensor product of `n` single-qubit matrices `W j : Matrix Bool Bool ℂ`. -/
private def tensorSingleQubit {n : ℕ} (W : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y y' => ∏ j : Fin n, W j (y j) (y' j)

private theorem tensorSingleQubit_mul {n : ℕ} (W₁ W₂ : Fin n → Matrix Bool Bool ℂ) :
    tensorSingleQubit W₁ * tensorSingleQubit W₂ = tensorSingleQubit (fun j => W₁ j * W₂ j) := by
  ext y y'
  rw [Matrix.mul_apply]
  simp only [tensorSingleQubit, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => W₁ j (y j) b * W₂ j b (y' j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]

private theorem tensorSingleQubit_conjTranspose {n : ℕ} (W : Fin n → Matrix Bool Bool ℂ) :
    (tensorSingleQubit W)ᴴ = tensorSingleQubit (fun j => (W j)ᴴ) := by
  ext y y'
  simp [tensorSingleQubit, Matrix.conjTranspose_apply, star_prod]

private theorem tensorSingleQubit_one (n : ℕ) :
    tensorSingleQubit (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y y'
  simp only [tensorSingleQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' => (h h').elim)]
    have hex : ∃ j : Fin n, y j ≠ y' j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem tensorSingleQubit_mem_clifford {n : ℕ} (W : Fin n → Matrix Bool Bool ℂ)
    (hW : ∀ j, IsSingleQubitClifford (W j)) :
    ∃ U ∈ cliffordSubgroup n, (U : Matrix _ _ ℂ) = tensorSingleQubit W := by
  have hunit : tensorSingleQubit W ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      tensorSingleQubit_conjTranspose, tensorSingleQubit_mul]
    have h1 : (fun j => W j * (W j)ᴴ) = fun _ => (1 : Matrix Bool Bool ℂ) :=
      funext fun j => by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hW j).1
    rw [h1, tensorSingleQubit_one]
  refine ⟨⟨tensorSingleQubit W, hunit⟩, ?_, rfl⟩
  intro v
  classical
  let s : Fin n → Bool := fun j => ((hW j).2 (v.1 j) (v.2 j)).choose
  let x' : Fin n → Bool := fun j => ((hW j).2 (v.1 j) (v.2 j)).choose_spec.choose
  let z' : Fin n → Bool := fun j => ((hW j).2 (v.1 j) (v.2 j)).choose_spec.choose_spec.choose
  have hspec : ∀ j, W j * singleQubitPauli (v.1 j) (v.2 j) * (W j)ᴴ =
      (signVal (s j) : ℂ) • singleQubitPauli (x' j) (z' j) :=
    fun j => ((hW j).2 (v.1 j) (v.2 j)).choose_spec.choose_spec.choose_spec
  refine ⟨∑ j : Fin n, s j, (x', z'), ?_⟩
  have hPv : pauliOp v = tensorSingleQubit (fun j => singleQubitPauli (v.1 j) (v.2 j)) := by
    ext y y'; exact pauliOp_apply_eq_prod v y y'
  have hPw : pauliOp (x', z') = tensorSingleQubit (fun j => singleQubitPauli (x' j) (z' j)) := by
    ext y y'; exact pauliOp_apply_eq_prod (x', z') y y'
  change tensorSingleQubit W * pauliOp v * (tensorSingleQubit W)ᴴ = _
  rw [hPv, hPw, tensorSingleQubit_conjTranspose, tensorSingleQubit_mul, tensorSingleQubit_mul]
  have hprod_sign : ∀ U : Finset (Fin n),
      ∏ j ∈ U, (signVal (s j) : ℂ) = (signVal (∑ j ∈ U, s j) : ℂ) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      change 1 = (signVal false : ℂ)
      simp [signVal_false]
    | @insert a U ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Bool.add_eq_xor, signVal_xor]
      push_cast
      rw [ih]
  ext y y'
  simp only [tensorSingleQubit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hcoord : ∀ j : Fin n,
      (W j * singleQubitPauli (v.1 j) (v.2 j) * (W j)ᴴ) (y j) (y' j) =
        (signVal (s j) : ℂ) * singleQubitPauli (x' j) (z' j) (y j) (y' j) := fun j => by
    rw [hspec j, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hcoord, Finset.prod_mul_distrib, hprod_sign Finset.univ]

/-- Permutation unitary `V_L |x⟩ = |L x⟩` for an `F_2`-linear involution `L` on `Fin n → Bool`. -/
private def permUnitary {n : ℕ} (L : (Fin n → Bool) → (Fin n → Bool)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x => if y = L x then 1 else 0

private theorem permUnitary_mem_clifford {n : ℕ}
    (L Lt : (Fin n → Bool) → (Fin n → Bool))
    (hL_add : ∀ a b, L (a + b) = L a + L b)
    (hL_invol : ∀ a, L (L a) = a)
    (hLt_adj : ∀ z a, z ⬝ᵥ L a = Lt z ⬝ᵥ a) :
    ∃ U ∈ cliffordSubgroup n, (U : Matrix _ _ ℂ) = permUnitary L := by
  have hHerm : (permUnitary L).IsHermitian := by
    ext y x
    simp only [permUnitary, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : x = L y ↔ y = L x := ⟨fun h => by rw [h, hL_invol], fun h => by rw [h, hL_invol]⟩
    by_cases h : x = L y
    · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
        ite_eq_left_iff.mpr (fun hn => (hn (hiff.mp h)).elim), star_one]
    · rw [ite_eq_right_iff.mpr (fun hy => (h hy).elim),
        ite_eq_right_iff.mpr (fun hy => (h (hiff.mpr hy)).elim), star_zero]
  have hSq : permUnitary L * permUnitary L = 1 := by
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (L x)]
    · by_cases h : y = x
      · subst h; simp [hL_invol]
      · have hne : y ≠ L (L x) := by rwa [hL_invol]
        simp [h, hne]
    · intro k _ hk
      have hne : k ≠ L x := hk
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hunit : permUnitary L ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    hHerm.mem_unitaryGroup_of_mul_self hSq
  refine ⟨⟨permUnitary L, hunit⟩, ?_, rfl⟩
  intro v
  -- Compute V_L * pauliString x z * V_Lᴴ = pauliString (L x) (Lt z).
  have hconj_str : permUnitary L * pauliString v.1 v.2 * (permUnitary L)ᴴ =
      pauliString (L v.1) (Lt v.2) := by
    rw [hHerm.eq]
    ext y y'
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (L y')]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (L y)]
      · rw [ite_eq_left_iff.mpr (fun h => (h (hL_invol y).symm).elim), one_mul]
        rw [pauliString_apply, pauliString_apply]
        have hcond : L y' = L y + v.1 ↔ y' = y + L v.1 := by
          constructor
          · intro h
            calc y' = L (L y') := (hL_invol y').symm
              _ = L (L y + v.1) := by rw [h]
              _ = L (L y) + L v.1 := hL_add _ _
              _ = y + L v.1 := by rw [hL_invol]
          · intro h
            rw [h, hL_add, hL_invol]
        by_cases hc : y' = y + L v.1
        · rw [ite_eq_left_iff.mpr (fun h => (h (hcond.mpr hc)).elim),
            ite_eq_left_iff.mpr (fun h => (h hc).elim), hLt_adj v.2 y']
        · rw [ite_eq_right_iff.mpr (fun h => (hc (hcond.mp h)).elim),
            ite_eq_right_iff.mpr (fun h => (hc h).elim)]
      · intro k _ hk
        have hne : y ≠ L k := fun h => hk (by rw [h, hL_invol])
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      have hne : k ≠ L y' := hk
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Relate the phases I^{w₁} and I^{w₂}: since L v.1 ⬝ᵥ Lt v.2 = v.1 ⬝ᵥ v.2, they differ by ±1.
  have hdot_eq : L v.1 ⬝ᵥ Lt v.2 = v.1 ⬝ᵥ v.2 := by
    rw [dotProduct_comm, ← hLt_adj, hL_invol, dotProduct_comm]
  have hphase_ratio : ∃ s : Bool,
      Complex.I ^ overlapWeight v.1 v.2 =
        (signVal s : ℂ) * Complex.I ^ overlapWeight (L v.1) (Lt v.2) := by
    have heq_neg1 : (-1 : ℂ) ^ overlapWeight v.1 v.2 =
        (-1 : ℂ) ^ overlapWeight (L v.1) (Lt v.2) := by
      rw [neg_one_pow_overlapWeight, neg_one_pow_overlapWeight, hdot_eq]
    have hratio_sq : (Complex.I ^ overlapWeight v.1 v.2 *
        (Complex.I ^ overlapWeight (L v.1) (Lt v.2))⁻¹) ^ 2 = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, pow_mul, pow_mul,
        Complex.I_sq, heq_neg1]
      exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
    rcases sq_eq_one_iff.mp hratio_sq with h1 | hm1
    · refine ⟨false, ?_⟩
      rw [signVal_false, Complex.ofReal_one, one_mul]
      exact eq_of_mul_inv_eq_one h1
    · refine ⟨true, ?_⟩
      rw [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      have hne : Complex.I ^ overlapWeight (L v.1) (Lt v.2) ≠ 0 :=
        pow_ne_zero _ Complex.I_ne_zero
      calc Complex.I ^ overlapWeight v.1 v.2
          = (Complex.I ^ overlapWeight v.1 v.2 *
              (Complex.I ^ overlapWeight (L v.1) (Lt v.2))⁻¹) *
              Complex.I ^ overlapWeight (L v.1) (Lt v.2) := by
            rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
        _ = (-1) * Complex.I ^ overlapWeight (L v.1) (Lt v.2) := by rw [hm1]
        _ = -(Complex.I ^ overlapWeight (L v.1) (Lt v.2)) := by ring
  rcases hphase_ratio with ⟨s, hs⟩
  refine ⟨s, (L v.1, Lt v.2), ?_⟩
  change permUnitary L * pauliOp v * (permUnitary L)ᴴ = (signVal s : ℂ) • pauliOp (L v.1, Lt v.2)
  rw [pauliOp_eq_smul_pauliString, pauliOp_eq_smul_pauliString, Matrix.mul_smul, Matrix.smul_mul,
    hconj_str, smul_smul, ← hs]

/-- The reference single-qubit `Z ⊗ I^{⊗ (n-1)}` operator on `n ≥ 1` qubits. -/
noncomputable def pauliZ0 {n : ℕ} (hn : 1 ≤ n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliOp (0, Pi.single ⟨0, hn⟩ true)

/-- **Clifford transitivity (Section 7, Lemma 7.1 proof)**: for every `n ≥ 1` and every
non-identity Pauli label `θ ∈ Θ_n`, there exists an `n`-qubit Clifford unitary `U_θ` such that
`U_θ (Z ⊗ I_{d/2}) U_θ* = P_θ`. -/
theorem exists_clifford_conj_pauliZ0_eq {n : ℕ} (hn : 1 ≤ n) (θ : NonIdPauliLabel n) :
    ∃ U ∈ cliffordSubgroup n,
      (U : Matrix _ _ ℂ) * pauliZ0 hn * (U : Matrix _ _ ℂ)ᴴ = pauliOp θ.1 := by
  classical
  let S : Finset (Fin n) := pauliSupport θ.1
  have hS : S.Nonempty := pauliSupport_nonempty θ
  rcases hS with ⟨j0, hj0⟩
  let i0 : Fin n := ⟨0, hn⟩
  -- Step 1: Single-qubit Clifford layer W₁ mapping ⊗_{j ∈ S} Z_j ↦ P_θ.
  let W₁ : Fin n → Matrix Bool Bool ℂ := fun j =>
    match θ.1.1 j, θ.1.2 j with
    | false, false => 1
    | false, true => 1
    | true, false => Gate.hadamardMatrix
    | true, true => gateSH
  have hW₁_cliff : ∀ j, IsSingleQubitClifford (W₁ j) := fun j => by
    dsimp only [W₁]
    cases θ.1.1 j <;> cases θ.1.2 j
    · exact isSingleQubitClifford_one
    · exact isSingleQubitClifford_one
    · exact isSingleQubitClifford_hadamard
    · exact isSingleQubitClifford_gateSH
  rcases tensorSingleQubit_mem_clifford W₁ hW₁_cliff with ⟨U₁, hU₁_mem, hU₁_val⟩
  let zS : Fin n → Bool := fun j => decide (j ∈ S)
  have hU₁_conj : (U₁ : Matrix _ _ ℂ) * pauliOp (0, zS) * (U₁ : Matrix _ _ ℂ)ᴴ = pauliOp θ.1 := by
    rw [hU₁_val]
    have hP0 : pauliOp (0, zS) = tensorSingleQubit (fun j => singleQubitPauli false (zS j)) := by
      ext y y'; exact pauliOp_apply_eq_prod (0, zS) y y'
    have hPθ : pauliOp θ.1 =
        tensorSingleQubit (fun j => singleQubitPauli (θ.1.1 j) (θ.1.2 j)) := by
      ext y y'; exact pauliOp_apply_eq_prod θ.1 y y'
    rw [hP0, hPθ, tensorSingleQubit_conjTranspose, tensorSingleQubit_mul, tensorSingleQubit_mul]
    congr 1
    funext j
    by_cases hj : j ∈ S
    · have hzSj : zS j = true := decide_eq_true hj
      rw [hzSj]
      rw [show j ∈ S ↔ θ.1.1 j = true ∨ θ.1.2 j = true from mem_pauliSupport] at hj
      dsimp only [W₁]
      cases hx : θ.1.1 j <;> cases hz : θ.1.2 j
      · simp [hx, hz] at hj
      · simp
      · simpa [signVal_false] using hadamard_conj_pauli false true
      · rw [gateSH, Matrix.conjTranspose_mul]
        calc gateS * Gate.hadamardMatrix * singleQubitPauli false true *
              (Gate.hadamardMatrixᴴ * gateSᴴ)
            = gateS * (Gate.hadamardMatrix * singleQubitPauli false true *
                Gate.hadamardMatrixᴴ) * gateSᴴ := by simp only [Matrix.mul_assoc]
          _ = gateS * singleQubitPauli true false * gateSᴴ := by
              rw [hadamard_conj_pauli]; simp [signVal_false]
          _ = singleQubitPauli true true := by
              rw [gateS_conj_pauli]; simp [signVal_false]
    · have hzSj : zS j = false := decide_eq_false hj
      rw [hzSj]
      rw [show j ∈ S ↔ θ.1.1 j = true ∨ θ.1.2 j = true from mem_pauliSupport, not_or] at hj
      have hx : θ.1.1 j = false := by
        cases h : θ.1.1 j with
        | false => rfl
        | true => exact (hj.1 h).elim
      have hz : θ.1.2 j = false := by
        cases h : θ.1.2 j with
        | false => rfl
        | true => exact (hj.2 h).elim
      simp [W₁, hx, hz]
  -- Step 2: CNOT-ladder permutation unitary V_L mapping Z_{j0} ↦ ⊗_{j ∈ S} Z_j.
  let L : (Fin n → Bool) → (Fin n → Bool) := fun b k =>
    if k = j0 then ∑ j ∈ S, b j else b k
  let Lt : (Fin n → Bool) → (Fin n → Bool) := fun z j =>
    if j ∈ S ∧ j ≠ j0 then z j + z j0 else z j
  have hL_add : ∀ a b, L (a + b) = L a + L b := by
    intro a b; ext k
    by_cases hk : k = j0
    · simp [L, hk, Finset.sum_add_distrib]
    · simp [L, hk]
  have hL_invol : ∀ a, L (L a) = a := by
    intro a; ext k
    by_cases hk : k = j0
    · rw [hk]
      simp only [L, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hj0]
      simp only [↓reduceIte]
      have hrest : ∑ j ∈ S.erase j0, (if j = j0 then ∑ i ∈ S, a i else a j) =
          ∑ j ∈ S.erase j0, a j :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hrest, ← Finset.add_sum_erase _ _ hj0, add_assoc]
      have hcancel : ∀ x : Bool, x + x = false := Bool.xor_self
      rw [hcancel]
      exact add_zero (a j0)
    · simp [L, hk]
  have hLt_adj : ∀ z a, z ⬝ᵥ L a = Lt z ⬝ᵥ a := by
    intro z a
    simp only [dotProduct, L, Lt]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    simp only [↓reduceIte, ne_eq, not_true_eq_false, and_false, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ hj0, add_assoc]
    congr 1
    have hsplit : ∑ k ∈ Finset.univ.erase j0, z k * (if k = j0 then ∑ j ∈ S, a j else a k) =
        ∑ k ∈ Finset.univ.erase j0, z k * a k :=
      Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    rw [hsplit]
    have hSsub : S.erase j0 ⊆ Finset.univ.erase j0 :=
      Finset.erase_subset_erase j0 (Finset.subset_univ S)
    rw [← Finset.sum_sdiff hSsub, ← Finset.sum_sdiff hSsub]
    have houter : ∑ k ∈ (Finset.univ.erase j0) \ (S.erase j0),
        (if k ∈ S ∧ k ≠ j0 then z k + z j0 else z k) * a k =
        ∑ k ∈ (Finset.univ.erase j0) \ (S.erase j0), z k * a k :=
      Finset.sum_congr rfl fun k hk => by
        have hnot : ¬ (k ∈ S ∧ k ≠ j0) := by
          rintro ⟨h1, h2⟩
          exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mpr ⟨h2, h1⟩)
        simp [hnot]
    have hinner : ∑ k ∈ S.erase j0,
        (if k ∈ S ∧ k ≠ j0 then z k + z j0 else z k) * a k =
        (∑ k ∈ S.erase j0, z k * a k) + ∑ k ∈ S.erase j0, z j0 * a k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : k ∈ S ∧ k ≠ j0 := ⟨Finset.mem_of_mem_erase hk, (Finset.mem_erase.mp hk).1⟩
      simp [h1, add_mul]
    rw [houter, hinner]
    abel
  rcases permUnitary_mem_clifford L Lt hL_add hL_invol hLt_adj with ⟨U₂, hU₂_mem, hU₂_val⟩
  have hLt_single : Lt (Pi.single j0 true) = zS := by
    ext j
    by_cases hj : j ∈ S
    · by_cases hjj0 : j = j0
      · subst hjj0; simp [Lt, zS, hj]
      · simp [Lt, zS, hj, hjj0]
    · have hne : j ≠ j0 := fun h => hj (h ▸ hj0)
      simp [Lt, zS, hj, Pi.single_eq_of_ne hne]
      rfl
  have hU₂_conj : (U₂ : Matrix _ _ ℂ) * pauliOp (0, Pi.single j0 true) * (U₂ : Matrix _ _ ℂ)ᴴ =
      pauliOp (0, zS) := by
    rw [hU₂_val, pauliOp_zero_left, pauliOp_zero_left, ← hLt_single]
    have hHerm2 : (permUnitary L).IsHermitian := by
      ext y x
      simp only [permUnitary, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hiff : x = L y ↔ y = L x := ⟨fun h => by rw [h, hL_invol], fun h => by rw [h, hL_invol]⟩
      by_cases h : x = L y
      · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          ite_eq_left_iff.mpr (fun hn => (hn (hiff.mp h)).elim), star_one]
      · rw [ite_eq_right_iff.mpr (fun hy => (h hy).elim),
          ite_eq_right_iff.mpr (fun hy => (h (hiff.mpr hy)).elim), star_zero]
    rw [hHerm2.eq]
    ext y y'
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (L y')]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (L y)]
      · rw [ite_eq_left_iff.mpr (fun h => (h (hL_invol y).symm).elim), one_mul]
        rw [pauliZPow_apply, pauliZPow_apply, hLt_adj]
        have heq_iff : L y = L y' ↔ y = y' :=
          ⟨fun h => by rw [← hL_invol y, h, hL_invol], fun h => by rw [h]⟩
        by_cases hy : y = y'
        · rw [ite_eq_left_iff.mpr (fun h => (h (heq_iff.mpr hy)).elim),
            ite_eq_left_iff.mpr (fun h => (h hy).elim)]
        · rw [ite_eq_right_iff.mpr (fun h => (hy (heq_iff.mp h)).elim),
            ite_eq_right_iff.mpr (fun h => (hy h).elim)]
      · intro k _ hk; simp [show y ≠ L k from fun h => hk (by rw [h, hL_invol])]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 3: Qubit-swap permutation unitary V_swap mapping Z_{i0} ↦ Z_{j0}.
  let π : Equiv.Perm (Fin n) := Equiv.swap i0 j0
  let Lswap : (Fin n → Bool) → (Fin n → Bool) := fun b k => b (π k)
  have hSwap_add : ∀ a b, Lswap (a + b) = Lswap a + Lswap b := fun _ _ => rfl
  have hSwap_invol : ∀ a, Lswap (Lswap a) = a := fun a => funext fun k => by
    simp [Lswap, π, Equiv.swap_apply_self]
  have hSwap_adj : ∀ z a, z ⬝ᵥ Lswap a = Lswap z ⬝ᵥ a := fun z a => by
    simp only [dotProduct, Lswap]
    refine Fintype.sum_equiv π _ _ fun k => ?_
    simp [π, Equiv.swap_apply_self]
  rcases permUnitary_mem_clifford Lswap Lswap hSwap_add hSwap_invol hSwap_adj with
    ⟨U₃, hU₃_mem, hU₃_val⟩
  have hSwap_single : Lswap (Pi.single i0 true) = Pi.single j0 true := by
    ext k
    simp only [Lswap, π]
    by_cases hk : k = j0
    · subst hk; simp
    · have hne : Equiv.swap i0 j0 k ≠ i0 := by
        intro h
        have := congrArg (Equiv.swap i0 j0) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hk this
      simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  have hU₃_conj : (U₃ : Matrix _ _ ℂ) * pauliZ0 hn * (U₃ : Matrix _ _ ℂ)ᴴ =
      pauliOp (0, Pi.single j0 true) := by
    rw [pauliZ0, hU₃_val, pauliOp_zero_left, pauliOp_zero_left, ← hSwap_single]
    have hHerm3 : (permUnitary Lswap).IsHermitian := by
      ext y x
      simp only [permUnitary, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hiff : x = Lswap y ↔ y = Lswap x :=
        ⟨fun h => by rw [h, hSwap_invol], fun h => by rw [h, hSwap_invol]⟩
      by_cases h : x = Lswap y
      · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          ite_eq_left_iff.mpr (fun hn => (hn (hiff.mp h)).elim), star_one]
      · rw [ite_eq_right_iff.mpr (fun hy => (h hy).elim),
          ite_eq_right_iff.mpr (fun hy => (h (hiff.mpr hy)).elim), star_zero]
    rw [hHerm3.eq]
    ext y y'
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (Lswap y')]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (Lswap y)]
      · rw [ite_eq_left_iff.mpr (fun h => (h (hSwap_invol y).symm).elim), one_mul]
        rw [pauliZPow_apply, pauliZPow_apply, hSwap_adj]
        have heq_iff : Lswap y = Lswap y' ↔ y = y' :=
          ⟨fun h => by rw [← hSwap_invol y, h, hSwap_invol], fun h => by rw [h]⟩
        by_cases hy : y = y'
        · rw [ite_eq_left_iff.mpr (fun h => (h (heq_iff.mpr hy)).elim),
            ite_eq_left_iff.mpr (fun h => (h hy).elim)]
        · rw [ite_eq_right_iff.mpr (fun h => (hy (heq_iff.mp h)).elim),
            ite_eq_right_iff.mpr (fun h => (hy h).elim)]
      · intro k _ hk; simp [show y ≠ Lswap k from fun h => hk (by rw [h, hSwap_invol])]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Combine U = U₁ * U₂ * U₃ ∈ cliffordSubgroup n.
  refine ⟨U₁ * U₂ * U₃, (cliffordSubgroup n).mul_mem
    ((cliffordSubgroup n).mul_mem hU₁_mem hU₂_mem) hU₃_mem, ?_⟩
  have hmul : ((U₁ * U₂ * U₃ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = U₁.1 * U₂.1 * U₃.1 := rfl
  rw [hmul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc U₁.1 * U₂.1 * U₃.1 * pauliZ0 hn * (U₃.1ᴴ * (U₂.1ᴴ * U₁.1ᴴ))
      = U₁.1 * (U₂.1 * (U₃.1 * pauliZ0 hn * U₃.1ᴴ) * U₂.1ᴴ) * U₁.1ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U₁.1 * (U₂.1 * pauliOp (0, Pi.single j0 true) * U₂.1ᴴ) * U₁.1ᴴ := by rw [hU₃_conj]
    _ = U₁.1 * pauliOp (0, zS) * U₁.1ᴴ := by rw [hU₂_conj]
    _ = pauliOp θ.1 := hU₁_conj

end CliffordGroup

/-! ### Construction 2 (Haar Scheme), Lemma 7.1, and Theorem 7.2 -/

section HaarScheme

/-- Computational-basis projector `|a⟩⟨a| ⊗ I_{d/2}` on the first qubit (`n ≥ 1`). -/
def firstQubitProj {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => if x ⟨0, hn⟩ = a then 1 else 0

/-- Identity `|a⟩⟨a| ⊗ I_{d/2} = (I + (-1)^a Z_0) / 2`. -/
theorem firstQubitProj_eq_half_one_add_pauliZ0 {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    firstQubitProj hn a = (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • pauliZ0 hn) := by
  ext x y
  simp only [firstQubitProj, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul, pauliZ0, pauliOp_zero_left, pauliZPow_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hdot : Pi.single (⟨0, hn⟩ : Fin n) true ⬝ᵥ x = x ⟨0, hn⟩ := by
      rw [dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [Bool.mul_eq_and]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdot]
    cases ha : a <;> cases hx : x ⟨0, hn⟩ <;>
      simp [signVal_false, signVal_true] <;> norm_num
  · simp [hxy]

/-- Encryption state of Construction 2 (`con:haar`):
`ρ_{U, a} = U (|a⟩⟨a| ⊗ (2/d) I_{d/2}) U*`. -/
noncomputable def haarEncState {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (a : Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  U.1 * ((2 / (2 ^ n : ℂ)) • firstQubitProj hn a) * U.1ᴴ

private theorem firstQubitProj_posSemidef {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    (firstQubitProj hn a).PosSemidef := by
  have hmul : (firstQubitProj hn a)ᴴ * firstQubitProj hn a = firstQubitProj hn a := by
    ext x y
    have hH : (firstQubitProj hn a)ᴴ = firstQubitProj hn a := by
      ext i j
      simp only [firstQubitProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : j = i
      · subst h; by_cases hx : j ⟨0, hn⟩ = a <;> simp [hx]
      · simp [h, Ne.symm h]
    rw [hH]
    simp only [firstQubitProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : x ⟨0, hn⟩ = a <;> simp [hx]
    · simp [hxy]
  rw [← hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Decryption POVM of Construction 2 (`con:haar`): apply `U*` and measure the first qubit in
the standard basis (effect `U (|a⟩⟨a| ⊗ I_{d/2}) U*`). -/
noncomputable def haarDecPOVM {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : POVM Bool (Fin n → Bool) where
  effect a := U.1 * firstQubitProj hn a * U.1ᴴ
  posSemidef a := (firstQubitProj_posSemidef hn a).mul_mul_conjTranspose_same U.1
  sum_effect := by
    have hsum : ∑ a : Bool, firstQubitProj hn a = 1 := by
      ext x y
      simp only [Matrix.sum_apply, Fintype.sum_bool, firstQubitProj, Matrix.diagonal_apply,
        Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; cases x ⟨0, hn⟩ <;> simp
      · simp [hxy]
    have hU : U.1 * U.1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one, hU]

theorem haarEncState_eq_reflection {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (a : Bool) :
    haarEncState hn U a =
      ((2 ^ n : ℂ)⁻¹) •
        (1 + (signVal a : ℂ) • (U.1 * pauliZ0 hn * U.1ᴴ)) := by
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  rw [haarEncState, firstQubitProj_eq_half_one_add_pauliZ0, smul_smul,
    show (2 / (2 : ℂ) ^ n) * (2 : ℂ)⁻¹ = ((2 : ℂ) ^ n)⁻¹ by ring,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    hU, Matrix.mul_smul, Matrix.smul_mul]

theorem haarEncState_isDensityMatrix {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (a : Bool) :
    IsDensityMatrix (haarEncState hn U a) := by
  let θ₀ : NonIdPauliLabel n := ⟨(0, Pi.single ⟨0, hn⟩ true), by
    intro h
    have := congrArg (fun p : PauliLabel n => p.2 ⟨0, hn⟩) h
    simp at this⟩
  have hbase_eq : (2 / (2 ^ n : ℂ)) • firstQubitProj hn a =
      (pauliReflectionEnsemble n).encState θ₀ a := by
    have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
    rw [ReflectionEnsemble.encState_eq_smul_eigenProj, hcard]
    congr 1
    rw [firstQubitProj_eq_half_one_add_pauliZ0]
    have h2 := (pauliReflectionEnsemble n).two_smul_eigenProj θ₀ a
    rw [pauliReflectionEnsemble_op] at h2
    calc (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • pauliZ0 hn)
        = (2 : ℂ)⁻¹ • ((2 : ℂ) • (pauliReflectionEnsemble n).eigenProj θ₀ a) := by
          rw [h2]; rfl
      _ = (pauliReflectionEnsemble n).eigenProj θ₀ a := by rw [smul_smul]; norm_num
  have hbase : IsDensityMatrix ((2 / (2 ^ n : ℂ)) • firstQubitProj hn a) := by
    rw [hbase_eq]
    exact (pauliReflectionEnsemble n).isDensityMatrix_encState θ₀ a
  exact hbase.conj_unitary U.2

theorem haarScheme_perfectlyCorrect {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (a : Bool) :
    (haarDecPOVM hn U).densityProb (haarEncState hn U a) a = 1 := by
  change ((U.1 * firstQubitProj hn a * U.1ᴴ) * haarEncState hn U a).trace.re = 1
  rw [haarEncState]
  have hU_left : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hproj2 : firstQubitProj hn a * firstQubitProj hn a = firstQubitProj hn a := by
    ext x y
    simp only [firstQubitProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : x ⟨0, hn⟩ = a <;> simp [hx]
    · simp [hxy]
  have hmul : (U.1 * firstQubitProj hn a * U.1ᴴ) *
      (U.1 * ((2 / (2 ^ n : ℂ)) • firstQubitProj hn a) * U.1ᴴ) =
      haarEncState hn U a := by
    rw [haarEncState]
    calc _ = U.1 * firstQubitProj hn a * (U.1ᴴ * U.1) *
            ((2 / (2 ^ n : ℂ)) • firstQubitProj hn a) * U.1ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U.1 * ((2 / (2 ^ n : ℂ)) • (firstQubitProj hn a * firstQubitProj hn a)) * U.1ᴴ := by
          rw [hU_left, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_smul]
      _ = _ := by rw [hproj2]
  rw [hmul, (haarEncState_isDensityMatrix hn U a).trace_eq_one, Complex.one_re]

/-- **Lemma 7.1**: For every Pauli key `θ ∈ Θ_n`, there exists an `n`-qubit Clifford unitary
`U_θ` such that the encryption states and decryption POVM of Construction 2 at `U_θ` are
identical to those of Construction 1 (Pauli instantiation) at `θ`. -/
theorem pauli_eq_haar_of_clifford {n : ℕ} (hn : 1 ≤ n) (θ : NonIdPauliLabel n) :
    ∃ U ∈ cliffordSubgroup n,
      (∀ a : Bool, haarEncState hn U a = (pauliReflectionEnsemble n).encState θ a) ∧
      haarDecPOVM hn U = (pauliReflectionEnsemble n).decPOVM θ := by
  rcases exists_clifford_conj_pauliZ0_eq hn θ with ⟨U, hU_mem, hU_conj⟩
  have heig : ∀ a : Bool,
      U.1 * firstQubitProj hn a * U.1ᴴ = (pauliReflectionEnsemble n).eigenProj θ a := by
    intro a
    have h2 := (pauliReflectionEnsemble n).two_smul_eigenProj θ a
    rw [pauliReflectionEnsemble_op] at h2
    have hU : U.1 * U.1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    rw [firstQubitProj_eq_half_one_add_pauliZ0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul,
      Matrix.smul_mul, hU_conj, ← h2, smul_smul]
    norm_num
  refine ⟨U, hU_mem, fun a => ?_, ?_⟩
  · rw [haarEncState, Matrix.mul_smul, Matrix.smul_mul, heig a,
      ReflectionEnsemble.encState_eq_smul_eigenProj]
    have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
    rw [hcard]
  · ext a i j
    change (U.1 * firstQubitProj hn a * U.1ᴴ) i j =
      ((pauliReflectionEnsemble n).decPOVM θ).effect a i j
    rw [heig a, ReflectionEnsemble.decPOVM_effect]

/-- Key-conditional winning probability of a splitting attack `(Φ, D^B, D^C)` against
Construction 2 at key `U ∈ G`. -/
noncomputable def haarCloningWinProbAt {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ)}
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (cloner : QuantumChannel (Fin n → Bool) (ιB × ιC))
    (bob : G → POVM Bool ιB) (charlie : G → POVM Bool ιC) (U : G) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ a : Bool,
    (((bob U).effect a ⊗ₖ (charlie U).effect a) *
      cloner.toLinearMap (haarEncState hn U.1 a)).trace.re

/-- Key-conditional winning probability lies in `[0, 1]`. -/
private theorem haarCloningWinProbAt_mem_Icc {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ)}
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (cloner : QuantumChannel (Fin n → Bool) (ιB × ιC))
    (bob : G → POVM Bool ιB) (charlie : G → POVM Bool ιC) (U : G) :
    0 ≤ haarCloningWinProbAt hn cloner bob charlie U ∧
      haarCloningWinProbAt hn cloner bob charlie U ≤ 1 := by
  have hterm : ∀ a : Bool,
      0 ≤ (((bob U).effect a ⊗ₖ (charlie U).effect a) *
        cloner.toLinearMap (haarEncState hn U.1 a)).trace.re ∧
      (((bob U).effect a ⊗ₖ (charlie U).effect a) *
        cloner.toLinearMap (haarEncState hn U.1 a)).trace.re ≤ 1 := by
    intro a
    have hdm := cloner.isDensityMatrix_apply (haarEncState_isDensityMatrix hn U.1 a)
    have hprod_prob : (((bob U).effect a ⊗ₖ (charlie U).effect a) *
        cloner.toLinearMap (haarEncState hn U.1 a)).trace.re =
        ((bob U).kronecker (charlie U)).densityProb
          (cloner.toLinearMap (haarEncState hn U.1 a)) (a, a) := rfl
    rw [hprod_prob]
    refine ⟨((bob U).kronecker (charlie U)).densityProb_nonneg hdm.posSemidef (a, a), ?_⟩
    have hsum := ((bob U).kronecker (charlie U)).sum_densityProb
      (cloner.toLinearMap (haarEncState hn U.1 a))
    rw [hdm.trace_eq_one, Complex.one_re] at hsum
    have hle : ((bob U).kronecker (charlie U)).densityProb
          (cloner.toLinearMap (haarEncState hn U.1 a)) (a, a) ≤
        ∑ p : Bool × Bool, ((bob U).kronecker (charlie U)).densityProb
          (cloner.toLinearMap (haarEncState hn U.1 a)) p :=
      Finset.single_le_sum (fun p _ =>
        ((bob U).kronecker (charlie U)).densityProb_nonneg hdm.posSemidef p) (Finset.mem_univ _)
    linarith
  rw [haarCloningWinProbAt, Fintype.sum_bool]
  constructor
  · linarith [(hterm true).1, (hterm false).1]
  · linarith [(hterm true).2, (hterm false).2]

/-- Haar-averaged cloning winning probability of `(Φ, D^B, D^C)` against Construction 2
instantiated with a compact subgroup `G ≤ U(2^n)` and normalized Haar measure `μ`. -/
noncomputable def haarCloningWinProb {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ)}
    [MeasurableSpace G] (μ : Measure G)
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (cloner : QuantumChannel (Fin n → Bool) (ιB × ιC))
    (bob : G → POVM Bool ιB) (charlie : G → POVM Bool ιC) : ℝ :=
  ∫ U : G, haarCloningWinProbAt hn cloner bob charlie U ∂μ

theorem haarCloningWinProbAt_eq_half_sum_densityProb {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ)}
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (cloner : QuantumChannel (Fin n → Bool) (ιB × ιC))
    (bob : G → POVM Bool ιB) (charlie : G → POVM Bool ιC) (U : G) :
    haarCloningWinProbAt hn cloner bob charlie U =
      (2 : ℝ)⁻¹ * ∑ a : Bool,
        ((bob U).kronecker (charlie U)).densityProb
          (cloner.toLinearMap (haarEncState hn U.1 a)) (a, a) := by
  rfl

theorem haarCloningWinProb_eq_const {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ)}
    [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (cloner : QuantumChannel (Fin n → Bool) (ιB × ιC))
    (bob : G → POVM Bool ιB) (charlie : G → POVM Bool ιC) {c : ℝ}
    (hc : ∀ U : G, haarCloningWinProbAt hn cloner bob charlie U = c) :
    haarCloningWinProb hn μ cloner bob charlie = c := by
  rw [haarCloningWinProb]
  simp_rw [hc]
  simp [integral_const]

/-- **Theorem 7.2 (`thm:haarmain`)**: Let `G` be any compact subgroup of the `2^n`-dimensional
unitary group containing the `n`-qubit Clifford group (`n ≥ 1`), equipped with its normalized
Haar probability measure `μ`. Then every measurable splitting attack against Construction 2
achieves joint cloning success probability at most `1/2 + (1/2) √(2^n / (4^n - 1))`. -/
theorem haar_unclonable_security {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ))
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (hClifford : cliffordSubgroup n ≤ G)
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (cloner : QuantumChannel (Fin n → Bool) (ιB × ιC))
    (bob : G → POVM Bool ιB) (charlie : G → POVM Bool ιC)
    (hmeas : AEStronglyMeasurable (haarCloningWinProbAt hn cloner bob charlie) μ) :
    haarCloningWinProb hn μ cloner bob charlie ≤
      (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) := by
  classical
  have _ : Nonempty (NonIdPauliLabel n) := nonempty_nonIdPauliLabel hn
  have _ : μ.IsMulRightInvariant :=
    MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  -- Pick U_θ ∈ cliffordSubgroup n ≤ G for each θ ∈ Θ_n via Lemma 7.1.
  let Uθ : NonIdPauliLabel n → G := fun θ =>
    ⟨(pauli_eq_haar_of_clifford hn θ).choose,
      hClifford (pauli_eq_haar_of_clifford hn θ).choose_spec.1⟩
  have hUθ_enc : ∀ θ a,
      haarEncState hn (Uθ θ).1 a = (pauliReflectionEnsemble n).encState θ a :=
    fun θ => (pauli_eq_haar_of_clifford hn θ).choose_spec.2.1
  -- Boundedness + measurability give integrability of U ↦ w(U) and its right translates.
  have hint : Integrable (haarCloningWinProbAt hn cloner bob charlie) μ := by
    refine Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun U => ?_)
    have hIcc := haarCloningWinProbAt_mem_Icc hn cloner bob charlie U
    rw [Real.norm_of_nonneg hIcc.1]
    exact hIcc.2
  have hint_shift : ∀ θ : NonIdPauliLabel n,
      Integrable (fun U : G => haarCloningWinProbAt hn cloner bob charlie (U * Uθ θ)) μ := by
    intro θ
    exact hint.comp_mul_right (Uθ θ)
  -- Pointwise bound: for every fixed U ∈ G, averaging w(U * U_θ) over θ ∈ Θ_n equals the
  -- winning probability of a valid Pauli splitting attack, hence ≤ 1/2 + (1/2)√(2^n/(4^n-1)).
  have hpointwise : ∀ U : G,
      (Fintype.card (NonIdPauliLabel n) : ℝ)⁻¹ *
        ∑ θ : NonIdPauliLabel n, haarCloningWinProbAt hn cloner bob charlie (U * Uθ θ) ≤
      (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) := by
    intro U
    let atkU : SplittingAttack (NonIdPauliLabel n) (Fin n → Bool) ιB ιC :=
      { cloner := cloner.comp (QuantumChannel.ofUnitary U.1.1 U.1.2)
        bob := fun θ => bob (U * Uθ θ)
        charlie := fun θ => charlie (U * Uθ θ) }
    have hwin_eq : cloningWinProb (pauliReflectionEnsemble n).encState atkU =
        (Fintype.card (NonIdPauliLabel n) : ℝ)⁻¹ *
          ∑ θ : NonIdPauliLabel n, haarCloningWinProbAt hn cloner bob charlie (U * Uθ θ) := by
      rw [cloningWinProb_eq_sum_densityProb]
      simp_rw [haarCloningWinProbAt, ← Finset.mul_sum]
      rw [← mul_assoc]
      have hconst : (2 * (Fintype.card (NonIdPauliLabel n) : ℝ))⁻¹ =
          (Fintype.card (NonIdPauliLabel n) : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by ring
      rw [hconst]
      congr 1
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun a _ => ?_
      have hstate : (QuantumChannel.ofUnitary U.1.1 U.1.2).toLinearMap
          ((pauliReflectionEnsemble n).encState θ a) = haarEncState hn (U * Uθ θ).1 a := by
        rw [QuantumChannel.ofUnitary_apply, ← hUθ_enc θ a, haarEncState, haarEncState]
        have hmul : (U * Uθ θ).1.1 = U.1.1 * (Uθ θ).1.1 := rfl
        rw [hmul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      change (((bob (U * Uθ θ)).effect a ⊗ₖ (charlie (U * Uθ θ)).effect a) *
          (cloner.comp (QuantumChannel.ofUnitary U.1.1 U.1.2)).toLinearMap
            ((pauliReflectionEnsemble n).encState θ a)).trace.re = _
      rw [QuantumChannel.comp_apply, hstate]
    rw [← hwin_eq]
    exact pauli_unclonable_security hn atkU
  -- Average over θ ∈ Θ_n and use right-invariance of Haar probability measure μ.
  have hMpos : (0 : ℝ) < (Fintype.card (NonIdPauliLabel n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have havg_int : haarCloningWinProb hn μ cloner bob charlie =
      ∫ U : G, ((Fintype.card (NonIdPauliLabel n) : ℝ)⁻¹ *
        ∑ θ : NonIdPauliLabel n, haarCloningWinProbAt hn cloner bob charlie (U * Uθ θ)) ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ (fun θ _ => hint_shift θ)]
    have hshift_eq : ∀ θ : NonIdPauliLabel n,
        ∫ U : G, haarCloningWinProbAt hn cloner bob charlie (U * Uθ θ) ∂μ =
          haarCloningWinProb hn μ cloner bob charlie :=
      fun θ => MeasureTheory.integral_mul_right_eq_self (haarCloningWinProbAt hn cloner bob charlie)
        (Uθ θ)
    simp_rw [hshift_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hMpos.ne', one_mul]
  rw [havg_int]
  have hint_avg : Integrable (fun U : G => (Fintype.card (NonIdPauliLabel n) : ℝ)⁻¹ *
      ∑ θ : NonIdPauliLabel n, haarCloningWinProbAt hn cloner bob charlie (U * Uθ θ)) μ :=
    (integrable_finsetSum _ (fun θ _ => hint_shift θ)).const_mul _
  calc ∫ U : G, ((Fintype.card (NonIdPauliLabel n) : ℝ)⁻¹ *
          ∑ θ : NonIdPauliLabel n, haarCloningWinProbAt hn cloner bob charlie (U * Uθ θ)) ∂μ
      ≤ ∫ _U : G, ((1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1))) ∂μ :=
        integral_mono hint_avg (integrable_const _) hpointwise
    _ = (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) := by
        simp [integral_const]

/-- Normalized Haar probability measure on any compact subgroup `G ≤ U(2^n)`. -/
noncomputable def normalizedHaarMeasure {n : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ))
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

theorem isProbabilityMeasure_normalizedHaarMeasure {n : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ))
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (normalizedHaarMeasure G) := by
  constructor
  exact Measure.haarMeasure_self

theorem isHaarMeasure_normalizedHaarMeasure {n : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ))
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (normalizedHaarMeasure G).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- The full `n`-qubit unitary group `U(2^n)` viewed as the top subgroup `⊤ ≤ U(2^n)`. -/
abbrev fullUnitarySubgroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) := ⊤

/-- **Corollary of Theorem 7.2 (`thm:haarmain`)**: security of Construction 2 when `G = U(2^n)`
is the entire `2^n`-dimensional unitary group (`G = ⊤`). -/
theorem full_unitary_haar_unclonable_security {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (fullUnitarySubgroup n)] [BorelSpace (fullUnitarySubgroup n)]
    (μ : Measure (fullUnitarySubgroup n))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {ιB ιC : Type*} [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
    (cloner : QuantumChannel (Fin n → Bool) (ιB × ιC))
    (bob : fullUnitarySubgroup n → POVM Bool ιB)
    (charlie : fullUnitarySubgroup n → POVM Bool ιC)
    (hmeas : AEStronglyMeasurable (haarCloningWinProbAt hn cloner bob charlie) μ) :
    haarCloningWinProb hn μ cloner bob charlie ≤
      (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ n / ((4 : ℝ) ^ n - 1)) := by
  have _ : CompactSpace (fullUnitarySubgroup n) :=
    isCompact_iff_compactSpace.mp isCompact_univ
  exact haar_unclonable_security hn (fullUnitarySubgroup n) μ le_top cloner bob charlie hmeas

end HaarScheme

end Papers.arxiv_2607_21811
