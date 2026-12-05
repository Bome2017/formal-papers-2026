module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Pauli Operator Basis and Completeness Identity

This module formalizes Appendix B (`main.tex:434-468`) and the operator-basis completeness
machinery of Section 2 and Appendix C of `arXiv:2601.11040`:

## Main definitions
- `pauliY`, `singlePauli`, `bitDot`, `pauliWeyl`: single-qubit and $n$-qubit Weyl-Heisenberg
  Pauli operators built on `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
- `IsHermitianOperatorBasis`: general $d^2$-element Hermitian trace-orthogonal operator basis
  with distinguished identity element.
- `leftUnitaryMatrix`, `rightUnitaryMatrix`: the unitary matrices $U_L, U_R$ built from
  matrix elements of an operator basis in Schmidt bases.

## Main results
- `isHermitianOperatorBasis_pauliWeyl`: the $n$-qubit Pauli matrices form a Hermitian operator
  basis.
- `pauliWeyl_mulVec_ket`, `pauliWeyl_commute_rel`: computational-basis action and commutation
  relation, plus explicit 1-qubit counterexamples `pauliWeyl_one_action_phase_counterexample`
  and `pauliWeyl_one_product_phase_counterexample` clarifying `main.tex:462,466`.
- `IsHermitianOperatorBasis.leftUnitaryMatrix_mem_unitaryGroup`,
  `IsHermitianOperatorBasis.sum_inner_mul_inner_eq`, `isHermitian_inner_toEuclideanLin`:
  unitarity, Hermitian inner-product symmetry, and SWAP completeness identity.
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_11040

/-! ### Section 1: Single-qubit and n-qubit Pauli operators (Appendix B) -/

/-- The single-qubit Pauli matrix `Y = i X Z = [[0, -i], [i, 0]]` on `Bool`. -/
@[expose] def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ)

/-- Explicit entries of `pauliY`. -/
@[simp]
theorem pauliY_apply (a b : Bool) :
    pauliY a b = if a = !b then (if b then -Complex.I else Complex.I) else 0 := by
  cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply]

/-- `pauliY` is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp [Matrix.conjTranspose_apply]

/-- `pauliY` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ :=
  isHermitian_pauliY.mem_unitaryGroup_of_mul_self pauliY_mul_self

/-- Single-site Pauli matrix `i^(p*q) X^p Z^q` indexed by bits `p, q : Bool`. -/
@[expose] def singlePauli (p q : Bool) : Matrix Bool Bool ℂ :=
  match p, q with
  | false, false => 1
  | true, false => Cslib.Quantum.pauliX
  | false, true => Cslib.Quantum.pauliZ
  | true, true => pauliY

/-- Entry formula for `singlePauli p q`. -/
theorem singlePauli_apply (p q a b : Bool) :
    singlePauli p q a b =
      if a = xor p b then
        (if p && q then Complex.I else 1) * (if q && b then -1 else 1)
      else 0 := by
  cases p <;> cases q <;> cases a <;> cases b <;> simp [singlePauli]

/-- Every single-site Pauli operator is Hermitian. -/
theorem isHermitian_singlePauli (p q : Bool) : (singlePauli p q).IsHermitian := by
  cases p <;> cases q
  · exact isHermitian_one
  · exact Cslib.Quantum.pauliZ_isHermitian
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact isHermitian_pauliY

/-- Every single-site Pauli operator squares to the identity. -/
theorem singlePauli_mul_self (p q : Bool) : singlePauli p q * singlePauli p q = 1 := by
  cases p <;> cases q
  · exact Matrix.mul_one 1
  · exact Cslib.Quantum.pauliZ_mul_self
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self

/-- Trace orthogonality of single-site Pauli matrices:
`Tr(σ_{p,q} σ_{p',q'}) = 2 δ_{(p,q),(p',q')}`.
-/
theorem trace_singlePauli_mul (p q p' q' : Bool) :
    (singlePauli p q * singlePauli p' q').trace =
      if p = p' ∧ q = q' then (2 : ℂ) else 0 := by
  cases p <;> cases q <;> cases p' <;> cases q' <;>
    simp [singlePauli, Matrix.trace, Matrix.mul_apply] <;> ring

/-- Single-site commutation relation `σ_{p,q} σ_{p',q'} = (-1)^(p q' + p' q) σ_{p',q'} σ_{p,q}`. -/
theorem singlePauli_commute (p q p' q' : Bool) :
    singlePauli p q * singlePauli p' q' =
      (if xor (p && q') (p' && q) then (-1 : ℂ) else 1) •
        (singlePauli p' q' * singlePauli p q) := by
  cases p <;> cases q <;> cases p' <;> cases q' <;>
    (ext a b; cases a <;> cases b <;> simp [singlePauli, Matrix.mul_apply])

/-- Integer dot product of two binary vectors `p, q : Fin n → ZMod 2` (`∑ k, p_k q_k` in `ℕ`). -/
@[expose] def bitDot {n : ℕ} (p q : Fin n → ZMod 2) : ℕ :=
  ∑ k : Fin n, (p k).val * (q k).val

/-- Indicator-sum formula for `bitDot`: `bitDot p q = ∑ k, if p k ≠ 0 ∧ q k ≠ 0 then 1 else 0`. -/
theorem bitDot_eq_sum_ite {n : ℕ} (p q : Fin n → ZMod 2) :
    bitDot p q = ∑ k : Fin n, if p k ≠ 0 ∧ q k ≠ 0 then 1 else 0 := by
  unfold bitDot
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  generalize p k = pk
  generalize q k = qk
  fin_cases pk <;> fin_cases qk <;> dsimp <;> decide

/-- `bitDot 0 q = 0`. -/
theorem bitDot_zero_left {n : ℕ} (q : Fin n → ZMod 2) : bitDot 0 q = 0 := by
  simp [bitDot]

/-- The `n`-qubit Weyl–Heisenberg Pauli operator `W_{p,q} = ⨂_k i^{p_k q_k} X_k^{p_k} Z_k^{q_k}`
from Appendix B (`main.tex:452`). -/
@[expose] def pauliWeyl (n : ℕ) (p q : Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun a b ↦
    ∏ k : Fin n, singlePauli (decide (p k ≠ 0)) (decide (q k ≠ 0))
      (decide (a k ≠ 0)) (decide (b k ≠ 0))

/-- Entry evaluation of `pauliWeyl`. -/
@[simp]
theorem pauliWeyl_apply (n : ℕ) (p q a b : Fin n → ZMod 2) :
    pauliWeyl n p q a b =
      ∏ k : Fin n, singlePauli (decide (p k ≠ 0)) (decide (q k ≠ 0))
        (decide (a k ≠ 0)) (decide (b k ≠ 0)) := rfl

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem zmod2_val_one : ZMod.val (1 : ZMod 2) = 1 := rfl

private theorem zmod2_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private theorem zmod2_decide_eq_iff (x y : ZMod 2) :
    decide (x ≠ 0) = decide (y ≠ 0) ↔ x = y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

private theorem zmod2_decide_xor (x y : ZMod 2) :
    xor (decide (x ≠ 0)) (decide (y ≠ 0)) = decide (x + y ≠ 0) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

private theorem zmod2_sum_eq (f : ZMod 2 → ℂ) : ∑ z : ZMod 2, f z = f 0 + f 1 := by
  exact Fin.sum_univ_two f

private theorem zmod2_mul_matrix_pi {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ)
    (a b : Fin n → ZMod 2) :
    ∑ c : Fin n → ZMod 2,
        (∏ k : Fin n, A k (decide (a k ≠ 0)) (decide (c k ≠ 0))) *
        (∏ k : Fin n, B k (decide (c k ≠ 0)) (decide (b k ≠ 0))) =
      ∏ k : Fin n, (A k * B k) (decide (a k ≠ 0)) (decide (b k ≠ 0)) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (z : ZMod 2) ↦
    A k (decide (a k ≠ 0)) (decide (z ≠ 0)) * B k (decide (z ≠ 0)) (decide (b k ≠ 0)))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  rw [zmod2_sum_eq]
  have h0 : decide ((0 : ZMod 2) ≠ 0) = false := by decide
  have h1 : decide ((1 : ZMod 2) ≠ 0) = true := by decide
  rw [h0, h1, add_comm]

/-- `W_{0,0} = I`. -/
@[simp]
theorem pauliWeyl_zero (n : ℕ) : pauliWeyl n 0 0 = 1 := by
  ext a b
  simp only [pauliWeyl_apply, Pi.zero_apply, ne_eq, not_true_eq_false, decide_false,
    singlePauli, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    have hex : ∃ k : Fin n, a k ≠ b k := by
      by_contra h
      push Not at h
      exact hab (funext h)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    have hne : decide (a k ≠ 0) ≠ decide (b k ≠ 0) := by
      intro heq
      exact hk ((zmod2_decide_eq_iff (a k) (b k)).mp heq)
    simpa [Matrix.one_apply] using hne

/-- Every `n`-qubit Pauli operator `W_{p,q}` is Hermitian. -/
theorem isHermitian_pauliWeyl (n : ℕ) (p q : Fin n → ZMod 2) :
    (pauliWeyl n p q).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliWeyl_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hH := congr_fun (congr_fun (isHermitian_singlePauli (decide (p k ≠ 0)) (decide (q k ≠ 0)))
    (decide (a k ≠ 0))) (decide (b k ≠ 0))
  simpa only [Matrix.conjTranspose_apply] using hH

/-- Every `n`-qubit Pauli operator satisfies `W_{p,q} * W_{p,q} = 1`. -/
theorem pauliWeyl_mul_self (n : ℕ) (p q : Fin n → ZMod 2) :
    pauliWeyl n p q * pauliWeyl n p q = 1 := by
  ext a b
  simp only [Matrix.mul_apply, pauliWeyl_apply]
  rw [zmod2_mul_matrix_pi]
  simp_rw [singlePauli_mul_self]
  have h1 := congr_fun (congr_fun (pauliWeyl_zero n) a) b
  simpa only [pauliWeyl_apply, Pi.zero_apply, ne_eq, not_true_eq_false, decide_false,
    singlePauli] using h1

/-- Every `n`-qubit Pauli operator is unitary. -/
theorem pauliWeyl_mem_unitaryGroup (n : ℕ) (p q : Fin n → ZMod 2) :
    pauliWeyl n p q ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  (isHermitian_pauliWeyl n p q).mem_unitaryGroup_of_mul_self (pauliWeyl_mul_self n p q)

/-- Trace orthogonality of `n`-qubit Pauli operators:
`Tr(W_{p,q} W_{p',q'}) = 2^n δ_{(p,q),(p',q')}`. -/
theorem trace_pauliWeyl_mul (n : ℕ) (p q p' q' : Fin n → ZMod 2) :
    (pauliWeyl n p q * pauliWeyl n p' q').trace =
      if (p, q) = (p', q') then ((2 ^ n : ℕ) : ℂ) else 0 := by
  have hmul (a b : Fin n → ZMod 2) :
      (pauliWeyl n p q * pauliWeyl n p' q') a b =
        ∏ k : Fin n,
          (singlePauli (decide (p k ≠ 0)) (decide (q k ≠ 0)) *
            singlePauli (decide (p' k ≠ 0)) (decide (q' k ≠ 0)))
          (decide (a k ≠ 0)) (decide (b k ≠ 0)) := by
    simp only [Matrix.mul_apply, pauliWeyl_apply]
    exact zmod2_mul_matrix_pi _ _ a b
  simp only [Matrix.trace, Matrix.diag_apply, hmul]
  rw [← Fintype.prod_sum (fun k (z : ZMod 2) ↦
    (singlePauli (decide (p k ≠ 0)) (decide (q k ≠ 0)) *
      singlePauli (decide (p' k ≠ 0)) (decide (q' k ≠ 0)))
    (decide (z ≠ 0)) (decide (z ≠ 0)))]
  have hsite (k : Fin n) :
      ∑ z : ZMod 2,
          (singlePauli (decide (p k ≠ 0)) (decide (q k ≠ 0)) *
            singlePauli (decide (p' k ≠ 0)) (decide (q' k ≠ 0)))
          (decide (z ≠ 0)) (decide (z ≠ 0)) =
        if p k = p' k ∧ q k = q' k then (2 : ℂ) else 0 := by
    rw [zmod2_sum_eq]
    have h0 : decide ((0 : ZMod 2) ≠ 0) = false := by decide
    have h1 : decide ((1 : ZMod 2) ≠ 0) = true := by decide
    have htr := trace_singlePauli_mul (decide (p k ≠ 0)) (decide (q k ≠ 0))
      (decide (p' k ≠ 0)) (decide (q' k ≠ 0))
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, zmod2_decide_eq_iff] at htr
    rw [h0, h1, add_comm, htr]
  simp_rw [hsite]
  by_cases h : (p, q) = (p', q')
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    have hex : ∃ k : Fin n, ¬(p k = p' k ∧ q k = q' k) := by
      by_contra hall
      push Not at hall
      exact h (Prod.ext (funext fun k ↦ (hall k).1) (funext fun k ↦ (hall k).2))
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr (fun heq ↦ absurd heq hk))

/-- Every non-identity `n`-qubit Pauli operator is traceless. -/
theorem trace_pauliWeyl_eq_zero {n : ℕ} {p q : Fin n → ZMod 2} (h : (p, q) ≠ (0, 0)) :
    (pauliWeyl n p q).trace = 0 := by
  have htr := trace_pauliWeyl_mul n p q 0 0
  rw [pauliWeyl_zero, Matrix.mul_one, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)] at htr
  exact htr

/-- Action of `W_{p,q}` on a computational basis vector `|b⟩`:
`W_{p,q} |b⟩ = i^{p·q} (-1)^{q·b} |p + b⟩` (clarifying `main.tex:462`). -/
theorem pauliWeyl_mulVec_ket (n : ℕ) (p q b : Fin n → ZMod 2) :
    pauliWeyl n p q *ᵥ (Cslib.Quantum.ket b).ofLp =
      (Complex.I ^ bitDot p q * (-1 : ℂ) ^ bitDot q b) •
        (Cslib.Quantum.ket (p + b)).ofLp := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pauliWeyl_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hab : a = p + b
  · subst hab
    simp only [↓reduceIte, bitDot, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [singlePauli_apply, Pi.add_apply, zmod2_decide_xor]
    simp only [↓reduceIte]
    rcases zmod2_eq_zero_or_one (p k) with hp | hp <;>
      rcases zmod2_eq_zero_or_one (q k) with hq | hq <;>
      rcases zmod2_eq_zero_or_one (b k) with hb | hb <;>
      simp [hp, hq, hb, zmod2_val_one]
  · simp only [hab, ↓reduceIte]
    have hex : ∃ k : Fin n, a k ≠ p k + b k := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [singlePauli_apply, zmod2_decide_xor]
    have hne : decide (a k ≠ 0) ≠ decide (p k + b k ≠ 0) := by
      intro heq
      exact hk ((zmod2_decide_eq_iff (a k) (p k + b k)).mp heq)
    exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)

/-- Matrix element `⟨a | W_{p,q} | b⟩ = δ_{a, p+b} i^{p·q} (-1)^{q·b}`. -/
theorem pauliWeyl_entry (n : ℕ) (p q a b : Fin n → ZMod 2) :
    pauliWeyl n p q a b =
      if a = p + b then Complex.I ^ bitDot p q * (-1 : ℂ) ^ bitDot q b else 0 := by
  have h := congr_fun (pauliWeyl_mulVec_ket n p q b) a
  simpa only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] using h

/-- Commutation relation of `n`-qubit Pauli operators (`main.tex:466`, second equality):
`W_{p,q} W_{p',q'} = (-1)^{p·q' + p'·q} W_{p',q'} W_{p,q}`. -/
theorem pauliWeyl_commute_rel (n : ℕ) (p q p' q' : Fin n → ZMod 2) :
    pauliWeyl n p q * pauliWeyl n p' q' =
      ((-1 : ℂ) ^ (bitDot p q' + bitDot p' q)) • (pauliWeyl n p' q' * pauliWeyl n p q) := by
  ext a b
  simp only [Matrix.mul_apply, pauliWeyl_apply, Matrix.smul_apply, smul_eq_mul]
  rw [zmod2_mul_matrix_pi, zmod2_mul_matrix_pi]
  simp only [bitDot, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hc := congr_fun (congr_fun (singlePauli_commute (decide (p k ≠ 0)) (decide (q k ≠ 0))
    (decide (p' k ≠ 0)) (decide (q' k ≠ 0))) (decide (a k ≠ 0))) (decide (b k ≠ 0))
  simp only [Matrix.smul_apply, smul_eq_mul] at hc
  rw [hc]
  congr 1
  rcases zmod2_eq_zero_or_one (p k) with hp | hp <;>
    rcases zmod2_eq_zero_or_one (q k) with hq | hq <;>
    rcases zmod2_eq_zero_or_one (p' k) with hp' | hp' <;>
    rcases zmod2_eq_zero_or_one (q' k) with hq' | hq' <;>
    simp [hp, hq, hp', hq', zmod2_val_one]

/-- Witness for `## Formalization Notes` (`main.tex:462`): on `n = 1` qubit with
`p = 0, q = 1, b = 1`,
`W_{0,1}|1⟩ = -|1⟩ ≠ i |1⟩` (so the second factor in `main.tex:462` is `(-1)^{q·b}`, not `i^{q·b}`).
-/
theorem pauliWeyl_one_action_phase_counterexample :
    let p : Fin 1 → ZMod 2 := fun _ ↦ 0
    let q : Fin 1 → ZMod 2 := fun _ ↦ 1
    let b : Fin 1 → ZMod 2 := fun _ ↦ 1
    pauliWeyl 1 p q *ᵥ (Cslib.Quantum.ket b).ofLp ≠
      (Complex.I ^ bitDot p q * Complex.I ^ bitDot q b) •
        (Cslib.Quantum.ket (p + b)).ofLp := by
  intro p q b h
  have h1 := congr_fun h b
  rw [pauliWeyl_mulVec_ket] at h1
  have hpb : p + b = b := by ext k; simp [p, b]
  have hpq : bitDot p q = 0 := by simp [bitDot, p]
  have hqb : bitDot q b = 1 := by decide
  rw [hpb, hpq, hqb] at h1
  simp only [Pi.smul_apply, Cslib.Quantum.ket_apply, ↓reduceIte, smul_eq_mul, mul_one,
    pow_zero, one_mul, pow_one] at h1
  have hre := congr_arg Complex.re h1
  norm_num at hre

/-- Witness for `## Formalization Notes` (`main.tex:466`, first equality): on `n = 1` qubit with
`p = 1, q = 0, p' = 0, q' = 1`, `W_{1,0} W_{0,1} = X Z = -i Y ≠ (-1)^{0} W_{1,1}`. -/
theorem pauliWeyl_one_product_phase_counterexample :
    let p : Fin 1 → ZMod 2 := fun _ ↦ 1
    let q : Fin 1 → ZMod 2 := fun _ ↦ 0
    let p' : Fin 1 → ZMod 2 := fun _ ↦ 0
    let q' : Fin 1 → ZMod 2 := fun _ ↦ 1
    pauliWeyl 1 p q * pauliWeyl 1 p' q' ≠
      ((-1 : ℂ) ^ bitDot q p') • pauliWeyl 1 (p + p') (q + q') := by
  intro p q p' q' h
  let a : Fin 1 → ZMod 2 := fun _ ↦ 0
  let b : Fin 1 → ZMod 2 := fun _ ↦ 1
  have hab := congr_fun (congr_fun h a) b
  have hqp : bitDot q p' = 0 := by simp [bitDot, q]
  rw [hqp] at hab
  simp only [Matrix.mul_apply, pauliWeyl_apply, Matrix.smul_apply, pow_zero, one_smul] at hab
  rw [zmod2_mul_matrix_pi] at hab
  simp only [Fin.prod_univ_one, Pi.add_apply, p, q, p', q', a, b] at hab
  have h1 : decide ((1 : ZMod 2) ≠ 0) = true := by decide
  have h0 : decide ((0 : ZMod 2) ≠ 0) = false := by decide
  have h10 : decide (((1 : ZMod 2) + 0) ≠ 0) = true := by decide
  have h01 : decide (((0 : ZMod 2) + 1) ≠ 0) = true := by decide
  rw [h1, h0, h10, h01] at hab
  simp only [singlePauli, Matrix.mul_apply, Fintype.sum_bool, Cslib.Quantum.pauliX_apply,
    Cslib.Quantum.pauliZ_apply, pauliY_apply] at hab
  norm_num at hab
  have him := congr_arg Complex.im hab
  norm_num at him

/-! ### Section 2: General Hermitian operator basis and completeness (Section 2 & Appendix C) -/

/-- A normalized Hermitian operator basis `{P_a}_{a ∈ κ}` on `ℂ^ι` containing the identity at
`idIdx`, satisfying `|κ| = |ι|²` and `Tr(P_a P_b) = |ι| δ_{a,b}` (`main.tex:230, 496-497`). -/
structure IsHermitianOperatorBasis {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : κ → Matrix ι ι ℂ) (idIdx : κ) : Prop where
  /-- The operator basis has cardinality `d²` where `d = |ι|`. -/
  card_eq : Fintype.card κ = Fintype.card ι * Fintype.card ι
  /-- Every basis operator is Hermitian. -/
  isHermitian : ∀ a, (P a).IsHermitian
  /-- Trace orthogonality `Tr(P_a P_b) = d δ_{a,b}`. -/
  trace_mul : ∀ a b, (P a * P b).trace = if a = b then (Fintype.card ι : ℂ) else 0
  /-- The distinguished index `idIdx` corresponds to the identity operator. -/
  apply_idIdx : P idIdx = 1

/-- The `n`-qubit Pauli operators `pauliWeyl n` form a Hermitian operator basis with
`idIdx = (0, 0)`.
-/
theorem isHermitianOperatorBasis_pauliWeyl (n : ℕ) :
    IsHermitianOperatorBasis (fun pq : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      pauliWeyl n pq.1 pq.2) (0, 0) where
  card_eq := by
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  isHermitian pq := isHermitian_pauliWeyl n pq.1 pq.2
  trace_mul pq pq' := by
    simpa [Fintype.card_pi, ZMod.card] using trace_pauliWeyl_mul n pq.1 pq.2 pq'.1 pq'.2
  apply_idIdx := pauliWeyl_zero n

/-- Every non-identity element of a Hermitian operator basis is traceless. -/
theorem IsHermitianOperatorBasis.trace_eq_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : κ → Matrix ι ι ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx) {a : κ} (ha : a ≠ idIdx) :
    (P a).trace = 0 := by
  have h := hP.trace_mul a idIdx
  rw [hP.apply_idIdx, Matrix.mul_one, ite_eq_right_iff.mpr (fun heq ↦ absurd heq ha)] at h
  exact h

/-- Operator-basis matrix `U_L` from Appendix C (`main.tex:478`) with entries
`U_L (a, (i, j)) = d^(-1/2) ⟨l_j | P_a | l_i⟩`, indexed by any orthonormal basis `l`. -/
@[expose] def leftUnitaryMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (l : ι → EuclideanSpace ℂ ι) :
    Matrix κ (ι × ι) ℂ :=
  Matrix.of fun a p ↦
    ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪l p.2, (P a).toEuclideanLin (l p.1)⟫_ℂ

/-- Entry formula for `leftUnitaryMatrix`. -/
theorem leftUnitaryMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (l : ι → EuclideanSpace ℂ ι) (a : κ) (p : ι × ι) :
    leftUnitaryMatrix P l a p =
      ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪l p.2, (P a).toEuclideanLin (l p.1)⟫_ℂ := rfl

/-- Operator-basis matrix `U_R` from Appendix C (`main.tex:478`) with entries
`U_R ((i, j), b) = d^(-1/2) ⟨r_j | P_b | r_i⟩`, indexed by any orthonormal basis `r`. -/
@[expose] def rightUnitaryMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (r : ι → EuclideanSpace ℂ ι) :
    Matrix (ι × ι) κ ℂ :=
  Matrix.of fun p b ↦
    ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪r p.2, (P b).toEuclideanLin (r p.1)⟫_ℂ

/-- Entry formula for `rightUnitaryMatrix`. -/
theorem rightUnitaryMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (r : ι → EuclideanSpace ℂ ι) (p : ι × ι) (b : κ) :
    rightUnitaryMatrix P r p b =
      ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪r p.2, (P b).toEuclideanLin (r p.1)⟫_ℂ := rfl

/-- Symmetry of `A.toEuclideanLin` in the inner product for Hermitian complex matrices. -/
theorem isHermitian_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    ⟪A.toEuclideanLin u, v⟫_ℂ = ⟪u, A.toEuclideanLin v⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private theorem inner_toEuclideanLin_eq_trace_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℂ = ∑ x : ι, ∑ y : ι, star (u.ofLp x) * A x y * v.ofLp y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private theorem sum_orthonormal_outer_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (x y : ι) :
    ∑ i : ι, (b i).ofLp x * star ((b i).ofLp y) = if x = y then 1 else 0 := by
  let U : Matrix ι ι ℂ := Matrix.of fun x i ↦ (b i).ofLp x
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    exact b.orthonormal
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hxy := congr_fun (congr_fun hUU x) y
  simpa only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using hxy

private theorem sum_inner_mul_inner_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (A B : Matrix ι ι ℂ) :
    ∑ i : ι, ∑ j : ι,
        ⟪b j, A.toEuclideanLin (b i)⟫_ℂ * ⟪b i, B.toEuclideanLin (b j)⟫_ℂ =
      (A * B).trace := by
  have hinner (i : ι) :
      ∑ j : ι, ⟪b j, A.toEuclideanLin (b i)⟫_ℂ * ⟪b i, B.toEuclideanLin (b j)⟫_ℂ =
        ⟪b i, (B * A).toEuclideanLin (b i)⟫_ℂ := by
    have hcomp : B.toEuclideanLin (A.toEuclideanLin (b i)) =
        (B * A).toEuclideanLin (b i) := by
      ext x
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [← hcomp]
    have hexp := (b.sum_repr' (A.toEuclideanLin (b i))).symm
    conv_rhs => rw [hexp]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
  simp_rw [hinner]
  rw [Matrix.trace_mul_comm]
  simp_rw [inner_toEuclideanLin_eq_trace_outer]
  calc
    ∑ i : ι, ∑ x : ι, ∑ y : ι,
        star ((b i).ofLp x) * (B * A) x y * (b i).ofLp y
      = ∑ x : ι, ∑ y : ι, (B * A) x y *
          ∑ i : ι, (b i).ofLp y * star ((b i).ofLp x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ∑ x : ι, ∑ y : ι, (B * A) x y * (if y = x then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_orthonormal_outer_eq_one b y x]
    _ = (B * A).trace := by
        simp [Matrix.trace, Matrix.diag_apply]

/-- `leftUnitaryMatrix P l` is unitary (Appendix C, `main.tex:482-499`). -/
theorem IsHermitianOperatorBasis.leftUnitaryMatrix_mem_unitaryGroup
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    (l : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    leftUnitaryMatrix P l * (leftUnitaryMatrix P l)ᴴ = 1 ∧
      (leftUnitaryMatrix P l)ᴴ * leftUnitaryMatrix P l = 1 := by
  have hd_eq : Fintype.card κ = Fintype.card (ι × ι) := by
    rw [hP.card_eq, Fintype.card_prod]
  let e : κ ≃ ι × ι := Fintype.equivOfCardEq hd_eq
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by simp [hP.card_eq])
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hd_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hsqrt_sq : (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) = ((Fintype.card ι : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  have hUU : leftUnitaryMatrix P l * (leftUnitaryMatrix P l)ᴴ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leftUnitaryMatrix, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hconj (i j : ι) :
        star (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
            ⟪l j, (P b).toEuclideanLin (l i)⟫_ℂ) =
          ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
            ⟪l i, (P b).toEuclideanLin (l j)⟫_ℂ := by
      rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← inner_conj_symm]
      rw [isHermitian_inner_toEuclideanLin (hP.isHermitian b)]
      simp only [starRingEnd_self_apply]
    simp_rw [hconj]
    calc
      ∑ i : ι, ∑ j : ι,
          (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ) *
          (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ * ⟪l i, (P b).toEuclideanLin (l j)⟫_ℂ)
        = (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) *
            ∑ i : ι, ∑ j : ι,
              ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ * ⟪l i, (P b).toEuclideanLin (l j)⟫_ℂ := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((Fintype.card ι : ℂ))⁻¹ * (P a * P b).trace := by
          rw [hsqrt_sq, sum_inner_mul_inner_orthonormalBasis l (P a) (P b)]
      _ = if a = b then 1 else 0 := by
          rw [hP.trace_mul a b]
          by_cases hab : a = b
          · subst hab
            have hne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            simp [hne]
          · simp [hab]
  refine ⟨hUU, ?_⟩
  let M : Matrix κ κ ℂ := (leftUnitaryMatrix P l).submatrix id e
  have hMM : M * Mᴴ = 1 := by
    ext a b
    have h := congr_fun (congr_fun hUU a) b
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq] at h ⊢
    rw [← h]
    exact Fintype.sum_equiv e
      (fun j ↦ leftUnitaryMatrix P l a (e j) * star (leftUnitaryMatrix P l b (e j)))
      (fun j ↦ leftUnitaryMatrix P l a j * star (leftUnitaryMatrix P l b j)) (fun _ ↦ rfl)
  have hM'M : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hMM)
  ext p q
  have hpq := congr_fun (congr_fun hM'M (e.symm p)) (e.symm q)
  simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, e.symm.injective.eq_iff] using hpq

/-- Completeness / SWAP identity (`main.tex:487-488`): for any Hermitian operator basis `{P_a}`
and any vectors `u, v, x, y ∈ ℂ^ι`,
`d⁻¹ ∑_a ⟨u | P_a | v⟩ conj(⟨x | P_a | y⟩) = ⟨u | x⟩ ⟨y | v⟩`. -/
theorem IsHermitianOperatorBasis.sum_inner_mul_conj_inner
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} (hP : IsHermitianOperatorBasis P idIdx)
    (u v x y : EuclideanSpace ℂ ι) :
    ((Fintype.card ι : ℂ))⁻¹ *
        ∑ a : κ, ⟪u, (P a).toEuclideanLin v⟫_ℂ * star ⟪x, (P a).toEuclideanLin y⟫_ℂ =
      ⟪u, x⟫_ℂ * ⟪y, v⟫_ℂ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by simp [hP.card_eq])
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  have hd_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  let e := EuclideanSpace.basisFun ι ℂ
  have hUnit := (hP.leftUnitaryMatrix_mem_unitaryGroup e).2
  have hbasis (i j k m : ι) :
      ((Fintype.card ι : ℂ))⁻¹ *
          ∑ a : κ, ⟪e i, (P a).toEuclideanLin (e j)⟫_ℂ *
            star ⟪e k, (P a).toEuclideanLin (e m)⟫_ℂ =
        (if i = k then 1 else 0) * (if m = j then 1 else 0) := by
    have hEntry := congr_fun (congr_fun hUnit (m, k)) (j, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leftUnitaryMatrix, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq] at hEntry
    have hsqrt_sq : (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹) = ((Fintype.card ι : ℂ))⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
    have hrew :
        ∑ a : κ, star (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
            ⟪e k, (P a).toEuclideanLin (e m)⟫_ℂ) *
          (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
            ⟪e i, (P a).toEuclideanLin (e j)⟫_ℂ) =
        ((Fintype.card ι : ℂ))⁻¹ *
          ∑ a : κ, ⟪e i, (P a).toEuclideanLin (e j)⟫_ℂ *
            star ⟪e k, (P a).toEuclideanLin (e m)⟫_ℂ := by
      rw [← hsqrt_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hrew] at hEntry
    rw [hEntry]
    by_cases hik : i = k <;> by_cases hmj : m = j <;> simp [hik, hmj, eq_comm]
  -- Direct expansion via `inner_toEuclideanLin_eq_trace_outer` and `⟪e i, P a (e j)⟫ = P a i j`.
  have hPA (a : κ) (i j : ι) : ⟪e i, (P a).toEuclideanLin (e j)⟫_ℂ = P a i j := by
    rw [inner_toEuclideanLin_eq_trace_outer]
    simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hbasis' (i j k m : ι) :
      ((Fintype.card ι : ℂ))⁻¹ * ∑ a : κ, P a i j * star (P a k m) =
        (if i = k then 1 else 0) * (if m = j then 1 else 0) := by
    simpa only [hPA] using hbasis i j k m
  have hexpand (a : κ) :
      ⟪u, (P a).toEuclideanLin v⟫_ℂ * star ⟪x, (P a).toEuclideanLin y⟫_ℂ =
        ∑ i, ∑ j, ∑ k, ∑ m,
          star (u.ofLp i) * v.ofLp j * x.ofLp k * star (y.ofLp m) *
            (P a i j * star (P a k m)) := by
    rw [inner_toEuclideanLin_eq_trace_outer, inner_toEuclideanLin_eq_trace_outer,
      star_sum]
    simp_rw [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hexpand]
  calc
    ((Fintype.card ι : ℂ))⁻¹ *
        ∑ a : κ, ∑ i, ∑ j, ∑ k, ∑ m,
          star (u.ofLp i) * v.ofLp j * x.ofLp k * star (y.ofLp m) *
            (P a i j * star (P a k m))
      = ∑ i, ∑ j, ∑ k, ∑ m,
          star (u.ofLp i) * v.ofLp j * x.ofLp k * star (y.ofLp m) *
            (((Fintype.card ι : ℂ))⁻¹ * ∑ a : κ, P a i j * star (P a k m)) := by
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ i, ∑ j, ∑ k, ∑ m,
          star (u.ofLp i) * v.ofLp j * x.ofLp k * star (y.ofLp m) *
            ((if i = k then 1 else 0) * (if m = j then 1 else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hbasis' i j k m]
    _ = (∑ i, star (u.ofLp i) * x.ofLp i) * (∑ j, star (y.ofLp j) * v.ofLp j) := by
        simp only [mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ⟪u, x⟫_ℂ * ⟪y, v⟫_ℂ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _


end Papers.arxiv_2601_11040
