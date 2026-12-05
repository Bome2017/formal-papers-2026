module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.CliffordWebs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Hadamard Layers, Lagrangian Normal Form, and Graph-State Diagrams

This module provides the linear-algebraic and semantic core for the Clifford graph-state normal
form:

## Main definitions

- `hadamardLayer`: tensor product of single-qubit Hadamard and identity matrices on `Fin k`.
- `swapH`: symplectic involution swapping `(x, z) ↦ (z, x)` on a designated subset of qubits.
- `GraphEdge`: simple undirected edges `(p, q)` (`p < q`) of an adjacency predicate on `Fin N`.
- `graphStateDiagram`: concrete graph-state ZX-diagram with optional boundary Hadamard gates.

## Main results

- `hadamardLayer_mul_self` and `hadamardLayer_mul_pauli_mul`: involution and Pauli-conjugation
  laws for `hadamardLayer`.
- `lagrangian_exists_hadamard_basis`: every Lagrangian subspace of `Fin N → ZMod 2 × ZMod 2`
  admits a graph-state basis after a boundary Hadamard layer `swapH Hbd`.
- `eval_graphStateDiagram_noH` and `eval_graphStateDiagram_eq_hadamardLayer`: exact closed-form
  semantics of `graphStateDiagram`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.3 and Appendix E.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding
open scoped Matrix

/-! ### 1. Hadamard layer matrices and symplectic swaps -/

section HadamardLayer

/-- Tensor product of Hadamard gates on `{i | S i = true}` and identity on `{i | S i = false}`. -/
noncomputable def hadamardLayer {k : ℕ} (S : Fin k → Bool) :
    Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  fun u v ↦ ∏ i : Fin k,
    if S i then ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * v i).val)
    else (if u i = v i then (1 : ℂ) else 0)

/-- `hadamardLayer S` is symmetric. -/
theorem hadamardLayer_transpose {k : ℕ} (S : Fin k → Bool) :
    (hadamardLayer S).transpose = hadamardLayer S := by
  ext u v
  simp only [Matrix.transpose_apply, hadamardLayer]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases S i <;> simp [mul_comm, eq_comm]

/-- `hadamardLayer S` is an involution: `H_S * H_S = 1`. -/
theorem hadamardLayer_mul_self {k : ℕ} (S : Fin k → Bool) :
    hadamardLayer S * hadamardLayer S = 1 := by
  ext u w
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hadamardLayer, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : ZMod 2) ↦
    (if S i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * b).val
     else if u i = b then 1 else 0) *
    (if S i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (b * w i).val
     else if b = w i then 1 else 0))]
  have h1 : ∀ i : Fin k,
      (∑ b : ZMod 2,
        (if S i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * b).val
         else if u i = b then 1 else 0) *
        (if S i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (b * w i).val
         else if b = w i then 1 else 0)) =
      (if u i = w i then (1 : ℂ) else 0) := by
    intro i
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    rw [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    cases S i
    · rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (w i) with hw | hw <;>
        rw [hu, hw] <;> simp [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    · rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (w i) with hw | hw <;>
        rw [hu, hw] <;> simp only [↓reduceIte, mul_zero, mul_one,
          ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
      · calc
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
            = 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = 1 := by rw [hsq]; norm_num
      · simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]; ring
      · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]; ring
      · calc
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * (-1) * ((Real.sqrt 2 : ℂ)⁻¹ * (-1))
            = 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = 1 := by rw [hsq]; norm_num
  simp_rw [h1]
  by_cases huw : u = w
  · subst huw; simp
  · simp only [huw, ↓reduceIte]
    have hne : ∃ i, u i ≠ w i := by
      by_contra h; push Not at h; exact huw (funext h)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Factor `(PauliOp.ofLocalFactors 0 f).toMatrix` entrywise as a product over qubits. -/
theorem ofLocalFactors_zero_toMatrix_eq_prod {k : ℕ} (f : Fin k → ZMod 2 × ZMod 2)
    (u w : Fin k → ZMod 2) :
    (PauliOp.ofLocalFactors 0 f).toMatrix u w =
      ∏ i : Fin k,
        Complex.I ^ ((f i).1 * (f i).2).val *
          (-1 : ℂ) ^ ((f i).2 * w i).val *
          (if u i = w i + (f i).1 then (1 : ℂ) else 0) := by
  rw [PauliOp.toMatrix_apply]
  have hphase : Complex.I ^ (PauliOp.ofLocalFactors 0 f).phase.val =
      ∏ i : Fin k, Complex.I ^ ((f i).1 * (f i).2).val := by
    rw [ofLocalFactors_phase, zero_add]
    have h14 : ((1 : ZMod 4)).val = 1 := rfl
    have hsum : ∀ s : Finset (Fin k),
        Complex.I ^ (∑ i ∈ s, (((f i).1 * (f i).2).val : ZMod 4)).val =
          ∏ i ∈ s, Complex.I ^ ((f i).1 * (f i).2).val := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.prod_cons, I_pow_zmod4_add, ih]
        congr 1
        rcases zmod2_cases ((f a).1 * (f a).2) with h | h <;> rw [h]
        · simp
        · rw [ZMod.val_one, Nat.cast_one, h14, pow_one]
    exact hsum Finset.univ
  have hx : (PauliOp.ofLocalFactors 0 f).xVec = fun i ↦ (f i).1 :=
    funext fun i ↦ ofLocalFactors_xVec 0 f i
  have hz : (PauliOp.ofLocalFactors 0 f).zVec = fun i ↦ (f i).2 :=
    funext fun i ↦ ofLocalFactors_zVec 0 f i
  rw [hphase, hx, hz]
  simp only [Finset.prod_mul_distrib]
  by_cases hu : u = w + fun i ↦ (f i).1
  · subst hu
    simp only [↓reduceIte, Pi.add_apply, Finset.prod_const_one, mul_one]
  · simp only [hu, ↓reduceIte]
    have hne : ∃ i, u i ≠ w i + (f i).1 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨i, hi⟩ := hne
    have h0 : (∏ j : Fin k, if u j = w j + (f j).1 then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [h0, mul_zero]

private theorem hadamard_conj_pauli_single (x z u w : ZMod 2) :
    (∑ a : ZMod 2, ∑ b : ZMod 2,
      ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u * a).val) *
        (Complex.I ^ (x * z).val * (-1 : ℂ) ^ (z * b).val *
          (if a = b + x then (1 : ℂ) else 0)) *
        ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (b * w).val)) =
    (-1 : ℂ) ^ (x * z).val *
      (Complex.I ^ (z * x).val * (-1 : ℂ) ^ (x * w).val *
        (if u = w + z then (1 : ℂ) else 0)) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hfac : ∀ a b : ZMod 2,
      ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u * a).val) *
        (Complex.I ^ (x * z).val * (-1 : ℂ) ^ (z * b).val *
          (if a = b + x then (1 : ℂ) else 0)) *
        ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (b * w).val) =
      (2 : ℂ)⁻¹ * Complex.I ^ (x * z).val *
        ((-1 : ℂ) ^ (u * a).val * (-1 : ℂ) ^ (z * b).val * (-1 : ℂ) ^ (b * w).val *
          (if a = b + x then (1 : ℂ) else 0)) := fun a b ↦ by
    calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * Complex.I ^ (x * z).val *
            ((-1 : ℂ) ^ (u * a).val * (-1 : ℂ) ^ (z * b).val * (-1 : ℂ) ^ (b * w).val *
              (if a = b + x then (1 : ℂ) else 0)) := by ring
      _ = _ := by rw [hsq]
  simp_rw [hfac, ← Finset.mul_sum]
  rw [mul_comm x z]
  have hinner : (∑ a : ZMod 2, ∑ b : ZMod 2,
      (-1 : ℂ) ^ (u * a).val * (-1 : ℂ) ^ (z * b).val * (-1 : ℂ) ^ (b * w).val *
        (if a = b + x then (1 : ℂ) else 0)) =
      2 * ((-1 : ℂ) ^ (z * x).val * (-1 : ℂ) ^ (x * w).val *
        (if u = w + z then (1 : ℂ) else 0)) := by
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h2z : (1 : ZMod 2) + 1 = 0 := by decide
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair h01]
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
      rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases w with rfl | rfl <;>
      simp only [add_zero, zero_add, h2z, h01, h10, mul_zero, mul_one, one_mul,
        ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, ↓reduceIte] <;> norm_num
  rw [hinner]
  ring

/-- Conjugating a Hermitian Pauli matrix `ofLocalFactors 0 f` by `hadamardLayer S` swaps `X ↔ Z`
on coordinates with `S i = true`, up to a `±1` sign. -/
theorem hadamardLayer_mul_pauli_mul {k : ℕ} (S : Fin k → Bool)
    (f : Fin k → ZMod 2 × ZMod 2) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      hadamardLayer S * (PauliOp.ofLocalFactors 0 f).toMatrix * hadamardLayer S =
        s • (PauliOp.ofLocalFactors 0
          (fun i ↦ if S i then ((f i).2, (f i).1) else f i)).toMatrix := by
  let s : ℂ := ∏ i : Fin k, if S i then (-1 : ℂ) ^ ((f i).1 * (f i).2).val else 1
  have hs : s = 1 ∨ s = -1 := by
    have hgen : ∀ t : Finset (Fin k),
        (∏ i ∈ t, if S i then (-1 : ℂ) ^ ((f i).1 * (f i).2).val else 1) = 1 ∨
        (∏ i ∈ t, if S i then (-1 : ℂ) ^ ((f i).1 * (f i).2).val else 1) = -1 := by
      intro t
      induction t using Finset.cons_induction with
      | empty => exact .inl (by simp)
      | cons a t ha ih =>
        rw [Finset.prod_cons]
        have h1 : (if S a then (-1 : ℂ) ^ ((f a).1 * (f a).2).val else 1) = 1 ∨
            (if S a then (-1 : ℂ) ^ ((f a).1 * (f a).2).val else 1) = -1 := by
          cases S a
          · exact .inl rfl
          · rcases zmod2_cases ((f a).1 * (f a).2) with h | h <;> rw [h]
            · exact .inl (by simp)
            · exact .inr (by simp [ZMod.val_one])
        rcases h1 with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2] <;> simp
    exact hgen Finset.univ
  refine ⟨s, hs, ?_⟩
  ext u w
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  let F : Fin k → ZMod 2 → ZMod 2 → ℂ := fun i a b ↦
    (if S i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (u i * a).val
     else if u i = a then 1 else 0) *
    (Complex.I ^ ((f i).1 * (f i).2).val * (-1 : ℂ) ^ ((f i).2 * b).val *
      (if a = b + (f i).1 then 1 else 0)) *
    (if S i then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (b * w i).val
     else if b = w i then 1 else 0)
  have hterm : ∀ a b : Fin k → ZMod 2,
      hadamardLayer S u a * (PauliOp.ofLocalFactors 0 f).toMatrix a b * hadamardLayer S b w =
        ∏ i : Fin k, F i (a i) (b i) := fun a b ↦ by
    rw [hadamardLayer, hadamardLayer, ofLocalFactors_zero_toMatrix_eq_prod]
    simp only [← Finset.prod_mul_distrib, F]
  simp_rw [hterm]
  have hsum2 : (∑ a : Fin k → ZMod 2, ∑ b : Fin k → ZMod 2, ∏ i : Fin k, F i (a i) (b i)) =
      ∏ i : Fin k, ∑ a : ZMod 2, ∑ b : ZMod 2, F i a b := by
    calc
      (∑ a : Fin k → ZMod 2, ∑ b : Fin k → ZMod 2, ∏ i : Fin k, F i (a i) (b i))
        = ∑ a : Fin k → ZMod 2, ∏ i : Fin k, ∑ b : ZMod 2, F i (a i) b :=
          Finset.sum_congr rfl fun a _ ↦ (Fintype.prod_sum (fun i b ↦ F i (a i) b)).symm
      _ = ∏ i : Fin k, ∑ a : ZMod 2, ∑ b : ZMod 2, F i a b :=
          (Fintype.prod_sum (fun i a ↦ ∑ b : ZMod 2, F i a b)).symm
  rw [hsum2, ofLocalFactors_zero_toMatrix_eq_prod]
  dsimp only [s]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [F]
  cases hSi : S i
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (u i)]
    · rw [Finset.sum_eq_single (w i)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [↓reduceIte]
    exact hadamard_conj_pauli_single (f i).1 (f i).2 (u i) (w i)

/-- Linear symplectic involution swapping `(x, z) ↦ (z, x)` on `{q | Hbd q = true}`. -/
def swapH {ι : Type*} (Hbd : ι → Bool) :
    (ι → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2 × ZMod 2) where
  toFun v q := if Hbd q then ((v q).2, (v q).1) else v q
  invFun v q := if Hbd q then ((v q).2, (v q).1) else v q
  left_inv v := by
    funext q; cases hH : Hbd q <;> simp [hH]
  right_inv v := by
    funext q; cases hH : Hbd q <;> simp [hH]
  map_add' u v := by
    funext q; cases hH : Hbd q <;> simp [hH]
  map_smul' c v := by
    funext q; cases hH : Hbd q <;> simp [hH]

/-- Coordinatewise evaluation of `swapH`. -/
theorem swapH_apply {ι : Type*} (Hbd : ι → Bool) (v : ι → ZMod 2 × ZMod 2) (q : ι) :
    swapH Hbd v q = if Hbd q then ((v q).2, (v q).1) else v q := by
  rfl

/-- `swapH` is an involution. -/
@[simp]
theorem swapH_swapH {ι : Type*} (Hbd : ι → Bool) (v : ι → ZMod 2 × ZMod 2) :
    swapH Hbd (swapH Hbd v) = v :=
  (swapH Hbd).left_inv v

/-- `swapH` preserves the symplectic inner product over `ZMod 2`. -/
theorem symplecticInner_swapH {ι : Type*} [Fintype ι] (Hbd : ι → Bool)
    (u v : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner (swapH Hbd u) (swapH Hbd v) = PauliOp.symplecticInner u v := by
  rw [PauliOp.symplecticInner_def, PauliOp.symplecticInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [swapH, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  cases Hbd q
  · rfl
  · simp only [↓reduceIte]; ring

/-- Conjugating a Pauli-stabilized matrix `A` by `(hadamardLayer S_out, hadamardLayer S_in)`
transforms the stabilizer symplectic vector by `swapH`. -/
theorem conj_hadamardLayer_stabilizes {n m : ℕ}
    (Hbd : Fin (n + m) → Bool)
    {A : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ}
    {v : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2}
    {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hA : A = s • ((PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * A *
      (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix)) :
    ∃ s' : ℂ, (s' = 1 ∨ s' = -1) ∧
      hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) * A *
          hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) =
        s' • ((PauliOp.ofLocalFactors 0
            (fun j ↦ swapH (fun q ↦ Hbd (finSumFinEquiv q)) v (.inr j))).toMatrix *
          (hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) * A *
            hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i)))) *
          (PauliOp.ofLocalFactors 0
            (fun i ↦ swapH (fun q ↦ Hbd (finSumFinEquiv q)) v (.inl i))).toMatrix) := by
  set HL := hadamardLayer (fun j : Fin m ↦ Hbd (finSumFinEquiv (.inr j)))
  set HR := hadamardLayer (fun i : Fin n ↦ Hbd (finSumFinEquiv (.inl i)))
  have hHL : HL * HL = 1 := hadamardLayer_mul_self _
  have hHR : HR * HR = 1 := hadamardLayer_mul_self _
  obtain ⟨sQ, hsQ, hQ⟩ := hadamardLayer_mul_pauli_mul
    (fun j : Fin m ↦ Hbd (finSumFinEquiv (.inr j))) (fun j ↦ v (.inr j))
  obtain ⟨sP, hsP, hP⟩ := hadamardLayer_mul_pauli_mul
    (fun i : Fin n ↦ Hbd (finSumFinEquiv (.inl i))) (fun i ↦ v (.inl i))
  have hsQ_sq : sQ * sQ = 1 := by rcases hsQ with rfl | rfl <;> norm_num
  have hsP_sq : sP * sP = 1 := by rcases hsP with rfl | rfl <;> norm_num
  have hQ' : (PauliOp.ofLocalFactors 0
      (fun j ↦ swapH (fun q ↦ Hbd (finSumFinEquiv q)) v (.inr j))).toMatrix =
      sQ • (HL * (PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * HL) := by
    change (PauliOp.ofLocalFactors 0
      (fun j ↦ if Hbd (finSumFinEquiv (.inr j)) then ((v (.inr j)).2, (v (.inr j)).1)
        else v (.inr j))).toMatrix = _
    rw [hQ, smul_smul, hsQ_sq, one_smul]
  have hP' : (PauliOp.ofLocalFactors 0
      (fun i ↦ swapH (fun q ↦ Hbd (finSumFinEquiv q)) v (.inl i))).toMatrix =
      sP • (HR * (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix * HR) := by
    change (PauliOp.ofLocalFactors 0
      (fun i ↦ if Hbd (finSumFinEquiv (.inl i)) then ((v (.inl i)).2, (v (.inl i)).1)
        else v (.inl i))).toMatrix = _
    rw [hP, smul_smul, hsP_sq, one_smul]
  refine ⟨s * sQ * sP, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hsQ with rfl | rfl <;> rcases hsP with rfl | rfl <;>
      simp
  · rw [hQ', hP']
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul :
        HL * (PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * HL *
          (HL * A * HR) *
          (HR * (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix * HR) =
        HL * ((PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * A *
          (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix) * HR := by
      calc
        HL * (PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * HL *
            (HL * A * HR) *
            (HR * (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix * HR)
          = HL * (PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * (HL * HL) * A *
              (HR * HR) * (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix * HR := by
            simp only [Matrix.mul_assoc]
        _ = HL * ((PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * A *
              (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix) * HR := by
            rw [hHL, hHR, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul]
    have hsc : s * sQ * sP * (sP * sQ) = s := by
      calc
        s * sQ * sP * (sP * sQ) = s * (sQ * sQ) * (sP * sP) := by ring
        _ = s := by rw [hsQ_sq, hsP_sq, mul_one, mul_one]
    rw [hsc]
    calc
      HL * A * HR
        = HL * (s • ((PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * A *
            (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix)) * HR := by
          conv_lhs => rw [hA]
      _ = s • (HL * ((PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * A *
            (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix) * HR) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]

end HadamardLayer

/-! ### 2. Symplectic-to-graph-state Lagrangian normal form -/

section SymplecticNormalForm

/-- **Symplectic-to-Graph-State Normal Form**: for any Lagrangian subspace `L` of
`Fin N → ZMod 2 × ZMod 2` (`Lᗮ = L`), there exist a Hadamard-layer mask `Hbd : Fin N → Bool`
and a symmetric `ZMod 2`-matrix `A : Fin N → Fin N → ZMod 2` such that the `N` vectors
`swapH Hbd (fun q ↦ (δ_{q,p}, A p q))` lie in `L` (and hence form a basis of `L`). -/
theorem lagrangian_exists_hadamard_basis {N : ℕ}
    (L : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2))
    (hL : PauliOp.symplecticBilin.orthogonal L = L) :
    ∃ (Hbd : Fin N → Bool) (A : Fin N → Fin N → ZMod 2),
      (∀ p q, A p q = A q p) ∧
      ∀ p : Fin N,
        swapH Hbd (fun q ↦ (if q = p then 1 else 0, A p q)) ∈ L := by
  classical
  let SurjOn (K : Finset (Fin N)) : Prop :=
    ∀ f : Fin N → ZMod 2, ∃ v ∈ L, ∀ q ∈ K, (v q).1 = f q
  let good : Finset (Finset (Fin N)) := Finset.univ.filter SurjOn
  have hempty : (∅ : Finset (Fin N)) ∈ good := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, SurjOn]
    exact fun _ ↦ ⟨0, L.zero_mem, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image good Finset.card ⟨∅, hempty⟩
  have hKsurj : SurjOn K := (Finset.mem_filter.mp hKmem).2
  let Hbd : Fin N → Bool := fun q ↦ !(decide (q ∈ K))
  let πX' : L →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    { toFun := fun v q ↦ ((swapH Hbd v.1) q).1
      map_add' := fun u v ↦ by
        funext q; simp only [Submodule.coe_add, map_add, Pi.add_apply, Prod.fst_add]
      map_smul' := fun c v ↦ by
        funext q; simp only [SetLike.val_smul, map_smul, Pi.smul_apply, Prod.smul_fst,
          RingHom.id_apply] }
  have hfinL : Module.finrank (ZMod 2) L = N := by
    have h := congrArg (fun S : Submodule (ZMod 2) (Fin N → ZMod 2 × ZMod 2) ↦
      Module.finrank (ZMod 2) S) hL
    rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
      finrank_symplecticSpace, Fintype.card_fin] at h
    omega
  have hinj : Function.Injective πX' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ hv0
    have h1 : ∀ q ∈ K, (v q).1 = 0 := fun q hq ↦ by
      have := congrFun hv0 q
      simpa [πX', swapH, Hbd, hq] using this
    have h2 : ∀ q ∉ K, (v q).2 = 0 := fun q hq ↦ by
      have := congrFun hv0 q
      simpa [πX', swapH, Hbd, hq] using this
    have h3 : ∀ q₀ ∉ K, (v q₀).1 = 0 := by
      intro q₀ hq₀
      by_contra hne
      have hvq1 : (v q₀).1 = 1 := by
        rcases zmod2_cases (v q₀).1 with h | h
        · exact (hne h).elim
        · exact h
      have hsurj' : SurjOn (insert q₀ K) := by
        intro f
        obtain ⟨u, huL, huK⟩ := hKsurj f
        by_cases hu0 : (u q₀).1 = f q₀
        · refine ⟨u, huL, fun q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqK
          · exact hu0
          · exact huK q hqK
        · refine ⟨u + v, L.add_mem huL hv, fun q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqK
          · simp only [Pi.add_apply, Prod.fst_add, hvq1]
            rcases zmod2_cases (u q).1 with h | h <;>
              rcases zmod2_cases (f q) with hf | hf <;>
              rw [h, hf] at hu0 ⊢ <;> first | exact (hu0 rfl).elim | decide
          · simp [Pi.add_apply, huK q hqK, h1 q hqK]
      have hmem' : insert q₀ K ∈ good :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurj'⟩
      have hle := hKmax (insert q₀ K) hmem'
      rw [Finset.card_insert_of_notMem hq₀] at hle
      omega
    have hx_all : ∀ q : Fin N, (v q).1 = 0 := fun q ↦
      if hq : q ∈ K then h1 q hq else h3 q hq
    have h4 : ∀ q₀ ∈ K, (v q₀).2 = 0 := by
      intro q₀ hq₀
      obtain ⟨u, huL, huK⟩ := hKsurj (fun q ↦ if q = q₀ then 1 else 0)
      have hv_orth : v ∈ PauliOp.symplecticBilin.orthogonal L := by rw [hL]; exact hv
      have h0 := hv_orth u huL
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at h0
      have hterm : ∀ q : Fin N,
          (u q).1 * (v q).2 + (u q).2 * (v q).1 = if q = q₀ then (v q₀).2 else 0 := by
        intro q
        rw [hx_all q, mul_zero, add_zero]
        by_cases hq : q ∈ K
        · rw [huK q hq]
          by_cases hqq : q = q₀
          · subst hqq; simp
          · simp [hqq]
        · have hne : q ≠ q₀ := fun h ↦ hq (h ▸ hq₀)
          rw [h2 q hq, mul_zero]; simp [hne]
      simp_rw [hterm] at h0
      simpa using h0
    have hz_all : ∀ q : Fin N, (v q).2 = 0 := fun q ↦
      if hq : q ∈ K then h4 q hq else h2 q hq
    apply Subtype.ext
    funext q
    exact Prod.ext (hx_all q) (hz_all q)
  have hsurj : Function.Surjective πX' := by
    have hfr : Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) (Fin N → ZMod 2) := by
      rw [hfinL, Module.finrank_fin_fun]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
  choose w hw using fun p : Fin N ↦ hsurj (fun q ↦ if q = p then 1 else 0)
  let A : Fin N → Fin N → ZMod 2 := fun p q ↦ (swapH Hbd (w p).1 q).2
  have hg_eq : ∀ p : Fin N,
      swapH Hbd (fun q ↦ (if q = p then 1 else 0, A p q)) = (w p).1 := by
    intro p
    have hsw : (fun q ↦ (if q = p then 1 else 0, A p q)) = swapH Hbd (w p).1 := by
      funext q
      exact Prod.ext (congrFun (hw p) q).symm rfl
    rw [hsw, swapH_swapH]
  refine ⟨Hbd, A, ?_, fun p ↦ by rw [hg_eq p]; exact (w p).2⟩
  intro p q
  have hwp : (w p).1 ∈ PauliOp.symplecticBilin.orthogonal L := by rw [hL]; exact (w p).2
  have h0 := hwp (w q).1 (w q).2
  rw [PauliOp.symplecticBilin_apply, ← symplecticInner_swapH Hbd,
    PauliOp.symplecticInner_def] at h0
  have hterm : ∀ r : Fin N,
      (swapH Hbd (w q).1 r).1 * (swapH Hbd (w p).1 r).2 +
        (swapH Hbd (w q).1 r).2 * (swapH Hbd (w p).1 r).1 =
      (if r = q then A p q else 0) + (if r = p then A q p else 0) := fun r ↦ by
    have h1 := congrFun (hw q) r; have h2 := congrFun (hw p) r
    dsimp only [πX', LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    rw [h1, h2]
    dsimp only [A]
    by_cases hrq : r = q <;> by_cases hrp : r = p
    · subst hrq; subst hrp; simp
    · subst hrq; simp [hrp]
    · subst hrp; simp [hrq]
    · simp [hrq, hrp]
  simp_rw [hterm, Finset.sum_add_distrib] at h0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  calc
    A p q = A p q + (A q p + A q p) := by rw [zmod2_add_self, add_zero]
    _ = (A p q + A q p) + A q p := by ring
    _ = A q p := by rw [h0, zero_add]

end SymplecticNormalForm

/-! ### 3. Concrete graph-state ZX-diagrams and their semantics -/

section GraphStateDiagram

/-- Undirected simple edges `(p, q)` with `p < q` and `adj p q = true`. -/
abbrev GraphEdge (N : ℕ) (adj : Fin N → Fin N → Bool) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 ∧ adj p.1 p.2 = true }

/-- Concrete graph-state ZX-diagram with `n` inputs, `m` outputs, `n + m` `Z`-spiders (one per
boundary port `q : Fin (n + m)` with phase `ph q`), internal `H`-edges specified by `adj`,
optional boundary `H`-gates on `{q | Hbd q = true}`, and scalar `c`. -/
@[expose]
noncomputable def graphStateDiagram (n m : ℕ)
    (adj : Fin (n + m) → Fin (n + m) → Bool)
    (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool)
    (c : ℂ) : ZXDiagram.{0} n m where
  Node := Fin (n + m) ⊕ (GraphEdge (n + m) adj ⊕ { q : Fin (n + m) // Hbd q = true })
  Wire := Fin (n + m) ⊕ ((GraphEdge (n + m) adj × Bool) ⊕ { q : Fin (n + m) // Hbd q = true })
  adj
    | .inl q, .inl q' => q = q' ∧ Hbd q = false
    | .inl q, .inr (.inl (e, false)) => e.1.1 = q
    | .inl q, .inr (.inl (e, true)) => e.1.2 = q
    | .inl q, .inr (.inr q') => q'.1 = q
    | .inr (.inl e), .inr (.inl (e', _)) => e = e'
    | .inr (.inl _), _ => False
    | .inr (.inr q), .inl q' => q.1 = q'
    | .inr (.inr q), .inr (.inr q') => q = q'
    | .inr (.inr _), .inr (.inl _) => False
  decAdj ν w := by
    cases ν with
    | inl q =>
      cases w with
      | inl q' => infer_instance
      | inr w' =>
        cases w' with
        | inl eb => rcases eb with ⟨e, b⟩; cases b <;> infer_instance
        | inr q' => infer_instance
    | inr ν' =>
      cases ν' with
      | inl e =>
        cases w with
        | inl _ => infer_instance
        | inr w' => cases w' <;> infer_instance
      | inr q =>
        cases w with
        | inl _ => infer_instance
        | inr w' => cases w' <;> infer_instance
  nodeType
    | .inl _ => .Z
    | .inr _ => .H
  phase
    | .inl q => ph q
    | .inr _ => 0
  inputs := ⟨fun i ↦ .inl (finSumFinEquiv (.inl i)),
    fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective (Sum.inl.inj h))⟩
  outputs := ⟨fun j ↦ .inl (finSumFinEquiv (.inr j)),
    fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective (Sum.inl.inj h))⟩
  scalar := c
  phase_H ν h := by cases ν with | inl _ => nomatch h | inr _ => rfl
  card_adj_H ν h := by
    classical
    cases ν with
    | inl _ => nomatch h
    | inr ν' =>
      cases ν' with
      | inl e =>
        refine Finset.card_eq_two.mpr
          ⟨Sum.inr (Sum.inl (e, false)), Sum.inr (Sum.inl (e, true)),
            (by intro h; cases (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), ?_⟩
        ext w
        cases w with
        | inl _ => simp
        | inr w' =>
          cases w' with
          | inr _ => simp
          | inl eb =>
            rcases eb with ⟨e', b⟩
            cases b with
            | false =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true, Finset.mem_singleton,
                Bool.false_eq_true, and_false, or_false]
              exact eq_comm
            | true =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false,
                Finset.mem_singleton, and_true, false_or]
              exact eq_comm
      | inr q =>
        refine Finset.card_eq_two.mpr
          ⟨Sum.inl q.1, Sum.inr (Sum.inr q), (by intro h; nomatch h), ?_⟩
        ext w
        cases w with
        | inl q' =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Sum.inl.injEq, Finset.mem_singleton, reduceCtorEq, or_false]
          exact eq_comm
        | inr w' =>
          cases w' with
          | inl _ => simp
          | inr q' =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              reduceCtorEq, Finset.mem_singleton, Sum.inr.injEq, false_or]
            exact eq_comm
  wire_endpoints w := by
    classical
    let W := Fin (n + m) ⊕ ((GraphEdge (n + m) adj × Bool) ⊕ { q : Fin (n + m) // Hbd q = true })
    let embIn : Fin n ↪ W := ⟨fun i ↦ .inl (finSumFinEquiv (.inl i)),
      fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective (Sum.inl.inj h))⟩
    let embOut : Fin m ↪ W := ⟨fun j ↦ .inl (finSumFinEquiv (.inr j)),
      fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective (Sum.inl.inj h))⟩
    cases w with
    | inl q =>
      have hin_iff : (Sum.inl q : W) ∈ Set.range embIn ↔ (finSumFinEquiv.symm q).isLeft := by
        constructor
        · rintro ⟨i, hi⟩
          have hq : finSumFinEquiv (.inl i) = q := Sum.inl.inj hi
          rw [← hq, Equiv.symm_apply_apply]; rfl
        · intro h
          cases hs : finSumFinEquiv.symm q with
          | inl i =>
            have hq := congrArg finSumFinEquiv hs
            rw [Equiv.apply_symm_apply] at hq
            exact ⟨i, congrArg Sum.inl hq.symm⟩
          | inr j => simp [hs] at h
      have hout_iff : (Sum.inl q : W) ∈ Set.range embOut ↔ (finSumFinEquiv.symm q).isRight := by
        constructor
        · rintro ⟨j, hj⟩
          have hq : finSumFinEquiv (.inr j) = q := Sum.inl.inj hj
          rw [← hq, Equiv.symm_apply_apply]; rfl
        · intro h
          cases hs : finSumFinEquiv.symm q with
          | inr j =>
            have hq := congrArg finSumFinEquiv hs
            rw [Equiv.apply_symm_apply] at hq
            exact ⟨j, congrArg Sum.inl hq.symm⟩
          | inl i => simp [hs] at h
      have hbd1 : (if (Sum.inl q : W) ∈ Set.range embIn then 1 else 0) +
          (if (Sum.inl q : W) ∈ Set.range embOut then 1 else 0) = 1 := by
        rw [ite_congr (propext hin_iff) (fun _ ↦ rfl) (fun _ ↦ rfl),
          ite_congr (propext hout_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
        cases finSumFinEquiv.symm q <;> simp
      have hadj1 : (Finset.univ.filter fun ν :
          Fin (n + m) ⊕ (GraphEdge (n + m) adj ⊕ { q : Fin (n + m) // Hbd q = true }) ↦
          match ν with
          | .inl q0 => q0 = q ∧ Hbd q0 = false
          | .inr (.inl _) => False
          | .inr (.inr q0) => q0.1 = q).card = 1 := by
        cases hH : Hbd q with
        | false =>
          refine Finset.card_eq_one.mpr ⟨Sum.inl q, ?_⟩
          ext ν
          cases ν with
          | inl q0 =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Sum.inl.injEq]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hH⟩⟩
          | inr ν' =>
            cases ν' with
            | inl _ => simp
            | inr q0 =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                reduceCtorEq, iff_false]
              intro hEq; rw [← hEq, q0.2] at hH; exact Bool.false_ne_true hH.symm
        | true =>
          refine Finset.card_eq_one.mpr ⟨Sum.inr (Sum.inr ⟨q, hH⟩), ?_⟩
          ext ν
          cases ν with
          | inl q0 =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              reduceCtorEq, iff_false]
            rintro ⟨rfl, hf⟩; rw [hH] at hf; exact Bool.false_ne_true hf.symm
          | inr ν' =>
            cases ν' with
            | inl _ => simp
            | inr q0 =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Sum.inr.injEq, Subtype.ext_iff]
      change _ + (if (Sum.inl q : W) ∈ Set.range embIn then 1 else 0) +
        (if (Sum.inl q : W) ∈ Set.range embOut then 1 else 0) = 2
      rw [Nat.add_assoc, hbd1]
      refine congrArg (· + 1) ?_
      convert hadj1 using 2
      ext ν
      cases ν with
      | inl _ => simp
      | inr ν' => cases ν' <;> simp
    | inr w' =>
      have hnoIn : ¬ ((Sum.inr w' : W) ∈ Set.range embIn) := by rintro ⟨_, h⟩; nomatch h
      have hnoOut : ¬ ((Sum.inr w' : W) ∈ Set.range embOut) := by rintro ⟨_, h⟩; nomatch h
      change _ + (if (Sum.inr w' : W) ∈ Set.range embIn then 1 else 0) +
        (if (Sum.inr w' : W) ∈ Set.range embOut then 1 else 0) = 2
      simp only [hnoIn, hnoOut, ↓reduceIte, add_zero]
      cases w' with
      | inl eb =>
        rcases eb with ⟨e, b⟩
        cases b with
        | false =>
          refine Finset.card_eq_two.mpr
            ⟨Sum.inl e.1.1, Sum.inr (Sum.inl e), (by intro h; nomatch h), ?_⟩
          ext ν
          cases ν with
          | inl q0 =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Sum.inl.injEq, Finset.mem_singleton, reduceCtorEq, or_false]
            exact eq_comm
          | inr ν' => cases ν' with | inl e0 => simp | inr _ => simp
        | true =>
          refine Finset.card_eq_two.mpr
            ⟨Sum.inl e.1.2, Sum.inr (Sum.inl e), (by intro h; nomatch h), ?_⟩
          ext ν
          cases ν with
          | inl q0 =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Sum.inl.injEq, Finset.mem_singleton, reduceCtorEq, or_false]
            exact eq_comm
          | inr ν' => cases ν' with | inl e0 => simp | inr _ => simp
      | inr q =>
        refine Finset.card_eq_two.mpr
          ⟨Sum.inl q.1, Sum.inr (Sum.inr q), (by intro h; nomatch h), ?_⟩
        ext ν
        cases ν with
        | inl q0 =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Sum.inl.injEq, Finset.mem_singleton, reduceCtorEq, or_false]
          exact eq_comm
        | inr ν' => cases ν' with | inl _ => simp | inr q0 => simp

/-- Adjacent wires of an internal edge `H`-gate in `graphStateDiagram`. -/
theorem graphStateDiagram_adjWires_edge {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) (c : ℂ) (e : GraphEdge (n + m) adj) :
    (graphStateDiagram n m adj ph Hbd c).adjWires (.inr (.inl e)) =
      {.inr (.inl (e, false)), .inr (.inl (e, true))} := by
  ext w
  refine ((graphStateDiagram n m adj ph Hbd c).mem_adjWires_iff _ w).trans ?_
  refine Iff.trans ?_ (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm
  cases w with
  | inl _ => simp [graphStateDiagram]
  | inr w' =>
    cases w' with
    | inr _ => simp [graphStateDiagram]
    | inl eb =>
      rcases eb with ⟨e', b⟩
      cases b with
      | false =>
        simp only [graphStateDiagram, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true,
          Bool.false_eq_true, and_false, or_false]
        exact eq_comm
      | true =>
        simp only [graphStateDiagram, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
          Bool.true_eq_false, and_false, and_true, false_or]
        exact eq_comm

/-- Adjacent wires of a boundary port `H`-gate in `graphStateDiagram`. -/
theorem graphStateDiagram_adjWires_port {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) (c : ℂ) (q : {q : Fin (n + m) // Hbd q = true}) :
    (graphStateDiagram n m adj ph Hbd c).adjWires (.inr (.inr q)) =
      {.inl q.1, .inr (.inr q)} := by
  ext w
  refine ((graphStateDiagram n m adj ph Hbd c).mem_adjWires_iff _ w).trans ?_
  refine Iff.trans ?_ (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm
  cases w with
  | inl q' =>
    simp only [graphStateDiagram, Sum.inl.injEq, reduceCtorEq, or_false]
    exact eq_comm
  | inr w' =>
    cases w' with
    | inl _ => simp [graphStateDiagram]
    | inr q' =>
      simp only [graphStateDiagram, reduceCtorEq, Sum.inr.injEq, false_or]
      exact eq_comm

/-- Adjacency of spider `q` to an external wire `q'` in `graphStateDiagram`. -/
theorem graphStateDiagram_adj_spider_ext {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) (c : ℂ) (q q' : Fin (n + m)) :
    (graphStateDiagram n m adj ph Hbd c).adj (.inl q) (.inl q') ↔ q = q' ∧ Hbd q = false :=
  Iff.rfl

/-- Adjacency of spider `q` to the `false` half-edge wire of `e` in `graphStateDiagram`. -/
theorem graphStateDiagram_adj_spider_edge_false {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) (c : ℂ) (q : Fin (n + m)) (e : GraphEdge (n + m) adj) :
    (graphStateDiagram n m adj ph Hbd c).adj (.inl q) (.inr (.inl (e, false))) ↔ e.1.1 = q :=
  Iff.rfl

/-- Adjacency of spider `q` to the `true` half-edge wire of `e` in `graphStateDiagram`. -/
theorem graphStateDiagram_adj_spider_edge_true {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) (c : ℂ) (q : Fin (n + m)) (e : GraphEdge (n + m) adj) :
    (graphStateDiagram n m adj ph Hbd c).adj (.inl q) (.inr (.inl (e, true))) ↔ e.1.2 = q :=
  Iff.rfl

/-- Adjacency of spider `q` to a boundary port wire `q'` in `graphStateDiagram`. -/
theorem graphStateDiagram_adj_spider_port {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool) (ph : Fin (n + m) → ℝ)
    (Hbd : Fin (n + m) → Bool) (c : ℂ) (q : Fin (n + m))
    (q' : {q : Fin (n + m) // Hbd q = true}) :
    (graphStateDiagram n m adj ph Hbd c).adj (.inl q) (.inr (.inr q')) ↔ q'.1 = q :=
  Iff.rfl

/-- `graphStateDiagram` is Clifford whenever all spider phases are multiples of `π/2`. -/
theorem isClifford_graphStateDiagram {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool)
    (ph : Fin (n + m) → ℝ) (Hbd : Fin (n + m) → Bool) (c : ℂ)
    (hph : ∀ q, IsCliffordPhase (ph q)) :
    (graphStateDiagram n m adj ph Hbd c).IsClifford := by
  let G := graphStateDiagram n m adj ph Hbd c
  change G.IsClifford
  rw [G.isClifford_iff]
  intro ν hsp
  rw [G.isSpider_iff] at hsp
  cases ν with
  | inl q => exact hph q
  | inr ν' => rcases hsp with h | h <;> nomatch h

/-- Closed-form semantics of `graphStateDiagram` when `Hbd = fun _ ↦ false` (no boundary
Hadamards). -/
theorem eval_graphStateDiagram_noH {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool)
    (ph : Fin (n + m) → ℝ) (c : ℂ)
    (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    (graphStateDiagram n m adj ph (fun _ ↦ false) c).eval y x =
      c * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj)) *
        (∏ q : Fin (n + m),
          (Complex.exp (Complex.I * (ph q : ℂ))) ^
            ((finSumFinEquiv.symm q).elim x y).val) *
        (∏ e : GraphEdge (n + m) adj,
          (-1 : ℂ) ^ (((finSumFinEquiv.symm e.1.1).elim x y) *
            ((finSumFinEquiv.symm e.1.2).elim x y)).val) := by
  let G := graphStateDiagram n m adj ph (fun _ ↦ false) c
  change G.eval y x = _
  let z : Fin (n + m) → ZMod 2 := fun q ↦ (finSumFinEquiv.symm q).elim x y
  let w0 : G.Wire → ZMod 2 := fun w ↦
    match w with
    | .inl q => z q
    | .inr (.inl (e, false)) => z e.1.1
    | .inr (.inl (e, true)) => z e.1.2
    | .inr (.inr q) => Bool.false_ne_true q.2 |>.elim
  rw [G.eval_apply]
  have huniq : ∀ cfg : G.Wire → ZMod 2, cfg ≠ w0 →
      (if (∀ i, cfg (G.inputs i) = x i) ∧ (∀ j, cfg (G.outputs j) = y j)
        then ∏ ν : G.Node, G.localAmp ν cfg else 0) = 0 := by
    intro cfg hne
    by_cases hbd : (∀ i, cfg (G.inputs i) = x i) ∧ (∀ j, cfg (G.outputs j) = y j)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hbd).elim]
      have hbd_q : ∀ q : Fin (n + m), cfg (.inl q) = z q := fun q ↦ by
        cases hq : finSumFinEquiv.symm q with
        | inl i =>
          have hEq : q = finSumFinEquiv (.inl i) := by
            have := congrArg finSumFinEquiv hq; simpa using this
          subst hEq
          have hi := hbd.1 i
          change cfg (.inl (finSumFinEquiv (.inl i))) = x i at hi
          simpa [z] using hi
        | inr j =>
          have hEq : q = finSumFinEquiv (.inr j) := by
            have := congrArg finSumFinEquiv hq; simpa using this
          subst hEq
          have hj := hbd.2 j
          change cfg (.inl (finSumFinEquiv (.inr j))) = y j at hj
          simpa [z] using hj
      have hex : ∃ e : GraphEdge (n + m) adj, ∃ b : Bool,
          cfg (.inr (.inl (e, b))) ≠ w0 (.inr (.inl (e, b))) := by
        by_contra hall
        push Not at hall
        apply hne; funext w
        cases w with
        | inl q => exact hbd_q q
        | inr w' =>
          cases w' with
          | inl eb => exact hall eb.1 eb.2
          | inr q => exact (Bool.false_ne_true q.2).elim
      obtain ⟨e, b, hneb⟩ := hex
      let q : Fin (n + m) := if b then e.1.2 else e.1.1
      let νq : G.Node := Sum.inl q
      let wbd : G.Wire := Sum.inl q
      let we : G.Wire := Sum.inr (.inl (e, b))
      have hmem_bd : wbd ∈ G.adjWires νq := (G.mem_adjWires_iff νq wbd).mpr ⟨rfl, rfl⟩
      have hmem_e : we ∈ G.adjWires νq := (G.mem_adjWires_iff νq we).mpr (by cases b <;> rfl)
      have hamp0 : G.localAmp νq cfg = 0 := by
        rw [G.localAmp_Z (ν := νq) rfl]
        have hdiff : cfg we ≠ cfg wbd := by
          change cfg (.inr (.inl (e, b))) ≠ cfg (.inl q)
          rw [hbd_q q]
          cases b
          · exact hneb
          · exact hneb
        have hnot0 : ¬ ∀ w ∈ G.adjWires νq, cfg w = 0 := fun h0 ↦
          hdiff ((h0 we hmem_e).trans (h0 wbd hmem_bd).symm)
        have hnot1 : ¬ ∀ w ∈ G.adjWires νq, cfg w = 1 := fun h1 ↦
          hdiff ((h1 we hmem_e).trans (h1 wbd hmem_bd).symm)
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim, mul_zero, add_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ νq) hamp0
    · simp [hbd]
  rw [Finset.sum_eq_single w0 (fun cfg _ hne ↦ huniq cfg hne)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hw0_bd : (∀ i, w0 (G.inputs i) = x i) ∧ (∀ j, w0 (G.outputs j) = y j) :=
    ⟨fun i ↦ by change z (finSumFinEquiv (.inl i)) = x i; simp [z],
     fun j ↦ by change z (finSumFinEquiv (.inr j)) = y j; simp [z]⟩
  rw [ite_eq_left_iff.mpr fun h ↦ (h hw0_bd).elim]
  have hprod_nodes : (∏ ν : G.Node, G.localAmp ν w0) =
      (∏ q : Fin (n + m), G.localAmp (Sum.inl q : G.Node) w0) *
        (∏ e : GraphEdge (n + m) adj, G.localAmp (Sum.inr (.inl e) : G.Node) w0) := by
    change (∏ ν : Fin (n + m) ⊕
      (GraphEdge (n + m) adj ⊕ { q : Fin (n + m) // false = true }),
      G.localAmp ν w0) = _
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have h1 : (∏ q : { q : Fin (n + m) // false = true },
        G.localAmp (Sum.inr (.inr q) : G.Node) w0) = 1 :=
      Finset.prod_eq_one fun q _ ↦ (Bool.false_ne_true q.2).elim
    rw [h1, mul_one]
  rw [hprod_nodes]
  have hZ : ∀ q : Fin (n + m),
      G.localAmp (Sum.inl q : G.Node) w0 = (Complex.exp (Complex.I * (ph q : ℂ))) ^ (z q).val := by
    intro q
    let νq : G.Node := Sum.inl q
    let wbd : G.Wire := Sum.inl q
    rw [G.localAmp_Z (ν := νq) rfl]
    have hconst : ∀ w ∈ G.adjWires νq, w0 w = z q := by
      intro w hw
      have hadj := (G.mem_adjWires_iff νq w).mp hw
      cases w with
      | inl q' => exact congrArg z hadj.1.symm
      | inr w' =>
        cases w' with
        | inl eb => rcases eb with ⟨e, b⟩; cases b <;> exact congrArg z hadj
        | inr q' => exact (Bool.false_ne_true q'.2).elim
    have hmem : wbd ∈ G.adjWires νq := (G.mem_adjWires_iff νq wbd).mpr ⟨rfl, rfl⟩
    rcases zmod2_cases (z q) with hz | hz
    · have h0 : ∀ w ∈ G.adjWires νq, w0 w = 0 := fun w hw ↦ (hconst w hw).trans hz
      have hnot1 : ¬ ∀ w ∈ G.adjWires νq, w0 w = 1 := fun h1 ↦
        (by decide : (0 : ZMod 2) ≠ 1) ((h0 wbd hmem).symm.trans (h1 wbd hmem))
      rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim,
        hz, ZMod.val_zero, pow_zero, mul_zero, add_zero]
    · have h1 : ∀ w ∈ G.adjWires νq, w0 w = 1 := fun w hw ↦ (hconst w hw).trans hz
      have hnot0 : ¬ ∀ w ∈ G.adjWires νq, w0 w = 0 := fun h0 ↦
        (by decide : (0 : ZMod 2) ≠ 1) ((h0 wbd hmem).symm.trans (h1 wbd hmem))
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
        hz, ZMod.val_one, pow_one, mul_one, zero_add]
      rfl
  have hH : ∀ e : GraphEdge (n + m) adj,
      G.localAmp (Sum.inr (.inl e) : G.Node) w0 =
        (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z e.1.1 * z e.1.2).val := by
    intro e
    let νe : G.Node := Sum.inr (.inl e)
    let wf : G.Wire := Sum.inr (.inl (e, false))
    let wt : G.Wire := Sum.inr (.inl (e, true))
    have hset : G.adjWires νe = {wf, wt} := by
      ext w
      rw [G.mem_adjWires_iff νe w, Finset.mem_insert, Finset.mem_singleton]
      cases w with
      | inl _ => simp [νe, wf, wt, G, graphStateDiagram]
      | inr w' =>
        cases w' with
        | inr q => exact (Bool.false_ne_true q.2).elim
        | inl eb =>
          rcases eb with ⟨e', b⟩
          cases b <;> simp [νe, wf, wt, G, graphStateDiagram, eq_comm]
    exact G.localAmp_H_pair (h := νe) rfl
      (by intro h; cases (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2) hset w0
  simp_rw [hZ, hH, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  change c * _ = _
  ring

/-- Every entry of `graphStateDiagram` with `Hbd = fun _ ↦ false` and `scalar = 1` is nonzero. -/
theorem eval_graphStateDiagram_noH_ne_zero {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool)
    (ph : Fin (n + m) → ℝ)
    (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    (graphStateDiagram n m adj ph (fun _ ↦ false) 1).eval y x ≠ 0 := by
  rw [eval_graphStateDiagram_noH, one_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · apply pow_ne_zero
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  · exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ pow_ne_zero _ (Complex.exp_ne_zero _)
  · exact Finset.prod_ne_zero_iff.mpr fun e _ ↦ pow_ne_zero _ (by norm_num)

/-- Semantics of `graphStateDiagram` with boundary Hadamards `Hbd` equals conjugation of the
no-boundary-Hadamard diagram by `hadamardLayer`. -/
theorem eval_graphStateDiagram_eq_hadamardLayer {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool)
    (ph : Fin (n + m) → ℝ) (Hbd : Fin (n + m) → Bool) (c : ℂ) :
    (graphStateDiagram n m adj ph Hbd c).eval =
      hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) *
        (graphStateDiagram n m adj ph (fun _ ↦ false) c).eval *
        hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) := by
  let G := graphStateDiagram n m adj ph Hbd c
  ext y x
  change G.eval y x = _
  rw [G.eval_apply, Matrix.mul_apply]
  have hRHS_expand :
      (∑ x' : Fin n → ZMod 2,
        (hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) *
          (graphStateDiagram n m adj ph (fun _ ↦ false) c).eval) y x' *
        hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) x' x) =
      ∑ x' : Fin n → ZMod 2, ∑ y' : Fin m → ZMod 2,
        hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) y y' *
          (graphStateDiagram n m adj ph (fun _ ↦ false) c).eval y' x' *
          hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) x' x := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [hRHS_expand]
  let zOut : Fin (n + m) → ZMod 2 := fun q ↦ (finSumFinEquiv.symm q).elim x y
  let mkCfg (s : Fin (n + m) → ZMod 2) : G.Wire → ZMod 2 := fun w ↦
    match w with
    | .inl q => zOut q
    | .inr (.inl (e, false)) => s e.1.1
    | .inr (.inl (e, true)) => s e.1.2
    | .inr (.inr q) => s q.1
  have hmk_inj : ∀ s₁ s₂ : Fin (n + m) → ZMod 2,
      (∀ q, Hbd q = false → s₁ q = zOut q) →
      (∀ q, Hbd q = false → s₂ q = zOut q) →
      mkCfg s₁ = mkCfg s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ hEq
    funext q
    cases hH : Hbd q with
    | false => exact (hs₁ q hH).trans (hs₂ q hH).symm
    | true => exact congrFun hEq (.inr (.inr ⟨q, hH⟩))
  have hval_mk : ∀ s : Fin (n + m) → ZMod 2,
      (∀ q, Hbd q = false → s q = zOut q) →
      (if (∀ i, mkCfg s (G.inputs i) = x i) ∧ (∀ j, mkCfg s (G.outputs j) = y j)
        then ∏ ν : G.Node, G.localAmp ν (mkCfg s) else 0) =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj)) *
        (∏ q : Fin (n + m), (Complex.exp (Complex.I * (ph q : ℂ))) ^ (s q).val) *
        (∏ e : GraphEdge (n + m) adj, (-1 : ℂ) ^ (s e.1.1 * s e.1.2).val) *
        (∏ q : { q : Fin (n + m) // Hbd q = true },
          (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q.1 * s q.1).val) := by
    intro s hs
    have hbd : (∀ i, mkCfg s (G.inputs i) = x i) ∧ (∀ j, mkCfg s (G.outputs j) = y j) :=
      ⟨fun i ↦ by change zOut (finSumFinEquiv (.inl i)) = x i; simp [zOut],
       fun j ↦ by change zOut (finSumFinEquiv (.inr j)) = y j; simp [zOut]⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hbd).elim]
    change (∏ ν : Fin (n + m) ⊕
      (GraphEdge (n + m) adj ⊕ { q : Fin (n + m) // Hbd q = true }),
      G.localAmp ν (mkCfg s)) = _
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hZ : ∀ q : Fin (n + m),
        G.localAmp (Sum.inl q : G.Node) (mkCfg s) =
          (Complex.exp (Complex.I * (ph q : ℂ))) ^ (s q).val := by
      intro q
      let νq : G.Node := Sum.inl q
      rw [G.localAmp_Z (ν := νq) rfl]
      have hconst : ∀ w ∈ G.adjWires νq, mkCfg s w = s q := by
        intro w hw
        have hadj := (G.mem_adjWires_iff νq w).mp hw
        cases w with
        | inl q' =>
          obtain ⟨rfl, hH⟩ := hadj
          exact (hs q hH).symm
        | inr w' =>
          cases w' with
          | inl eb => rcases eb with ⟨e, b⟩; cases b <;> exact congrArg s hadj
          | inr q' => exact congrArg s hadj
      have hne : (G.adjWires νq).Nonempty := by
        cases hH : Hbd q with
        | false =>
          let wbd : G.Wire := Sum.inl q
          exact ⟨wbd, (G.mem_adjWires_iff νq wbd).mpr ⟨rfl, hH⟩⟩
        | true =>
          let win : G.Wire := Sum.inr (.inr ⟨q, hH⟩)
          exact ⟨win, (G.mem_adjWires_iff νq win).mpr rfl⟩
      obtain ⟨w₀, hw₀⟩ := hne
      rcases zmod2_cases (s q) with hsq | hsq
      · have h0 : ∀ w ∈ G.adjWires νq, mkCfg s w = 0 :=
          fun w hw ↦ (hconst w hw).trans hsq
        have hnot1 : ¬ ∀ w ∈ G.adjWires νq, mkCfg s w = 1 := fun h1 ↦
          (by decide : (0 : ZMod 2) ≠ 1) ((h0 w₀ hw₀).symm.trans (h1 w₀ hw₀))
        rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim,
          hsq, ZMod.val_zero, pow_zero, mul_zero, add_zero]
      · have h1 : ∀ w ∈ G.adjWires νq, mkCfg s w = 1 :=
          fun w hw ↦ (hconst w hw).trans hsq
        have hnot0 : ¬ ∀ w ∈ G.adjWires νq, mkCfg s w = 0 := fun h0 ↦
          (by decide : (0 : ZMod 2) ≠ 1) ((h0 w₀ hw₀).symm.trans (h1 w₀ hw₀))
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          hsq, ZMod.val_one, pow_one, mul_one, zero_add]
        rfl
    have hHe : ∀ e : GraphEdge (n + m) adj,
        G.localAmp (Sum.inr (.inl e) : G.Node) (mkCfg s) =
          (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (s e.1.1 * s e.1.2).val := by
      intro e
      let νe : G.Node := Sum.inr (.inl e)
      let wf : G.Wire := Sum.inr (.inl (e, false))
      let wt : G.Wire := Sum.inr (.inl (e, true))
      have hset : G.adjWires νe = {wf, wt} := by
        ext w; rw [G.mem_adjWires_iff νe w, Finset.mem_insert, Finset.mem_singleton]
        cases w with
        | inl _ => simp [νe, wf, wt, G, graphStateDiagram]
        | inr w' =>
          cases w' with
          | inr _ => simp [νe, wf, wt, G, graphStateDiagram]
          | inl eb =>
            rcases eb with ⟨e', b⟩
            cases b <;> simp [νe, wf, wt, G, graphStateDiagram, eq_comm]
      exact G.localAmp_H_pair (h := νe) rfl
        (by intro h; cases (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2) hset (mkCfg s)
    have hHb : ∀ q : { q : Fin (n + m) // Hbd q = true },
        G.localAmp (Sum.inr (.inr q) : G.Node) (mkCfg s) =
          (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q.1 * s q.1).val := by
      intro q
      let νq : G.Node := Sum.inr (.inr q)
      let w1 : G.Wire := Sum.inl q.1
      let w2 : G.Wire := Sum.inr (.inr q)
      have hset : G.adjWires νq = {w1, w2} := by
        ext w; rw [G.mem_adjWires_iff νq w, Finset.mem_insert, Finset.mem_singleton]
        cases w with
        | inl q' => simp [νq, w1, w2, G, graphStateDiagram, eq_comm]
        | inr w' =>
          cases w' with
          | inl _ => simp [νq, w1, w2, G, graphStateDiagram]
          | inr q' => simp [νq, w1, w2, G, graphStateDiagram, eq_comm]
      exact G.localAmp_H_pair (h := νq) rfl (by intro h; nomatch h) hset (mkCfg s)
    simp_rw [hZ, hHe, hHb, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hzero_other : ∀ cfg : G.Wire → ZMod 2,
      (¬ ∃ s : Fin (n + m) → ZMod 2,
        (∀ q, Hbd q = false → s q = zOut q) ∧ cfg = mkCfg s) →
      (if (∀ i, cfg (G.inputs i) = x i) ∧ (∀ j, cfg (G.outputs j) = y j)
        then ∏ ν : G.Node, G.localAmp ν cfg else 0) = 0 := by
    intro cfg hnot
    by_cases hbd : (∀ i, cfg (G.inputs i) = x i) ∧ (∀ j, cfg (G.outputs j) = y j)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hbd).elim]
      have hbd_q : ∀ q : Fin (n + m), cfg (.inl q) = zOut q := fun q ↦ by
        cases hq : finSumFinEquiv.symm q with
        | inl i =>
          have hEq : q = finSumFinEquiv (.inl i) := by
            have := congrArg finSumFinEquiv hq; simpa using this
          subst hEq
          have hi := hbd.1 i
          change cfg (.inl (finSumFinEquiv (.inl i))) = x i at hi
          simpa [zOut] using hi
        | inr j =>
          have hEq : q = finSumFinEquiv (.inr j) := by
            have := congrArg finSumFinEquiv hq; simpa using this
          subst hEq
          have hj := hbd.2 j
          change cfg (.inl (finSumFinEquiv (.inr j))) = y j at hj
          simpa [zOut] using hj
      let s : Fin (n + m) → ZMod 2 := fun q ↦
        if hH : Hbd q = true then cfg (.inr (.inr ⟨q, hH⟩)) else zOut q
      have hs_false : ∀ q, Hbd q = false → s q = zOut q := fun q hH ↦ by
        simp [s, hH]
      have hne : cfg ≠ mkCfg s := fun hEq ↦ hnot ⟨s, hs_false, hEq⟩
      have hex : ∃ e : GraphEdge (n + m) adj, ∃ b : Bool,
          cfg (.inr (.inl (e, b))) ≠ mkCfg s (.inr (.inl (e, b))) := by
        by_contra hall
        push Not at hall
        apply hne; funext w
        cases w with
        | inl q => exact hbd_q q
        | inr w' =>
          cases w' with
          | inl eb => exact hall eb.1 eb.2
          | inr q => simp [mkCfg, s, q.2]
      obtain ⟨e, b, hneb⟩ := hex
      let q : Fin (n + m) := if b then e.1.2 else e.1.1
      let νq : G.Node := Sum.inl q
      let we : G.Wire := Sum.inr (.inl (e, b))
      have hmem_e : we ∈ G.adjWires νq := (G.mem_adjWires_iff νq we).mpr (by cases b <;> rfl)
      have hmem_ref : ∃ wref ∈ G.adjWires νq, cfg wref = s q := by
        cases hH : Hbd q with
        | false =>
          let wbd : G.Wire := Sum.inl q
          exact ⟨wbd, (G.mem_adjWires_iff νq wbd).mpr ⟨rfl, hH⟩,
            (hbd_q q).trans (hs_false q hH).symm⟩
        | true =>
          let win : G.Wire := Sum.inr (.inr ⟨q, hH⟩)
          exact ⟨win, (G.mem_adjWires_iff νq win).mpr rfl, by simp [s, hH, win]⟩
      obtain ⟨wref, hwref, hcfg_ref⟩ := hmem_ref
      have hdiff : cfg we ≠ cfg wref := by
        rw [hcfg_ref]
        cases b
        · exact hneb
        · exact hneb
      have hamp0 : G.localAmp νq cfg = 0 := by
        rw [G.localAmp_Z (ν := νq) rfl]
        have hnot0 : ¬ ∀ w ∈ G.adjWires νq, cfg w = 0 := fun h0 ↦
          hdiff ((h0 we hmem_e).trans (h0 wref hwref).symm)
        have hnot1 : ¬ ∀ w ∈ G.adjWires νq, cfg w = 1 := fun h1 ↦
          hdiff ((h1 we hmem_e).trans (h1 wref hwref).symm)
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim, mul_zero, add_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ νq) hamp0
    · simp [hbd]
  let Sgood : Finset (Fin (n + m) → ZMod 2) :=
    Finset.univ.filter fun s ↦ ∀ q, Hbd q = false → s q = zOut q
  have hLHS : (∑ cfg : G.Wire → ZMod 2,
      if (∀ i, cfg (G.inputs i) = x i) ∧ (∀ j, cfg (G.outputs j) = y j)
      then ∏ ν : G.Node, G.localAmp ν cfg else 0) =
      ∑ s ∈ Sgood,
        ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj)) *
        (∏ q : Fin (n + m), (Complex.exp (Complex.I * (ph q : ℂ))) ^ (s q).val) *
        (∏ e : GraphEdge (n + m) adj, (-1 : ℂ) ^ (s e.1.1 * s e.1.2).val) *
        (∏ q : { q : Fin (n + m) // Hbd q = true },
          (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q.1 * s q.1).val) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Sgood.image mkCfg))]
    · rw [Finset.sum_image (fun s₁ hs₁ s₂ hs₂ hEq ↦
        hmk_inj s₁ s₂ (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2 hEq)]
      exact Finset.sum_congr rfl fun s hs ↦ hval_mk s (Finset.mem_filter.mp hs).2
    · intro cfg _ hnot
      apply hzero_other cfg
      rintro ⟨s, hs, rfl⟩
      exact hnot (Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
  rw [hLHS, Finset.mul_sum]
  let pairEquiv : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ (Fin (n + m) → ZMod 2) :=
    { toFun := fun xy q ↦ (finSumFinEquiv.symm q).elim xy.1 xy.2
      invFun := fun s ↦
        (fun i ↦ s (finSumFinEquiv (.inl i)), fun j ↦ s (finSumFinEquiv (.inr j)))
      left_inv := fun ⟨a, b⟩ ↦ by ext i <;> simp
      right_inv := fun s ↦ by
        funext q
        cases hq : finSumFinEquiv.symm q with
        | inl i =>
          have hEq : finSumFinEquiv (.inl i) = q := by
            have := congrArg finSumFinEquiv hq; simpa using this.symm
          change (finSumFinEquiv.symm q).elim _ _ = s q
          rw [hq]; exact congrArg s hEq
        | inr j =>
          have hEq : finSumFinEquiv (.inr j) = q := by
            have := congrArg finSumFinEquiv hq; simpa using this.symm
          change (finSumFinEquiv.symm q).elim _ _ = s q
          rw [hq]; exact congrArg s hEq }
  have hRHS : (∑ x' : Fin n → ZMod 2, ∑ y' : Fin m → ZMod 2,
      hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) y y' *
        (graphStateDiagram n m adj ph (fun _ ↦ false) c).eval y' x' *
        hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) x' x) =
      ∑ s : Fin (n + m) → ZMod 2,
        c * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj)) *
          (∏ q : Fin (n + m), (Complex.exp (Complex.I * (ph q : ℂ))) ^ (s q).val) *
          (∏ e : GraphEdge (n + m) adj, (-1 : ℂ) ^ (s e.1.1 * s e.1.2).val) *
          (∏ q : Fin (n + m),
            if Hbd q then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * s q).val
            else if zOut q = s q then 1 else 0) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv pairEquiv]
    rintro ⟨x', y'⟩
    rw [eval_graphStateDiagram_noH]
    have hHprod :
        hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) y y' *
          hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) x' x =
        ∏ q : Fin (n + m),
          if Hbd q then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * pairEquiv (x', y') q).val
          else if zOut q = pairEquiv (x', y') q then 1 else 0 := by
      have hreidx :
          (∏ a : Fin n ⊕ Fin m,
            if Hbd (finSumFinEquiv a) then
              (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut (finSumFinEquiv a) *
                pairEquiv (x', y') (finSumFinEquiv a)).val
            else if zOut (finSumFinEquiv a) = pairEquiv (x', y') (finSumFinEquiv a)
              then 1 else 0) =
          ∏ q : Fin (n + m),
            if Hbd q then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * pairEquiv (x', y') q).val
            else if zOut q = pairEquiv (x', y') q then 1 else 0 :=
        Fintype.prod_equiv finSumFinEquiv _ _ fun _ ↦ rfl
      rw [← hreidx, Fintype.prod_sum_type, mul_comm]
      congr 1
      · simp only [hadamardLayer]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [zOut, pairEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inl]
        refine ite_congr rfl (fun _ ↦ by rw [mul_comm (x' i) (x i)])
          (fun _ ↦ ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl))
      · simp only [hadamardLayer]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [zOut, pairEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
    dsimp only [pairEquiv, Equiv.coe_fn_mk] at hHprod ⊢
    calc
      hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) y y' *
          (c * (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) *
            (∏ q : Fin (n + m), (Complex.exp (Complex.I * (ph q : ℂ))) ^
              ((finSumFinEquiv.symm q).elim x' y').val) *
            (∏ e : GraphEdge (n + m) adj,
              (-1 : ℂ) ^ ((finSumFinEquiv.symm e.1.1).elim x' y' *
                (finSumFinEquiv.symm e.1.2).elim x' y').val)) *
          hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) x' x
        = c * (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) *
            (∏ q : Fin (n + m), (Complex.exp (Complex.I * (ph q : ℂ))) ^
              ((finSumFinEquiv.symm q).elim x' y').val) *
            (∏ e : GraphEdge (n + m) adj,
              (-1 : ℂ) ^ ((finSumFinEquiv.symm e.1.1).elim x' y' *
                (finSumFinEquiv.symm e.1.2).elim x' y').val) *
            (hadamardLayer (fun j ↦ Hbd (finSumFinEquiv (.inr j))) y y' *
              hadamardLayer (fun i ↦ Hbd (finSumFinEquiv (.inl i))) x' x) := by ring
      _ = _ := by rw [hHprod]
  rw [hRHS]
  rw [← Finset.sum_subset (Finset.subset_univ Sgood)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsF := (Finset.mem_filter.mp hs).2
    have hprodH : (∏ q : Fin (n + m),
        if Hbd q then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * s q).val
        else if zOut q = s q then 1 else 0) =
        ∏ q : { q : Fin (n + m) // Hbd q = true },
          (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q.1 * s q.1).val := by
      rw [← Finset.prod_subtype (Finset.univ.filter fun q : Fin (n + m) ↦ Hbd q = true)
        (by simp) (fun q ↦ (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * s q).val)]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun q : Fin (n + m) ↦ Hbd q = true)]
      have h1 : (∏ q ∈ Finset.univ.filter (fun q : Fin (n + m) ↦ Hbd q = true),
          if Hbd q then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * s q).val
          else if zOut q = s q then 1 else 0) =
          ∏ q ∈ Finset.univ.filter (fun q : Fin (n + m) ↦ Hbd q = true),
            (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * s q).val :=
        Finset.prod_congr rfl fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
      have h2 : (∏ q ∈ Finset.univ.filter (fun q : Fin (n + m) ↦ ¬ Hbd q = true),
          if Hbd q then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q * s q).val
          else if zOut q = s q then 1 else 0) = 1 :=
        Finset.prod_eq_one fun q hq ↦ by
          have hf : Hbd q = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hq).2
          simp [hf, (hsF q hf).symm]
      rw [h1, h2, mul_one]
    rw [hprodH]
    change c * _ = _
    ring
  · intro s _ hnot
    have hex : ∃ q : Fin (n + m), Hbd q = false ∧ s q ≠ zOut q := by
      by_contra h; push Not at h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨q, hH, hne⟩ := hex
    have h0 : (∏ q' : Fin (n + m),
        if Hbd q' then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (zOut q' * s q').val
        else if zOut q' = s q' then 1 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hH, Ne.symm hne])
    rw [h0, mul_zero]

end GraphStateDiagram

end Papers.arxiv_2603_09580
