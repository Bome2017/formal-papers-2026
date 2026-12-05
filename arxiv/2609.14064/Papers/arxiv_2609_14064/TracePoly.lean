module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kochrekar, A. S. Garge, "Matrices
   over non-commutative rings as sums of fifth and seventh powers", arXiv:2609.14064,
   https://arxiv.org/abs/2609.14064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14064.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Computable Non-Commutative Polynomial and Matrix-Trace Normalization

Provides a canonical sorted list representation `NCPoly n` for non-commutative polynomials
over `ℤ` in `n` variables, together with computable cyclic-sum and matrix-trace-power
normalizers whose kernel reductions agree with ring evaluation `ncEval` and `Matrix.trace`.

## Main declarations
* `NCMonom`, `NCPoly`, `monomCmp` — canonical sorted representation of non-commutative
  polynomials over `ℤ`.
* `ncZero`, `ncOne`, `ncVar`, `ncInt`, `ncNeg`, `ncSmul`, `ncAddStep`, `ncAdd`, `ncSub`,
  `ncMulTerm`, `ncMul`, `ncPow`, `ncSum`, `ncProd` — computable polynomial operations via pure
  structural recursion.
* `ncCyclicSum`, `ncCyclicSum5`, `ncCyclicSum7` — computable cyclic sums matching `cyclicSum`.
* `ncMatId`, `ncMatMul`, `ncMatPow`, `ncMatTrace`, `ncMatTracePow` — computable matrix
  operations and fast trace-of-power evaluation via concrete row lists.
* `ncEval` and `ncEval_*` soundness theorems, plus `ncEval_eq_of_eq` and
  `ncEval_eq_zero_of_eq`.

## Source correspondence
* Supports computational polynomial and matrix-trace identities in
  `waring-noncomm-final.tex`: Remark `\label{r52}`, Lemma `\label{lbi5}`,
  Lemma `\label{lcalc52}`, Lemma `\label{lcalc53}`, Lemma `\label{lcalc73}`,
  Lemma `\label{lbi7}`, and Theorem `\label{t74}`.
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

/-- Non-commutative monomial in `n` variables `Fin n`, represented as a list of indices. -/
abbrev NCMonom (n : ℕ) := List (Fin n)

/-- Non-commutative polynomial over `ℤ` in `n` variables as a list of `(monomial, coeff)`. -/
abbrev NCPoly (n : ℕ) := List (NCMonom n × ℤ)

/-- Purely structural lexicographical comparison on `NCMonom n`. -/
@[expose] def monomCmp {n : ℕ} : NCMonom n → NCMonom n → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match Nat.beq x.1 y.1 with
      | true => monomCmp xs ys
      | false =>
          match Nat.ble x.1 y.1 with
          | true => .lt
          | false => .gt

/-- Zero polynomial `0`. -/
@[expose] def ncZero {n : ℕ} : NCPoly n := []

/-- Unit polynomial `1`. -/
@[expose] def ncOne {n : ℕ} : NCPoly n := [([], 1)]

/-- Variable `x_i` (`i : Fin n`). -/
@[expose] def ncVar {n : ℕ} (i : Fin n) : NCPoly n := [([i], 1)]

/-- Integer constant `c` embedded into `NCPoly n`. -/
@[expose] def ncInt {n : ℕ} (c : ℤ) : NCPoly n :=
  match c with
  | .ofNat 0 => []
  | _ => [([], c)]

/-- Additive inverse `-p`. -/
@[expose] def ncNeg {n : ℕ} (p : NCPoly n) : NCPoly n :=
  p.map fun t ↦ (t.1, -t.2)

/-- Integer scalar multiple `c • p`. -/
@[expose] def ncSmul {n : ℕ} (c : ℤ) (p : NCPoly n) : NCPoly n :=
  match c with
  | .ofNat 0 => []
  | _ => p.map fun t ↦ (t.1, c * t.2)

/-- Single-step merge of leading term `(m₁, c₁)` and tail merge callback `addTail` into `q`. -/
@[expose] def ncAddStep {n : ℕ} (m₁ : NCMonom n) (c₁ : ℤ) (p' : NCPoly n)
    (addTail : NCPoly n → NCPoly n) : NCPoly n → NCPoly n
  | [] => (m₁, c₁) :: p'
  | (m₂, c₂) :: q' =>
      match monomCmp m₁ m₂ with
      | .lt => (m₁, c₁) :: addTail ((m₂, c₂) :: q')
      | .gt => (m₂, c₂) :: ncAddStep m₁ c₁ p' addTail q'
      | .eq =>
          match c₁ + c₂ with
          | .ofNat 0 => addTail q'
          | c => (m₁, c) :: addTail q'

/-- Canonical sum `p + q` via pure structural recursion. -/
@[expose] def ncAdd {n : ℕ} : NCPoly n → NCPoly n → NCPoly n
  | [], q => q
  | (m₁, c₁) :: p', q => ncAddStep m₁ c₁ p' (ncAdd p') q

/-- Difference `p - q`. -/
@[expose] def ncSub {n : ℕ} (p q : NCPoly n) : NCPoly n :=
  ncAdd p (ncNeg q)

/-- Left multiplication of `q` by a single term `(m, c)`. -/
@[expose] def ncMulTerm {n : ℕ} (m : NCMonom n) (c : ℤ) (q : NCPoly n) : NCPoly n :=
  match c with
  | .ofNat 0 => []
  | _ => q.map fun t ↦ (m ++ t.1, c * t.2)

/-- Product `p * q` via pure structural recursion. -/
@[expose] def ncMul {n : ℕ} : NCPoly n → NCPoly n → NCPoly n
  | [], _ => []
  | _, [] => []
  | (m, c) :: p', q => ncAdd (ncMulTerm m c q) (ncMul p' q)

/-- Power `p ^ k` via structural recursion on `k : ℕ`. -/
@[expose] def ncPow {n : ℕ} (p : NCPoly n) : ℕ → NCPoly n
  | 0 => ncOne
  | k + 1 =>
      match k with
      | 0 => p
      | _ => ncMul p (ncPow p k)

/-- Sum of a list of non-commutative polynomials. -/
@[expose] def ncSum {n : ℕ} : List (NCPoly n) → NCPoly n
  | [] => []
  | p :: ps => ncAdd p (ncSum ps)

/-- Product of a list of non-commutative polynomials. -/
@[expose] def ncProd {n : ℕ} : List (NCPoly n) → NCPoly n
  | [] => ncOne
  | p :: ps => ncMul p (ncProd ps)

/-- General `k`-fold cyclic sum of polynomials. -/
@[expose] def ncCyclicSum {k n : ℕ} (v : Fin k → NCPoly n) : NCPoly n :=
  ncSum ((List.finRange k).map fun j ↦ ncProd ((List.finRange k).map fun i ↦ v (i + j)))

/-- Specialized 5-fold cyclic sum `C(p₁, p₂, p₃, p₄, p₅)`. -/
@[expose] def ncCyclicSum5 {n : ℕ} (p₁ p₂ p₃ p₄ p₅ : NCPoly n) : NCPoly n :=
  ncSum
    [ ncMul p₁ (ncMul p₂ (ncMul p₃ (ncMul p₄ p₅)))
    , ncMul p₂ (ncMul p₃ (ncMul p₄ (ncMul p₅ p₁)))
    , ncMul p₃ (ncMul p₄ (ncMul p₅ (ncMul p₁ p₂)))
    , ncMul p₄ (ncMul p₅ (ncMul p₁ (ncMul p₂ p₃)))
    , ncMul p₅ (ncMul p₁ (ncMul p₂ (ncMul p₃ p₄))) ]

/-- Specialized 7-fold cyclic sum `C(p₁, p₂, p₃, p₄, p₅, p₆, p₇)`. -/
@[expose] def ncCyclicSum7 {n : ℕ} (p₁ p₂ p₃ p₄ p₅ p₆ p₇ : NCPoly n) : NCPoly n :=
  ncSum
    [ ncMul p₁ (ncMul p₂ (ncMul p₃ (ncMul p₄ (ncMul p₅ (ncMul p₆ p₇)))))
    , ncMul p₂ (ncMul p₃ (ncMul p₄ (ncMul p₅ (ncMul p₆ (ncMul p₇ p₁)))))
    , ncMul p₃ (ncMul p₄ (ncMul p₅ (ncMul p₆ (ncMul p₇ (ncMul p₁ p₂)))))
    , ncMul p₄ (ncMul p₅ (ncMul p₆ (ncMul p₇ (ncMul p₁ (ncMul p₂ p₃)))))
    , ncMul p₅ (ncMul p₆ (ncMul p₇ (ncMul p₁ (ncMul p₂ (ncMul p₃ p₄)))))
    , ncMul p₆ (ncMul p₇ (ncMul p₁ (ncMul p₂ (ncMul p₃ (ncMul p₄ p₅)))))
    , ncMul p₇ (ncMul p₁ (ncMul p₂ (ncMul p₃ (ncMul p₄ (ncMul p₅ p₆))))) ]

/-- Evaluation of `p : NCPoly n` under variable assignment `ρ : Fin n → R`. -/
def ncEval {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (p : NCPoly n) : R :=
  (p.map fun t ↦ t.2 • (t.1.map ρ).prod).sum

theorem ncEval_def {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (p : NCPoly n) :
    ncEval ρ p = (p.map fun t ↦ t.2 • (t.1.map ρ).prod).sum := by
  unfold ncEval
  rfl

private theorem eq_of_monomCmp_eq {n : ℕ} :
    ∀ {u v : NCMonom n}, monomCmp u v = .eq → u = v
  | [], [] => fun _ ↦ rfl
  | [], _ :: _ => by simp [monomCmp]
  | _ :: _, [] => by simp [monomCmp]
  | x :: xs, y :: ys => by
      intro h
      simp only [monomCmp] at h
      cases hbeq : Nat.beq x.1 y.1 with
      | true =>
          rw [hbeq] at h
          rw [Fin.ext (Nat.eq_of_beq_eq_true hbeq), eq_of_monomCmp_eq h]
      | false =>
          rw [hbeq] at h
          cases hble : Nat.ble x.1 y.1 <;> simp [hble] at h

private theorem ncEval_nil {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) :
    ncEval ρ ([] : NCPoly n) = 0 := by
  simp [ncEval_def]

private theorem ncEval_cons {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    (t : NCMonom n × ℤ) (p : NCPoly n) :
    ncEval ρ (t :: p) = t.2 • (t.1.map ρ).prod + ncEval ρ p := by
  simp [ncEval_def]

@[simp]
theorem ncEval_ncZero {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) :
    ncEval ρ (ncZero : NCPoly n) = 0 := by
  simp [ncZero, ncEval_def]

@[simp]
theorem ncEval_ncOne {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) :
    ncEval ρ (ncOne : NCPoly n) = 1 := by
  simp [ncOne, ncEval_def]

@[simp]
theorem ncEval_ncVar {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (i : Fin n) :
    ncEval ρ (ncVar i) = ρ i := by
  simp [ncVar, ncEval_def]

private theorem ncInt_of_ne_zero {n : ℕ} {c : ℤ} (hc : c ≠ 0) :
    ncInt (n := n) c = [([], c)] := by
  cases c with
  | ofNat k => cases k with | zero => contradiction | succ k => rfl
  | negSucc k => rfl

@[simp]
theorem ncEval_ncInt {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (c : ℤ) :
    ncEval ρ (ncInt c : NCPoly n) = (c : R) := by
  by_cases hc : c = 0
  · subst hc
    rw [show ncInt (n := n) 0 = [] from rfl, ncEval_nil]
    simp
  · simp [ncInt_of_ne_zero hc, ncEval_def]

@[simp]
theorem ncEval_ncNeg {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (p : NCPoly n) :
    ncEval ρ (ncNeg p) = -ncEval ρ p := by
  induction p with
  | nil => simp [ncNeg, ncEval_nil]
  | cons t p ih =>
      simp only [ncNeg, List.map_cons, ncEval_cons] at ih ⊢
      rw [ih, neg_zsmul, neg_add]

private theorem ncSmul_of_ne_zero {n : ℕ} {c : ℤ} (hc : c ≠ 0) (p : NCPoly n) :
    ncSmul c p = p.map fun t ↦ (t.1, c * t.2) := by
  cases c with
  | ofNat k => cases k with | zero => contradiction | succ k => rfl
  | negSucc k => rfl

@[simp]
theorem ncEval_ncSmul {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (c : ℤ) (p : NCPoly n) :
    ncEval ρ (ncSmul c p) = c • ncEval ρ p := by
  by_cases hc : c = 0
  · subst hc
    rw [show ncSmul (0 : ℤ) p = [] from rfl, ncEval_nil, zero_smul]
  · rw [ncSmul_of_ne_zero hc]
    induction p with
    | nil => simp [ncEval_nil]
    | cons t p ih =>
        simp only [List.map_cons, ncEval_cons] at ih ⊢
        rw [ih, smul_add, mul_smul]

private theorem ncEval_ncAddStep {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    (m₁ : NCMonom n) (c₁ : ℤ) (p' : NCPoly n) (addTail : NCPoly n → NCPoly n)
    (hTail : ∀ q, ncEval ρ (addTail q) = ncEval ρ p' + ncEval ρ q) (q : NCPoly n) :
    ncEval ρ (ncAddStep m₁ c₁ p' addTail q) =
      c₁ • (m₁.map ρ).prod + ncEval ρ p' + ncEval ρ q := by
  induction q with
  | nil => simp only [ncAddStep, ncEval_cons, ncEval_nil, add_zero]
  | cons t₂ q' ihq =>
      rcases t₂ with ⟨m₂, c₂⟩
      simp only [ncAddStep]
      cases hcmp : monomCmp m₁ m₂ with
      | lt =>
          simp only [ncEval_cons, hTail ((m₂, c₂) :: q')]
          abel
      | gt =>
          simp only [ncEval_cons, ihq]
          abel
      | eq =>
          have hm : m₁ = m₂ := eq_of_monomCmp_eq hcmp
          subst hm
          have hsum : (c₁ + c₂) • (m₁.map ρ).prod =
              c₁ • (m₁.map ρ).prod + c₂ • (m₁.map ρ).prod := add_zsmul _ c₁ c₂
          cases hadd : c₁ + c₂ with
          | ofNat k =>
              cases k with
              | zero =>
                  have hz : c₁ • (m₁.map ρ).prod + c₂ • (m₁.map ρ).prod = 0 := by
                    rw [← hsum, hadd]
                    exact zero_smul ℤ _
                  simp only [hTail q', ncEval_cons]
                  calc
                    ncEval ρ p' + ncEval ρ q' =
                        (0 + ncEval ρ p') + ncEval ρ q' := by rw [zero_add]
                    _ = (c₁ • (m₁.map ρ).prod + c₂ • (m₁.map ρ).prod +
                          ncEval ρ p') + ncEval ρ q' := by rw [hz]
                    _ = c₁ • (m₁.map ρ).prod + ncEval ρ p' +
                          (c₂ • (m₁.map ρ).prod + ncEval ρ q') := by abel
              | succ k =>
                  simp only [ncEval_cons, hTail q']
                  rw [← hadd, hsum]
                  abel
          | negSucc k =>
              simp only [ncEval_cons, hTail q']
              rw [← hadd, hsum]
              abel

@[simp]
theorem ncEval_ncAdd {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (p q : NCPoly n) :
    ncEval ρ (ncAdd p q) = ncEval ρ p + ncEval ρ q := by
  induction p generalizing q with
  | nil => simp [ncAdd, ncEval_nil]
  | cons t₁ p' ih =>
      rcases t₁ with ⟨m₁, c₁⟩
      simp only [ncAdd, ncEval_cons]
      exact ncEval_ncAddStep ρ m₁ c₁ p' (ncAdd p') ih q

@[simp]
theorem ncEval_ncSub {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (p q : NCPoly n) :
    ncEval ρ (ncSub p q) = ncEval ρ p - ncEval ρ q := by
  simp [ncSub, sub_eq_add_neg]

private theorem ncMulTerm_of_ne_zero {n : ℕ} (m : NCMonom n) {c : ℤ} (hc : c ≠ 0)
    (q : NCPoly n) :
    ncMulTerm m c q = q.map fun t ↦ (m ++ t.1, c * t.2) := by
  cases c with
  | ofNat k => cases k with | zero => contradiction | succ k => rfl
  | negSucc k => rfl

@[simp]
theorem ncEval_ncMulTerm {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    (m : NCMonom n) (c : ℤ) (q : NCPoly n) :
    ncEval ρ (ncMulTerm m c q) = (c • (m.map ρ).prod) * ncEval ρ q := by
  by_cases hc : c = 0
  · subst hc
    rw [show ncMulTerm m (0 : ℤ) q = [] from rfl, ncEval_nil, zero_smul, zero_mul]
  · rw [ncMulTerm_of_ne_zero m hc]
    induction q with
    | nil => simp [ncEval_nil]
    | cons t q ih =>
        simp only [List.map_cons, ncEval_cons] at ih ⊢
        rw [ih, mul_add, List.map_append, List.prod_append, mul_smul, ← mul_smul_comm,
          ← smul_mul_assoc]

@[simp]
theorem ncEval_ncMul {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (p q : NCPoly n) :
    ncEval ρ (ncMul p q) = ncEval ρ p * ncEval ρ q := by
  induction p with
  | nil => simp [ncMul, ncEval_nil]
  | cons t p ih =>
      rcases t with ⟨m, c⟩
      cases q with
      | nil => simp [ncMul, ncEval_nil]
      | cons t₂ q' =>
          simp only [ncMul, ncEval_ncAdd, ncEval_ncMulTerm, ih, ncEval_cons, add_mul]

@[simp]
theorem ncEval_ncPow {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (p : NCPoly n) (k : ℕ) :
    ncEval ρ (ncPow p k) = (ncEval ρ p) ^ k := by
  induction k with
  | zero => simp [ncPow]
  | succ k ih =>
      cases k with
      | zero => simp [ncPow]
      | succ k =>
          simp only [ncPow] at ih ⊢
          rw [ncEval_ncMul, ih, ← pow_succ']

@[simp]
theorem ncEval_ncSum {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (ps : List (NCPoly n)) :
    ncEval ρ (ncSum ps) = (ps.map (ncEval ρ)).sum := by
  induction ps with
  | nil => simp [ncSum, ncEval_nil]
  | cons p ps ih => simp [ncSum, ih]

@[simp]
theorem ncEval_ncProd {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R) (ps : List (NCPoly n)) :
    ncEval ρ (ncProd ps) = (ps.map (ncEval ρ)).prod := by
  induction ps with
  | nil => simp [ncProd]
  | cons p ps ih => simp [ncProd, ih]

@[simp]
theorem ncEval_ncCyclicSum {R : Type*} [Ring R] {k n : ℕ} (ρ : Fin n → R)
    (v : Fin k → NCPoly n) :
    ncEval ρ (ncCyclicSum v) = cyclicSum (fun i ↦ ncEval ρ (v i)) := by
  simp only [ncCyclicSum, ncEval_ncSum, List.map_map, Function.comp_def, ncEval_ncProd]
  rw [cyclicSum_def, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp [cyclicProd_def]

@[simp]
theorem ncEval_ncCyclicSum5 {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    (p₁ p₂ p₃ p₄ p₅ : NCPoly n) :
    ncEval ρ (ncCyclicSum5 p₁ p₂ p₃ p₄ p₅) =
      cyclicSum ![ncEval ρ p₁, ncEval ρ p₂, ncEval ρ p₃, ncEval ρ p₄, ncEval ρ p₅] := by
  simp only [ncCyclicSum5, ncEval_ncSum, List.map_cons, List.map_nil, ncEval_ncMul,
    List.sum_cons, List.sum_nil, add_zero, cyclicSum_five, mul_assoc, add_assoc]

@[simp]
theorem ncEval_ncCyclicSum7 {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    (p₁ p₂ p₃ p₄ p₅ p₆ p₇ : NCPoly n) :
    ncEval ρ (ncCyclicSum7 p₁ p₂ p₃ p₄ p₅ p₆ p₇) =
      cyclicSum ![ncEval ρ p₁, ncEval ρ p₂, ncEval ρ p₃, ncEval ρ p₄, ncEval ρ p₅,
        ncEval ρ p₆, ncEval ρ p₇] := by
  simp only [ncCyclicSum7, ncEval_ncSum, List.map_cons, List.map_nil, ncEval_ncMul,
    List.sum_cons, List.sum_nil, add_zero, cyclicSum_seven, mul_assoc, add_assoc]

/-- Identity `m × m` polynomial matrix. -/
@[expose] def ncMatId (m n : ℕ) : Fin m → Fin m → NCPoly n :=
  fun i j ↦ match Nat.beq i.1 j.1 with | true => ncOne | false => ncZero

/-- Matrix product `A * B` for `m × m` polynomial matrices via `List.finRange m`. -/
@[expose] def ncMatMul {m n : ℕ} (A B : Fin m → Fin m → NCPoly n) :
    Fin m → Fin m → NCPoly n :=
  fun i j ↦ ncSum ((List.finRange m).map fun k ↦ ncMul (A i k) (B k j))

/-- Matrix power `M ^ k` for `m × m` polynomial matrices. -/
@[expose] def ncMatPow {m n : ℕ} (M : Fin m → Fin m → NCPoly n) :
    ℕ → Fin m → Fin m → NCPoly n
  | 0 => ncMatId m n
  | k + 1 =>
      match k with
      | 0 => M
      | _ => ncMatMul (ncMatPow M k) M

/-- Matrix trace for `m × m` polynomial matrices via `List.finRange m`. -/
@[expose] def ncMatTrace {m n : ℕ} (M : Fin m → Fin m → NCPoly n) : NCPoly n :=
  ncSum ((List.finRange m).map fun i ↦ M i i)

/-- Entrywise row addition on concrete polynomial rows. -/
@[expose] def ncRowAdd {n : ℕ} : List (NCPoly n) → List (NCPoly n) → List (NCPoly n)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ncAdd x y :: ncRowAdd xs ys

/-- Row-times-matrix product on concrete row grids, skipping `[]` entries. -/
@[expose] def ncGridRowMul {n : ℕ} :
    List (NCPoly n) → List (List (NCPoly n)) → List (NCPoly n)
  | [], _ => []
  | _ :: _, [] => []
  | [] :: as, _ :: bs => ncGridRowMul as bs
  | a :: as, b :: bs => ncRowAdd (b.map (ncMul a)) (ncGridRowMul as bs)

/-- Concrete `List (List (NCPoly n))` matrix multiplication. -/
@[expose] def ncGridMul {n : ℕ} (A B : List (List (NCPoly n))) : List (List (NCPoly n)) :=
  A.map fun row ↦ ncGridRowMul row B

/-- Concrete `(k + 1)`-st power of a row grid. -/
@[expose] def ncGridPow {n : ℕ} (G : List (List (NCPoly n))) :
    ℕ → List (List (NCPoly n))
  | 0 => G
  | k + 1 => ncGridMul G (ncGridPow G k)

/-- Dot product of row `r` with column `j` of grid `B`, skipping `[]` entries in `r`. -/
@[expose] def ncGridRowColDot {n : ℕ} (j : ℕ) :
    List (NCPoly n) → List (List (NCPoly n)) → NCPoly n
  | [], _ => []
  | _ :: _, [] => []
  | [] :: as, _ :: bs => ncGridRowColDot j as bs
  | a :: as, b :: bs => ncAdd (ncMul a (b.getD j [])) (ncGridRowColDot j as bs)

/-- Trace of the matrix product `A * B` on concrete row grids starting at row index `i`. -/
@[expose] def ncGridTraceMulAux {n : ℕ} :
    List (List (NCPoly n)) → List (List (NCPoly n)) → ℕ → NCPoly n
  | [], _, _ => []
  | r :: rs, B, i => ncAdd (ncGridRowColDot i r B) (ncGridTraceMulAux rs B (i + 1))

/-- Convert a matrix `Fin m → Fin m → NCPoly n` into a concrete row grid. -/
@[expose] def ncMatToGrid {m n : ℕ} (M : Fin m → Fin m → NCPoly n) :
    List (List (NCPoly n)) :=
  (List.finRange m).map fun i ↦ (List.finRange m).map fun j ↦ M i j

/-- Fast computable trace of `M ^ k` via concrete row grids. -/
@[expose] def ncMatTracePow {m n : ℕ} (M : Fin m → Fin m → NCPoly n) : ℕ → NCPoly n
  | 0 => ncInt (m : ℤ)
  | 1 => ncMatTrace M
  | k + 2 =>
      let G := ncMatToGrid M
      ncGridTraceMulAux G (ncGridPow G k) 0

@[simp]
theorem ncEval_ncMatId {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R) (i j : Fin m) :
    ncEval ρ (ncMatId m n i j) = (1 : Matrix (Fin m) (Fin m) R) i j := by
  simp only [ncMatId, Matrix.one_apply]
  cases hbeq : Nat.beq i.1 j.1 with
  | true =>
      have hij : i = j := Fin.ext (Nat.eq_of_beq_eq_true hbeq)
      simp [hij]
  | false =>
      have hij : i ≠ j := fun h ↦ by subst h; simp at hbeq
      simp [hij]

@[simp]
theorem ncEval_ncMatMul {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (A B : Fin m → Fin m → NCPoly n) (i j : Fin m) :
    ncEval ρ (ncMatMul A B i j) =
      (Matrix.of (fun r c ↦ ncEval ρ (A r c)) *
        Matrix.of (fun r c ↦ ncEval ρ (B r c))) i j := by
  simp [ncMatMul, Matrix.mul_apply, Fin.sum_univ_def, List.map_map, Function.comp_def]

@[simp]
theorem ncEval_ncMatPow {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (M : Fin m → Fin m → NCPoly n) (k : ℕ) (i j : Fin m) :
    ncEval ρ (ncMatPow M k i j) = ((Matrix.of fun r c ↦ ncEval ρ (M r c)) ^ k) i j := by
  induction k generalizing i j with
  | zero => simp [ncMatPow]
  | succ k ih =>
      cases k with
      | zero => simp [ncMatPow]
      | succ k =>
          change ncEval ρ (ncMatMul (ncMatPow M (k + 1)) M i j) = _
          rw [pow_succ, ncEval_ncMatMul]
          simp only [Matrix.mul_apply, Matrix.of_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [ih i r]

@[simp]
theorem ncEval_ncMatTrace {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (M : Fin m → Fin m → NCPoly n) :
    ncEval ρ (ncMatTrace M) = (Matrix.of fun i j ↦ ncEval ρ (M i j)).trace := by
  simp [ncMatTrace, Matrix.trace, Fin.sum_univ_def, List.map_map, Function.comp_def]

private theorem ncEval_ncRowAdd_getD {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    (xs ys : List (NCPoly n)) (j : ℕ) :
    ncEval ρ ((ncRowAdd xs ys).getD j []) =
      ncEval ρ (xs.getD j []) + ncEval ρ (ys.getD j []) := by
  induction xs generalizing ys j with
  | nil => simp [ncRowAdd, ncEval_nil]
  | cons x xs ih =>
      cases ys with
      | nil => simp [ncRowAdd, ncEval_nil]
      | cons y ys =>
          cases j with
          | zero => simp [ncRowAdd]
          | succ j =>
              rw [ncRowAdd, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
              exact ih ys j

private theorem getD_map_ncMul {n : ℕ} (a : NCPoly n) (b : List (NCPoly n)) (j : ℕ) :
    (b.map (ncMul a)).getD j [] = ncMul a (b.getD j []) := by
  induction b generalizing j with
  | nil =>
      cases a <;> simp [ncMul]
  | cons x xs ih =>
      cases j with
      | zero => simp
      | succ j =>
          rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
          exact ih j

private theorem ncEval_ncGridRowMul_getD {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (row : List (NCPoly n)) (B : List (List (NCPoly n)))
    (f : Fin m → R) (N : Matrix (Fin m) (Fin m) R)
    (hrow : row.length = m ∧ ∀ k : Fin m, ncEval ρ (row.getD k.1 []) = f k)
    (hB : B.length = m ∧ ∀ k j : Fin m, ncEval ρ ((B.getD k.1 []).getD j.1 []) = N k j)
    (j : Fin m) :
    ncEval ρ ((ncGridRowMul row B).getD j.1 []) = ∑ k : Fin m, f k * N k j := by
  rcases hrow with ⟨hrlen, hf⟩
  rcases hB with ⟨hBlen, hN⟩
  rw [Fin.sum_univ_def]
  have aux : ∀ (l : List (NCPoly n)) (G : List (List (NCPoly n))),
      l.length = G.length →
      ncEval ρ ((ncGridRowMul l G).getD j.1 []) =
        ((List.finRange l.length).map fun k ↦
          ncEval ρ (l.getD k.1 []) * ncEval ρ ((G.getD k.1 []).getD j.1 [])).sum := by
    intro l
    induction l with
    | nil =>
        intro G hl
        simp [ncGridRowMul, ncEval_nil]
    | cons a as iha =>
        intro G hl
        cases G with
        | nil => simp at hl
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            have ih' := iha bs hl
            rw [List.length_cons, List.finRange_succ]
            simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
              Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
            cases a with
            | nil =>
                simp only [ncGridRowMul, ncEval_nil, zero_mul, zero_add]
                exact ih'
            | cons t ts =>
                simp only [ncGridRowMul, ncEval_ncRowAdd_getD, getD_map_ncMul, ncEval_ncMul]
                rw [ih']
  rw [aux row B (hrlen.trans hBlen.symm)]
  have hf' : (List.finRange row.length).map (fun k ↦ ncEval ρ (row.getD k.1 []) *
      ncEval ρ ((B.getD k.1 []).getD j.1 [])) =
      (List.finRange m).map (fun k ↦ f k * N k j) := by
    subst hrlen
    refine List.map_congr_left fun k _ ↦ ?_
    rw [hf k, hN k j]
  exact congrArg List.sum hf'

private theorem ncGridMul_length {n : ℕ} (A B : List (List (NCPoly n))) :
    (ncGridMul A B).length = A.length :=
  List.length_map _

private theorem ncGridMul_getD {n : ℕ} (A B : List (List (NCPoly n))) (i : ℕ) :
    (ncGridMul A B).getD i [] = ncGridRowMul (A.getD i []) B := by
  induction A generalizing i with
  | nil => simp [ncGridMul, ncGridRowMul]
  | cons r rs ih =>
      cases i with
      | zero => simp [ncGridMul]
      | succ i =>
          rw [ncGridMul, List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
          exact ih i

private theorem ncEval_ncGridRowColDot {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (row : List (NCPoly n)) (B : List (List (NCPoly n)))
    (f : Fin m → R) (N : Matrix (Fin m) (Fin m) R)
    (hrow : row.length = m ∧ ∀ k : Fin m, ncEval ρ (row.getD k.1 []) = f k)
    (hB : B.length = m ∧ ∀ k j : Fin m, ncEval ρ ((B.getD k.1 []).getD j.1 []) = N k j)
    (j : Fin m) :
    ncEval ρ (ncGridRowColDot j.1 row B) = ∑ k : Fin m, f k * N k j := by
  rcases hrow with ⟨hrlen, hf⟩
  rcases hB with ⟨hBlen, hN⟩
  rw [Fin.sum_univ_def]
  have aux : ∀ (l : List (NCPoly n)) (G : List (List (NCPoly n))),
      l.length = G.length →
      ncEval ρ (ncGridRowColDot j.1 l G) =
        ((List.finRange l.length).map fun k ↦
          ncEval ρ (l.getD k.1 []) * ncEval ρ ((G.getD k.1 []).getD j.1 [])).sum := by
    intro l
    induction l with
    | nil =>
        intro G hl
        simp [ncGridRowColDot, ncEval_nil]
    | cons a as iha =>
        intro G hl
        cases G with
        | nil => simp at hl
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            have ih' := iha bs hl
            rw [List.length_cons, List.finRange_succ]
            simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
              Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
            cases a with
            | nil =>
                simp only [ncGridRowColDot, ncEval_nil, zero_mul, zero_add]
                exact ih'
            | cons t ts =>
                simp only [ncGridRowColDot, ncEval_ncAdd, ncEval_ncMul]
                rw [ih']
  rw [aux row B (hrlen.trans hBlen.symm)]
  have hf' : (List.finRange row.length).map (fun k ↦ ncEval ρ (row.getD k.1 []) *
      ncEval ρ ((B.getD k.1 []).getD j.1 [])) =
      (List.finRange m).map (fun k ↦ f k * N k j) := by
    subst hrlen
    refine List.map_congr_left fun k _ ↦ ?_
    rw [hf k, hN k j]
  exact congrArg List.sum hf'

private theorem ncMatToGrid_spec {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (M : Fin m → Fin m → NCPoly n) :
    (ncMatToGrid M).length = m ∧
      (∀ i : Fin m, ((ncMatToGrid M).getD i.1 []).length = m) ∧
      (∀ i j : Fin m, ncEval ρ (((ncMatToGrid M).getD i.1 []).getD j.1 []) =
        ncEval ρ (M i j)) := by
  refine ⟨by simp [ncMatToGrid], fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp [ncMatToGrid, List.getD_eq_getElem?_getD]
  · simp [ncMatToGrid, List.getD_eq_getElem?_getD]

private theorem ncGridPow_spec {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (M : Fin m → Fin m → NCPoly n) (k : ℕ) :
    (ncGridPow (ncMatToGrid M) k).length = m ∧
      ∀ i j : Fin m,
        ncEval ρ (((ncGridPow (ncMatToGrid M) k).getD i.1 []).getD j.1 []) =
          ((Matrix.of fun r c ↦ ncEval ρ (M r c)) ^ (k + 1)) i j := by
  have hM := ncMatToGrid_spec ρ M
  induction k with
  | zero =>
      refine ⟨hM.1, fun i j ↦ ?_⟩
      simpa [ncGridPow] using hM.2.2 i j
  | succ k ih =>
      rcases ih with ⟨ihLen, ihVal⟩
      refine ⟨by simp [ncGridPow, ncGridMul_length, hM.1], fun i j ↦ ?_⟩
      simp only [ncGridPow, ncGridMul_getD]
      rw [ncEval_ncGridRowMul_getD ρ ((ncMatToGrid M).getD i.1 [])
        (ncGridPow (ncMatToGrid M) k)
        (fun c ↦ ncEval ρ (M i c))
        ((Matrix.of fun r c ↦ ncEval ρ (M r c)) ^ (k + 1))
        ⟨hM.2.1 i, fun c ↦ hM.2.2 i c⟩ ⟨ihLen, ihVal⟩ j]
      conv_rhs => rw [pow_succ', Matrix.mul_apply]
      rfl

private theorem ncEval_ncGridTraceMulAux {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (A B : List (List (NCPoly n)))
    (MA MB : Matrix (Fin m) (Fin m) R)
    (hA : A.length = m ∧ (∀ i : Fin m, (A.getD i.1 []).length = m) ∧
      ∀ i j : Fin m, ncEval ρ ((A.getD i.1 []).getD j.1 []) = MA i j)
    (hB : B.length = m ∧ ∀ i j : Fin m, ncEval ρ ((B.getD i.1 []).getD j.1 []) = MB i j) :
    ncEval ρ (ncGridTraceMulAux A B 0) = (MA * MB).trace := by
  rcases hA with ⟨hAlen, hArow, hAval⟩
  have aux : ∀ (l : List (List (NCPoly n))) (s : ℕ) (hsl : s + l.length = m),
      (∀ (i : ℕ) (hi : i < l.length), (l.getD i []).length = m ∧
        ∀ j : Fin m, ncEval ρ ((l.getD i []).getD j.1 []) = MA ⟨s + i, by omega⟩ j) →
      ncEval ρ (ncGridTraceMulAux l B s) =
        ∑ i : Fin l.length, (MA * MB) ⟨s + i.1, by have := i.isLt; omega⟩
          ⟨s + i.1, by have := i.isLt; omega⟩ := by
    intro l
    induction l with
    | nil =>
        intro s _ _
        simp [ncGridTraceMulAux, ncEval_nil]
    | cons r rs ihl =>
        intro s hsl hr
        simp only [List.length_cons] at hsl ⊢
        rw [Fin.sum_univ_succ]
        simp only [ncGridTraceMulAux, ncEval_ncAdd]
        have hr0 := hr 0 (by simp)
        simp only [List.getD_cons_zero, Nat.add_zero] at hr0
        have hdot := ncEval_ncGridRowColDot ρ r B
          (fun k ↦ MA ⟨s, by omega⟩ k) MB hr0 hB ⟨s, by omega⟩
        have hih := ihl (s + 1) (by omega) fun i hi ↦ by
          have hri := hr (i + 1) (by simp only [List.length_cons]; omega)
          simp only [List.getD_cons_succ] at hri
          refine ⟨hri.1, fun j ↦ ?_⟩
          rw [hri.2 j]
          have hcast : (⟨s + (i + 1), by omega⟩ : Fin m) = ⟨s + 1 + i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hcast]
        rw [hdot, hih]
        simp only [Matrix.mul_apply, Fin.val_zero, Nat.add_zero, Fin.val_succ]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast : (⟨s + (i.1 + 1), by have := i.isLt; omega⟩ : Fin m) =
            ⟨s + 1 + i.1, by have := i.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hcast]
  have h0 := aux A 0 (by omega) fun i hi ↦ by
    let hi' : Fin m := ⟨i, by omega⟩
    have hzi : (⟨0 + i, by omega⟩ : Fin m) = hi' := Fin.ext (Nat.zero_add i)
    refine ⟨hArow hi', fun j ↦ ?_⟩
    rw [hzi]
    exact hAval hi' j
  rw [h0, Matrix.trace]
  subst hAlen
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply]

@[simp]
theorem ncEval_ncMatTracePow {R : Type*} [Ring R] {m n : ℕ} (ρ : Fin n → R)
    (M : Fin m → Fin m → NCPoly n) (k : ℕ) :
    ncEval ρ (ncMatTracePow M k) = ((Matrix.of fun i j ↦ ncEval ρ (M i j)) ^ k).trace := by
  cases k with
  | zero =>
      simp [ncMatTracePow, Matrix.trace]
  | succ k =>
      cases k with
      | zero => simp [ncMatTracePow]
      | succ k =>
          simp only [ncMatTracePow]
          have hM := ncMatToGrid_spec ρ M
          have hP := ncGridPow_spec ρ M k
          rw [ncEval_ncGridTraceMulAux ρ (ncMatToGrid M) (ncGridPow (ncMatToGrid M) k)
            (Matrix.of fun i j ↦ ncEval ρ (M i j))
            ((Matrix.of fun i j ↦ ncEval ρ (M i j)) ^ (k + 1)) hM hP, ← pow_succ']

/-- Equality bridge for normalized polynomial equivalence `p = q`. -/
theorem ncEval_eq_of_eq {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    {p q : NCPoly n} (h : p = q) :
    ncEval ρ p = ncEval ρ q :=
  congrArg (ncEval ρ) h

/-- Zero bridge for a polynomial normalizing to `[]`. -/
theorem ncEval_eq_zero_of_eq {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    {p : NCPoly n} (h : p = []) :
    ncEval ρ p = 0 := by
  rw [h, ncEval_nil]

end

end Papers.arxiv_2609_14064
