module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize
public import Papers.arxiv_2607_22524.SignMagnitude
public import Papers.arxiv_2607_22524.Bezout

import CslibFrontier.Computability.Circuit.Bird
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense Matrix Products, Certificate Composition, Bird Determinant, and Preparation

Instrumented matrix arithmetic executions and complementary-minor preparation for Junye Ji,
*Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form in Lean 4*
(`arXiv:2607.22524`), Sections 3.2, 6.2--6.3, 7.1, and Appendix A.1.

## Main definitions

* `dotTermBound`, `matMulBound`, `compBound`: closed bounds `T`, `MatMul`, `Comp`
  (`eq:dotbound`--`eq:compbound`).
* `birdIterWidth`, `birdEntryCost`, `detExecBound`, `prepBound`: Bird determinant and
  preparation bounds (`eq:detexecapp`, `eq:prep0`--`eq:preprec`).
* `matMulExec`, `certComposePure`, `certComposeExec`: dense square products and four-product
  certificate composition.
* `birdDetExec`: instrumented Bird division-free determinant verified against `Matrix.det`
  via `Cslib.Circuits.Bird.spec_eq_det`.
* `HasNonzeroLeadingMinors`, `preparePure`, `prepareExec`: deterministic complementary-minor
  row preparation.

## Main results

* `matMulExec_val`, `matMulExec_cost_le`: value alignment and `MatMul(n, l, r)` cost bound.
* `certComposeExec_val`, `certComposePure_cert`, `certComposeExec_cost_le`: certificate
  composition correctness and `Comp(n, l, r)` cost bound.
* `birdDetExec_val`, `birdDetExec_cost_le`: Bird determinant equals `A.det` with cost `≤ Det(n, b)`.
* `prepareExec_val`, `preparePure_spec`, `prepareExec_cost_le`: preparation establishes
  nonzero leading principal minors with cost `≤ Prep(n, b)`.
-/

public section

namespace Papers.arxiv_2607_22524

open Matrix

/-! ### Closed matrix, composition, Bird determinant, and preparation cost bounds -/

/-- Dot-product term cost bound `T(n, l, r)` (`eq:dotbound`). -/
@[expose] def dotTermBound (n l r : ℕ) : ℕ :=
  mulCost l r + addCost (l + r) (n * (l + r + 1))

/-- Dense square product cost bound `MatMul(n, l, r) = n^3 * T(n, l, r)` (`eq:matmulbound`). -/
@[expose] def matMulBound (n l r : ℕ) : ℕ :=
  n ^ 3 * dotTermBound n l r

/-- Four-product certificate composition bound `Comp(n, l, r)` (`eq:compbound`). -/
@[expose] def compBound (n l r : ℕ) : ℕ :=
  2 * matMulBound n l r + 2 * matMulBound n r l

/-- Bird iteration entry width `I(n, b, s) = s * (Nat.size n + b + 3) + b + 2` (Appendix A.1). -/
@[expose] def birdIterWidth (n b s : ℕ) : ℕ :=
  s * (n.size + b + 3) + b + 2

/-- Bird single-entry cost bound `E_det(n, b, c)` (Appendix A.1). -/
@[expose] def birdEntryCost (n b c : ℕ) : ℕ :=
  let Δ := n * (c + 1)
  let Θ := n * (c + b + 1)
  n * addCost c Δ + 1 + mulCost Δ b + n * dotTermBound n c b +
    addCost (Δ + b) Θ + mulCost 1 Δ

/-- Bird determinant execution cost bound `Det(n, b)` (`eq:detexecapp`). -/
@[expose] def detExecBound (n b : ℕ) : ℕ :=
  n ^ 3 * birdEntryCost n b (birdIterWidth n b n) + mulCost 1 (birdIterWidth n b n)

/-- Complementary-minor preparation cost recurrence `Prep(n, b)` (`eq:prep0`--`eq:preprec`). -/
@[expose] def prepBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (k + 1) * (detExecBound k b + 1) + prepBound k b

/-- Base case `prepBound 0 b = 0` (`eq:prep0`). -/
@[simp] theorem prepBound_zero (b : ℕ) : prepBound 0 b = 0 := rfl

/-- Recursive step `prepBound (k + 1) b = (k + 1) * (Det(k, b) + 1) + Prep(k, b)`
(`eq:preprec`). -/
theorem prepBound_succ (k b : ℕ) :
    prepBound (k + 1) b = (k + 1) * (detExecBound k b + 1) + prepBound k b := rfl

/-- Monotonicity of `dotTermBound`. -/
theorem dotTermBound_mono {n₁ n₂ l₁ l₂ r₁ r₂ : ℕ}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hr : r₁ ≤ r₂) :
    dotTermBound n₁ l₁ r₁ ≤ dotTermBound n₂ l₂ r₂ := by
  unfold dotTermBound
  have h1 := mulCost_mono hl hr
  have h2 := addCost_mono (Nat.add_le_add hl hr)
    (Nat.mul_le_mul hn (show l₁ + r₁ + 1 ≤ l₂ + r₂ + 1 by omega))
  omega

/-- Monotonicity of `matMulBound`. -/
theorem matMulBound_mono {n₁ n₂ l₁ l₂ r₁ r₂ : ℕ}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hr : r₁ ≤ r₂) :
    matMulBound n₁ l₁ r₁ ≤ matMulBound n₂ l₂ r₂ := by
  unfold matMulBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hn 3) (dotTermBound_mono hn hl hr)

/-- Monotonicity of `compBound`. -/
theorem compBound_mono {n₁ n₂ l₁ l₂ r₁ r₂ : ℕ}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hr : r₁ ≤ r₂) :
    compBound n₁ l₁ r₁ ≤ compBound n₂ l₂ r₂ := by
  unfold compBound
  have h1 := matMulBound_mono hn hl hr
  have h2 := matMulBound_mono hn hr hl
  omega

/-- Monotonicity of `birdIterWidth`. -/
theorem birdIterWidth_mono {n₁ n₂ b₁ b₂ s₁ s₂ : ℕ}
    (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) (hs : s₁ ≤ s₂) :
    birdIterWidth n₁ b₁ s₁ ≤ birdIterWidth n₂ b₂ s₂ := by
  unfold birdIterWidth
  have hsz : n₁.size ≤ n₂.size := Nat.size_le_size hn
  have hm := Nat.mul_le_mul hs (show n₁.size + b₁ + 3 ≤ n₂.size + b₂ + 3 by omega)
  omega

/-- Monotonicity of `birdEntryCost`. -/
theorem birdEntryCost_mono {n₁ n₂ b₁ b₂ c₁ c₂ : ℕ}
    (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    birdEntryCost n₁ b₁ c₁ ≤ birdEntryCost n₂ b₂ c₂ := by
  unfold birdEntryCost
  dsimp only
  have hΔ : n₁ * (c₁ + 1) ≤ n₂ * (c₂ + 1) := Nat.mul_le_mul hn (by omega)
  have hΘ : n₁ * (c₁ + b₁ + 1) ≤ n₂ * (c₂ + b₂ + 1) := Nat.mul_le_mul hn (by omega)
  have t1 := Nat.mul_le_mul hn (addCost_mono hc hΔ)
  have t2 := mulCost_mono hΔ hb
  have t3 := Nat.mul_le_mul hn (dotTermBound_mono hn hc hb)
  have t4 := addCost_mono (Nat.add_le_add hΔ hb) hΘ
  have t5 := mulCost_mono (le_refl 1) hΔ
  omega

/-- Monotonicity of `detExecBound`. -/
theorem detExecBound_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    detExecBound n₁ b₁ ≤ detExecBound n₂ b₂ := by
  unfold detExecBound
  have hi := birdIterWidth_mono hn hb hn
  have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left hn 3) (birdEntryCost_mono hn hb hi)
  have h2 := mulCost_mono (le_refl 1) hi
  omega

/-- Monotonicity of `prepBound` in width `b`. -/
theorem prepBound_mono_right {n b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    prepBound n b₁ ≤ prepBound n b₂ := by
  induction n with
  | zero => simp [prepBound]
  | succ k ih =>
    simp only [prepBound]
    have hd := detExecBound_mono (le_refl k) hb
    have hm := Nat.mul_le_mul_left (k + 1) (show detExecBound k b₁ + 1 ≤ detExecBound k b₂ + 1 by
      omega)
    omega

/-! ### Instrumented dot product and dense matrix multiplication -/

/-- Recursive instrumented partial dot product over indices `0, ..., k - 1`. -/
def dotExecAux (n : ℕ) (u v : Fin n → ℤ) : (k : ℕ) → k ≤ n → ℤ × List ArithCharge
  | 0, _ => (0, [])
  | k + 1, hk =>
      let prev := dotExecAux n u v k (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩
      let x := u idx
      let y := v idx
      let m := signMagnitudeMulRun x y
      let a := signMagnitudeAddRun m.val prev.1
      (a.val, prev.2 ++ [.mul x y m rfl, .add m.val prev.1 a rfl])

/-- Instrumented dot product of two length-`n` integer vectors. -/
def dotExec {n : ℕ} (u v : Fin n → ℤ) : ℤ × List ArithCharge :=
  dotExecAux n u v n (le_refl n)

private theorem dotExecAux_spec {n l r : ℕ} (u v : Fin n → ℤ)
    (hu : ∀ i, integerBitLength (u i) ≤ l) (hv : ∀ i, integerBitLength (v i) ≤ r) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (dotExecAux n u v k hk).1 = ∑ j : Fin k, u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ *
        v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ∧
      integerBitLength (dotExecAux n u v k hk).1 ≤ k * (l + r + 1) ∧
      traceCost (dotExecAux n u v k hk).2 ≤ k * dotTermBound n l r := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [dotExecAux]
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    simp only [dotExecAux]
    set prev := dotExecAux n u v k (Nat.le_of_succ_le hk)
    set idx : Fin n := ⟨k, hk⟩
    set m := signMagnitudeMulRun (u idx) (v idx)
    set a := signMagnitudeAddRun m.val prev.1
    have hm_val : m.val = u idx * v idx := signMagnitudeMulRun_val (u idx) (v idx)
    have ha_val : a.val = u idx * v idx + prev.1 := by
      rw [signMagnitudeAddRun_val, hm_val]
    have hsum : a.val = ∑ j : Fin (k + 1),
        u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ * v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
      rw [Fin.sum_univ_castSucc, ha_val, hprev.1, add_comm]
      rfl
    have hm_bl : integerBitLength m.val ≤ l + r := by
      rw [hm_val]
      exact le_trans (integerBitLength_mul_le _ _) (Nat.add_le_add (hu idx) (hv idx))
    have ha_bl : integerBitLength a.val ≤ (k + 1) * (l + r + 1) := by
      rw [signMagnitudeAddRun_val]
      have h1 := integerBitLength_add_le m.val prev.1
      have hprev_bl := hprev.2.1
      have hmax : max (integerBitLength m.val) (integerBitLength prev.1) ≤
          k * (l + r + 1) + (l + r) := by
        apply max_le <;> omega
      rw [Nat.succ_mul]
      omega
    have hm_cost : m.cost ≤ mulCost l r :=
      le_trans (signMagnitudeMulRun_cost_le _ _) (mulCost_mono (hu idx) (hv idx))
    have hprev_n : integerBitLength prev.1 ≤ n * (l + r + 1) :=
      le_trans hprev.2.1 (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hk))
    have ha_cost : a.cost ≤ addCost (l + r) (n * (l + r + 1)) :=
      le_trans (signMagnitudeAddRun_cost_le _ _) (addCost_mono hm_bl hprev_n)
    have htrace : traceCost (prev.2 ++ [.mul (u idx) (v idx) m rfl, .add m.val prev.1 a rfl]) ≤
        (k + 1) * dotTermBound n l r := by
      rw [traceCost_append, traceCost_cons, traceCost_cons, traceCost_nil,
        ArithCharge.cost_mul, ArithCharge.cost_add, Nat.succ_mul]
      have hpc := hprev.2.2
      unfold dotTermBound at hpc ⊢
      omega
    exact ⟨hsum, ha_bl, htrace⟩

/-- Value correctness of `dotExec`: returns exact `∑ j, u j * v j`. -/
theorem dotExec_val {n : ℕ} (u v : Fin n → ℤ) :
    (dotExec u v).1 = ∑ j : Fin n, u j * v j := by
  have h := dotExecAux_spec u v
    (l := Finset.univ.sup fun i ↦ integerBitLength (u i))
    (r := Finset.univ.sup fun i ↦ integerBitLength (v i))
    (fun i ↦ Finset.le_sup (f := fun i ↦ integerBitLength (u i)) (Finset.mem_univ i))
    (fun i ↦ Finset.le_sup (f := fun i ↦ integerBitLength (v i)) (Finset.mem_univ i))
    n (le_refl n)
  exact h.1

/-- Cost bound of `dotExec`: `≤ n * T(n, l, r)`. -/
theorem dotExec_cost_le {n l r : ℕ} {u v : Fin n → ℤ}
    (hu : ∀ i, integerBitLength (u i) ≤ l) (hv : ∀ i, integerBitLength (v i) ≤ r) :
    traceCost (dotExec u v).2 ≤ n * dotTermBound n l r :=
  (dotExecAux_spec u v hu hv n (le_refl n)).2.2

/-- Instrumented dense square matrix multiplication emitting every executed multiplication
and addition leaf in row-major order. -/
def matMulExec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ × List ArithCharge :=
  let entry := fun i j ↦ dotExec (fun k ↦ A i k) (fun k ↦ B k j)
  let M := Matrix.of fun i j ↦ (entry i j).1
  let tr := ((List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦ (entry i j).2).flatten
  (M, tr)

/-- Value correctness of `matMulExec`: returns exact `A * B`. -/
theorem matMulExec_val {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (matMulExec A B).1 = A * B := by
  ext i j
  simp only [matMulExec, Matrix.of_apply, Matrix.mul_apply]
  exact dotExec_val (fun k ↦ A i k) (fun k ↦ B k j)

private theorem list_sum_map_le {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)
    omega

/-- Cost bound of `matMulExec`: `traceCost (matMulExec A B).2 ≤ MatMul(n, l, r)`
(`eq:matmulbound`). -/
theorem matMulExec_cost_le {n l r : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ l) (hB : matrixBitLength B ≤ r) :
    traceCost (matMulExec A B).2 ≤ matMulBound n l r := by
  unfold matMulExec matMulBound
  dsimp only
  rw [traceCost_flatten]
  set traces := (List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦ (dotExec (fun k ↦ A i k) (fun k ↦ B k j)).2
  have hlen : traces.length = n * n := by
    unfold traces
    rw [List.length_flatMap]
    simp [List.length_map, List.length_finRange]
  have hmem : ∀ t ∈ traces, traceCost t ≤ n * dotTermBound n l r := by
    intro t ht
    unfold traces at ht
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨i, _, hi⟩
    rw [List.mem_map] at hi
    rcases hi with ⟨j, _, rfl⟩
    exact dotExec_cost_le
      (fun k ↦ le_trans (integerBitLength_entry_le_matrixBitLength A i k) hA)
      (fun k ↦ le_trans (integerBitLength_entry_le_matrixBitLength B k j) hB)
  have hsum := list_sum_map_le traces traceCost (n * dotTermBound n l r) hmem
  rw [hlen] at hsum
  have hpow : n * n * (n * dotTermBound n l r) = n ^ 3 * dotTermBound n l r := by ring
  omega

/-! ### Four-product certificate composition -/

/-- Pure composition of two two-sided certificates: `c₁` transforms `A ↦ M`, `c₂` transforms
`M ↦ S`, yielding `(S, c₂.U * c₁.U, c₁.U⁻¹ * c₂.U⁻¹, c₁.V * c₂.V, c₂.V⁻¹ * c₁.V⁻¹)`. -/
def certComposePure {n : ℕ} (c₁ c₂ : SmithData n) : SmithData n where
  smith := c₂.smith
  leftMul := c₂.leftMul * c₁.leftMul
  leftInv := c₁.leftInv * c₂.leftInv
  rightMul := c₁.rightMul * c₂.rightMul
  rightInv := c₂.rightInv * c₁.rightInv

/-- Smith matrix of `certComposePure c₁ c₂`. -/
@[simp] theorem certComposePure_smith {n : ℕ} (c₁ c₂ : SmithData n) :
    (certComposePure c₁ c₂).smith = c₂.smith := by rfl

/-- Left multiplier of `certComposePure c₁ c₂`. -/
@[simp] theorem certComposePure_leftMul {n : ℕ} (c₁ c₂ : SmithData n) :
    (certComposePure c₁ c₂).leftMul = c₂.leftMul * c₁.leftMul := by rfl

/-- Left inverse of `certComposePure c₁ c₂`. -/
@[simp] theorem certComposePure_leftInv {n : ℕ} (c₁ c₂ : SmithData n) :
    (certComposePure c₁ c₂).leftInv = c₁.leftInv * c₂.leftInv := by rfl

/-- Right multiplier of `certComposePure c₁ c₂`. -/
@[simp] theorem certComposePure_rightMul {n : ℕ} (c₁ c₂ : SmithData n) :
    (certComposePure c₁ c₂).rightMul = c₁.rightMul * c₂.rightMul := by rfl

/-- Right inverse of `certComposePure c₁ c₂`. -/
@[simp] theorem certComposePure_rightInv {n : ℕ} (c₁ c₂ : SmithData n) :
    (certComposePure c₁ c₂).rightInv = c₂.rightInv * c₁.rightInv := by rfl

/-- Instrumented four-product certificate composition executing all four dense products
(Section 3.3, Section 6.3). -/
def certComposeExec {n : ℕ} (c₁ c₂ : SmithData n) : SmithData n × List ArithCharge :=
  let uExec := matMulExec c₂.leftMul c₁.leftMul
  let uiExec := matMulExec c₁.leftInv c₂.leftInv
  let vExec := matMulExec c₁.rightMul c₂.rightMul
  let viExec := matMulExec c₂.rightInv c₁.rightInv
  (⟨c₂.smith, uExec.1, uiExec.1, vExec.1, viExec.1⟩,
    uExec.2 ++ uiExec.2 ++ vExec.2 ++ viExec.2)

/-- Alignment: `certComposeExec` computes the exact same five matrices as `certComposePure`. -/
theorem certComposeExec_val {n : ℕ} (c₁ c₂ : SmithData n) :
    (certComposeExec c₁ c₂).1 = certComposePure c₁ c₂ := by
  unfold certComposeExec certComposePure
  simp only [matMulExec_val]

/-- Correctness: composing valid two-sided certificates yields a valid two-sided certificate. -/
theorem certComposePure_cert {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {c₁ c₂ : SmithData n}
    (h₁ : IsTwoSidedCert A c₁) (h₂ : IsTwoSidedCert c₁.smith c₂) :
    IsTwoSidedCert A (certComposePure c₁ c₂) := by
  apply IsTwoSidedCert.mk_of_forward
  · change c₂.leftMul * c₁.leftMul * A * (c₁.rightMul * c₂.rightMul) = c₂.smith
    calc c₂.leftMul * c₁.leftMul * A * (c₁.rightMul * c₂.rightMul)
        = c₂.leftMul * (c₁.leftMul * A * c₁.rightMul) * c₂.rightMul := by
            simp only [Matrix.mul_assoc]
      _ = c₂.leftMul * c₁.smith * c₂.rightMul := by rw [h₁.forward]
      _ = c₂.smith := h₂.forward
  · change c₁.leftInv * c₂.leftInv * (c₂.leftMul * c₁.leftMul) = 1
    calc c₁.leftInv * c₂.leftInv * (c₂.leftMul * c₁.leftMul)
        = c₁.leftInv * (c₂.leftInv * c₂.leftMul) * c₁.leftMul := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₂.left_inv_mul, Matrix.mul_one, h₁.left_inv_mul]
  · change c₂.leftMul * c₁.leftMul * (c₁.leftInv * c₂.leftInv) = 1
    calc c₂.leftMul * c₁.leftMul * (c₁.leftInv * c₂.leftInv)
        = c₂.leftMul * (c₁.leftMul * c₁.leftInv) * c₂.leftInv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₁.left_mul_inv, Matrix.mul_one, h₂.left_mul_inv]
  · change c₂.rightInv * c₁.rightInv * (c₁.rightMul * c₂.rightMul) = 1
    calc c₂.rightInv * c₁.rightInv * (c₁.rightMul * c₂.rightMul)
        = c₂.rightInv * (c₁.rightInv * c₁.rightMul) * c₂.rightMul := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₁.right_inv_mul, Matrix.mul_one, h₂.right_inv_mul]
  · change c₁.rightMul * c₂.rightMul * (c₂.rightInv * c₁.rightInv) = 1
    calc c₁.rightMul * c₂.rightMul * (c₂.rightInv * c₁.rightInv)
        = c₁.rightMul * (c₂.rightMul * c₂.rightInv) * c₁.rightInv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₂.right_mul_inv, Matrix.mul_one, h₁.right_mul_inv]

/-- Entry-width bound on all four transformation matrices of `certComposePure c₁ c₂`. -/
theorem certComposePure_width_le {n l r : ℕ} {c₁ c₂ : SmithData n}
    (h₁U : matrixBitLength c₁.leftMul ≤ l) (h₁Ui : matrixBitLength c₁.leftInv ≤ l)
    (h₁V : matrixBitLength c₁.rightMul ≤ l) (h₁Vi : matrixBitLength c₁.rightInv ≤ l)
    (h₂U : matrixBitLength c₂.leftMul ≤ r) (h₂Ui : matrixBitLength c₂.leftInv ≤ r)
    (h₂V : matrixBitLength c₂.rightMul ≤ r) (h₂Vi : matrixBitLength c₂.rightInv ≤ r) :
    matrixBitLength (certComposePure c₁ c₂).leftMul ≤ n.size + l + r ∧
    matrixBitLength (certComposePure c₁ c₂).leftInv ≤ n.size + l + r ∧
    matrixBitLength (certComposePure c₁ c₂).rightMul ≤ n.size + l + r ∧
    matrixBitLength (certComposePure c₁ c₂).rightInv ≤ n.size + l + r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [certComposePure]
    have h := matrixBitLength_mul_le h₂U h₁U; omega
  · exact matrixBitLength_mul_le h₁Ui h₂Ui
  · exact matrixBitLength_mul_le h₁V h₂V
  · dsimp only [certComposePure]
    have h := matrixBitLength_mul_le h₂Vi h₁Vi; omega

/-- Cost bound of `certComposeExec`: `≤ Comp(n, l, r)` (`eq:compbound`). -/
theorem certComposeExec_cost_le {n l r : ℕ} {c₁ c₂ : SmithData n}
    (h₁U : matrixBitLength c₁.leftMul ≤ l) (h₁Ui : matrixBitLength c₁.leftInv ≤ l)
    (h₁V : matrixBitLength c₁.rightMul ≤ l) (h₁Vi : matrixBitLength c₁.rightInv ≤ l)
    (h₂U : matrixBitLength c₂.leftMul ≤ r) (h₂Ui : matrixBitLength c₂.leftInv ≤ r)
    (h₂V : matrixBitLength c₂.rightMul ≤ r) (h₂Vi : matrixBitLength c₂.rightInv ≤ r) :
    traceCost (certComposeExec c₁ c₂).2 ≤ compBound n l r := by
  unfold certComposeExec compBound
  dsimp only
  simp only [traceCost_append]
  have hu := matMulExec_cost_le h₂U h₁U
  have hui := matMulExec_cost_le h₁Ui h₂Ui
  have hv := matMulExec_cost_le h₁V h₂V
  have hvi := matMulExec_cost_le h₂Vi h₁Vi
  omega

/-! ### Instrumented Bird division-free determinant (Section 3.2, Appendix A.1) -/

/-- Instrumented sum of `f k` over indices `k : Fin n` strictly greater than `i` (i.e. `k ∈ Ioi i`),
computed sequentially over `k = i + 1, ..., n - 1`. -/
def tailSumExec (n : ℕ) (f : Fin n → ℤ) (i : ℕ) : (k : ℕ) → k ≤ n → ℤ × List ArithCharge
  | 0, _ => (0, [])
  | k + 1, hk =>
      let prev := tailSumExec n f i k (Nat.le_of_succ_le hk)
      if i < k then
        let term := f ⟨k, hk⟩
        let a := signMagnitudeAddRun term prev.1
        (a.val, prev.2 ++ [.add term prev.1 a rfl])
      else
        prev

private theorem tailSumExec_spec {n c : ℕ} (f : Fin n → ℤ) (i : Fin n)
    (hf : ∀ k, integerBitLength (f k) ≤ c) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (tailSumExec n f i.val k hk).1 =
        ∑ j : Fin n with i < j ∧ j.val < k, f j ∧
      integerBitLength (tailSumExec n f i.val k hk).1 ≤ k * (c + 1) ∧
      traceCost (tailSumExec n f i.val k hk).2 ≤ k * addCost c (n * (c + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [tailSumExec]
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    simp only [tailSumExec]
    set prev := tailSumExec n f i.val k (Nat.le_of_succ_le hk)
    have hset : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < k + 1) =
        if h : i.val < k then
          insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < k)
        else
          Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < k := by
      ext j
      split_ifs with hik <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff, Fin.lt_def] <;> omega
    by_cases hik : i.val < k
    · simp only [hik, ↓reduceIte, ↓reduceDIte] at hset ⊢
      set term := f ⟨k, hk⟩
      set a := signMagnitudeAddRun term prev.1
      have hnotmem : (⟨k, hk⟩ : Fin n) ∉
          Finset.univ.filter (fun j : Fin n ↦ i < j ∧ j.val < k) := by
        simp
      have hval : a.val =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ j.val < k + 1), f j := by
        rw [hset, Finset.sum_insert hnotmem, signMagnitudeAddRun_val, hprev.1]
      have hbl : integerBitLength a.val ≤ (k + 1) * (c + 1) := by
        rw [signMagnitudeAddRun_val]
        have h1 := integerBitLength_add_le term prev.1
        have h2 : integerBitLength term ≤ c := hf ⟨k, hk⟩
        have h3 := hprev.2.1
        have hmax : max (integerBitLength term) (integerBitLength prev.1) ≤ k * (c + 1) + c := by
          apply max_le <;> omega
        rw [Nat.succ_mul]; omega
      have hcost : traceCost (prev.2 ++ [.add term prev.1 a rfl]) ≤
          (k + 1) * addCost c (n * (c + 1)) := by
        rw [traceCost_append, traceCost_cons, traceCost_nil, ArithCharge.cost_add, Nat.succ_mul]
        have ha : a.cost ≤ addCost c (n * (c + 1)) :=
          le_trans (signMagnitudeAddRun_cost_le term prev.1)
            (addCost_mono (hf ⟨k, hk⟩) (le_trans hprev.2.1
              (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hk))))
        have hpc := hprev.2.2
        omega
      exact ⟨hval, hbl, hcost⟩
    · simp only [hik, ↓reduceIte, ↓reduceDIte] at hset ⊢
      refine ⟨by rw [hset]; exact hprev.1,
        le_trans hprev.2.1 (Nat.mul_le_mul_right _ (Nat.le_succ k)),
        le_trans hprev.2.2 (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩

/-- Instrumented tail dot product `∑_{k > i} u k * v k` over `k = 0, ..., n - 1`. -/
def tailDotExec (n : ℕ) (u v : Fin n → ℤ) (i : ℕ) : (k : ℕ) → k ≤ n → ℤ × List ArithCharge
  | 0, _ => (0, [])
  | k + 1, hk =>
      let prev := tailDotExec n u v i k (Nat.le_of_succ_le hk)
      if i < k then
        let idx : Fin n := ⟨k, hk⟩
        let m := signMagnitudeMulRun (u idx) (v idx)
        let a := signMagnitudeAddRun m.val prev.1
        (a.val, prev.2 ++ [.mul (u idx) (v idx) m rfl, .add m.val prev.1 a rfl])
      else
        prev

private theorem tailDotExec_spec {n c b : ℕ} (u v : Fin n → ℤ) (i : Fin n)
    (hu : ∀ k, integerBitLength (u k) ≤ c) (hv : ∀ k, integerBitLength (v k) ≤ b) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (tailDotExec n u v i.val k hk).1 =
        ∑ j : Fin n with i < j ∧ j.val < k, u j * v j ∧
      integerBitLength (tailDotExec n u v i.val k hk).1 ≤ k * (c + b + 1) ∧
      traceCost (tailDotExec n u v i.val k hk).2 ≤ k * dotTermBound n c b := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [tailDotExec]
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    simp only [tailDotExec]
    set prev := tailDotExec n u v i.val k (Nat.le_of_succ_le hk)
    have hset : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < k + 1) =
        if h : i.val < k then
          insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < k)
        else
          Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < k := by
      ext j
      split_ifs with hik <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff, Fin.lt_def] <;> omega
    by_cases hik : i.val < k
    · simp only [hik, ↓reduceIte, ↓reduceDIte] at hset ⊢
      set idx : Fin n := ⟨k, hk⟩
      set m := signMagnitudeMulRun (u idx) (v idx)
      set a := signMagnitudeAddRun m.val prev.1
      have hnotmem : idx ∉ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ j.val < k) := by
        simp [idx]
      have hm_val : m.val = u idx * v idx := signMagnitudeMulRun_val (u idx) (v idx)
      have hval : a.val =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ j.val < k + 1), u j * v j := by
        rw [hset, Finset.sum_insert hnotmem, signMagnitudeAddRun_val, hm_val, hprev.1]
      have hm_bl : integerBitLength m.val ≤ c + b := by
        rw [hm_val]
        exact le_trans (integerBitLength_mul_le _ _) (Nat.add_le_add (hu idx) (hv idx))
      have hbl : integerBitLength a.val ≤ (k + 1) * (c + b + 1) := by
        rw [signMagnitudeAddRun_val]
        have h1 := integerBitLength_add_le m.val prev.1
        have h3 := hprev.2.1
        have hmax : max (integerBitLength m.val) (integerBitLength prev.1) ≤
            k * (c + b + 1) + (c + b) := by
          apply max_le <;> omega
        rw [Nat.succ_mul]; omega
      have hcost : traceCost (prev.2 ++ [.mul (u idx) (v idx) m rfl, .add m.val prev.1 a rfl]) ≤
          (k + 1) * dotTermBound n c b := by
        rw [traceCost_append, traceCost_cons, traceCost_cons, traceCost_nil,
          ArithCharge.cost_mul, ArithCharge.cost_add, Nat.succ_mul]
        have hm : m.cost ≤ mulCost c b :=
          le_trans (signMagnitudeMulRun_cost_le _ _) (mulCost_mono (hu idx) (hv idx))
        have ha : a.cost ≤ addCost (c + b) (n * (c + b + 1)) :=
          le_trans (signMagnitudeAddRun_cost_le m.val prev.1)
            (addCost_mono hm_bl (le_trans hprev.2.1
              (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hk))))
        have hpc := hprev.2.2
        unfold dotTermBound at hpc ⊢
        omega
      exact ⟨hval, hbl, hcost⟩
    · simp only [hik, ↓reduceIte, ↓reduceDIte] at hset ⊢
      refine ⟨by rw [hset]; exact hprev.1,
        le_trans hprev.2.1 (Nat.mul_le_mul_right _ (Nat.le_succ k)),
        le_trans hprev.2.2 (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩

/-- Instrumented single-entry evaluation of Bird's step
`(-∑_{k > i} F k k) * A i j + ∑_{k > i} F i k * A k j`. -/
def birdStepEntryExec {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    ℤ × List ArithCharge :=
  let diagSum := tailSumExec n (fun k ↦ F k k) i.val n (le_refl n)
  let negDiag := signMagnitudeMulRun (-1) diagSum.1
  let prodDiag := signMagnitudeMulRun negDiag.val (A i j)
  let tailDot := tailDotExec n (fun k ↦ F i k) (fun k ↦ A k j) i.val n (le_refl n)
  let total := signMagnitudeAddRun prodDiag.val tailDot.1
  (total.val,
    diagSum.2 ++
    [.mul (-1) diagSum.1 negDiag rfl, .mul negDiag.val (A i j) prodDiag rfl] ++
    tailDot.2 ++
    [.add prodDiag.val tailDot.1 total rfl])

private theorem birdStepEntryExec_val {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (birdStepEntryExec A F i j).1 = BirdDet.Spec.stepEntry A F i j := by
  unfold birdStepEntryExec
  rw [BirdDet.Spec.stepEntry_eq]
  simp only [Matrix.of_apply, signMagnitudeAddRun_val, signMagnitudeMulRun_val]
  have hdiag := (tailSumExec_spec (c := matrixBitLength F) (fun k ↦ F k k) i
    (fun k ↦ integerBitLength_entry_le_matrixBitLength F k k) n (le_refl n)).1
  have hdot := (tailDotExec_spec (c := matrixBitLength F) (b := matrixBitLength A)
    (fun k ↦ F i k) (fun k ↦ A k j) i
    (fun k ↦ integerBitLength_entry_le_matrixBitLength F i k)
    (fun k ↦ integerBitLength_entry_le_matrixBitLength A k j) n (le_refl n)).1
  have hfilter : (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k.val < n) = Finset.Ioi i := by
    ext k; simp [Finset.mem_Ioi]
  rw [hfilter] at hdiag hdot
  rw [hdiag, hdot]
  ring

private theorem birdStepEntryExec_cost_le {n b c : ℕ} {A F : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ b) (hF : matrixBitLength F ≤ c) (i j : Fin n) :
    traceCost (birdStepEntryExec A F i j).2 ≤ birdEntryCost n b c := by
  unfold birdStepEntryExec birdEntryCost
  dsimp only
  simp only [traceCost_append, traceCost_cons, traceCost_nil,
    ArithCharge.cost_mul, ArithCharge.cost_add]
  have hdiag := tailSumExec_spec (c := c) (fun k ↦ F k k) i
    (fun k ↦ le_trans (integerBitLength_entry_le_matrixBitLength F k k) hF) n (le_refl n)
  have hdot := tailDotExec_spec (c := c) (b := b) (fun k ↦ F i k) (fun k ↦ A k j) i
    (fun k ↦ le_trans (integerBitLength_entry_le_matrixBitLength F i k) hF)
    (fun k ↦ le_trans (integerBitLength_entry_le_matrixBitLength A k j) hA) n (le_refl n)
  set dS := tailSumExec n (fun k ↦ F k k) i.val n (le_refl n)
  set negD := signMagnitudeMulRun (-1) dS.1
  set prodD := signMagnitudeMulRun negD.val (A i j)
  set tD := tailDotExec n (fun k ↦ F i k) (fun k ↦ A k j) i.val n (le_refl n)
  set tot := signMagnitudeAddRun prodD.val tD.1
  have hneg_bl : integerBitLength negD.val ≤ n * (c + 1) := by
    rw [signMagnitudeMulRun_val]
    simpa [neg_one_mul, integerBitLength_neg] using hdiag.2.1
  have hAij : integerBitLength (A i j) ≤ b :=
    le_trans (integerBitLength_entry_le_matrixBitLength A i j) hA
  have hprod_bl : integerBitLength prodD.val ≤ n * (c + 1) + b := by
    rw [signMagnitudeMulRun_val]
    exact le_trans (integerBitLength_mul_le _ _) (Nat.add_le_add hneg_bl hAij)
  have c_neg : negD.cost ≤ mulCost 1 (n * (c + 1)) := by
    refine le_trans (signMagnitudeMulRun_cost_le (-1) dS.1) ?_
    rw [integerBitLength_neg_one]
    exact mulCost_mono (le_refl 1) hdiag.2.1
  have c_prod : prodD.cost ≤ mulCost (n * (c + 1)) b :=
    le_trans (signMagnitudeMulRun_cost_le negD.val (A i j)) (mulCost_mono hneg_bl hAij)
  have c_tot : tot.cost ≤ addCost (n * (c + 1) + b) (n * (c + b + 1)) :=
    le_trans (signMagnitudeAddRun_cost_le prodD.val tD.1) (addCost_mono hprod_bl hdot.2.1)
  have h1 := hdiag.2.2
  have h2 := hdot.2.2
  omega

/-- Instrumented one-iteration matrix update for Bird's determinant algorithm. -/
def birdStepExec {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ × List ArithCharge :=
  let entry := fun i j ↦ birdStepEntryExec A F i j
  let M := Matrix.of fun i j ↦ (entry i j).1
  let tr := ((List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦ (entry i j).2).flatten
  (M, tr)

private theorem birdStepExec_val {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ) :
    (birdStepExec A F).1 = BirdDet.Spec.stepEntry A F := by
  ext i j
  simp only [birdStepExec, Matrix.of_apply]
  exact birdStepEntryExec_val A F i j

private theorem birdStep_bitLength_le {n b c : ℕ} {A F : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ b) (hF : matrixBitLength F ≤ c) :
    matrixBitLength (BirdDet.Spec.stepEntry A F) ≤ c + (n.size + b + 3) := by
  rw [BirdDet.Spec.stepEntry_eq, matrixBitLength_le_iff]
  intro i j
  simp only [Matrix.of_apply]
  have hdiag_bl : integerBitLength (-∑ k ∈ Finset.Ioi i, F k k) ≤ n.size + c := by
    rw [integerBitLength_neg]
    have hsum : ∑ k ∈ Finset.Ioi i, F k k =
        ∑ k : Fin n, (if i < k then F k k else 0) := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp [Finset.mem_Ioi]
    rw [hsum]
    apply integerBitLength_sum_fin_le
    intro k
    split_ifs
    · exact le_trans (integerBitLength_entry_le_matrixBitLength F k k) hF
    · simp
  have hterm1 : integerBitLength ((-∑ k ∈ Finset.Ioi i, F k k) * A i j) ≤ n.size + c + b :=
    le_trans (integerBitLength_mul_le _ _)
      (Nat.add_le_add hdiag_bl (le_trans (integerBitLength_entry_le_matrixBitLength A i j) hA))
  have hterm2 : integerBitLength (∑ k ∈ Finset.Ioi i, F i k * A k j) ≤ n.size + c + b := by
    have hsum : ∑ k ∈ Finset.Ioi i, F i k * A k j =
        ∑ k : Fin n, (if i < k then F i k * A k j else 0) := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp [Finset.mem_Ioi]
    rw [hsum, add_assoc]
    apply integerBitLength_sum_fin_le
    intro k
    split_ifs
    · exact le_trans (integerBitLength_mul_le _ _)
        (Nat.add_le_add (le_trans (integerBitLength_entry_le_matrixBitLength F i k) hF)
          (le_trans (integerBitLength_entry_le_matrixBitLength A k j) hA))
    · simp
  have hadd := integerBitLength_add_le ((-∑ k ∈ Finset.Ioi i, F k k) * A i j)
    (∑ k ∈ Finset.Ioi i, F i k * A k j)
  have hm : max (integerBitLength ((-∑ k ∈ Finset.Ioi i, F k k) * A i j))
      (integerBitLength (∑ k ∈ Finset.Ioi i, F i k * A k j)) ≤ n.size + c + b :=
    max_le hterm1 hterm2
  omega

/-- Iterated Bird step execution performing `s` Bird iterations from `F`. -/
def birdIterExec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ℕ → Matrix (Fin n) (Fin n) ℤ × List ArithCharge
  | 0 => (A, [])
  | s + 1 =>
      let prev := birdIterExec A s
      let step := birdStepExec A prev.1
      (step.1, prev.2 ++ step.2)

private theorem birdIterExec_spec {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ b) :
    ∀ s : ℕ, s ≤ n →
      (birdIterExec A s).1 = (BirdDet.Spec.stepEntry A)^[s] A ∧
      matrixBitLength (birdIterExec A s).1 ≤ birdIterWidth n b s ∧
      traceCost (birdIterExec A s).2 ≤ s * n ^ 2 * birdEntryCost n b (birdIterWidth n b n) := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨rfl, ?_, by simp [birdIterExec]⟩
    unfold birdIterWidth
    change matrixBitLength A ≤ _
    omega
  | succ s ih =>
    intro hsn
    have hprev := ih (Nat.le_of_succ_le hsn)
    simp only [birdIterExec]
    have hval : (birdStepExec A (birdIterExec A s).1).1 =
        (BirdDet.Spec.stepEntry A)^[s + 1] A := by
      rw [birdStepExec_val, hprev.1, Function.iterate_succ_apply']
    have hbl : matrixBitLength (birdStepExec A (birdIterExec A s).1).1 ≤
        birdIterWidth n b (s + 1) := by
      rw [birdStepExec_val]
      have h1 := birdStep_bitLength_le hA hprev.2.1
      unfold birdIterWidth at h1 ⊢
      rw [Nat.succ_mul]
      omega
    have hstep_cost : traceCost (birdStepExec A (birdIterExec A s).1).2 ≤
        n ^ 2 * birdEntryCost n b (birdIterWidth n b n) := by
      unfold birdStepExec
      dsimp only
      rw [traceCost_flatten]
      set traces := (List.finRange n).flatMap fun i ↦
        (List.finRange n).map fun j ↦ (birdStepEntryExec A (birdIterExec A s).1 i j).2
      have hlen : traces.length = n * n := by
        unfold traces
        rw [List.length_flatMap]
        simp [List.length_map, List.length_finRange]
      have hFs : matrixBitLength (birdIterExec A s).1 ≤ birdIterWidth n b n :=
        le_trans hprev.2.1 (birdIterWidth_mono (le_refl n) (le_refl b) (Nat.le_of_succ_le hsn))
      have hmem : ∀ t ∈ traces, traceCost t ≤ birdEntryCost n b (birdIterWidth n b n) := by
        intro t ht
        unfold traces at ht
        rw [List.mem_flatMap] at ht
        rcases ht with ⟨i, _, hi⟩
        rw [List.mem_map] at hi
        rcases hi with ⟨j, _, rfl⟩
        exact birdStepEntryExec_cost_le hA hFs i j
      have hsum := list_sum_map_le traces traceCost (birdEntryCost n b (birdIterWidth n b n)) hmem
      rw [hlen, ← sq] at hsum
      exact hsum
    have htotal : traceCost ((birdIterExec A s).2 ++ (birdStepExec A (birdIterExec A s).1).2) ≤
        (s + 1) * n ^ 2 * birdEntryCost n b (birdIterWidth n b n) := by
      rw [traceCost_append]
      have hpc := hprev.2.2
      have hmul : (s + 1) * n ^ 2 * birdEntryCost n b (birdIterWidth n b n) =
          s * n ^ 2 * birdEntryCost n b (birdIterWidth n b n) +
          n ^ 2 * birdEntryCost n b (birdIterWidth n b n) := by ring
      omega
    exact ⟨hval, hbl, htotal⟩

/-- Instrumented Bird division-free determinant execution (Section 3.2, Appendix A.1). -/
def birdDetExec : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → ℤ × List ArithCharge
  | 0, _ => (1, [])
  | k + 1, A =>
      let iter := birdIterExec A k
      let sgn : ℤ := if k % 2 = 0 then 1 else -1
      let final := signMagnitudeMulRun sgn (iter.1 0 0)
      (final.val, iter.2 ++ [.mul sgn (iter.1 0 0) final rfl])

/-- Value correctness of `birdDetExec`: equals `A.det` via `Cslib.Circuits.Bird.spec_eq_det`. -/
theorem birdDetExec_val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (birdDetExec A).1 = A.det := by
  cases n with
  | zero =>
    simp [birdDetExec, Matrix.det_fin_zero]
  | succ k =>
    rw [← Cslib.Circuits.Bird.spec_eq_det A, BirdDet.Spec.birdDetSpec_succ]
    simp only [birdDetExec, signMagnitudeMulRun_val]
    have hiter := (birdIterExec_spec (b := matrixBitLength A) (le_refl _) k (Nat.le_succ k)).1
    rw [hiter]
    congr 1
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmod : (m + m) % 2 = 0 := by omega
      have hpow : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [hmod, hpow]
    · have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp [hpow]

/-- Cost bound of `birdDetExec`: `traceCost (birdDetExec A).2 ≤ Det(n, b)` (`eq:detexecapp`). -/
theorem birdDetExec_cost_le {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ b) :
    traceCost (birdDetExec A).2 ≤ detExecBound n b := by
  cases n with
  | zero =>
    simp [birdDetExec]
  | succ k =>
    unfold birdDetExec detExecBound
    dsimp only
    rw [traceCost_append, traceCost_cons, traceCost_nil, ArithCharge.cost_mul]
    have hiter := birdIterExec_spec hA k (Nat.le_succ k)
    have hsgn_bl : integerBitLength (if k % 2 = 0 then (1 : ℤ) else -1) ≤ 1 := by
      split_ifs <;> simp
    have hentry_bl : integerBitLength ((birdIterExec A k).1 0 0) ≤
        birdIterWidth (k + 1) b (k + 1) :=
      le_trans (integerBitLength_entry_le_matrixBitLength _ 0 0)
        (le_trans hiter.2.1 (birdIterWidth_mono (le_refl _) (le_refl _) (Nat.le_succ k)))
    have hfinal := le_trans (signMagnitudeMulRun_cost_le _ _) (mulCost_mono hsgn_bl hentry_bl)
    have hiter_c : k * (k + 1) ^ 2 * birdEntryCost (k + 1) b (birdIterWidth (k + 1) b (k + 1)) ≤
        (k + 1) ^ 3 * birdEntryCost (k + 1) b (birdIterWidth (k + 1) b (k + 1)) := by
      have hpow : k * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by
        have h1 : (k + 1) ^ 3 = (k + 1) * (k + 1) ^ 2 := by ring
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.le_succ k)
      exact Nat.mul_le_mul_right _ hpow
    have hpc := hiter.2.2
    omega

/-! ### Complementary-minor row preparation (Section 3.2, `eq:prep0`--`eq:preprec`) -/

/-- A square integer matrix `A` has every leading principal minor nonzero. -/
@[expose] def HasNonzeroLeadingMinors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ (t : ℕ) (ht : t ≤ n), (A.submatrix (Fin.castLE ht) (Fin.castLE ht)).det ≠ 0

/-- Permutation moving row `r : Fin (k + 1)` to the last position while keeping the remaining
`k` rows in order (`i.castSucc ↦ r.succAbove i`, `Fin.last k ↦ r`). -/
def moveRowToLast {k : ℕ} (r : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases r (fun i ↦ r.succAbove i)
  invFun := fun j ↦
    if h : j = r then Fin.last k
    else if hj : j.val < r.val then ⟨j.val, by omega⟩
    else ⟨j.val - 1, by omega⟩
  left_inv := by
    intro x
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i
      simp only [Fin.lastCases_castSucc]
      have hne : r.succAbove i ≠ r := Fin.succAbove_ne r i
      simp only [hne, ↓reduceDIte]
      by_cases hi : i.val < r.val
      · have hval : (r.succAbove i).val = i.val := by
          simp [Fin.succAbove, Fin.lt_def, hi]
        simp only [hval, hi, ↓reduceDIte]
        ext; rfl
      · have hval : (r.succAbove i).val = i.val + 1 := by
          have hnotlt : ¬ i.castSucc < r := by simpa [Fin.lt_def] using hi
          simp [Fin.succAbove, hnotlt]
        have hnot : ¬ (r.succAbove i).val < r.val := by omega
        simp only [hnot, ↓reduceDIte]
        ext; simp [hval]
  right_inv := by
    intro j
    by_cases hjr : j = r
    · subst hjr; simp
    · simp only [hjr, ↓reduceDIte]
      by_cases hj : j.val < r.val
      · simp only [hj, ↓reduceDIte]
        have hcast : (⟨j.val, by omega⟩ : Fin (k + 1)) =
            Fin.castSucc ⟨j.val, by omega⟩ := rfl
        rw [hcast, Fin.lastCases_castSucc]
        ext
        simp [Fin.succAbove, Fin.lt_def, hj]
      · simp only [hj, ↓reduceDIte]
        have hjgt : r.val < j.val := by
          have hne : j.val ≠ r.val := fun h ↦ hjr (Fin.ext h)
          omega
        have hcast : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) =
            Fin.castSucc ⟨j.val - 1, by omega⟩ := rfl
        rw [hcast, Fin.lastCases_castSucc]
        have hle : r ≤ (⟨j.val - 1, by omega⟩ : Fin k).castSucc := by
          simp [Fin.le_def]; omega
        rw [Fin.succAbove_of_le_castSucc r _ hle]
        ext; simp; omega

/-- Lift a permutation `τ : Equiv.Perm (Fin k)` to `Fin (k + 1)` fixing `Fin.last k`. -/
def liftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases (Fin.last k) (fun i ↦ (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun i ↦ (τ.symm i).castSucc)
  left_inv := by
    intro x
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv := by
    intro x
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

/-- Applying `moveRowToLast r` to `i.castSucc` yields `r.succAbove i`. -/
@[simp] theorem moveRowToLast_castSucc {k : ℕ} (r : Fin (k + 1)) (i : Fin k) :
    moveRowToLast r i.castSucc = r.succAbove i := by
  simp [moveRowToLast]

/-- Applying `liftPerm τ` to `i.castSucc` yields `(τ i).castSucc`. -/
@[simp] theorem liftPerm_castSucc {k : ℕ} (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    liftPerm τ i.castSucc = (τ i).castSucc := by
  simp [liftPerm]

/-- Pure existence of a row index `r` whose complementary minor deleting row `r` and last
column is nonzero, proved by Laplace expansion along the last column. -/
theorem exists_nonzero_complementary_minor {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hA : A.det ≠ 0) :
    ∃ r : Fin (k + 1), (A.submatrix r.succAbove Fin.castSucc).det ≠ 0 := by
  by_contra hall
  push Not at hall
  have hdet := Matrix.det_succ_column A (Fin.last k)
  have hsucc : (Fin.last k).succAbove = Fin.castSucc := by
    ext i; simp [Fin.succAbove, Fin.lt_def, i.isLt]
  rw [hsucc] at hdet
  have hzero : A.det = 0 := by
    rw [hdet]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hall r, mul_zero]
  exact hA hzero

/-- Deterministic scan finding the first row `r` with nonzero complementary minor
(pure version). -/
def findComplementaryMinorPure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (idx : ℕ) → idx ≤ k + 1 → Option (Fin (k + 1))
  | 0, _ => none
  | m + 1, hm =>
      match findComplementaryMinorPure A m (Nat.le_of_succ_le hm) with
      | some r => some r
      | none =>
          let r : Fin (k + 1) := ⟨m, hm⟩
          if (A.submatrix r.succAbove Fin.castSucc).det ≠ 0 then some r else none

/-- Instrumented complementary-minor scan binding each `birdDetExec` and `zeroTest` run once
and branching on its value (Section 3.2, `main.tex:333`). -/
def findComplementaryMinorExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (idx : ℕ) → idx ≤ k + 1 → Option (Fin (k + 1)) × List ArithCharge
  | 0, _ => (none, [])
  | m + 1, hm =>
      let prev := findComplementaryMinorExec A m (Nat.le_of_succ_le hm)
      match prev.1 with
      | some _ => prev
      | none =>
          let r : Fin (k + 1) := ⟨m, hm⟩
          let detRun := birdDetExec (A.submatrix r.succAbove Fin.castSucc)
          let tr := prev.2 ++ detRun.2 ++ [.zeroTest detRun.1]
          if detRun.1 ≠ 0 then (some r, tr) else (none, tr)

private theorem findComplementaryMinor_spec {k b : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} (hA : matrixBitLength A ≤ b) :
    ∀ (m : ℕ) (hm : m ≤ k + 1),
      (findComplementaryMinorExec A m hm).1 = findComplementaryMinorPure A m hm ∧
      (∀ r, findComplementaryMinorPure A m hm = some r →
        (A.submatrix r.succAbove Fin.castSucc).det ≠ 0) ∧
      (findComplementaryMinorPure A m hm = none →
        ∀ j : Fin (k + 1), j.val < m → (A.submatrix j.succAbove Fin.castSucc).det = 0) ∧
      traceCost (findComplementaryMinorExec A m hm).2 ≤ m * (detExecBound k b + 1) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp [findComplementaryMinorExec, findComplementaryMinorPure]
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    simp only [findComplementaryMinorExec, findComplementaryMinorPure]
    rw [hprev.1]
    cases hp : findComplementaryMinorPure A m (Nat.le_of_succ_le hm) with
    | some r =>
      dsimp only
      refine ⟨by rw [hprev.1, hp],
        fun r' hr' ↦ hprev.2.1 r' (by cases hr'; exact hp),
        fun hnone ↦ (by cases hnone),
        le_trans hprev.2.2.2 (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩
    | none =>
      dsimp only
      set r : Fin (k + 1) := ⟨m, hm⟩
      set detRun := birdDetExec (A.submatrix r.succAbove Fin.castSucc)
      have hdet_eq : detRun.1 = (A.submatrix r.succAbove Fin.castSucc).det :=
        birdDetExec_val _
      have hsub_bl : matrixBitLength (A.submatrix r.succAbove Fin.castSucc) ≤ b :=
        le_trans (matrixBitLength_submatrix_le A _ _) hA
      have hdet_cost : traceCost detRun.2 ≤ detExecBound k b := birdDetExec_cost_le hsub_bl
      have htr_cost : traceCost ((findComplementaryMinorExec A m (Nat.le_of_succ_le hm)).2 ++
          detRun.2 ++ [.zeroTest detRun.1]) ≤ (m + 1) * (detExecBound k b + 1) := by
        simp only [traceCost_append, traceCost_cons, traceCost_nil, ArithCharge.cost_zeroTest]
        rw [Nat.succ_mul]
        have hpc := hprev.2.2.2
        omega
      by_cases hne : (A.submatrix r.succAbove Fin.castSucc).det ≠ 0
      · have hne' : detRun.1 ≠ 0 := by rwa [hdet_eq]
        split_ifs
        exact ⟨rfl, fun r' hr' ↦ (by cases hr'; exact hne), fun h0 ↦ (by cases h0), htr_cost⟩
      · have hne' : ¬ detRun.1 ≠ 0 := by rwa [hdet_eq]
        split_ifs
        refine ⟨rfl, fun _ h0 ↦ (by cases h0), ?_, htr_cost⟩
        intro _ j hj
        by_cases hjm : j.val < m
        · exact hprev.2.2.1 hp j hjm
        · have hjeq : j = r := by ext; change j.val = m; omega
          subst hjeq
          exact not_not.mp hne

/-- Pure complementary-minor preparation returning a row permutation `σ` making every
leading principal minor of `(permRowStep σ).fwd * A` nonzero. -/
def preparePure : {n : ℕ} → (A : Matrix (Fin n) (Fin n) ℤ) → A.det ≠ 0 → Equiv.Perm (Fin n)
  | 0, _, _ => Equiv.refl (Fin 0)
  | k + 1, A, hA =>
      match h : findComplementaryMinorPure A (k + 1) (le_refl (k + 1)) with
      | some r =>
          have hr : (A.submatrix r.succAbove Fin.castSucc).det ≠ 0 :=
            (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
              (le_refl _)).2.1 r h
          let τ := preparePure (A.submatrix r.succAbove Fin.castSucc) hr
          (liftPerm τ).trans (moveRowToLast r)
      | none =>
          False.elim (by
            obtain ⟨r, hr⟩ := exists_nonzero_complementary_minor A hA
            have h0 := (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
              (le_refl _)).2.2.1 h r r.isLt
            exact hr h0)

/-- Instrumented complementary-minor preparation returning `(σ, trace)` (Section 3.2). -/
def prepareExec : {n : ℕ} → (A : Matrix (Fin n) (Fin n) ℤ) → A.det ≠ 0 →
    Equiv.Perm (Fin n) × List ArithCharge
  | 0, _, _ => (Equiv.refl (Fin 0), [])
  | k + 1, A, hA =>
      match h : (findComplementaryMinorExec A (k + 1) (le_refl (k + 1))).1 with
      | some r =>
          have hp : findComplementaryMinorPure A (k + 1) (le_refl (k + 1)) = some r := by
            rw [← (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
              (le_refl _)).1, h]
          have hr : (A.submatrix r.succAbove Fin.castSucc).det ≠ 0 :=
            (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
              (le_refl _)).2.1 r hp
          let recExec := prepareExec (A.submatrix r.succAbove Fin.castSucc) hr
          ((liftPerm recExec.1).trans (moveRowToLast r),
            (findComplementaryMinorExec A (k + 1) (le_refl (k + 1))).2 ++ recExec.2)
      | none =>
          False.elim (by
            have hp : findComplementaryMinorPure A (k + 1) (le_refl (k + 1)) = none := by
              rw [← (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
                (le_refl _)).1, h]
            obtain ⟨r, hr⟩ := exists_nonzero_complementary_minor A hA
            have h0 := (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
              (le_refl _)).2.2.1 hp r r.isLt
            exact hr h0)

/-- Alignment: `prepareExec` computes the exact same permutation as `preparePure`. -/
theorem prepareExec_val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    (prepareExec A hA).1 = preparePure A hA := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold prepareExec preparePure
    have hscan := (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
      (le_refl _)).1
    split
    · next r h1 =>
      split
      · next r' h2 =>
        have hrr : r = r' := Option.some.inj (by rw [← h1, hscan, h2])
        subst hrr
        dsimp only
        congr 2
        exact ih (A.submatrix r.succAbove Fin.castSucc) _
      · next h2 =>
        rw [h1, h2] at hscan
        cases hscan
    · next h1 =>
      exfalso
      have hp : findComplementaryMinorPure A (k + 1) (le_refl (k + 1)) = none := by
        rw [← hscan, h1]
      obtain ⟨r, hr⟩ := exists_nonzero_complementary_minor A hA
      exact hr ((findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
        (le_refl _)).2.2.1 hp r r.isLt)

/-- Correctness of preparation: `(permRowStep (preparePure A hA)).fwd * A` has all leading
principal minors nonzero. -/
theorem preparePure_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    HasNonzeroLeadingMinors ((permRowStep (preparePure A hA)).fwd * A) := by
  induction n with
  | zero =>
    intro t ht
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    simp [Matrix.det_fin_zero]
  | succ k ih =>
    unfold preparePure
    split
    · next r h2 =>
      dsimp only
      set A' := A.submatrix r.succAbove Fin.castSucc
      have hr : A'.det ≠ 0 :=
        (findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
          (le_refl _)).2.1 r h2
      have hih := ih A' hr
      set τ := preparePure A' hr
      set σ := (liftPerm τ).trans (moveRowToLast r)
      intro t ht
      by_cases htk : t ≤ k
      · have hsub : (((permRowStep σ).fwd * A).submatrix (Fin.castLE ht) (Fin.castLE ht)) =
            (((permRowStep τ).fwd * A').submatrix (Fin.castLE htk) (Fin.castLE htk)) := by
          ext i j
          simp only [Matrix.submatrix_apply, permRowStep_mul_apply, σ, Equiv.trans_apply]
          have hcast : Fin.castLE ht i = (Fin.castLE htk i).castSucc := rfl
          have hcastj : Fin.castLE ht j = (Fin.castLE htk j).castSucc := rfl
          rw [hcast, hcastj, liftPerm_castSucc, moveRowToLast_castSucc]
          rfl
        rw [hsub]
        exact hih t htk
      · have hteq : t = k + 1 := by omega
        subst hteq
        have hsub : (((permRowStep σ).fwd * A).submatrix (Fin.castLE (le_refl (k + 1)))
            (Fin.castLE (le_refl (k + 1)))) = (permRowStep σ).fwd * A := by
          ext i j; simp
        rw [hsub, Matrix.det_mul]
        have hperm_ne : ((permRowStep σ).fwd).det ≠ 0 := by
          intro h0
          have h1 : ((permRowStep σ).fwd).det * ((permRowStep σ).inv).det = 1 := by
            rw [← Matrix.det_mul, (permRowStep σ).mul_inv, Matrix.det_one]
          rw [h0, zero_mul] at h1
          exact zero_ne_one h1
        exact mul_ne_zero hperm_ne hA
    · next h2 =>
      exfalso
      obtain ⟨r, hr⟩ := exists_nonzero_complementary_minor A hA
      exact hr ((findComplementaryMinor_spec (b := matrixBitLength A) (le_refl _) (k + 1)
        (le_refl _)).2.2.1 h2 r r.isLt)

/-- Cost bound of `prepareExec`: `traceCost (prepareExec A hA).2 ≤ Prep(n, b)`
(`eq:prep0`--`eq:preprec`). -/
theorem prepareExec_cost_le {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0)
    (hb : matrixBitLength A ≤ b) :
    traceCost (prepareExec A hA).2 ≤ prepBound n b := by
  induction n with
  | zero =>
    simp [prepareExec, prepBound]
  | succ k ih =>
    unfold prepareExec prepBound
    have hspec := findComplementaryMinor_spec hb (k + 1) (le_refl (k + 1))
    split
    · next r hr_eq =>
      dsimp only
      rw [traceCost_append]
      have hsub_bl : matrixBitLength (A.submatrix r.succAbove Fin.castSucc) ≤ b :=
        le_trans (matrixBitLength_submatrix_le A _ _) hb
      have hr_det : (A.submatrix r.succAbove Fin.castSucc).det ≠ 0 :=
        hspec.2.1 r (by rw [← hspec.1, hr_eq])
      have hrec := ih hr_det hsub_bl
      have hsc := hspec.2.2.2
      omega
    · next hs1 =>
      exfalso
      have hp : findComplementaryMinorPure A (k + 1) (le_refl (k + 1)) = none := by
        rw [← hspec.1, hs1]
      obtain ⟨r, hr⟩ := exists_nonzero_complementary_minor A hA
      exact hr (hspec.2.2.1 hp r r.isLt)

end Papers.arxiv_2607_22524

end
