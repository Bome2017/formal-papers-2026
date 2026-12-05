module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.ClassicalCircuit
public import Papers.arxiv_2603_16527.LinearOperator
import Mathlib.Tactic.FinCases

/-!
# Logarithmic-Depth Clamped Hamming-Weight Circuit `G_n`

This module formalizes the clamped Hamming-weight function `g_n : {0, 1}^n → {0, 1, 2}`, its
merge operator `h : {0, 1, 2}^2 → {0, 1, 2}`, the base circuits `G_2` and `Q_h`, and the
balanced binary-tree reversible circuit `G_n` of Appendix B.2.2 (`main.tex` lines 583–733)
achieving `O(log n)` depth, `O(n)` size, and exact `2(n - 2) + n % 2` ancillae for `n ≥ 2`.

## Main definitions

* `Papers.arxiv_2603_16527.clampedWeight`: `g_n(x) = min(2, hammingWeight x) ∈ Fin 3`.
* `Papers.arxiv_2603_16527.mergeWeight`: `h(a, b) = min(2, a + b) ∈ Fin 3`.
* `Papers.arxiv_2603_16527.exactOne`: `f_n(x) = decide (hammingWeight x = 1)`.
* `Papers.arxiv_2603_16527.circuitG2`, `circuitQh`: base circuits for `g_2` and `h`.

## Main results

* `Papers.arxiv_2603_16527.exists_circuitG_on`: wire-polymorphic uncomputed `G_n`.
* `Papers.arxiv_2603_16527.prop_circuitGn`: Proposition `G_n` (`main.tex` lines 583–592).
-/

public section

namespace Papers.arxiv_2603_16527

/-! ### Clamped Hamming weight `g_n`, merge `h`, and EXACT-one `f_n` -/

/-- The clamped Hamming-weight function `g_n : {0, 1}^n → {0, 1, 2}` (`main.tex` line 585). -/
def clampedWeight {n : ℕ} (x : Fin n → Bool) : Fin 3 :=
  ⟨min 2 (hammingWeight x), by omega⟩

/-- The merge function `h : {0, 1, 2}^2 → {0, 1, 2}` (`main.tex` line 598). -/
def mergeWeight (a b : Fin 3) : Fin 3 :=
  ⟨min 2 (a.val + b.val), by omega⟩

/-- The EXACT-one Boolean function `f_n : {0, 1}^n → {0, 1}` (`main.tex` lines 162, 738). -/
def exactOne {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x = 1)

theorem exactOne_eq_decide {n : ℕ} (x : Fin n → Bool) :
    exactOne x = decide (hammingWeight x = 1) := by
  rfl

/-- First bit of the 2-qubit binary encoding `0 ↦ (0,0), 1 ↦ (1,0), 2 ↦ (0,1)`. -/
def encodeWeightBit0 (v : Fin 3) : Bool :=
  decide (v.val = 1)

/-- Second bit of the 2-qubit binary encoding `0 ↦ (0,0), 1 ↦ (1,0), 2 ↦ (0,1)`. -/
def encodeWeightBit1 (v : Fin 3) : Bool :=
  decide (v.val = 2)

theorem exactOne_eq_clampedWeight_mod_two {n : ℕ} (x : Fin n → Bool) :
    exactOne x = decide ((clampedWeight x).val % 2 = 1) := by
  simp only [exactOne, clampedWeight]
  by_cases h1 : hammingWeight x = 1
  · simp [h1]
  · by_cases h0 : hammingWeight x = 0
    · simp [h0]
    · have h2 : 2 ≤ hammingWeight x := by omega
      simp [h1, Nat.min_eq_left h2]

theorem encodeWeightBit0_clampedWeight {n : ℕ} (x : Fin n → Bool) :
    encodeWeightBit0 (clampedWeight x) = exactOne x := by
  simp only [encodeWeightBit0, clampedWeight, exactOne]
  by_cases h1 : hammingWeight x = 1
  · simp [h1]
  · by_cases h0 : hammingWeight x = 0
    · simp [h0]
    · have h2 : 2 ≤ hammingWeight x := by omega
      simp [h1, Nat.min_eq_left h2]

theorem encodeWeightBit1_clampedWeight {n : ℕ} (x : Fin n → Bool) :
    encodeWeightBit1 (clampedWeight x) = decide (2 ≤ hammingWeight x) := by
  simp only [encodeWeightBit1, clampedWeight]
  by_cases h2 : 2 ≤ hammingWeight x
  · simp [h2]
  · have hlt : hammingWeight x < 2 := by omega
    simp [Nat.min_eq_right (Nat.le_of_lt hlt), h2, Nat.ne_of_lt hlt]

/-- Hamming weight restricted to a list of wires `xs` in state `s`. -/
def listWeight {N : ℕ} (xs : List (Fin N)) (s : Fin N → Bool) : ℕ :=
  (xs.filter fun q => s q).length

@[simp] theorem listWeight_nil {N : ℕ} (s : Fin N → Bool) : listWeight [] s = 0 := by rfl

@[simp] theorem listWeight_cons {N : ℕ} (q : Fin N) (xs : List (Fin N)) (s : Fin N → Bool) :
    listWeight (q :: xs) s = (if s q then 1 else 0) + listWeight xs s := by
  cases hq : s q <;> simp [listWeight, hq]
  omega

@[simp] theorem listWeight_append {N : ℕ} (xs ys : List (Fin N)) (s : Fin N → Bool) :
    listWeight (xs ++ ys) s = listWeight xs s + listWeight ys s := by
  simp [listWeight, List.filter_append]

theorem listWeight_congr {N : ℕ} {xs : List (Fin N)} {s₁ s₂ : Fin N → Bool}
    (h : ∀ q ∈ xs, s₁ q = s₂ q) : listWeight xs s₁ = listWeight xs s₂ := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [listWeight_cons, h q (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem q hx))]

theorem listWeight_eq_zero_iff {N : ℕ} (xs : List (Fin N)) (s : Fin N → Bool) :
    listWeight xs s = 0 ↔ xs.all (fun q => !s q) = true := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    cases hq : s q <;> simp [hq, ih]

theorem listWeight_finRange {n N : ℕ} (h : n ≤ N) (s : Fin N → Bool) :
    listWeight ((List.finRange n).map (Fin.castLE h)) s =
      hammingWeight (fun i : Fin n => s (Fin.castLE h i)) := by
  rw [listWeight, hammingWeight_eq_card]
  have h1 : ∀ l : List (Fin n),
      ((l.map (Fin.castLE h)).filter fun q => s q).length =
        (l.filter fun i => s (Fin.castLE h i)).length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => cases ha : s (Fin.castLE h a) <;> simp [ha, ih]
  rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp

/-- Clamped weight on a list of wires. -/
def listClampedWeight {N : ℕ} (xs : List (Fin N)) (s : Fin N → Bool) : Fin 3 :=
  ⟨min 2 (listWeight xs s), by omega⟩

theorem listClampedWeight_append {N : ℕ} (xs ys : List (Fin N)) (s : Fin N → Bool) :
    listClampedWeight (xs ++ ys) s =
      mergeWeight (listClampedWeight xs s) (listClampedWeight ys s) := by
  apply Fin.ext
  simp only [listClampedWeight, mergeWeight, listWeight_append]
  omega

theorem listClampedWeight_congr {N : ℕ} {xs : List (Fin N)} {s₁ s₂ : Fin N → Bool}
    (h : ∀ q ∈ xs, s₁ q = s₂ q) : listClampedWeight xs s₁ = listClampedWeight xs s₂ := by
  apply Fin.ext; simp only [listClampedWeight, listWeight_congr h]

theorem encodeWeightBit0_listClampedWeight {N : ℕ} (xs : List (Fin N)) (s : Fin N → Bool) :
    encodeWeightBit0 (listClampedWeight xs s) = decide (listWeight xs s = 1) := by
  simp only [encodeWeightBit0, listClampedWeight]
  by_cases h1 : listWeight xs s = 1
  · simp [h1]
  · by_cases h0 : listWeight xs s = 0
    · simp [h0]
    · have h2 : 2 ≤ listWeight xs s := by omega
      simp [h1, Nat.min_eq_left h2]

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi _; simp

/-! ### Base circuits `G_2` and `Q_h` -/

/-- The 4-qubit base circuit `G_2` (`main.tex` Figure A.2 and line 672):
wires `(0, 1)` are inputs `(x₀, x₁)`, wires `(2, 3)` are initially-zero outputs. -/
def circuitG2 : ClassicalCircuit 4 :=
  ((ClassicalCircuit.single (.cnot (0 : Fin 4) (2 : Fin 4) (by decide))).append
    (ClassicalCircuit.single (.cnot (1 : Fin 4) (2 : Fin 4) (by decide)))).append
    (ClassicalCircuit.single (.toffoli (0 : Fin 4) (1 : Fin 4) (3 : Fin 4)
      (by decide) (by decide) (by decide)))

theorem depth_circuitG2 : circuitG2.depth = 3 := by
  simp [circuitG2]

theorem size_circuitG2 : circuitG2.size = 3 := by
  simp [circuitG2]

theorem run_circuitG2 (s : Fin 4 → Bool) (h2 : s (2 : Fin 4) = false)
    (h3 : s (3 : Fin 4) = false) :
    circuitG2.run s =
      Function.update (Function.update s (2 : Fin 4)
        (encodeWeightBit0 (listClampedWeight [(0 : Fin 4), (1 : Fin 4)] s)))
        (3 : Fin 4) (encodeWeightBit1 (listClampedWeight [(0 : Fin 4), (1 : Fin 4)] s)) := by
  ext q
  simp only [circuitG2, ClassicalCircuit.run_append, ClassicalCircuit.run_single,
    ClassicalGate.step_cnot, ClassicalGate.step_toffoli]
  fin_cases q <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
    simp [h0, h1, h2, h3, encodeWeightBit0, encodeWeightBit1, listClampedWeight, listWeight]

private theorem qhL0_disj :
    ([ClassicalGate.x (1 : Fin 6), .x (3 : Fin 6), .x (5 : Fin 6)]).Pairwise
      fun a b => Disjoint a.wireSet b.wireSet := by
  simp [ClassicalGate.wireSet_x]

private theorem qhL4_disj :
    ([ClassicalGate.x (1 : Fin 6), .x (3 : Fin 6),
      .toffoli (0 : Fin 6) (2 : Fin 6) (5 : Fin 6) (by decide) (by decide) (by decide)]).Pairwise
      fun a b => Disjoint a.wireSet b.wireSet := by
  simp [ClassicalGate.wireSet_x, ClassicalGate.wireSet_toffoli]

/-- The 5-depth, 9-gate merge circuit `Q_h` on 6 qubits (`main.tex` Figure A.3 and lines 679–703):
wires `(0, 1)` hold `g(x⁽ˡ⁾)`, `(2, 3)` hold `g(x⁽ᵏ⁾)`, and `(4, 5)` are initially-zero outputs. -/
def circuitQh : ClassicalCircuit 6 :=
  let L0 : ClassicalLayer 6 :=
    ⟨[.x (1 : Fin 6), .x (3 : Fin 6), .x (5 : Fin 6)], qhL0_disj⟩
  let L4 : ClassicalLayer 6 :=
    ⟨[.x (1 : Fin 6), .x (3 : Fin 6),
      .toffoli (0 : Fin 6) (2 : Fin 6) (5 : Fin 6) (by decide) (by decide) (by decide)],
      qhL4_disj⟩
  ((((ClassicalCircuit.ofLayer L0).append
    (ClassicalCircuit.single (.toffoli (0 : Fin 6) (3 : Fin 6) (4 : Fin 6)
      (by decide) (by decide) (by decide)))).append
    (ClassicalCircuit.single (.toffoli (2 : Fin 6) (1 : Fin 6) (4 : Fin 6)
      (by decide) (by decide) (by decide)))).append
    (ClassicalCircuit.single (.toffoli (1 : Fin 6) (3 : Fin 6) (5 : Fin 6)
      (by decide) (by decide) (by decide)))).append
    (ClassicalCircuit.ofLayer L4)

theorem depth_circuitQh : circuitQh.depth = 5 := by
  simp [circuitQh]

theorem size_circuitQh : circuitQh.size = 9 := by
  simp [circuitQh]

private theorem circuitQh_spec_bits (a b : Fin 3) (s : Fin 6 → Bool)
    (ha0 : s (0 : Fin 6) = encodeWeightBit0 a) (ha1 : s (1 : Fin 6) = encodeWeightBit1 a)
    (hb0 : s (2 : Fin 6) = encodeWeightBit0 b) (hb1 : s (3 : Fin 6) = encodeWeightBit1 b)
    (hc0 : s (4 : Fin 6) = false) (hc1 : s (5 : Fin 6) = false) :
    circuitQh.run s =
      Function.update (Function.update s (4 : Fin 6) (encodeWeightBit0 (mergeWeight a b)))
        (5 : Fin 6) (encodeWeightBit1 (mergeWeight a b)) := by
  ext q
  simp only [circuitQh, ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer,
    ClassicalCircuit.run_single, ClassicalLayer.run_cons, ClassicalLayer.run_nil,
    ClassicalGate.step_x, ClassicalGate.step_toffoli]
  fin_cases q <;> fin_cases a <;> fin_cases b <;>
    simp [ha0, ha1, hb0, hb1, hc0, hc1, encodeWeightBit0, encodeWeightBit1, mergeWeight]

/-! ### Balanced binary-tree construction of `G_n` with exact `2(n - 2) + n % 2` ancillae -/

private def embed4 {N : ℕ} (w0 w1 w2 w3 : Fin N) (hnd : ([w0, w1, w2, w3]).Nodup) :
    { f : Fin 4 → Fin N //
      Function.Injective f ∧ f 0 = w0 ∧ f 1 = w1 ∧ f 2 = w2 ∧ f 3 = w3 ∧
      ∀ i, f i ∈ [w0, w1, w2, w3] } := by
  let f : Fin 4 → Fin N := ![w0, w1, w2, w3]
  refine ⟨f, ?_, rfl, rfl, rfl, rfl, fun i => by fin_cases i <;> simp [f]⟩
  intro i j hij
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto

private def embed6 {N : ℕ} (w0 w1 w2 w3 w4 w5 : Fin N)
    (hnd : ([w0, w1, w2, w3, w4, w5]).Nodup) :
    { f : Fin 6 → Fin N //
      Function.Injective f ∧ f 0 = w0 ∧ f 1 = w1 ∧ f 2 = w2 ∧ f 3 = w3 ∧ f 4 = w4 ∧ f 5 = w5 ∧
      ∀ i, f i ∈ [w0, w1, w2, w3, w4, w5] } := by
  let f : Fin 6 → Fin N := ![w0, w1, w2, w3, w4, w5]
  refine ⟨f, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun i => by fin_cases i <;> simp [f]⟩
  intro i j hij
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto

private theorem clog_half_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 m := by
  rw [Nat.clog_of_one_lt (by norm_num) (by omega : 1 < m)]
  have : m + 2 - 1 = m + 1 := by omega
  rw [this]

private theorem nodup_qh6_of_nodup6 {α : Type*} {a b c d e f : α}
    (h : ([e, f, a, b, c, d]).Nodup) : ([a, b, c, d, e, f]).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
  tauto

private theorem nodup_qh3_of_nodup6 {α : Type*} {x2 o0 o1 a0 a1 a2 : α}
    (h : ([x2, o0, o1, a0, a1, a2]).Nodup) : ([a0, a1, x2, a2, o0, o1]).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
  tauto

private theorem nodup_split7 {α : Type*} {A B C D E F G : List α}
    (h : (A ++ B ++ C ++ D ++ E ++ F ++ G).Nodup) :
    (A ++ D ++ F).Nodup ∧ (B ++ E ++ G).Nodup ∧ (D ++ E ++ C).Nodup ∧
    (∀ q ∈ A ++ D ++ F, q ∉ B ++ E ++ G) ∧
    (∀ q ∈ A ++ D ++ F, q ∉ C) ∧
    (∀ q ∈ B ++ E ++ G, q ∉ C) ∧
    (∀ q ∈ A ++ B, q ∉ C ++ D ++ E) := by
  rw [List.nodup_append] at h; rcases h with ⟨h6, hG, d6G⟩
  rw [List.nodup_append] at h6; rcases h6 with ⟨h5, hF, d5F⟩
  rw [List.nodup_append] at h5; rcases h5 with ⟨h4, hE, d4E⟩
  rw [List.nodup_append] at h4; rcases h4 with ⟨h3, hD, d3D⟩
  rw [List.nodup_append] at h3; rcases h3 with ⟨h2, hC, d2C⟩
  rw [List.nodup_append] at h2; rcases h2 with ⟨hA, hB, dAB⟩
  have dAD : ∀ a ∈ A, ∀ b ∈ D, a ≠ b := fun a ha b hb =>
    d3D a (List.mem_append_left _ (List.mem_append_left _ ha)) b hb
  have dAF : ∀ a ∈ A, ∀ b ∈ F, a ≠ b := fun a ha b hb =>
    d5F a (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ ha)))) b hb
  have dDF : ∀ a ∈ D, ∀ b ∈ F, a ≠ b := fun a ha b hb =>
    d5F a (List.mem_append_left _ (List.mem_append_right _ ha)) b hb
  have dBE : ∀ a ∈ B, ∀ b ∈ E, a ≠ b := fun a ha b hb =>
    d4E a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))) b hb
  have dBG : ∀ a ∈ B, ∀ b ∈ G, a ≠ b := fun a ha b hb =>
    d6G a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ha))))) b hb
  have dEG : ∀ a ∈ E, ∀ b ∈ G, a ≠ b := fun a ha b hb =>
    d6G a (List.mem_append_left _ (List.mem_append_right _ ha)) b hb
  have dDE : ∀ a ∈ D, ∀ b ∈ E, a ≠ b := fun a ha b hb =>
    d4E a (List.mem_append_right _ ha) b hb
  have dCD : ∀ a ∈ C, ∀ b ∈ D, a ≠ b := fun a ha b hb =>
    d3D a (List.mem_append_right _ ha) b hb
  have dCE : ∀ a ∈ C, ∀ b ∈ E, a ≠ b := fun a ha b hb =>
    d4E a (List.mem_append_left _ (List.mem_append_right _ ha)) b hb
  have dAE : ∀ a ∈ A, ∀ b ∈ E, a ≠ b := fun a ha b hb =>
    d4E a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))) b hb
  have dAG : ∀ a ∈ A, ∀ b ∈ G, a ≠ b := fun a ha b hb =>
    d6G a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ ha))))) b hb
  have dBD : ∀ a ∈ B, ∀ b ∈ D, a ≠ b := fun a ha b hb =>
    d3D a (List.mem_append_left _ (List.mem_append_right _ ha)) b hb
  have dDG : ∀ a ∈ D, ∀ b ∈ G, a ≠ b := fun a ha b hb =>
    d6G a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))) b hb
  have dBF : ∀ a ∈ B, ∀ b ∈ F, a ≠ b := fun a ha b hb =>
    d5F a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ha)))) b hb
  have dEF : ∀ a ∈ E, ∀ b ∈ F, a ≠ b := fun a ha b hb =>
    d5F a (List.mem_append_right _ ha) b hb
  have dFG : ∀ a ∈ F, ∀ b ∈ G, a ≠ b := fun a ha b hb =>
    d6G a (List.mem_append_right _ ha) b hb
  have dCF : ∀ a ∈ C, ∀ b ∈ F, a ≠ b := fun a ha b hb =>
    d5F a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))) b hb
  have dCG : ∀ a ∈ C, ∀ b ∈ G, a ≠ b := fun a ha b hb =>
    d6G a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ha)))) b hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    exact ⟨⟨hA, hD, dAD⟩, hF, fun a ha b hb =>
      (List.mem_append.mp ha).elim (fun h1 => dAF a h1 b hb) (fun h1 => dDF a h1 b hb)⟩
  · rw [List.nodup_append, List.nodup_append]
    exact ⟨⟨hB, hE, dBE⟩, hG, fun a ha b hb =>
      (List.mem_append.mp ha).elim (fun h1 => dBG a h1 b hb) (fun h1 => dEG a h1 b hb)⟩
  · rw [List.nodup_append, List.nodup_append]
    exact ⟨⟨hD, hE, dDE⟩, hC, fun a ha b hb =>
      (List.mem_append.mp ha).elim (fun h1 => (dCD b hb a h1).symm)
        (fun h1 => (dCE b hb a h1).symm)⟩
  · intro q hq1 hq2
    simp only [List.mem_append] at hq1 hq2
    rcases hq1 with (h1 | h1) | h1 <;> rcases hq2 with (h2 | h2) | h2
    · exact dAB q h1 q h2 rfl
    · exact dAE q h1 q h2 rfl
    · exact dAG q h1 q h2 rfl
    · exact dBD q h2 q h1 rfl
    · exact dDE q h1 q h2 rfl
    · exact dDG q h1 q h2 rfl
    · exact dBF q h2 q h1 rfl
    · exact dEF q h2 q h1 rfl
    · exact dFG q h1 q h2 rfl
  · intro q hq1 hq2
    simp only [List.mem_append] at hq1
    rcases hq1 with (h1 | h1) | h1
    · exact d2C q (List.mem_append_left _ h1) q hq2 rfl
    · exact dCD q hq2 q h1 rfl
    · exact dCF q hq2 q h1 rfl
  · intro q hq1 hq2
    simp only [List.mem_append] at hq1
    rcases hq1 with (h1 | h1) | h1
    · exact d2C q (List.mem_append_right _ h1) q hq2 rfl
    · exact dCE q hq2 q h1 rfl
    · exact dCG q hq2 q h1 rfl
  · intro q hq1 hq2
    simp only [List.mem_append] at hq1 hq2
    rcases hq2 with (h2 | h2) | h2
    · exact d2C q (List.mem_append.mpr hq1) q h2 rfl
    · exact d3D q (List.mem_append_left _ (List.mem_append.mpr hq1)) q h2 rfl
    · exact d4E q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append.mpr hq1)))
        q h2 rfl

private theorem exists_circuitG_fwd_two {N : ℕ} (xs : List (Fin N)) (out0 out1 : Fin N)
    (ancs : List (Fin N)) (hlen : xs.length = 2) (hnd : (xs ++ [out0, out1] ++ ancs).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 5 * Nat.clog 2 ((2 + 1) / 2) + 3 ∧
      C.size ≤ 8 * 2 - 12 ∧
      (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet,
        q ∈ xs ∨ q = out0 ∨ q = out1 ∨ q ∈ ancs) ∧
      ∀ s : Fin N → Bool,
        s out0 = false → s out1 = false → (∀ a ∈ ancs, s a = false) →
        C.run s out0 = encodeWeightBit0 (listClampedWeight xs s) ∧
        C.run s out1 = encodeWeightBit1 (listClampedWeight xs s) ∧
        ∀ q ∈ xs, C.run s q = s q := by
  have hnd_flat : (xs ++ out0 :: out1 :: ancs).Nodup := by simpa [List.append_assoc] using hnd
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  have hnd4 : ([x0, x1, out0, out1]).Nodup := hnd_flat.sublist (by simp)
  rcases embed4 x0 x1 out0 out1 hnd4 with ⟨f, hfinj, hf0, hf1, hf2, hf3, hfmem⟩
  let C := circuitG2.mapWires f hfinj
  refine ⟨C, by simp [C, depth_circuitG2], by simp [C, size_circuitG2], ?_, ?_⟩
  · intro A hA g hg q hq
    rcases circuitG2.wireSet_mapWires_mem f hfinj hA hg hq with ⟨i, rfl⟩
    have hm := hfmem i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;> simp [h]
  · intro s ho0 ho1 _
    have hrun := run_circuitG2 (s ∘ f) (by simp [Function.comp, hf2, ho0])
      (by simp [Function.comp, hf3, ho1])
    have hcw : listClampedWeight [(0 : Fin 4), (1 : Fin 4)] (s ∘ f) =
        listClampedWeight [x0, x1] s := by
      apply Fin.ext
      simp only [listClampedWeight, listWeight_cons, listWeight_nil, Function.comp, hf0, hf1]
    have ho0_eq : C.run s out0 = encodeWeightBit0 (listClampedWeight [x0, x1] s) := by
      rw [← hf2, circuitG2.run_mapWires_apply f hfinj s (2 : Fin 4), hrun, hcw]; simp
    have ho1_eq : C.run s out1 = encodeWeightBit1 (listClampedWeight [x0, x1] s) := by
      rw [← hf3, circuitG2.run_mapWires_apply f hfinj s (3 : Fin 4), hrun, hcw]; simp
    refine ⟨ho0_eq, ho1_eq, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [← hf0, circuitG2.run_mapWires_apply f hfinj s (0 : Fin 4), hrun]; simp [hf0]
    · rw [← hf1, circuitG2.run_mapWires_apply f hfinj s (1 : Fin 4), hrun]; simp [hf1]

private theorem exists_circuitG_fwd_three {N : ℕ} (xs : List (Fin N)) (out0 out1 : Fin N)
    (ancs : List (Fin N)) (hlen : xs.length = 3) (hanc_len : ancs.length = 3)
    (hnd : (xs ++ [out0, out1] ++ ancs).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 5 * Nat.clog 2 ((3 + 1) / 2) + 3 ∧
      C.size ≤ 8 * 3 - 12 ∧
      (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet,
        q ∈ xs ∨ q = out0 ∨ q = out1 ∨ q ∈ ancs) ∧
      ∀ s : Fin N → Bool,
        s out0 = false → s out1 = false → (∀ a ∈ ancs, s a = false) →
        C.run s out0 = encodeWeightBit0 (listClampedWeight xs s) ∧
        C.run s out1 = encodeWeightBit1 (listClampedWeight xs s) ∧
        ∀ q ∈ xs, C.run s q = s q := by
  have hnd_flat : (xs ++ out0 :: out1 :: ancs).Nodup := by simpa [List.append_assoc] using hnd
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  rcases ancs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hanc_len
  have hnd8 : ([x0, x1, x2, out0, out1, a0, a1, a2]).Nodup := by
    simpa [List.cons_append, List.nil_append] using hnd_flat
  have hnd_g2 : ([x0, x1, a0, a1]).Nodup :=
    hnd8.sublist (List.Sublist.cons_cons x0 (List.Sublist.cons_cons x1
      (List.Sublist.cons x2 (List.Sublist.cons out0 (List.Sublist.cons out1
        (List.Sublist.cons_cons a0 (List.Sublist.cons_cons a1
          (List.Sublist.cons a2 .slnil))))))))
  have hnd_qh : ([a0, a1, x2, a2, out0, out1]).Nodup :=
    nodup_qh3_of_nodup6 (hnd8.sublist
      (List.Sublist.cons x0 (List.Sublist.cons x1 (List.Sublist.refl _))))
  rcases embed4 x0 x1 a0 a1 hnd_g2 with ⟨f4, hf4inj, hf40, hf41, hf42, hf43, hf4mem⟩
  rcases embed6 a0 a1 x2 a2 out0 out1 hnd_qh with
    ⟨f6, hf6inj, hf60, hf61, hf62, hf63, hf64, hf65, hf6mem⟩
  let C1 := circuitG2.mapWires f4 hf4inj
  let C2 := circuitQh.mapWires f6 hf6inj
  let C := C1.append C2
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · have hc : Nat.clog 2 ((3 + 1) / 2) = 1 := by decide
    simp only [C, C1, C2, ClassicalCircuit.depth_append, ClassicalCircuit.depth_mapWires,
      depth_circuitG2, depth_circuitQh, hc]
    omega
  · simp only [C, C1, C2, ClassicalCircuit.size_append, ClassicalCircuit.size_mapWires,
      size_circuitG2, size_circuitQh]
    omega
  · intro A hA g hg q hq
    simp only [C, ClassicalCircuit.layers_append, List.mem_append] at hA
    rcases hA with hA1 | hA2
    · rcases circuitG2.wireSet_mapWires_mem f4 hf4inj hA1 hg hq with ⟨i, rfl⟩
      have hm := hf4mem i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> simp [h]
    · rcases circuitQh.wireSet_mapWires_mem f6 hf6inj hA2 hg hq with ⟨i, rfl⟩
      have hm := hf6mem i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> simp [h]
  · intro s ho0 ho1 hancs
    have ha0 : s a0 = false := hancs a0 (by simp)
    have ha1 : s a1 = false := hancs a1 (by simp)
    have ha2 : s a2 = false := hancs a2 (by simp)
    set s1 := C1.run s
    have hr1 := run_circuitG2 (s ∘ f4) (by simp [Function.comp, hf42, ha0])
      (by simp [Function.comp, hf43, ha1])
    have hcw12 : listClampedWeight [(0 : Fin 4), (1 : Fin 4)] (s ∘ f4) =
        listClampedWeight [x0, x1] s := by
      apply Fin.ext
      simp only [listClampedWeight, listWeight_cons, listWeight_nil, Function.comp, hf40, hf41]
    have hs1_a0 : s1 a0 = encodeWeightBit0 (listClampedWeight [x0, x1] s) := by
      rw [← hf42]; change (circuitG2.mapWires f4 hf4inj).run s (f4 2) = _
      rw [circuitG2.run_mapWires_apply, hr1, hcw12]; simp
    have hs1_a1 : s1 a1 = encodeWeightBit1 (listClampedWeight [x0, x1] s) := by
      rw [← hf43]; change (circuitG2.mapWires f4 hf4inj).run s (f4 3) = _
      rw [circuitG2.run_mapWires_apply, hr1, hcw12]; simp
    have hnot_f4 : ∀ q, q ∉ [x0, x1, a0, a1] → ∀ i : Fin 4, f4 i ≠ q := fun q hq i h =>
      hq (h ▸ hf4mem i)
    have hnd_a : ([x0, x1] ++ [x2, out0, out1] ++ [a0, a1] ++ [a2]).Nodup := by
      simpa using hnd8
    rw [List.nodup_append] at hnd_a; rcases hnd_a with ⟨hnd_b, _, d_a2⟩
    rw [List.nodup_append] at hnd_b; rcases hnd_b with ⟨hnd_c, _, d_a01⟩
    rw [List.nodup_append] at hnd_c; rcases hnd_c with ⟨_, _, d_mid⟩
    have hx2_n : x2 ∉ [x0, x1, a0, a1] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact d_mid x0 (by simp) x2 (by simp) h.symm
      · exact d_mid x1 (by simp) x2 (by simp) h.symm
      · exact d_a01 x2 (by simp) a0 (by simp) h
      · exact d_a01 x2 (by simp) a1 (by simp) h
    have ho0_n : out0 ∉ [x0, x1, a0, a1] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact d_mid x0 (by simp) out0 (by simp) h.symm
      · exact d_mid x1 (by simp) out0 (by simp) h.symm
      · exact d_a01 out0 (by simp) a0 (by simp) h
      · exact d_a01 out0 (by simp) a1 (by simp) h
    have ho1_n : out1 ∉ [x0, x1, a0, a1] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact d_mid x0 (by simp) out1 (by simp) h.symm
      · exact d_mid x1 (by simp) out1 (by simp) h.symm
      · exact d_a01 out1 (by simp) a0 (by simp) h
      · exact d_a01 out1 (by simp) a1 (by simp) h
    have ha2_n : a2 ∉ [x0, x1, a0, a1] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact d_a2 x0 (by simp) a2 (by simp) h.symm
      · exact d_a2 x1 (by simp) a2 (by simp) h.symm
      · exact d_a2 a0 (by simp) a2 (by simp) h.symm
      · exact d_a2 a1 (by simp) a2 (by simp) h.symm
    have hx0_n6 : x0 ∉ [a0, a1, x2, a2, out0, out1] := by
      have h1 := List.nodup_cons.mp hnd8
      intro hm; apply h1.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with h | h | h | h | h | h <;> simp [h]
    have hx1_n6 : x1 ∉ [a0, a1, x2, a2, out0, out1] := by
      have h1 := List.nodup_cons.mp (List.nodup_cons.mp hnd8).2
      intro hm; apply h1.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with h | h | h | h | h | h <;> simp [h]
    have hs1_x2 : s1 x2 = s x2 :=
      circuitG2.run_mapWires_of_not_range f4 hf4inj s (hnot_f4 x2 hx2_n)
    have hs1_a2 : s1 a2 = false :=
      (circuitG2.run_mapWires_of_not_range f4 hf4inj s (hnot_f4 a2 ha2_n)).trans ha2
    have hs1_o0 : s1 out0 = false :=
      (circuitG2.run_mapWires_of_not_range f4 hf4inj s (hnot_f4 out0 ho0_n)).trans ho0
    have hs1_o1 : s1 out1 = false :=
      (circuitG2.run_mapWires_of_not_range f4 hf4inj s (hnot_f4 out1 ho1_n)).trans ho1
    have hs1_x0 : s1 x0 = s x0 := by
      rw [← hf40]; change (circuitG2.mapWires f4 hf4inj).run s (f4 0) = _
      rw [circuitG2.run_mapWires_apply, hr1]; simp [hf40]
    have hs1_x1 : s1 x1 = s x1 := by
      rw [← hf41]; change (circuitG2.mapWires f4 hf4inj).run s (f4 1) = _
      rw [circuitG2.run_mapWires_apply, hr1]; simp [hf41]
    have hb0 : s1 x2 = encodeWeightBit0 (listClampedWeight [x2] s) := by
      rw [hs1_x2]; cases h : s x2 <;>
        simp [encodeWeightBit0, listClampedWeight, listWeight, h]
    have hb1 : s1 a2 = encodeWeightBit1 (listClampedWeight [x2] s) := by
      rw [hs1_a2]; cases h : s x2 <;>
        simp [encodeWeightBit1, listClampedWeight, listWeight, h]
    have hr2 := circuitQh_spec_bits (listClampedWeight [x0, x1] s)
      (listClampedWeight [x2] s) (s1 ∘ f6)
      (by simp [Function.comp, hf60, hs1_a0]) (by simp [Function.comp, hf61, hs1_a1])
      (by simp [Function.comp, hf62, hb0]) (by simp [Function.comp, hf63, hb1])
      (by simp [Function.comp, hf64, hs1_o0]) (by simp [Function.comp, hf65, hs1_o1])
    have hmerge : mergeWeight (listClampedWeight [x0, x1] s) (listClampedWeight [x2] s) =
        listClampedWeight [x0, x1, x2] s := by
      simpa using (listClampedWeight_append [x0, x1] [x2] s).symm
    have hnot_f6 : ∀ q, q ∉ [a0, a1, x2, a2, out0, out1] → ∀ i : Fin 6, f6 i ≠ q :=
      fun q hq i h => hq (h ▸ hf6mem i)
    refine ⟨?_, ?_, ?_⟩
    · simp only [C, ClassicalCircuit.run_append]
      rw [← hf64]; change (circuitQh.mapWires f6 hf6inj).run s1 (f6 4) = _
      rw [circuitQh.run_mapWires_apply, hr2, hmerge]; simp
    · simp only [C, ClassicalCircuit.run_append]
      rw [← hf65]; change (circuitQh.mapWires f6 hf6inj).run s1 (f6 5) = _
      rw [circuitQh.run_mapWires_apply, hr2, hmerge]; simp
    · intro q hq
      simp only [C, ClassicalCircuit.run_append]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (circuitQh.run_mapWires_of_not_range f6 hf6inj s1 (hnot_f6 _ hx0_n6)).trans hs1_x0
      · exact (circuitQh.run_mapWires_of_not_range f6 hf6inj s1 (hnot_f6 _ hx1_n6)).trans hs1_x1
      · rw [← hf62]; change (circuitQh.mapWires f6 hf6inj).run s1 (f6 2) = _
        rw [circuitQh.run_mapWires_apply, hr2]; simp [hf62, hs1_x2]

/-- Recursive forward body of `G_n`: for `n ≥ 2`, builds `C` writing `g_n(x)` to `(out0, out1)`
using `2(n - 2) + n % 2` initially-zero ancillae, preserving all input wires in `xs`. -/
private theorem exists_circuitG_fwd_on {N : ℕ} (n : ℕ) (hn : 2 ≤ n) :
    ∀ (xs : List (Fin N)) (out0 out1 : Fin N) (ancs : List (Fin N)),
      xs.length = n →
      ancs.length = 2 * (n - 2) + n % 2 →
      (xs ++ [out0, out1] ++ ancs).Nodup →
      ∃ C : ClassicalCircuit N,
        C.depth ≤ 5 * Nat.clog 2 ((n + 1) / 2) + 3 ∧
        C.size ≤ 8 * n - 12 ∧
        (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet,
          q ∈ xs ∨ q = out0 ∨ q = out1 ∨ q ∈ ancs) ∧
        ∀ s : Fin N → Bool,
          s out0 = false → s out1 = false → (∀ a ∈ ancs, s a = false) →
          C.run s out0 = encodeWeightBit0 (listClampedWeight xs s) ∧
          C.run s out1 = encodeWeightBit1 (listClampedWeight xs s) ∧
          ∀ q ∈ xs, C.run s q = s q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs out0 out1 ancs hlen hanc_len hnd
    by_cases hn2 : n = 2
    · subst hn2; exact exists_circuitG_fwd_two xs out0 out1 ancs hlen hnd
    · by_cases hn3 : n = 3
      · subst hn3; exact exists_circuitG_fwd_three xs out0 out1 ancs hlen (by omega) hnd
      · have hn4 : 4 ≤ n := by omega
        let l := 2 * ((n + 2) / 4)
        let k := n - l
        have hl2 : 2 ≤ l := by omega
        have hk2 : 2 ≤ k := by omega
        have hl_lt : l < n := by omega
        have hk_lt : k < n := by omega
        let xsL := xs.take l
        let xsR := xs.drop l
        have hxs_eq : xs = xsL ++ xsR := (List.take_append_drop l xs).symm
        have hxsL_len : xsL.length = l := by simp [xsL, hlen]; omega
        have hxsR_len : xsR.length = k := by simp [xsR, hlen, k]
        let ancL_n := 2 * (l - 2) + l % 2
        let ancR_n := 2 * (k - 2) + k % 2
        have hanc_split : ancs.length = 4 + ancL_n + ancR_n := by
          simp only [hanc_len, ancL_n, ancR_n, l, k]; omega
        rcases ancs with _ | ⟨a0, _ | ⟨a1, _ | ⟨b0, _ | ⟨b1, rest⟩⟩⟩⟩
        · simp at hanc_split; omega
        · simp at hanc_split; omega
        · simp at hanc_split; omega
        · simp at hanc_split; omega
        simp only [List.length_cons] at hanc_split
        let ancsL := rest.take ancL_n
        let ancsR := rest.drop ancL_n
        have hrest_eq : rest = ancsL ++ ancsR := (List.take_append_drop ancL_n rest).symm
        have hancsL_len : ancsL.length = ancL_n := by simp [ancsL]; omega
        have hancsR_len : ancsR.length = ancR_n := by simp [ancsR]; omega
        have hnd7 :
            (xsL ++ xsR ++ [out0, out1] ++ [a0, a1] ++ [b0, b1] ++ ancsL ++ ancsR).Nodup := by
          simpa [hxs_eq, hrest_eq, List.append_assoc] using hnd
        rcases nodup_split7 hnd7 with
          ⟨hndL, hndR, hnd_qh, hdisj_LR_list, hdisj_LC, hdisj_RC, hdisj_AB_CDE⟩
        rcases ih l hl_lt hl2 xsL a0 a1 ancsL hxsL_len hancsL_len hndL with
          ⟨CL, hCLd, hCLs, hCLw, hCLrun⟩
        rcases ih k hk_lt hk2 xsR b0 b1 ancsR hxsR_len hancsR_len hndR with
          ⟨CR, hCRd, hCRs, hCRw, hCRrun⟩
        have hL_wires : ∀ q, (q ∈ xsL ∨ q = a0 ∨ q = a1 ∨ q ∈ ancsL) →
            q ∈ xsL ++ [a0, a1] ++ ancsL := by intro q hq; simp at hq ⊢; tauto
        have hR_wires : ∀ q, (q ∈ xsR ∨ q = b0 ∨ q = b1 ∨ q ∈ ancsR) →
            q ∈ xsR ++ [b0, b1] ++ ancsR := by intro q hq; simp at hq ⊢; tauto
        have hdisj_CL_CR : ∀ L₁ ∈ CL.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ CR.layers, ∀ g₂ ∈ L₂.gates,
            Disjoint g₁.wireSet g₂.wireSet := by
          intro L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          exact hdisj_LR_list q (hL_wires q (hCLw L₁ hL₁ g₁ hg₁ q hq1))
            (hR_wires q (hCRw L₂ hL₂ g₂ hg₂ q hq2))
        rcases embed6 a0 a1 b0 b1 out0 out1 hnd_qh with
          ⟨f6, hf6inj, hf60, hf61, hf62, hf63, hf64, hf65, hf6mem⟩
        let Cpar := CL.parallel CR hdisj_CL_CR
        let Cmerge := circuitQh.mapWires f6 hf6inj
        let C := Cpar.append Cmerge
        have hml : (l + 1) / 2 ≤ ((n + 1) / 2 + 1) / 2 := by omega
        have hmk : (k + 1) / 2 ≤ ((n + 1) / 2 + 1) / 2 := by omega
        have hm2 : 2 ≤ (n + 1) / 2 := by omega
        have hclog_l : Nat.clog 2 ((l + 1) / 2) + 1 ≤ Nat.clog 2 ((n + 1) / 2) :=
          le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hml) 1) (clog_half_le hm2)
        have hclog_k : Nat.clog 2 ((k + 1) / 2) + 1 ≤ Nat.clog 2 ((n + 1) / 2) :=
          le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hmk) 1) (clog_half_le hm2)
        refine ⟨C, ?_, ?_, ?_, ?_⟩
        · simp only [C, Cpar, Cmerge, ClassicalCircuit.depth_append,
            ClassicalCircuit.depth_parallel, ClassicalCircuit.depth_mapWires, depth_circuitQh]
          omega
        · simp only [C, Cpar, Cmerge, ClassicalCircuit.size_append,
            ClassicalCircuit.size_parallel, ClassicalCircuit.size_mapWires, size_circuitQh]
          omega
        · intro A hA g hg q hq
          simp only [C, ClassicalCircuit.layers_append, List.mem_append] at hA
          rcases hA with hAp | hAm
          · rcases CL.wireSet_parallel_mem CR hdisj_CL_CR hAp hg with
              ⟨A₁, hA₁, hg₁⟩ | ⟨A₂, hA₂, hg₂⟩
            · rcases hCLw A₁ hA₁ g hg₁ q hq with h | rfl | rfl | h
              · exact Or.inl (by rw [hxs_eq]; exact List.mem_append_left _ h)
              · exact Or.inr (Or.inr (Or.inr (by simp)))
              · exact Or.inr (Or.inr (Or.inr (by simp)))
              · exact Or.inr (Or.inr (Or.inr (by
                  simp only [List.mem_cons]
                  right; right; right; right
                  rw [hrest_eq]; exact List.mem_append_left _ h)))
            · rcases hCRw A₂ hA₂ g hg₂ q hq with h | rfl | rfl | h
              · exact Or.inl (by rw [hxs_eq]; exact List.mem_append_right _ h)
              · exact Or.inr (Or.inr (Or.inr (by simp)))
              · exact Or.inr (Or.inr (Or.inr (by simp)))
              · exact Or.inr (Or.inr (Or.inr (by
                  simp only [List.mem_cons]
                  right; right; right; right
                  rw [hrest_eq]; exact List.mem_append_right _ h)))
          · rcases circuitQh.wireSet_mapWires_mem f6 hf6inj hAm hg hq with ⟨i, rfl⟩
            have hm := hf6mem i
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h | h | h | h <;> simp [h]
        · intro s ho0 ho1 hancs
          have ha0 : s a0 = false := hancs a0 (by simp)
          have ha1 : s a1 = false := hancs a1 (by simp)
          have hb0 : s b0 = false := hancs b0 (by simp)
          have hb1 : s b1 = false := hancs b1 (by simp)
          have hancsL : ∀ a ∈ ancsL, s a = false := fun a ha =>
            hancs a (by
              simp only [List.mem_cons]
              right; right; right; right
              rw [hrest_eq]; exact List.mem_append_left _ ha)
          have hancsR : ∀ a ∈ ancsR, s a = false := fun a ha =>
            hancs a (by
              simp only [List.mem_cons]
              right; right; right; right
              rw [hrest_eq]; exact List.mem_append_right _ ha)
          have hL_not_R : ∀ q ∈ xsL ++ [a0, a1] ++ ancsL,
              ∀ A ∈ CR.layers, ∀ g ∈ A.gates, g.target ≠ q := fun q hq A hA g hg heq =>
            hdisj_LR_list q hq
              (hR_wires q (heq ▸ hCRw A hA g hg g.target g.target_mem_wireSet))
          have hR_not_L : ∀ q ∈ xsR ++ [b0, b1] ++ ancsR,
              ∀ A ∈ CL.layers, ∀ g ∈ A.gates, g.target ≠ q := fun q hq A hA g hg heq =>
            hdisj_LR_list q (hL_wires q (heq ▸ hCLw A hA g hg g.target g.target_mem_wireSet)) hq
          have hout_not_CL : ∀ q ∈ ([out0, out1] : List (Fin N)),
              ∀ A ∈ CL.layers, ∀ g ∈ A.gates, g.target ≠ q := fun q hq A hA g hg heq =>
            hdisj_LC q (hL_wires q (heq ▸ hCLw A hA g hg g.target g.target_mem_wireSet)) hq
          have hout_not_CR : ∀ q ∈ ([out0, out1] : List (Fin N)),
              ∀ A ∈ CR.layers, ∀ g ∈ A.gates, g.target ≠ q := fun q hq A hA g hg heq =>
            hdisj_RC q (hR_wires q (heq ▸ hCRw A hA g hg g.target g.target_mem_wireSet)) hq
          set s1 := Cpar.run s
          have hs1_eq : s1 = CR.run (CL.run s) := CL.run_parallel CR hdisj_CL_CR s
          have hCLs_res := hCLrun s ha0 ha1 hancsL
          have hCL_pres_R : ∀ q ∈ xsR ++ [b0, b1] ++ ancsR, CL.run s q = s q := fun q hq =>
            CL.run_of_not_target s (hR_not_L q hq)
          have hCRs_res := hCRrun (CL.run s)
            (by rw [hCL_pres_R b0 (by simp), hb0])
            (by rw [hCL_pres_R b1 (by simp), hb1])
            (fun a ha => by rw [hCL_pres_R a (by simp [ha]), hancsR a ha])
          have hcwR : listClampedWeight xsR (CL.run s) = listClampedWeight xsR s :=
            listClampedWeight_congr fun q hq => hCL_pres_R q (by simp [hq])
          have hs1_a0 : s1 a0 = encodeWeightBit0 (listClampedWeight xsL s) := by
            rw [hs1_eq, CR.run_of_not_target _ (hL_not_R a0 (by simp)), hCLs_res.1]
          have hs1_a1 : s1 a1 = encodeWeightBit1 (listClampedWeight xsL s) := by
            rw [hs1_eq, CR.run_of_not_target _ (hL_not_R a1 (by simp)), hCLs_res.2.1]
          have hs1_b0 : s1 b0 = encodeWeightBit0 (listClampedWeight xsR s) := by
            rw [hs1_eq, hCRs_res.1, hcwR]
          have hs1_b1 : s1 b1 = encodeWeightBit1 (listClampedWeight xsR s) := by
            rw [hs1_eq, hCRs_res.2.1, hcwR]
          have hs1_o0 : s1 out0 = false := by
            rw [hs1_eq, CR.run_of_not_target _ (hout_not_CR out0 (by simp)),
              CL.run_of_not_target _ (hout_not_CL out0 (by simp)), ho0]
          have hs1_o1 : s1 out1 = false := by
            rw [hs1_eq, CR.run_of_not_target _ (hout_not_CR out1 (by simp)),
              CL.run_of_not_target _ (hout_not_CL out1 (by simp)), ho1]
          have hr2 := circuitQh_spec_bits (listClampedWeight xsL s) (listClampedWeight xsR s)
            (s1 ∘ f6)
            (by simp [Function.comp, hf60, hs1_a0]) (by simp [Function.comp, hf61, hs1_a1])
            (by simp [Function.comp, hf62, hs1_b0]) (by simp [Function.comp, hf63, hs1_b1])
            (by simp [Function.comp, hf64, hs1_o0]) (by simp [Function.comp, hf65, hs1_o1])
          have hmerge : mergeWeight (listClampedWeight xsL s) (listClampedWeight xsR s) =
              listClampedWeight xs s := by
            rw [hxs_eq, listClampedWeight_append]
          refine ⟨?_, ?_, ?_⟩
          · simp only [C, ClassicalCircuit.run_append]
            rw [← hf64]; change (circuitQh.mapWires f6 hf6inj).run s1 (f6 4) = _
            rw [circuitQh.run_mapWires_apply, hr2, hmerge]; simp
          · simp only [C, ClassicalCircuit.run_append]
            rw [← hf65]; change (circuitQh.mapWires f6 hf6inj).run s1 (f6 5) = _
            rw [circuitQh.run_mapWires_apply, hr2, hmerge]; simp
          · intro q hq
            have hq_not_m : ∀ i : Fin 6, f6 i ≠ q := by
              intro i hi
              have hm := hf6mem i
              rw [hi] at hm
              rw [hxs_eq] at hq
              exact hdisj_AB_CDE q hq (by simp at hm ⊢; tauto)
            simp only [C, ClassicalCircuit.run_append]
            rw [circuitQh.run_mapWires_of_not_range f6 hf6inj s1 hq_not_m, hs1_eq]
            rw [hxs_eq, List.mem_append] at hq
            rcases hq with hL | hR
            · rw [CR.run_of_not_target _ (hL_not_R q (by simp [hL])), hCLs_res.2.2 q hL]
            · rw [hCRs_res.2.2 q hR, hCL_pres_R q (by simp [hR])]

/-- For `n ≥ 3`, construct the top-level pre-merge body `Cbody` (never touching `out0, out1`)
that computes left and right half-weights into `(a0, a1)` and `(b0, b1)`. -/
private theorem exists_circuitG_body_on {N : ℕ} (xs : List (Fin N)) (out0 out1 : Fin N)
    (ancs : List (Fin N)) (hn3 : 3 ≤ xs.length)
    (hanc_len : ancs.length = 2 * (xs.length - 2) + xs.length % 2)
    (hnd : (xs ++ [out0, out1] ++ ancs).Nodup) :
    ∃ (Cbody : ClassicalCircuit N) (a0 a1 b0 b1 : Fin N),
      Cbody.depth ≤ 5 * Nat.clog 2 xs.length + 3 ∧
      Cbody.size ≤ 8 * xs.length - 12 ∧
      ([a0, a1, b0, b1, out0, out1]).Nodup ∧
      (∀ q ∈ ([a0, a1, b0, b1] : List (Fin N)), q ∈ xs ∨ q ∈ ancs) ∧
      (∀ A ∈ Cbody.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet, q ∈ xs ∨ q ∈ ancs) ∧
      ∀ s : Fin N → Bool, (∀ a ∈ ancs, s a = false) →
        ∃ vL vR : Fin 3,
          mergeWeight vL vR = listClampedWeight xs s ∧
          Cbody.run s a0 = encodeWeightBit0 vL ∧
          Cbody.run s a1 = encodeWeightBit1 vL ∧
          Cbody.run s b0 = encodeWeightBit0 vR ∧
          Cbody.run s b1 = encodeWeightBit1 vR := by
  set n := xs.length
  have hnd_flat : (xs ++ out0 :: out1 :: ancs).Nodup := by simpa [List.append_assoc] using hnd
  by_cases h3 : n = 3
  · rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp [n] at h3
    rcases ancs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp [n] at hanc_len
    have hnd_g2 : ([x0, x1, a0, a1]).Nodup :=
      hnd_flat.sublist (List.Sublist.cons_cons x0 (List.Sublist.cons_cons x1
        (List.Sublist.cons x2 (List.Sublist.cons out0 (List.Sublist.cons out1
          (List.Sublist.cons_cons a0 (List.Sublist.cons_cons a1
            (List.Sublist.cons a2 .slnil))))))))
    have hnd_qh : ([a0, a1, x2, a2, out0, out1]).Nodup :=
      nodup_qh3_of_nodup6 (hnd_flat.sublist
        (List.Sublist.cons x0 (List.Sublist.cons x1 (List.Sublist.refl _))))
    rcases embed4 x0 x1 a0 a1 hnd_g2 with ⟨f4, hf4inj, hf40, hf41, hf42, hf43, hf4mem⟩
    let Cbody := circuitG2.mapWires f4 hf4inj
    refine ⟨Cbody, a0, a1, x2, a2, ?_, ?_, hnd_qh, ?_, ?_, ?_⟩
    · simp only [Cbody, ClassicalCircuit.depth_mapWires, depth_circuitG2]; omega
    · simp only [Cbody, ClassicalCircuit.size_mapWires, size_circuitG2]; omega
    · intro q hq; simp at hq ⊢; tauto
    · intro A hA g hg q hq
      rcases circuitG2.wireSet_mapWires_mem f4 hf4inj hA hg hq with ⟨i, rfl⟩
      have hm := hf4mem i; simp at hm ⊢; tauto
    · intro s hancs
      have ha0 : s a0 = false := hancs a0 (by simp)
      have ha1 : s a1 = false := hancs a1 (by simp)
      have ha2 : s a2 = false := hancs a2 (by simp)
      have hr1 := run_circuitG2 (s ∘ f4) (by simp [Function.comp, hf42, ha0])
        (by simp [Function.comp, hf43, ha1])
      have hcw12 : listClampedWeight [(0 : Fin 4), (1 : Fin 4)] (s ∘ f4) =
          listClampedWeight [x0, x1] s := by
        apply Fin.ext
        simp only [listClampedWeight, listWeight_cons, listWeight_nil, Function.comp, hf40, hf41]
      have hnot_f4 : ∀ q, q ∉ [x0, x1, a0, a1] → ∀ i : Fin 4, f4 i ≠ q := fun q hq i h =>
        hq (h ▸ hf4mem i)
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hnd_flat
      refine ⟨listClampedWeight [x0, x1] s, listClampedWeight [x2] s, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using (listClampedWeight_append [x0, x1] [x2] s).symm
      · rw [← hf42]; change (circuitG2.mapWires f4 hf4inj).run s (f4 2) = _
        rw [circuitG2.run_mapWires_apply, hr1, hcw12]; simp
      · rw [← hf43]; change (circuitG2.mapWires f4 hf4inj).run s (f4 3) = _
        rw [circuitG2.run_mapWires_apply, hr1, hcw12]; simp
      · rw [circuitG2.run_mapWires_of_not_range f4 hf4inj s (hnot_f4 x2 (by simp; tauto))]
        cases h : s x2 <;> simp [encodeWeightBit0, listClampedWeight, listWeight, h]
      · rw [circuitG2.run_mapWires_of_not_range f4 hf4inj s (hnot_f4 a2 (by simp; tauto)), ha2]
        cases h : s x2 <;> simp [encodeWeightBit1, listClampedWeight, listWeight, h]
  · have hn4 : 4 ≤ n := by omega
    let l := 2 * ((n + 2) / 4)
    let k := n - l
    have hl2 : 2 ≤ l := by omega
    have hk2 : 2 ≤ k := by omega
    let xsL := xs.take l
    let xsR := xs.drop l
    have hxs_eq : xs = xsL ++ xsR := (List.take_append_drop l xs).symm
    have hxsL_len : xsL.length = l := by simp [xsL]; omega
    have hxsR_len : xsR.length = k := by simp [xsR, n, k]
    let ancL_n := 2 * (l - 2) + l % 2
    let ancR_n := 2 * (k - 2) + k % 2
    have hanc_split : ancs.length = 4 + ancL_n + ancR_n := by
      simp only [hanc_len, ancL_n, ancR_n, l, k, n]; omega
    rcases ancs with _ | ⟨a0, _ | ⟨a1, _ | ⟨b0, _ | ⟨b1, rest⟩⟩⟩⟩
    · simp at hanc_split; omega
    · simp at hanc_split; omega
    · simp at hanc_split; omega
    · simp at hanc_split; omega
    simp only [List.length_cons] at hanc_split
    let ancsL := rest.take ancL_n
    let ancsR := rest.drop ancL_n
    have hrest_eq : rest = ancsL ++ ancsR := (List.take_append_drop ancL_n rest).symm
    have hancsL_len : ancsL.length = ancL_n := by simp [ancsL]; omega
    have hancsR_len : ancsR.length = ancR_n := by simp [ancsR]; omega
    have hnd7 :
        (xsL ++ xsR ++ [out0, out1] ++ [a0, a1] ++ [b0, b1] ++ ancsL ++ ancsR).Nodup := by
      simpa [hxs_eq, hrest_eq, List.append_assoc] using hnd
    rcases nodup_split7 hnd7 with
      ⟨hndL, hndR, hnd_qh, hdisj_LR_list, _, _, _⟩
    rcases exists_circuitG_fwd_on l hl2 xsL a0 a1 ancsL hxsL_len hancsL_len hndL with
      ⟨CL, hCLd, hCLs, hCLw, hCLrun⟩
    rcases exists_circuitG_fwd_on k hk2 xsR b0 b1 ancsR hxsR_len hancsR_len hndR with
      ⟨CR, hCRd, hCRs, hCRw, hCRrun⟩
    have hL_wires : ∀ q, (q ∈ xsL ∨ q = a0 ∨ q = a1 ∨ q ∈ ancsL) →
        q ∈ xsL ++ [a0, a1] ++ ancsL := by intro q hq; simp at hq ⊢; tauto
    have hR_wires : ∀ q, (q ∈ xsR ∨ q = b0 ∨ q = b1 ∨ q ∈ ancsR) →
        q ∈ xsR ++ [b0, b1] ++ ancsR := by intro q hq; simp at hq ⊢; tauto
    have hdisj_CL_CR : ∀ L₁ ∈ CL.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ CR.layers, ∀ g₂ ∈ L₂.gates,
        Disjoint g₁.wireSet g₂.wireSet := by
      intro L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hdisj_LR_list q (hL_wires q (hCLw L₁ hL₁ g₁ hg₁ q hq1))
        (hR_wires q (hCRw L₂ hL₂ g₂ hg₂ q hq2))
    let Cbody := CL.parallel CR hdisj_CL_CR
    have hclog_l : Nat.clog 2 ((l + 1) / 2) ≤ Nat.clog 2 n :=
      Nat.clog_mono_right 2 (by omega)
    have hclog_k : Nat.clog 2 ((k + 1) / 2) ≤ Nat.clog 2 n :=
      Nat.clog_mono_right 2 (by omega)
    refine ⟨Cbody, a0, a1, b0, b1, ?_, ?_, hnd_qh, ?_, ?_, ?_⟩
    · simp only [Cbody, ClassicalCircuit.depth_parallel]; omega
    · simp only [Cbody, ClassicalCircuit.size_parallel]; omega
    · intro q hq; simp at hq ⊢; tauto
    · intro A hA g hg q hq
      rcases CL.wireSet_parallel_mem CR hdisj_CL_CR hA hg with
        ⟨A₁, hA₁, hg₁⟩ | ⟨A₂, hA₂, hg₂⟩
      · rcases hCLw A₁ hA₁ g hg₁ q hq with h | rfl | rfl | h
        · exact Or.inl (by rw [hxs_eq]; exact List.mem_append_left _ h)
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (by
            simp only [List.mem_cons]
            right; right; right; right
            rw [hrest_eq]; exact List.mem_append_left _ h)
      · rcases hCRw A₂ hA₂ g hg₂ q hq with h | rfl | rfl | h
        · exact Or.inl (by rw [hxs_eq]; exact List.mem_append_right _ h)
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (by
            simp only [List.mem_cons]
            right; right; right; right
            rw [hrest_eq]; exact List.mem_append_right _ h)
    · intro s hancs
      have ha0 : s a0 = false := hancs a0 (by simp)
      have ha1 : s a1 = false := hancs a1 (by simp)
      have hb0 : s b0 = false := hancs b0 (by simp)
      have hb1 : s b1 = false := hancs b1 (by simp)
      have hancsL : ∀ a ∈ ancsL, s a = false := fun a ha =>
        hancs a (by
          simp only [List.mem_cons]
          right; right; right; right
          rw [hrest_eq]; exact List.mem_append_left _ ha)
      have hancsR : ∀ a ∈ ancsR, s a = false := fun a ha =>
        hancs a (by
          simp only [List.mem_cons]
          right; right; right; right
          rw [hrest_eq]; exact List.mem_append_right _ ha)
      have hL_not_R : ∀ q ∈ xsL ++ [a0, a1] ++ ancsL,
          ∀ A ∈ CR.layers, ∀ g ∈ A.gates, g.target ≠ q := fun q hq A hA g hg heq =>
        hdisj_LR_list q hq
          (hR_wires q (heq ▸ hCRw A hA g hg g.target g.target_mem_wireSet))
      have hR_not_L : ∀ q ∈ xsR ++ [b0, b1] ++ ancsR,
          ∀ A ∈ CL.layers, ∀ g ∈ A.gates, g.target ≠ q := fun q hq A hA g hg heq =>
        hdisj_LR_list q (hL_wires q (heq ▸ hCLw A hA g hg g.target g.target_mem_wireSet)) hq
      have hCLs_res := hCLrun s ha0 ha1 hancsL
      have hCL_pres_R : ∀ q ∈ xsR ++ [b0, b1] ++ ancsR, CL.run s q = s q := fun q hq =>
        CL.run_of_not_target s (hR_not_L q hq)
      have hCRs_res := hCRrun (CL.run s)
        (by rw [hCL_pres_R b0 (by simp), hb0])
        (by rw [hCL_pres_R b1 (by simp), hb1])
        (fun a ha => by rw [hCL_pres_R a (by simp [ha]), hancsR a ha])
      have hcwR : listClampedWeight xsR (CL.run s) = listClampedWeight xsR s :=
        listClampedWeight_congr fun q hq => hCL_pres_R q (by simp [hq])
      refine ⟨listClampedWeight xsL s, listClampedWeight xsR s, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hxs_eq, listClampedWeight_append]
      · rw [CL.run_parallel CR hdisj_CL_CR s, CR.run_of_not_target _ (hL_not_R a0 (by simp)),
          hCLs_res.1]
      · rw [CL.run_parallel CR hdisj_CL_CR s, CR.run_of_not_target _ (hL_not_R a1 (by simp)),
          hCLs_res.2.1]
      · rw [CL.run_parallel CR hdisj_CL_CR s, hCRs_res.1, hcwR]
      · rw [CL.run_parallel CR hdisj_CL_CR s, hCRs_res.2.1, hcwR]

/-- Full uncomputed `G_n` circuit on arbitrary wire lists `(xs, out0, out1, ancs)` (`n ≥ 2`):
writes `g_n(x)` onto `(out0, out1)` and restores ALL `2(n - 2) + n % 2` ancillae to `0` (and
leaves all inputs `xs` unchanged), in depth `≤ 10 * Nat.clog 2 n + 11` and size `≤ 16 * n`. -/
theorem exists_circuitG_on {N : ℕ} (xs : List (Fin N)) (out0 out1 : Fin N) (ancs : List (Fin N))
    (hn : 2 ≤ xs.length) (hanc_len : ancs.length = 2 * (xs.length - 2) + xs.length % 2)
    (hnd : (xs ++ [out0, out1] ++ ancs).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 10 * Nat.clog 2 xs.length + 11 ∧
      C.size ≤ 16 * xs.length ∧
      (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet,
        q ∈ xs ∨ q = out0 ∨ q = out1 ∨ q ∈ ancs) ∧
      ∀ s : Fin N → Bool,
        s out0 = false → s out1 = false → (∀ a ∈ ancs, s a = false) →
        C.run s = Function.update (Function.update s out0
            (encodeWeightBit0 (listClampedWeight xs s)))
          out1 (encodeWeightBit1 (listClampedWeight xs s)) := by
  set n := xs.length
  have hnd_flat : (xs ++ out0 :: out1 :: ancs).Nodup := by simpa [List.append_assoc] using hnd
  by_cases hn2 : n = 2
  · rcases exists_circuitG_fwd_on 2 le_rfl xs out0 out1 ancs hn2 (by omega) hnd with
      ⟨C, hd, hs, hw, hrun⟩
    have hanc_nil : ancs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨C, ?_, ?_, hw, fun s ho0 ho1 hancs => ?_⟩
    · have : Nat.clog 2 2 = 1 := by decide
      have : Nat.clog 2 ((2 + 1) / 2) = 0 := by decide
      omega
    · omega
    · rcases hrun s ho0 ho1 hancs with ⟨h0, h1, hxs⟩
      have ho01 : out0 ≠ out1 := by
        rw [List.nodup_append] at hnd_flat
        have h1 := List.nodup_cons.mp hnd_flat.2.1
        exact fun h => h1.1 (h ▸ List.mem_cons_self ..)
      ext q
      by_cases hq1 : q = out1
      · subst hq1; simp [h1]
      · by_cases hq0 : q = out0
        · subst hq0; simp [ho01, h0]
        · rw [Function.update_of_ne hq1, Function.update_of_ne hq0]
          by_cases hqx : q ∈ xs
          · exact hxs q hqx
          · exact C.run_of_not_target s fun A hA g hg heq => by
              rcases hw A hA g hg g.target g.target_mem_wireSet with h | h | h | h
              · exact hqx (heq ▸ h)
              · exact hq0 (heq.symm.trans h)
              · exact hq1 (heq.symm.trans h)
              · simp [hanc_nil] at h
  · rcases exists_circuitG_body_on xs out0 out1 ancs (by omega) hanc_len hnd with
      ⟨Cbody, a0, a1, b0, b1, hBd, hBs, hnd_qh, hab_mem, hBw, hBrun⟩
    change Cbody.depth ≤ 5 * Nat.clog 2 n + 3 at hBd
    change Cbody.size ≤ 8 * n - 12 at hBs
    rcases embed6 a0 a1 b0 b1 out0 out1 hnd_qh with
      ⟨f6, hf6inj, hf60, hf61, hf62, hf63, hf64, hf65, hf6mem⟩
    let Cmerge := circuitQh.mapWires f6 hf6inj
    let C := (Cbody.append Cmerge).append Cbody.reverse
    have hout_not_body : ∀ q ∈ ([out0, out1] : List (Fin N)),
        ∀ A ∈ Cbody.layers, ∀ g ∈ A.gates, q ∉ g.wireSet := by
      intro q hq A hA g hg hmem
      have hxa := hBw A hA g hg q hmem
      have hnd3 := hnd
      rw [List.nodup_append] at hnd3
      rcases hnd3 with ⟨h12, _, d12_3⟩
      rw [List.nodup_append] at h12
      rcases h12 with ⟨_, _, d1_2⟩
      rcases hxa with hx | ha
      · exact d1_2 q hx q hq rfl
      · exact d12_3 q (List.mem_append_right _ hq) q ha rfl
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · simp only [C, Cmerge, ClassicalCircuit.depth_append, ClassicalCircuit.depth_reverse,
        ClassicalCircuit.depth_mapWires, depth_circuitQh]
      omega
    · simp only [C, Cmerge, ClassicalCircuit.size_append, ClassicalCircuit.size_reverse,
        ClassicalCircuit.size_mapWires, size_circuitQh]
      omega
    · intro A hA g hg q hq
      simp only [C, ClassicalCircuit.layers_append, List.mem_append] at hA
      rcases hA with (hAb | hAm) | hAr
      · rcases hBw A hAb g hg q hq with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases circuitQh.wireSet_mapWires_mem f6 hf6inj hAm hg hq with ⟨i, rfl⟩
        have hm := hf6mem i
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h
        · rcases hab_mem (f6 i) (by simp [h]) with hx | ha
          · exact Or.inl hx
          · exact Or.inr (Or.inr (Or.inr ha))
        · rcases hab_mem (f6 i) (by simp [h]) with hx | ha
          · exact Or.inl hx
          · exact Or.inr (Or.inr (Or.inr ha))
        · rcases hab_mem (f6 i) (by simp [h]) with hx | ha
          · exact Or.inl hx
          · exact Or.inr (Or.inr (Or.inr ha))
        · rcases hab_mem (f6 i) (by simp [h]) with hx | ha
          · exact Or.inl hx
          · exact Or.inr (Or.inr (Or.inr ha))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · simp only [ClassicalCircuit.layers_reverse, List.mem_map] at hAr
        rcases hAr with ⟨A₀, hA₀, rfl⟩
        rw [ClassicalLayer.gates_reverse] at hg
        rcases hBw A₀ (List.mem_reverse.mp hA₀) g (List.mem_reverse.mp hg) q hq with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
    · intro s ho0 ho1 hancs
      rcases hBrun s hancs with ⟨vL, vR, hmerge, ha0, ha1, hb0, hb1⟩
      have ho0_body : Cbody.run s out0 = false := by
        rw [Cbody.run_of_not_target s fun A hA g hg heq =>
          hout_not_body out0 (by simp) A hA g hg (by rw [← heq]; exact g.target_mem_wireSet), ho0]
      have ho1_body : Cbody.run s out1 = false := by
        rw [Cbody.run_of_not_target s fun A hA g hg heq =>
          hout_not_body out1 (by simp) A hA g hg (by rw [← heq]; exact g.target_mem_wireSet), ho1]
      have hmerge_run : Cmerge.run (Cbody.run s) =
          Function.update (Function.update (Cbody.run s) out0
            (encodeWeightBit0 (listClampedWeight xs s)))
            out1 (encodeWeightBit1 (listClampedWeight xs s)) := by
        have hr := circuitQh_spec_bits vL vR (Cbody.run s ∘ f6)
          (by simp [Function.comp, hf60, ha0]) (by simp [Function.comp, hf61, ha1])
          (by simp [Function.comp, hf62, hb0]) (by simp [Function.comp, hf63, hb1])
          (by simp [Function.comp, hf64, ho0_body]) (by simp [Function.comp, hf65, ho1_body])
        rw [hmerge] at hr
        ext q
        by_cases hrange : ∃ i : Fin 6, f6 i = q
        · rcases hrange with ⟨i, rfl⟩
          rw [circuitQh.run_mapWires_apply f6 hf6inj (Cbody.run s) i, hr]
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_qh
          fin_cases i
          · simp [hf60, hnd_qh.1.2.2.2.1, hnd_qh.1.2.2.2.2]
          · simp [hf61, hnd_qh.2.1.2.2.1, hnd_qh.2.1.2.2.2]
          · simp [hf62, hnd_qh.2.2.1.2.1, hnd_qh.2.2.1.2.2]
          · simp [hf63, hnd_qh.2.2.2.1.1, hnd_qh.2.2.2.1.2]
          · simp [hf64, hnd_qh.2.2.2.2.1]
          · simp [hf65]
        · push Not at hrange
          rw [circuitQh.run_mapWires_of_not_range f6 hf6inj _ hrange]
          have hne0 : q ≠ out0 := fun h => hrange 4 (hf64.trans h.symm)
          have hne1 : q ≠ out1 := fun h => hrange 5 (hf65.trans h.symm)
          simp [hne0, hne1]
      have hout_not_rev : ∀ q ∈ ([out0, out1] : List (Fin N)),
          ∀ A ∈ Cbody.reverse.layers, ∀ g ∈ A.gates, q ∉ g.wireSet := by
        intro q hq A hA g hg
        simp only [ClassicalCircuit.layers_reverse, List.mem_map] at hA
        rcases hA with ⟨A₀, hA₀, rfl⟩
        rw [ClassicalLayer.gates_reverse] at hg
        exact hout_not_body q hq A₀ (List.mem_reverse.mp hA₀) g (List.mem_reverse.mp hg)
      simp only [C, ClassicalCircuit.run_append]
      rw [hmerge_run,
        Cbody.reverse.run_update_of_not_mem (hout_not_rev out1 (by simp)),
        Cbody.reverse.run_update_of_not_mem (hout_not_rev out0 (by simp)),
        Cbody.run_reverse_run]

/-- **Proposition `G_n` (`main.tex` lines 583–592)**:
For `n ≥ 2` (`n = 2m + r`, `r = n % 2`), there exists a reversible circuit `G_n` on
`n + 2 + (2 * (n - 2) + n % 2)` qubits (input register `0..n-1`, 2-qubit output register
`n, n+1`, and `2(n - 2) + n % 2` zeroed ancillae) of depth `≤ 10 * Nat.clog 2 n + 11` and
size `≤ 16 * n` mapping `|x⟩|00⟩|0...0⟩ ↦ |x⟩|g_n(x)⟩|0...0⟩`. -/
theorem prop_circuitGn (n : ℕ) (hn : 2 ≤ n) :
    let ancCount := 2 * (n - 2) + n % 2
    ∃ C : ClassicalCircuit (n + 2 + ancCount),
      C.depth ≤ 10 * Nat.clog 2 n + 11 ∧
      C.size ≤ 16 * n ∧
      ∀ s : Fin (n + 2 + ancCount) → Bool,
        s ⟨n, by omega⟩ = false →
        s ⟨n + 1, by omega⟩ = false →
        (∀ i : Fin ancCount, s ⟨n + 2 + i.val, by omega⟩ = false) →
        C.run s =
          Function.update
            (Function.update s ⟨n, by omega⟩
              (encodeWeightBit0 (clampedWeight fun i : Fin n => s (Fin.castLE (by omega) i))))
            ⟨n + 1, by omega⟩
            (encodeWeightBit1 (clampedWeight fun i : Fin n => s (Fin.castLE (by omega) i))) := by
  intro ancCount
  let N := n + 2 + ancCount
  let xs : List (Fin N) := (List.finRange n).map (Fin.castLE (by omega))
  let out0 : Fin N := ⟨n, by omega⟩
  let out1 : Fin N := ⟨n + 1, by omega⟩
  let ancs : List (Fin N) := (List.finRange ancCount).map fun i => ⟨n + 2 + i.val, by omega⟩
  have hxs_len : xs.length = n := by simp [xs]
  have hancs_len : ancs.length = ancCount := by simp [ancs]
  have hnd : (xs ++ [out0, out1] ++ ancs).Nodup := by
    have hvals : (xs ++ [out0, out1] ++ ancs).map Fin.val = List.range N := by
      have h1 : xs.map Fin.val = List.range n := by
        simp [xs, List.map_map, Function.comp_def]
      have h2 : ancs.map Fin.val = (List.range ancCount).map (fun k => n + 2 + k) := by
        rw [← map_val_finRange ancCount, List.map_map]
        simp only [List.map_map]; rfl
      rw [List.map_append, List.map_append, h1, h2]
      simp only [List.map_cons, List.map_nil, out0, out1]
      have hrange_split : ∀ a b : ℕ,
          List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := fun a b => by
        induction b with
        | zero => simp
        | succ b ih =>
          rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
            List.map_singleton, ih, List.append_assoc]
      rw [show N = (n + 2) + ancCount from rfl, hrange_split (n + 2) ancCount,
        show n + 2 = (n + 1) + 1 from rfl, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    exact List.Nodup.of_map Fin.val (hvals ▸ List.nodup_range)
  rcases exists_circuitG_on xs out0 out1 ancs (by omega) (by omega) hnd with
    ⟨C, hd, hs, _, hrun⟩
  refine ⟨C, by simpa [hxs_len] using hd, by simpa [hxs_len] using hs, fun s ho0 ho1 hancs => ?_⟩
  have hancs' : ∀ a ∈ ancs, s a = false := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hancs i
  have hcw : listClampedWeight xs s =
      clampedWeight (fun i : Fin n => s (Fin.castLE (by omega) i)) := by
    apply Fin.ext
    simp only [listClampedWeight, clampedWeight, xs, listWeight_finRange]
  rw [hrun s ho0 ho1 hancs', hcw]

end Papers.arxiv_2603_16527
