module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Schrottenloher, "Optimized Point
   Addition Circuits for Elliptic Curve Discrete Logarithms", arXiv:2606.02235,
   https://arxiv.org/abs/2606.02235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02235.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Gate-Level Quantum Arithmetic Circuits (`arXiv:2606.02235`)

Gate-level quantum circuit constructions in `Cslib.Quantum.GateCode` (`CslibFrontier`)
supporting Section 4 (`sec:approxarith`, `main.tex:496-659`) of André Schrottenloher,
*Optimized Point Addition Circuits for Elliptic Curve Discrete Logarithms* (`arXiv:2606.02235`):

- **CDKM ripple-carry adder (`main.tex:508`)**: Cuccaro–Draper–Kutin–Moulton `MAJ`/`UMA`
  in-place $n$-bit addition circuit `cdkmAddCodes n` on `2 * n + 1` qubits (wire `0` = carry-in
  ancilla, wire `2*k + 1` = target `b_k`, wire `2*k + 2` = source `a_k`), proved well-formed
  (`IsClassical`), exact on computational basis states (`Circuit.eval_ofCodes_ket`), and using
  exact Toffoli count **`2 * n`** (`main.tex:508`).
- **CDKM subtraction (`main.tex:508`)**: `cdkmSubCodes n := (cdkmAddCodes n).reverse`, proved to
  compute `(b - a) mod 2^n` with exact Toffoli count **`2 * n`**.
- **CDKM unsigned comparator (`main.tex:508`)**: `cdkmLtCodes n` on `2 * n + 2` qubits, XORing
  `decide (a < b)` into target qubit `2 * n + 1` while restoring all inputs and ancilla cleanly,
  using exact Toffoli count **`2 * n`**.
- **Cyclic right shift and controlled constant XOR (`main.tex:537,646`)**: `shiftRightCodes`
  and `cxorConstCodes`, both using **`0` Toffoli gates**, with exact bit-level correctness.

## Main definitions

* `Papers.arxiv_2606_02235.majCodes`, `umaCodes`, `cdkmAddFrom`, `cdkmAddCodes`,
  `cdkmSubCodes`: CDKM ripple-carry adder and subtractor in `Cslib.Quantum.GateCode`.
* `Papers.arxiv_2606_02235.majSweepCodes`, `cdkmLtCodes`: CDKM unsigned `<` comparator.
* `Papers.arxiv_2606_02235.shiftRightCodes`, `cxorConstCodes`: zero-Toffoli shift and
  controlled constant XOR circuits.

## Main results

* `Papers.arxiv_2606_02235.toffoliCount_cdkmAddCodes`, `toffoliCount_cdkmSubCodes`,
  `toffoliCount_cdkmLtCodes`: exact `2 * n` Toffoli counts (`main.tex:508`).
* `Papers.arxiv_2606_02235.cdkmAdd_correct`, `cdkmAdd_quantum_eval`: exact arithmetic and
  quantum basis-state correctness of `cdkmAddCodes`.
* `Papers.arxiv_2606_02235.cdkmSub_correct`: exact modular-$2^n$ subtraction correctness.
* `Papers.arxiv_2606_02235.cdkmLt_correct`, `cdkmLt_quantum_eval`: exact `<` comparison and
  clean restoration of inputs.
* `Papers.arxiv_2606_02235.shiftRightCodes_correct`, `cxorConstCodes_correct`: exactness of
  zero-Toffoli shift and controlled constant XOR circuits.
-/

public section

namespace Papers.arxiv_2606_02235

open Cslib.Quantum
open Cslib.Quantum.GateCode

/-! ### Boolean majority and carry-ripple arithmetic helpers -/

/-- Boolean majority (full-adder carry-out) of `(c, b, a)`. -/
def boolMaj (c b a : Bool) : Bool :=
  a ^^ ((c ^^ a) && (b ^^ a))

/-- `boolMaj` agrees with integer carry `(a.toNat + b.toNat + c.toNat) / 2 == 1`. -/
theorem boolMaj_toNat (c b a : Bool) :
    (a ^^ b ^^ c).toNat + 2 * (boolMaj c b a).toNat = a.toNat + b.toNat + c.toNat := by
  cases c <;> cases b <;> cases a <;> decide

/-- Read `len` interleaved `b`-bits starting at bit index `k` (wires `2*k + 1, 2*(k+1) + 1, ...`)
as a little-endian natural number. -/
def readRegB {m : ℕ} (x : Fin m → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, len + 1 => (readBit x (2 * k + 1)).toNat + 2 * readRegB x (k + 1) len

/-- Read `len` interleaved `a`-bits starting at bit index `k` (wires `2*k + 2, 2*(k+1) + 2, ...`)
as a little-endian natural number. -/
def readRegA {m : ℕ} (x : Fin m → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, len + 1 => (readBit x (2 * k + 2)).toNat + 2 * readRegA x (k + 1) len

/-- `readRegB` is bounded above by $2^{\text{len}}$. -/
theorem readRegB_lt {m : ℕ} (x : Fin m → Bool) (k len : ℕ) :
    readRegB x k len < 2 ^ len := by
  induction len generalizing k with
  | zero => simp [readRegB]
  | succ len ih =>
    simp only [readRegB, pow_succ]
    have h1 : (readBit x (2 * k + 1)).toNat ≤ 1 := by cases readBit x (2 * k + 1) <;> decide
    have h2 := ih (k + 1)
    omega

/-- `readRegA` is bounded above by $2^{\text{len}}$. -/
theorem readRegA_lt {m : ℕ} (x : Fin m → Bool) (k len : ℕ) :
    readRegA x k len < 2 ^ len := by
  induction len generalizing k with
  | zero => simp [readRegA]
  | succ len ih =>
    simp only [readRegA, pow_succ]
    have h1 : (readBit x (2 * k + 2)).toNat ≤ 1 := by cases readBit x (2 * k + 2) <;> decide
    have h2 := ih (k + 1)
    omega

private lemma readRegB_congr {m : ℕ} {x y : Fin m → Bool} (k len : ℕ)
    (h : ∀ j < len, readBit x (2 * (k + j) + 1) = readBit y (2 * (k + j) + 1)) :
    readRegB x k len = readRegB y k len := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
    simp only [readRegB]
    have h0 := h 0 (Nat.zero_lt_succ len)
    simp only [add_zero] at h0
    rw [h0, ih (k + 1) fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this]

private lemma readRegA_congr {m : ℕ} {x y : Fin m → Bool} (k len : ℕ)
    (h : ∀ j < len, readBit x (2 * (k + j) + 2) = readBit y (2 * (k + j) + 2)) :
    readRegA x k len = readRegA y k len := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
    simp only [readRegA]
    have h0 := h 0 (Nat.zero_lt_succ len)
    simp only [add_zero] at h0
    rw [h0, ih (k + 1) fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this]

/-! ### CDKM `MAJ` and `UMA` sub-circuits (`main.tex:508`) -/

/-- Cuccaro–Draper–Kutin–Moulton `MAJ(c, b, a)` gate sequence (2 CNOTs + 1 Toffoli). -/
def majCodes (c b a : ℕ) : List GateCode :=
  [(false, b, [a]), (false, c, [a]), (false, a, [c, b])]

/-- Cuccaro–Draper–Kutin–Moulton `UMA(c, b, a)` gate sequence (1 Toffoli + 2 CNOTs). -/
def umaCodes (c b a : ℕ) : List GateCode :=
  [(false, a, [c, b]), (false, c, [a]), (false, b, [c])]

/-- `majCodes` uses exactly 1 Toffoli gate. -/
@[simp]
theorem toffoliCount_majCodes (c b a : ℕ) : toffoliCount (majCodes c b a) = 1 := by
  simp [majCodes]

/-- `umaCodes` uses exactly 1 Toffoli gate. -/
@[simp]
theorem toffoliCount_umaCodes (c b a : ℕ) : toffoliCount (umaCodes c b a) = 1 := by
  simp [umaCodes]

/-- `majCodes c b a` is well-formed whenever `c, b, a < m` are pairwise distinct. -/
theorem isClassical_majCodes {m c b a : ℕ} (hc : c < m) (hb : b < m) (ha : a < m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) :
    IsClassical m (majCodes c b a) := by
  intro g hg
  simp only [majCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    exact ⟨rfl, by simp [WellFormed, hc, hb, ha, hcb, hca, hba, hca.symm, hba.symm]⟩

/-- `umaCodes c b a` is well-formed whenever `c, b, a < m` are pairwise distinct. -/
theorem isClassical_umaCodes {m c b a : ℕ} (hc : c < m) (hb : b < m) (ha : a < m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) :
    IsClassical m (umaCodes c b a) := by
  intro g hg
  simp only [umaCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    exact ⟨rfl, by simp [WellFormed, hc, hb, ha, hcb, hca, hcb.symm, hca.symm, hba.symm]⟩

private lemma readBit_majCodes {m c b a : ℕ} (hc : c < m) (hb : b < m) (ha : a < m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) (x : Fin m → Bool) :
    readBit (classicalRun (majCodes c b a) x) c = (readBit x c ^^ readBit x a) ∧
    readBit (classicalRun (majCodes c b a) x) b = (readBit x b ^^ readBit x a) ∧
    readBit (classicalRun (majCodes c b a) x) a =
      boolMaj (readBit x c) (readBit x b) (readBit x a) ∧
    ∀ q, q ≠ c → q ≠ b → q ≠ a → readBit (classicalRun (majCodes c b a) x) q = readBit x q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [majCodes, readBit_classicalStep, hc, hb, ha, hcb, hca, hcb.symm, hba.symm]
  · simp [majCodes, readBit_classicalStep, hc, hb, ha, hcb, hba, hcb.symm, hba.symm]
  · simp [majCodes, boolMaj, readBit_classicalStep, hc, hb, ha, hcb, hcb.symm, hca.symm, hba.symm]
  · intro q hqc hqb hqa
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x
    simp only [majCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [hqc.symm, hqb.symm, hqa.symm]

private lemma readBit_umaCodes {m c b a : ℕ} (hc : c < m) (hb : b < m) (ha : a < m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) (x : Fin m → Bool) :
    let a0 := readBit x a ^^ (readBit x c && readBit x b)
    let c0 := readBit x c ^^ a0
    readBit (classicalRun (umaCodes c b a) x) a = a0 ∧
    readBit (classicalRun (umaCodes c b a) x) c = c0 ∧
    readBit (classicalRun (umaCodes c b a) x) b = (readBit x b ^^ c0) ∧
    ∀ q, q ≠ c → q ≠ b → q ≠ a → readBit (classicalRun (umaCodes c b a) x) q = readBit x q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [umaCodes, readBit_classicalStep, hc, hb, ha, hca, hca.symm, hba.symm]
  · simp [umaCodes, readBit_classicalStep, hc, hb, ha, hcb, hca]
  · simp [umaCodes, readBit_classicalStep, hc, hb, ha, hca, hba, hcb.symm]
  · intro q hqc hqb hqa
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x
    simp only [umaCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [hqc.symm, hqb.symm, hqa.symm]

/-! ### Recursive CDKM ripple-carry adder and subtractor (`main.tex:508`) -/

/-- Recursive CDKM adder on `len` bits starting at bit index `k`, operating on wires
`2 * k` through `2 * (k + len)`. -/
def cdkmAddFrom (k : ℕ) : ℕ → List GateCode
  | 0 => []
  | len + 1 =>
    majCodes (2 * k) (2 * k + 1) (2 * k + 2) ++
      cdkmAddFrom (k + 1) len ++
      umaCodes (2 * k) (2 * k + 1) (2 * k + 2)

/-- Full `n`-bit CDKM ripple-carry adder (`main.tex:508`) on `2 * n + 1` qubits. -/
def cdkmAddCodes (n : ℕ) : List GateCode :=
  cdkmAddFrom 0 n

/-- Full `n`-bit CDKM ripple-carry subtractor (`cdkmAddCodes n` reversed). -/
def cdkmSubCodes (n : ℕ) : List GateCode :=
  (cdkmAddCodes n).reverse

/-- `cdkmAddFrom k len` is well-formed whenever `2 * (k + len) < m`. -/
theorem isClassical_cdkmAddFrom {m : ℕ} (k len : ℕ) (hm : 2 * (k + len) < m) :
    IsClassical m (cdkmAddFrom k len) := by
  induction len generalizing k with
  | zero => intro g hg; simp [cdkmAddFrom] at hg
  | succ len ih =>
    simp only [cdkmAddFrom, IsClassical.append]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact isClassical_majCodes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact ih (k + 1) (by omega)
    · exact isClassical_umaCodes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `cdkmAddCodes n` is a well-formed classical circuit on `2 * n + 1` qubits. -/
theorem isClassical_cdkmAddCodes (n : ℕ) : IsClassical (2 * n + 1) (cdkmAddCodes n) :=
  isClassical_cdkmAddFrom 0 n (by omega)

/-- `cdkmSubCodes n` is a well-formed classical circuit on `2 * n + 1` qubits. -/
theorem isClassical_cdkmSubCodes (n : ℕ) : IsClassical (2 * n + 1) (cdkmSubCodes n) :=
  isClassical_reverse (isClassical_cdkmAddCodes n)

/-- **Toffoli count of `cdkmAddFrom`**: exactly `2 * len` Toffoli gates. -/
theorem toffoliCount_cdkmAddFrom (k len : ℕ) :
    toffoliCount (cdkmAddFrom k len) = 2 * len := by
  induction len generalizing k with
  | zero => simp [cdkmAddFrom]
  | succ len ih =>
    simp only [cdkmAddFrom, toffoliCount_append, toffoliCount_majCodes, toffoliCount_umaCodes,
      ih (k + 1)]
    omega

/-- **Toffoli count of CDKM $n$-bit addition (`main.tex:508`)**: exactly `2 * n` Toffoli gates. -/
theorem toffoliCount_cdkmAddCodes (n : ℕ) :
    toffoliCount (cdkmAddCodes n) = 2 * n :=
  toffoliCount_cdkmAddFrom 0 n

/-- **Toffoli count of CDKM $n$-bit subtraction (`main.tex:508`)**: exactly `2 * n` Toffoli
gates. -/
theorem toffoliCount_cdkmSubCodes (n : ℕ) :
    toffoliCount (cdkmSubCodes n) = 2 * n := by
  rw [cdkmSubCodes, toffoliCount_reverse, toffoliCount_cdkmAddCodes]

private theorem cdkmAddFrom_spec {m : ℕ} (k len : ℕ) (hm : 2 * (k + len) < m)
    (x : Fin m → Bool) :
    let y := classicalRun (cdkmAddFrom k len) x
    readBit y (2 * k) = readBit x (2 * k) ∧
    (∀ j < len, readBit y (2 * (k + j) + 2) = readBit x (2 * (k + j) + 2)) ∧
    readRegB y k len =
      (readRegA x k len + readRegB x k len + (readBit x (2 * k)).toNat) % 2 ^ len ∧
    (∀ q, q < 2 * k ∨ 2 * (k + len) < q → readBit y q = readBit x q) := by
  induction len generalizing k x with
  | zero =>
    refine ⟨rfl, fun j hj => by omega, by simp [readRegB, readRegA, Nat.mod_one], fun _ _ => rfl⟩
  | succ len ih =>
    set c := readBit x (2 * k)
    set b0 := readBit x (2 * k + 1)
    set a0 := readBit x (2 * k + 2)
    set x1 := classicalRun (majCodes (2 * k) (2 * k + 1) (2 * k + 2)) x
    set x2 := classicalRun (cdkmAddFrom (k + 1) len) x1
    set y := classicalRun (umaCodes (2 * k) (2 * k + 1) (2 * k + 2)) x2
    have hy_eq : classicalRun (cdkmAddFrom k (len + 1)) x = y := by
      simp only [cdkmAddFrom, classicalRun_append, x1, x2, y]
    have hmaj := readBit_majCodes (c := 2 * k) (b := 2 * k + 1) (a := 2 * k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) x
    have hrec := ih (k + 1) (by omega) x1
    dsimp only at hrec
    have huma := readBit_umaCodes (c := 2 * k) (b := 2 * k + 1) (a := 2 * k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) x2
    dsimp only at huma
    have hx2_c : readBit x2 (2 * k) = (c ^^ a0) := by
      rw [hrec.2.2.2 (2 * k) (Or.inl (by omega))]
      exact hmaj.1
    have hx2_b : readBit x2 (2 * k + 1) = (b0 ^^ a0) := by
      rw [hrec.2.2.2 (2 * k + 1) (Or.inl (by omega))]
      exact hmaj.2.1
    have hx2_a : readBit x2 (2 * k + 2) = boolMaj c b0 a0 := by
      have h0 := hrec.1
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at h0
      rw [h0]
      exact hmaj.2.2.1
    have ha0_rec :
        (readBit x2 (2 * k + 2) ^^ (readBit x2 (2 * k) && readBit x2 (2 * k + 1))) = a0 := by
      rw [hx2_a, hx2_c, hx2_b, boolMaj]
      cases a0 <;> cases b0 <;> cases c <;> decide
    have hc_rec : (readBit x2 (2 * k) ^^ a0) = c := by
      rw [hx2_c]
      cases a0 <;> cases c <;> decide
    have hb_rec : (readBit x2 (2 * k + 1) ^^ c) = (a0 ^^ b0 ^^ c) := by
      rw [hx2_b]
      cases a0 <;> cases b0 <;> cases c <;> decide
    have hy_a : readBit y (2 * k + 2) = a0 := by
      have := huma.1
      rw [ha0_rec] at this
      exact this
    have hy_c : readBit y (2 * k) = c := by
      have := huma.2.1
      rw [ha0_rec, hc_rec] at this
      exact this
    have hy_b : readBit y (2 * k + 1) = (a0 ^^ b0 ^^ c) := by
      have := huma.2.2.1
      rw [ha0_rec, hc_rec, hb_rec] at this
      exact this
    have hy_gt : ∀ q, 2 * k + 2 < q → readBit y q = readBit x2 q := fun q hq =>
      huma.2.2.2 q (by omega) (by omega) (by omega)
    have hx1_gt : ∀ q, 2 * k + 2 < q → readBit x1 q = readBit x q := fun q hq =>
      hmaj.2.2.2 q (by omega) (by omega) (by omega)
    have hregA_x1 : readRegA x1 (k + 1) len = readRegA x (k + 1) len :=
      readRegA_congr (k + 1) len fun j _ => hx1_gt _ (by omega)
    have hregB_x1 : readRegB x1 (k + 1) len = readRegB x (k + 1) len :=
      readRegB_congr (k + 1) len fun j _ => hx1_gt _ (by omega)
    have hregB_y : readRegB y (k + 1) len = readRegB x2 (k + 1) len :=
      readRegB_congr (k + 1) len fun j _ => hy_gt _ (by omega)
    rw [hy_eq]
    refine ⟨hy_c, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa only [add_zero] using hy_a
      | succ j =>
        have hj' : j < len := Nat.lt_of_succ_lt_succ hj
        rw [show 2 * (k + (j + 1)) + 2 = 2 * ((k + 1) + j) + 2 by omega]
        rw [hy_gt _ (by omega), hrec.2.1 j hj', hx1_gt _ (by omega)]
    · have hrecB : readRegB x2 (k + 1) len =
          (readRegA x1 (k + 1) len + readRegB x1 (k + 1) len +
            (readBit x1 (2 * (k + 1))).toNat) % 2 ^ len := hrec.2.2.1
      have hcarry : readBit x1 (2 * (k + 1)) = boolMaj c b0 a0 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        exact hmaj.2.2.1
      simp only [readRegB, readRegA, hy_b, hregB_y, hrecB, hregA_x1, hregB_x1, hcarry]
      have hfa := boolMaj_toNat c b0 a0
      have hpow : 2 ^ (len + 1) = 2 * 2 ^ len := by rw [pow_succ, mul_comm]
      have hdiv :
          (a0.toNat + 2 * readRegA x (k + 1) len + (b0.toNat + 2 * readRegB x (k + 1) len) +
            c.toNat) =
          (a0 ^^ b0 ^^ c).toNat +
            2 * (readRegA x (k + 1) len + readRegB x (k + 1) len + (boolMaj c b0 a0).toNat) := by
        omega
      have hbit_lt : (a0 ^^ b0 ^^ c).toNat < 2 := by cases (a0 ^^ b0 ^^ c) <;> decide
      set B := readRegA x (k + 1) len + readRegB x (k + 1) len + (boolMaj c b0 a0).toNat
      have hdecomp : (a0 ^^ b0 ^^ c).toNat + 2 * B =
          ((a0 ^^ b0 ^^ c).toNat + 2 * (B % 2 ^ len)) + (2 * 2 ^ len) * (B / 2 ^ len) := by
        have hdm := Nat.div_add_mod B (2 ^ len)
        linarith
      have hmod_lt : (a0 ^^ b0 ^^ c).toNat + 2 * (B % 2 ^ len) < 2 * 2 ^ len := by
        have hlt := Nat.mod_lt B (Nat.two_pow_pos len)
        omega
      rw [hdiv, hpow, hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
    · intro q hq
      rcases hq with hlt | hgt
      · rw [huma.2.2.2 q (by omega) (by omega) (by omega),
          hrec.2.2.2 q (Or.inl (by omega)), hmaj.2.2.2 q (by omega) (by omega) (by omega)]
      · rw [hy_gt q (by omega), hrec.2.2.2 q (Or.inr (by omega)), hx1_gt q (by omega)]

/-- **CDKM $n$-bit addition correctness (`main.tex:508`)**: on `2 * n + 1` qubits with carry-in
ancilla `x 0 = false`, `cdkmAddCodes n` preserves `a` and wire `0 = false`, and maps register `b`
to `(a + b) % 2 ^ n`. -/
theorem cdkmAdd_correct (n : ℕ) (x : Fin (2 * n + 1) → Bool) (hc : readBit x 0 = false) :
    let y := classicalRun (cdkmAddCodes n) x
    readBit y 0 = false ∧
    readRegA y 0 n = readRegA x 0 n ∧
    readRegB y 0 n = (readRegA x 0 n + readRegB x 0 n) % 2 ^ n := by
  have hspec := cdkmAddFrom_spec (m := 2 * n + 1) 0 n (by omega) x
  refine ⟨by simpa [cdkmAddCodes, hc] using hspec.1, ?_, ?_⟩
  · exact readRegA_congr 0 n fun j hj => by simpa [cdkmAddCodes] using hspec.2.1 j hj
  · simpa [cdkmAddCodes, hc] using hspec.2.2.1

/-- **Quantum circuit semantics of CDKM addition**: `Circuit.ofCodes (2 * n + 1) (cdkmAddCodes n)`
acts on computational basis states as `|x⟩ ↦ |classicalRun (cdkmAddCodes n) x⟩`. -/
theorem cdkmAdd_quantum_eval (n : ℕ) (x : Fin (2 * n + 1) → Bool) :
    Circuit.eval (Circuit.ofCodes (2 * n + 1) (cdkmAddCodes n)) (ket x) =
      ket (classicalRun (cdkmAddCodes n) x) :=
  Circuit.eval_ofCodes_ket (isClassical_cdkmAddCodes n) x

/-- **CDKM $n$-bit subtraction correctness (`main.tex:508`)**: running `cdkmSubCodes n` on
`(c₀ = false, b, a)` preserves `c₀ = false` and `a`, and maps `b` to `(b + 2^n - a) % 2^n`. -/
theorem cdkmSub_correct (n : ℕ) (x : Fin (2 * n + 1) → Bool) (hc : readBit x 0 = false) :
    let y := classicalRun (cdkmSubCodes n) x
    readBit y 0 = false ∧
    readRegA y 0 n = readRegA x 0 n ∧
    (readRegA x 0 n + readRegB y 0 n) % 2 ^ n = readRegB x 0 n := by
  set y := classicalRun (cdkmSubCodes n) x
  have hinv : classicalRun (cdkmAddCodes n) y = x := by
    dsimp only [y, cdkmSubCodes]
    rw [← classicalRun_append]
    exact classicalRun_reverse_append (isClassical_cdkmAddCodes n) x
  have hspec := cdkmAddFrom_spec (m := 2 * n + 1) 0 n (by omega) y
  have hyc : readBit y 0 = false := by
    have h0 := hspec.1
    simp only [cdkmAddCodes] at hinv
    rw [hinv, hc] at h0
    exact h0.symm
  have hya : readRegA y 0 n = readRegA x 0 n := by
    have hA : readRegA (classicalRun (cdkmAddCodes n) y) 0 n = readRegA y 0 n :=
      readRegA_congr 0 n fun j hj => by simpa [cdkmAddCodes] using hspec.2.1 j hj
    rw [hinv] at hA
    exact hA.symm
  have hyb : (readRegA x 0 n + readRegB y 0 n) % 2 ^ n = readRegB x 0 n := by
    have hB := hspec.2.2.1
    simp only [cdkmAddCodes] at hinv
    rw [hinv, hyc, hya] at hB
    simpa only [Bool.toNat_false, add_zero] using hB.symm
  exact ⟨hyc, hya, hyb⟩

/-! ### CDKM $n$-bit unsigned `<` comparator in `2 * n` Toffoli gates (`main.tex:508`) -/

/-- Forward `MAJ` sweep on `len` bits starting at bit index `k`, using `len` Toffoli gates. -/
def majSweepCodes (k : ℕ) : ℕ → List GateCode
  | 0 => []
  | len + 1 => majCodes (2 * k) (2 * k + 1) (2 * k + 2) ++ majSweepCodes (k + 1) len

/-- Bitwise NOT on the `n` source wires `2 * j + 2` (`0 ≤ j < n`), using `0` Toffoli gates. -/
def flipACodes (n : ℕ) : List GateCode :=
  (List.range n).map fun j => (false, 2 * j + 2, [])

/-- CDKM $n$-bit unsigned comparator `cdkmLtCodes n` on `2 * n + 2` qubits:
XORs `decide (a < b)` into target qubit `2 * n + 1` while preserving all input wires and carry
ancilla `0 = false`, using **exact Toffoli count `2 * n`** (`main.tex:508`). -/
def cdkmLtCodes (n : ℕ) : List GateCode :=
  flipACodes n ++ majSweepCodes 0 n ++ [(false, 2 * n + 1, [2 * n])] ++
    (majSweepCodes 0 n).reverse ++ flipACodes n

theorem toffoliCount_majSweepCodes (k len : ℕ) :
    toffoliCount (majSweepCodes k len) = len := by
  induction len generalizing k with
  | zero => simp [majSweepCodes]
  | succ len ih =>
    simp only [majSweepCodes, toffoliCount_append, toffoliCount_majCodes, ih (k + 1)]
    omega

theorem toffoliCount_flipACodes (n : ℕ) : toffoliCount (flipACodes n) = 0 := by
  induction n with
  | zero => simp [flipACodes]
  | succ n ih =>
    simp only [flipACodes, List.range_succ, List.map_append, List.map_singleton,
      toffoliCount_append, toffoliCount_cons_not, toffoliCount_nil, add_zero]
    exact ih

/-- **Toffoli count of CDKM $n$-bit comparison (`main.tex:508`)**: exactly `2 * n` Toffoli
gates. -/
theorem toffoliCount_cdkmLtCodes (n : ℕ) : toffoliCount (cdkmLtCodes n) = 2 * n := by
  simp only [cdkmLtCodes, toffoliCount_append, toffoliCount_flipACodes, toffoliCount_majSweepCodes,
    toffoliCount_reverse, toffoliCount_cons_cnot, toffoliCount_nil]
  omega

private theorem isClassical_majSweepCodes {m : ℕ} (k len : ℕ) (hm : 2 * (k + len) < m) :
    IsClassical m (majSweepCodes k len) := by
  induction len generalizing k with
  | zero => intro g hg; simp [majSweepCodes] at hg
  | succ len ih =>
    simp only [majSweepCodes, IsClassical.append]
    exact ⟨isClassical_majCodes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      ih (k + 1) (by omega)⟩

private theorem isClassical_flipACodes {m : ℕ} (n : ℕ) (hm : 2 * n < m) :
    IsClassical m (flipACodes n) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  exact ⟨rfl, by simp [WellFormed]; omega⟩

/-- `cdkmLtCodes n` is a well-formed classical circuit on `2 * n + 2` qubits. -/
theorem isClassical_cdkmLtCodes (n : ℕ) : IsClassical (2 * n + 2) (cdkmLtCodes n) := by
  simp only [cdkmLtCodes, IsClassical.append]
  refine ⟨⟨⟨⟨isClassical_flipACodes n (by omega), isClassical_majSweepCodes 0 n (by omega)⟩,
    ?_⟩, isClassical_reverse (isClassical_majSweepCodes 0 n (by omega))⟩,
    isClassical_flipACodes n (by omega)⟩
  intro g hg
  rw [List.mem_singleton] at hg
  subst hg
  exact ⟨rfl, by simp [WellFormed]⟩

private lemma majSweep_carryOut {m : ℕ} (k len : ℕ) (hm : 2 * (k + len) < m)
    (x : Fin m → Bool) :
    readBit (classicalRun (majSweepCodes k len) x) (2 * (k + len)) =
      decide (2 ^ len ≤ readRegA x k len + readRegB x k len + (readBit x (2 * k)).toNat) ∧
    (∀ q, 2 * (k + len) < q → readBit (classicalRun (majSweepCodes k len) x) q = readBit x q) := by
  induction len generalizing k x with
  | zero =>
    have h0 : (readBit x (2 * k)).toNat < 1 ↔ readBit x (2 * k) = false := by
      cases readBit x (2 * k) <;> decide
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [majSweepCodes, classicalRun_nil, add_zero, pow_zero, readRegA, readRegB, zero_add]
    cases readBit x (2 * k) <;> decide
  | succ len ih =>
    set x1 := classicalRun (majCodes (2 * k) (2 * k + 1) (2 * k + 2)) x
    have hmaj := readBit_majCodes (c := 2 * k) (b := 2 * k + 1) (a := 2 * k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) x
    have hrec := ih (k + 1) (by omega) x1
    have hx1_gt : ∀ q, 2 * k + 2 < q → readBit x1 q = readBit x q := fun q hq =>
      hmaj.2.2.2 q (by omega) (by omega) (by omega)
    have hA : readRegA x1 (k + 1) len = readRegA x (k + 1) len :=
      readRegA_congr (k + 1) len fun j _ => hx1_gt _ (by omega)
    have hB : readRegB x1 (k + 1) len = readRegB x (k + 1) len :=
      readRegB_congr (k + 1) len fun j _ => hx1_gt _ (by omega)
    have hcarry : readBit x1 (2 * (k + 1)) =
        boolMaj (readBit x (2 * k)) (readBit x (2 * k + 1)) (readBit x (2 * k + 2)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      exact hmaj.2.2.1
    rw [majSweepCodes, classicalRun_append]
    refine ⟨?_, ?_⟩
    · have h1 := hrec.1
      rw [show k + 1 + len = k + (len + 1) by omega] at h1
      rw [h1, hA, hB, hcarry]
      simp only [readRegA, readRegB]
      have hfa := boolMaj_toNat (readBit x (2 * k)) (readBit x (2 * k + 1)) (readBit x (2 * k + 2))
      have hbit_le : ((readBit x (2 * k + 2)) ^^ (readBit x (2 * k + 1)) ^^
          (readBit x (2 * k))).toNat ≤ 1 := by
        cases (readBit x (2 * k + 2) ^^ readBit x (2 * k + 1) ^^ readBit x (2 * k)) <;> decide
      have hpow : 2 ^ (len + 1) = 2 * 2 ^ len := by rw [pow_succ, mul_comm]
      rw [hpow]
      have hiff : 2 ^ len ≤ readRegA x (k + 1) len + readRegB x (k + 1) len +
          (boolMaj (readBit x (2 * k)) (readBit x (2 * k + 1)) (readBit x (2 * k + 2))).toNat ↔
          2 * 2 ^ len ≤ (readBit x (2 * k + 2)).toNat + 2 * readRegA x (k + 1) len +
            ((readBit x (2 * k + 1)).toNat + 2 * readRegB x (k + 1) len) +
            (readBit x (2 * k)).toNat := by
        omega
      exact decide_eq_decide.mpr hiff
    · intro q hq
      rw [hrec.2 q (by omega), hx1_gt q (by omega)]

private lemma readBit_flipACodes {m : ℕ} (n : ℕ) (hm : 2 * n < m) (x : Fin m → Bool) (q : ℕ) :
    readBit (classicalRun (flipACodes n) x) q =
      if ∃ j < n, q = 2 * j + 2 then !readBit x q else readBit x q := by
  have hstep : ∀ k ≤ n, readBit (classicalRun (flipACodes k) x) q =
      if ∃ j < k, q = 2 * j + 2 then !readBit x q else readBit x q := by
    intro k hk
    induction k with
    | zero => simp [flipACodes]
    | succ k ih =>
      rw [flipACodes, List.range_succ, List.map_append, List.map_singleton, classicalRun_append,
        classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have ih' := ih (Nat.le_of_succ_le hk)
      rw [flipACodes] at ih'
      rw [ih']
      simp only [target_mk, controls_mk, List.all_nil, Bool.and_true]
      by_cases hqk : q = 2 * k + 2
      · subst hqk
        have hnot : ¬ ∃ j < k, 2 * k + 2 = 2 * j + 2 := by rintro ⟨j, hj, heq⟩; omega
        have hex : ∃ j < k + 1, 2 * k + 2 = 2 * j + 2 := ⟨k, Nat.lt_succ_self k, rfl⟩
        have hlt : 2 * k + 2 < m := by omega
        simp only [hnot, hex, ↓reduceIte, hlt, and_self, decide_true, Bool.xor_true]
      · have hiff : (∃ j < k, q = 2 * j + 2) ↔ (∃ j < k + 1, q = 2 * j + 2) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            have : j ≠ k := fun h => hqk (by omega)
            exact ⟨j, by omega, rfl⟩
        simp only [hqk, false_and, decide_false, Bool.xor_false]
        exact if_congr hiff rfl rfl
  exact hstep n le_rfl

private lemma flipACodes_spec {m : ℕ} (n : ℕ) (hm : 2 * n < m) (x : Fin m → Bool) :
    readBit (classicalRun (flipACodes n) x) 0 = readBit x 0 ∧
    readRegB (classicalRun (flipACodes n) x) 0 n = readRegB x 0 n ∧
    readRegA (classicalRun (flipACodes n) x) 0 n + readRegA x 0 n + 1 = 2 ^ n ∧
    ∀ q, 2 * n < q → readBit (classicalRun (flipACodes n) x) q = readBit x q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readBit_flipACodes n hm x 0]
    have h : ¬ ∃ j < n, 0 = 2 * j + 2 := by rintro ⟨j, _, h⟩; omega
    simp only [h, ↓reduceIte]
  · refine readRegB_congr 0 n fun j hj => ?_
    simp only [zero_add]
    rw [readBit_flipACodes n hm x]
    have h : ¬ ∃ j' < n, 2 * j + 1 = 2 * j' + 2 := by rintro ⟨j', _, h⟩; omega
    simp only [h, ↓reduceIte]
  · have hsum : ∀ k len, k + len ≤ n →
        readRegA (classicalRun (flipACodes n) x) k len + readRegA x k len + 1 = 2 ^ len := by
      intro k len hkl
      induction len generalizing k with
      | zero => simp [readRegA]
      | succ len ih =>
        simp only [readRegA, pow_succ]
        rw [readBit_flipACodes n hm x (2 * k + 2)]
        have hex : ∃ j < n, 2 * k + 2 = 2 * j + 2 := ⟨k, by omega, rfl⟩
        simp only [hex, ↓reduceIte]
        have hbit : (!readBit x (2 * k + 2)).toNat + (readBit x (2 * k + 2)).toNat = 1 := by
          cases readBit x (2 * k + 2) <;> decide
        have ih' := ih (k + 1) (by omega)
        omega
    exact hsum 0 n (by omega)
  · intro q hq
    rw [readBit_flipACodes n hm x q]
    have h : ¬ ∃ j < n, q = 2 * j + 2 := by rintro ⟨j, hj, heq⟩; omega
    simp only [h, ↓reduceIte]

private lemma classicalRun_flipACodes_involutive {m : ℕ} (n : ℕ) (hm : 2 * n < m)
    (x : Fin m → Bool) :
    classicalRun (flipACodes n) (classicalRun (flipACodes n) x) = x := by
  refine funext_readBit fun q => ?_
  rw [readBit_flipACodes n hm, readBit_flipACodes n hm]
  split_ifs <;> simp

/-- **CDKM $n$-bit unsigned comparison correctness (`main.tex:508`)**:
on `2 * n + 2` qubits with carry ancilla `x 0 = false`, `cdkmLtCodes n` XORs `decide (a < b)`
into target qubit `2 * n + 1` and restores every wire `q < 2 * n + 1` identically! -/
theorem cdkmLt_correct (n : ℕ) (x : Fin (2 * n + 2) → Bool) (hc : readBit x 0 = false) :
    let y := classicalRun (cdkmLtCodes n) x
    readBit y (2 * n + 1) = (readBit x (2 * n + 1) ^^ decide (readRegA x 0 n < readRegB x 0 n)) ∧
    ∀ q < 2 * n + 1, readBit y q = readBit x q := by
  set x1 := classicalRun (flipACodes n) x
  set x2 := classicalRun (majSweepCodes 0 n) x1
  set x3 := classicalStep (false, 2 * n + 1, [2 * n]) x2
  set x4 := classicalRun (majSweepCodes 0 n).reverse x3
  set y := classicalRun (flipACodes n) x4
  have hy_eq : classicalRun (cdkmLtCodes n) x = y := by
    simp only [cdkmLtCodes, classicalRun_append, classicalRun_cons, classicalRun_nil,
      x1, x2, x3, x4, y]
  have hflip := flipACodes_spec (m := 2 * n + 2) n (by omega) x
  have hmaj := majSweep_carryOut (m := 2 * n + 2) 0 n (by omega) x1
  have hcarry : readBit x2 (2 * n) = decide (readRegA x 0 n < readRegB x 0 n) := by
    have h1 := hmaj.1
    simp only [zero_add] at h1
    rw [h1, hflip.1, hc, hflip.2.1]
    have hA : readRegA x1 0 n + readRegA x 0 n + 1 = 2 ^ n := hflip.2.2.1
    have hAlt := readRegA_lt x 0 n
    have hBlt := readRegB_lt x 0 n
    have hiff : 2 ^ n ≤ readRegA x1 0 n + readRegB x 0 n + false.toNat ↔
        readRegA x 0 n < readRegB x 0 n := by
      simp only [Bool.toNat_false, add_zero]
      omega
    exact decide_eq_decide.mpr hiff
  have hstep_tgt : readBit x3 (2 * n + 1) =
      (readBit x (2 * n + 1) ^^ decide (readRegA x 0 n < readRegB x 0 n)) := by
    simp only [x3, readBit_classicalStep, target_mk, controls_mk, List.all_cons, List.all_nil,
      Bool.and_true, show 2 * n + 1 < 2 * n + 2 by omega, and_true, decide_true, Bool.true_and,
      hcarry]
    rw [hmaj.2 (2 * n + 1) (by omega), hflip.2.2.2 (2 * n + 1) (by omega)]
  have hmaj_no_tgt : ∀ g ∈ (majSweepCodes 0 n).reverse, target g ≠ 2 * n + 1 := by
    intro g hg
    rw [List.mem_reverse] at hg
    have hbd : ∀ k len, ∀ g ∈ majSweepCodes k len, target g ≤ 2 * (k + len) := by
      intro k len
      induction len generalizing k with
      | zero => intro g hg; simp [majSweepCodes] at hg
      | succ len ih =>
        intro g hg
        simp only [majSweepCodes, List.mem_append] at hg
        rcases hg with hg | hg
        · simp only [majCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> (simp only [target_mk]; omega)
        · have := ih (k + 1) g hg
          omega
    have := hbd 0 n g hg
    omega
  have hx4_tgt : readBit x4 (2 * n + 1) = readBit x3 (2 * n + 1) :=
    readBit_classicalRun_of_forall_ne hmaj_no_tgt x3
  have hy_tgt : readBit y (2 * n + 1) = readBit x4 (2 * n + 1) :=
    (flipACodes_spec (m := 2 * n + 2) n (by omega) x4).2.2.2 (2 * n + 1) (by omega)
  have hx3_eq_x2 : ∀ q < 2 * n + 1, readBit x3 q = readBit x2 q := by
    intro q hq
    simp only [x3, readBit_classicalStep, target_mk]
    have hne : q ≠ 2 * n + 1 := by omega
    simp [hne]
  have hagree_rev : ∀ (gs : List GateCode),
      (∀ g ∈ gs, target g < 2 * n + 1 ∧ ∀ c ∈ controls g, c < 2 * n + 1) →
      ∀ (a b : Fin (2 * n + 2) → Bool), (∀ q < 2 * n + 1, readBit a q = readBit b q) →
      ∀ q < 2 * n + 1, readBit (classicalRun gs a) q = readBit (classicalRun gs b) q := by
    intro gs hgs
    induction gs with
    | nil => intro a b hab q hq; exact hab q hq
    | cons g gs ih =>
      intro a b hab q hq
      rw [classicalRun_cons, classicalRun_cons]
      refine ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ _ (fun p hp => ?_) q hq
      have hg0 := hgs g (List.mem_cons_self ..)
      rw [readBit_classicalStep, readBit_classicalStep, hab p hp]
      have hall : ∀ cs : List ℕ, (∀ c ∈ cs, c < 2 * n + 1) →
          cs.all (readBit a) = cs.all (readBit b) := by
        intro cs hcs
        induction cs with
        | nil => rfl
        | cons c cs ihcs =>
          rw [List.all_cons, List.all_cons, hab c (hcs c (List.mem_cons_self ..)),
            ihcs fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')]
      rw [hall (controls g) hg0.2]
  have hmaj_wires : ∀ g ∈ (majSweepCodes 0 n).reverse,
      target g < 2 * n + 1 ∧ ∀ c ∈ controls g, c < 2 * n + 1 := by
    intro g hg
    rw [List.mem_reverse] at hg
    obtain ⟨h1, h2⟩ := isClassical_majSweepCodes (m := 2 * n + 1) 0 n (by omega) g hg
    rcases g with ⟨b, t, cs⟩
    subst h1
    exact ⟨h2.2.2 t (List.mem_cons_self ..), fun c hc => h2.2.2 c (List.mem_cons_of_mem _ hc)⟩
  have hflip_wires : ∀ g ∈ flipACodes n,
      target g < 2 * n + 1 ∧ ∀ c ∈ controls g, c < 2 * n + 1 := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨by simp; omega, fun _ hc => by simp at hc⟩
  have hx4_eq_x1 : ∀ q < 2 * n + 1, readBit x4 q = readBit x1 q := by
    intro q hq
    have h1 := hagree_rev (majSweepCodes 0 n).reverse hmaj_wires x3 x2 hx3_eq_x2 q hq
    have h2 : classicalRun (majSweepCodes 0 n).reverse x2 = x1 := by
      dsimp only [x2]
      rw [← classicalRun_append]
      exact classicalRun_append_reverse (isClassical_majSweepCodes 0 n (by omega)) x1
    rw [h1, h2]
  have hy_eq_x : ∀ q < 2 * n + 1, readBit y q = readBit x q := by
    intro q hq
    have h1 := hagree_rev (flipACodes n) hflip_wires x4 x1 hx4_eq_x1 q hq
    have h2 : classicalRun (flipACodes n) x1 = x :=
      classicalRun_flipACodes_involutive n (by omega) x
    rw [h1, h2]
  rw [hy_eq]
  exact ⟨by rw [hy_tgt, hx4_tgt, hstep_tgt], hy_eq_x⟩

/-- **Quantum circuit semantics of CDKM comparison**:
`Circuit.ofCodes (2 * n + 2) (cdkmLtCodes n)` acts on computational basis states as
`|x⟩ ↦ |classicalRun (cdkmLtCodes n) x⟩`. -/
theorem cdkmLt_quantum_eval (n : ℕ) (x : Fin (2 * n + 2) → Bool) :
    Circuit.eval (Circuit.ofCodes (2 * n + 2) (cdkmLtCodes n)) (ket x) =
      ket (classicalRun (cdkmLtCodes n) x) :=
  Circuit.eval_ofCodes_ket (isClassical_cdkmLtCodes n) x

/-! ### Zero-Toffoli cyclic right shift (`shift_right`) and controlled constant XOR (`cxor`) -/

/-- Zero-Toffoli cyclic right shift by 1 (`shift_right(r, 1)`, `main.tex:537`) on wires
`0, 1, ..., n` (`n + 1` wires total), built from `Cslib.Quantum.GateCode.swapWireCodes`.
Moves wire `j` to wire `j + 1` (and wire `n` to wire `0`). -/
def shiftRightCodes : ℕ → List GateCode
  | 0 => []
  | n + 1 => swapWireCodes n (n + 1) ++ shiftRightCodes n

/-- `shiftRightCodes n` uses zero Toffoli gates. -/
theorem toffoliCount_shiftRightCodes (n : ℕ) : toffoliCount (shiftRightCodes n) = 0 := by
  induction n with
  | zero => simp [shiftRightCodes]
  | succ n ih =>
    simp [shiftRightCodes, toffoliCount_swapWireCodes, ih]

/-- `shiftRightCodes n` is well-formed on `n + 1` (or more) qubits. -/
theorem isClassical_shiftRightCodes {m : ℕ} (n : ℕ) (hm : n < m) :
    IsClassical m (shiftRightCodes n) := by
  induction n with
  | zero => intro g hg; simp [shiftRightCodes] at hg
  | succ n ih =>
    simp only [shiftRightCodes, IsClassical.append]
    exact ⟨isClassical_swapWireCodes (by omega) (by omega) (by omega), ih (by omega)⟩

private lemma readBit_swapWireCodes_right {left right width : ℕ} (hne : left ≠ right)
    (hleft : left < width) (hright : right < width) (x : Fin width → Bool) :
    readBit (classicalRun (swapWireCodes left right) x) right = readBit x left := by
  simp only [swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hleft, hright,
    and_true, decide_true, Bool.true_and, hne.symm, decide_false, Bool.false_and, Bool.xor_false]
  cases readBit x left <;> cases readBit x right <;> decide

/-- **Exact bit action of `shiftRightCodes`**: for `n < m`, `shiftRightCodes n` cyclically shifts
wires `0, ..., n` right by 1 (`j ↦ j + 1`, `n ↦ 0`) and leaves wires `> n` unchanged. -/
theorem shiftRightCodes_correct {m : ℕ} (n : ℕ) (hm : n < m) (x : Fin m → Bool) :
    readBit (classicalRun (shiftRightCodes n) x) 0 = readBit x n ∧
    (∀ j < n, readBit (classicalRun (shiftRightCodes n) x) (j + 1) = readBit x j) ∧
    (∀ q, n < q → readBit (classicalRun (shiftRightCodes n) x) q = readBit x q) := by
  induction n generalizing x with
  | zero =>
    exact ⟨rfl, fun _ h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    set x1 := classicalRun (swapWireCodes n (n + 1)) x
    have hsw_l := readBit_classicalRun_swapWireCodes (left := n) (right := n + 1)
      (by omega) (by omega) (by omega) x
    have hsw_r := readBit_swapWireCodes_right (left := n) (right := n + 1)
      (by omega) (by omega) (by omega) x
    have hsw_ne : ∀ q, q ≠ n → q ≠ n + 1 → readBit x1 q = readBit x q :=
      fun q h1 h2 => readBit_classicalRun_swapWireCodes_of_ne h1 h2 x
    have hrec := ih (by omega) x1
    rw [shiftRightCodes, classicalRun_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec.1, hsw_l]
    · intro j hj
      by_cases hjn : j = n
      · subst hjn
        rw [hrec.2.2 (j + 1) (by omega), hsw_r]
      · rw [hrec.2.1 j (by omega), hsw_ne j (by omega) (by omega)]
    · intro q hq
      rw [hrec.2.2 q (by omega), hsw_ne q (by omega) (by omega)]

/-- Zero-Toffoli controlled XOR of an `n`-bit constant `c` onto wires `0..n-1` controlled on
wire `ctrl ≥ n` (`cxor(ctrl, c, y_reg)`, `main.tex:646`). -/
def cxorConstCodes (ctrl n c : ℕ) : List GateCode :=
  ((List.range n).filter fun j => c.testBit j).map fun j => (false, j, [ctrl])

/-- `cxorConstCodes` uses zero Toffoli gates (pure CNOTs, `main.tex:646`). -/
theorem toffoliCount_cxorConstCodes (ctrl n c : ℕ) :
    toffoliCount (cxorConstCodes ctrl n c) = 0 := by
  induction n with
  | zero => simp [cxorConstCodes]
  | succ n ih =>
    have hsplit : cxorConstCodes ctrl (n + 1) c =
        cxorConstCodes ctrl n c ++
          if c.testBit n then [(false, n, [ctrl])] else [] := by
      simp only [cxorConstCodes, List.range_succ, List.filter_append, List.filter_cons,
        List.filter_nil, List.map_append]
      cases c.testBit n <;> simp
    rw [hsplit, toffoliCount_append, ih]
    cases c.testBit n <;> simp

/-- `cxorConstCodes ctrl n c` is well-formed whenever `n ≤ ctrl` and `ctrl < m`. -/
theorem isClassical_cxorConstCodes {m : ℕ} (ctrl n c : ℕ) (hcn : n ≤ ctrl) (hcm : ctrl < m) :
    IsClassical m (cxorConstCodes ctrl n c) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
  rw [List.mem_filter, List.mem_range] at hj
  exact ⟨rfl, by simp [WellFormed]; omega⟩

/-- **Exact bit action of `cxorConstCodes`** (`main.tex:646`): for `j < n`, wire `j` is XORed
with `c.testBit j` iff wire `ctrl` is `true`, and all wires `≥ n` are unchanged. -/
theorem cxorConstCodes_correct {m : ℕ} (ctrl n c : ℕ) (hcn : n ≤ ctrl) (hcm : ctrl < m)
    (x : Fin m → Bool) :
    (∀ j < n, readBit (classicalRun (cxorConstCodes ctrl n c) x) j =
      (readBit x j ^^ (readBit x ctrl && c.testBit j))) ∧
    (∀ q ≥ n, readBit (classicalRun (cxorConstCodes ctrl n c) x) q = readBit x q) := by
  have hmain : ∀ k ≤ n,
      (∀ j < k, readBit (classicalRun (cxorConstCodes ctrl k c) x) j =
        (readBit x j ^^ (readBit x ctrl && c.testBit j))) ∧
      (∀ q ≥ k, readBit (classicalRun (cxorConstCodes ctrl k c) x) q = readBit x q) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ h => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      have hsplit : cxorConstCodes ctrl (k + 1) c =
          cxorConstCodes ctrl k c ++
            if c.testBit k then [(false, k, [ctrl])] else [] := by
        simp only [cxorConstCodes, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil, List.map_append]
        cases c.testBit k <;> simp
      rw [hsplit, classicalRun_append]
      cases hbit : c.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, classicalRun_nil]
        refine ⟨fun j hj => ?_, fun q hq => ih'.2 q (by omega)⟩
        by_cases hjk : j < k
        · exact ih'.1 j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          simp only [hbit, Bool.and_false, Bool.xor_false]
          exact ih'.2 j le_rfl
      · simp only [↓reduceIte, classicalRun_cons, classicalRun_nil]
        have hctrl_val : readBit (classicalRun (cxorConstCodes ctrl k c) x) ctrl =
            readBit x ctrl := ih'.2 ctrl (by omega)
        refine ⟨fun j hj => ?_, fun q hq => ?_⟩
        · rw [readBit_classicalStep]
          simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hctrl_val]
          by_cases hjk : j < k
          · have hne : j ≠ k := by omega
            simp [hne, ih'.1 j hjk]
          · have hjeq : j = k := by omega
            subst hjeq
            have hjm : j < m := by omega
            simp [hjm, hbit, ih'.2 j le_rfl]
        · rw [readBit_classicalStep]
          have hne : q ≠ k := by omega
          simp [hne, ih'.2 q (by omega)]
  exact hmain n le_rfl

end Papers.arxiv_2606_02235
