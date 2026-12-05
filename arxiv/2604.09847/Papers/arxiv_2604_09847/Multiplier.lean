module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09847.AdderTree
public import Papers.arxiv_2604_09847.CliffordT
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fast Quantum Multiplication Algorithm (Algorithm 3 & Claim 2)

This module assembles the complete seven-step `fast_quantum_multiplication_algorithm`
(Algorithm 3, `algo:multiplication`, `main.tex:1172-1198`) of Sun and Borissov (`arXiv:2604.09847`)
over both the `{CNOT, Toffoli}` layered gate model and the exact zero-ancilla Clifford+$T$
compilation (`CliffordT.lean`), proving **Claim 2** (`main.tex:1201-1203`), linearity on arbitrary
quantum superpositions, exact Table 2/3 resource bounds, formal `Asymptotics.IsBigO` complexity
bounds (`O(log² n)` circuit depth and `T`-depth; `O(n²)` gates, Toffolis, `T`-count, and
ancillas), and a concrete 4-bit ground witness (`11 * 13 = 143`).

## Main definitions

* `Papers.arxiv_2604_09847.xReg`, `Papers.arxiv_2604_09847.yReg`,
  `Papers.arxiv_2604_09847.xCopyRegs`, `Papers.arxiv_2604_09847.yCopyRegs`,
  `Papers.arxiv_2604_09847.partialProdRegs`: register allocation across `totalWires n`.
* `Papers.arxiv_2604_09847.fastQuantumMultiplier`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplierCliffordT`: Algorithm 3 in `{CNOT, Toffoli}` and
  exact Clifford+$T$ form.
* `Papers.arxiv_2604_09847.multiplierInitState`,
  `Papers.arxiv_2604_09847.multiplierFinalState`: computational basis states
  `|x⟩|y⟩|0⟩^{⊗2n}|0⟩^{⊗(3n²-2n)}` and `|x⟩|y⟩|xy⟩|0⟩^{⊗(3n²-2n)}`.

## Main results

* `Papers.arxiv_2604_09847.fastQuantumMultiplier_exec`,
  `Papers.arxiv_2604_09847.claim_fast_quantum_multiplication`,
  `Papers.arxiv_2604_09847.claim_fast_quantum_multiplication_superposition`: exact correctness
  of Algorithm 3 on computational basis states and arbitrary quantum superpositions.
* `Papers.arxiv_2604_09847.fastQuantumMultiplier_depth_le`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplier_toffoliDepth_le`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplier_toffoliCount_le`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplier_gateCount_le`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplierCliffordT_tDepth_le`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplierCliffordT_tCount_le`: exact resource bounds.
* `Papers.arxiv_2604_09847.fastCopy_depth_isBigO`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplier_depth_isBigO`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplierCliffordT_tDepth_isBigO`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplierCliffordT_tCount_isBigO`,
  `Papers.arxiv_2604_09847.fastQuantumMultiplier_ancillaCount_isBigO`: asymptotic `IsBigO` bounds.
* `Papers.arxiv_2604_09847.fastQuantumMultiplier_witness_4bit`: concrete 4-bit witness
  (`11 * 13 = 143`).
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum Filter Asymptotics

/-! ### Multiplier register layout and basis states -/

/-- Input register `[0, n)` holding the `n`-bit multiplicand `|x⟩`. -/
def xReg (n : ℕ) : List ℕ := regRange 0 n

/-- Input register `[n, 2n)` holding the `n`-bit multiplier `|y⟩`. -/
def yReg (n : ℕ) : List ℕ := regRange n n

/-- The `n` copies of `|x⟩`: copy `0` is `xReg n` (`[0, n)`), and copies `1 .. n - 1` occupy the
first half `[4n, 3n + n^2)` of Pool C. -/
def xCopyRegs (n : ℕ) : List (List ℕ) :=
  xReg n :: (List.range (n - 1)).map fun i => regRange (4 * n + i * n) n

/-- The `n` copies of `|y⟩`: copy `0` is `yReg n` (`[n, 2n)`), and copies `1 .. n - 1` occupy the
second half `[3n + n^2, 2n + 2n^2)` of Pool C. -/
def yCopyRegs (n : ℕ) : List (List ℕ) :=
  yReg n :: (List.range (n - 1)).map fun i => regRange (3 * n + n ^ 2 + i * n) n

/-- The `n` partial-product registers `α^{(0, 0)}, …, α^{(0, n - 1)}` occupying Pool A
`[2n + 2n^2, 2n + 3n^2)`. -/
def partialProdRegs (n : ℕ) : List (List ℕ) :=
  (List.range n).map (partialProdReg n)

/-- Step 1 (and Step 5) of Algorithm 3: parallel `fast_copy` of `|x⟩` and `|y⟩` into Pool C. -/
def step1FastCopy (n : ℕ) : LayeredCircuit :=
  LayeredCircuit.parTwo (fastCopyCircuit (xCopyRegs n)) (fastCopyCircuit (yCopyRegs n))

/-- Step 2 of Algorithm 3: parallel `partial_products` writing `α^{(0, r)} = y_r x` into Pool A. -/
def step2PartialProds (n : ℕ) : LayeredCircuit :=
  partialProductsCircuit n (yCopyRegs n) (xCopyRegs n) (partialProdRegs n)

/-- **Algorithm 3 (`fast_quantum_multiplication_algorithm`, `main.tex:1172-1198`)**:
seven-step reversible circuit over `{CNOT, Toffoli}` on `totalWires n = 2n + 3n^2` qubits
mapping `|x⟩|y⟩|0⟩^{⊗2n}|0⟩^{⊗(3n^2-2n)} ↦ |x⟩|y⟩|xy⟩|0⟩^{⊗(3n^2-2n)}`. -/
def fastQuantumMultiplier (n : ℕ) : LayeredCircuit :=
  step1FastCopy n ++
  step2PartialProds n ++
  (step1FastCopy n).rev ++
  parallelAdderTree n ++
  step1FastCopy n ++
  (step2PartialProds n).rev ++
  (step1FastCopy n).rev

/-- Exact zero-ancilla Clifford+$T$ compilation of Algorithm 3 over `{H, CNOT, T, T†}`. -/
def fastQuantumMultiplierCliffordT (n : ℕ) : CliffordTCircuit :=
  compileCliffordT (fastQuantumMultiplier n)

/-- Computational basis input state `|x⟩|y⟩|0⟩^{⊗2n}|0⟩^{⊗(3n^2-2n)}` on `totalWires n` qubits. -/
def multiplierInitState (n x y : ℕ) : Fin (totalWires n) → Bool :=
  fun i =>
    if i.val < n then x.testBit i.val
    else if i.val < 2 * n then y.testBit (i.val - n)
    else false

/-- Computational basis output state `|x⟩|y⟩|xy⟩|0⟩^{⊗(3n^2-2n)}` on `totalWires n` qubits. -/
def multiplierFinalState (n x y : ℕ) : Fin (totalWires n) → Bool :=
  fun i =>
    if i.val < n then x.testBit i.val
    else if i.val < 2 * n then y.testBit (i.val - n)
    else if i.val < 4 * n then (x * y).testBit (i.val - 2 * n)
    else false

/-! ### Register-layout invariants -/

private theorem range_regRange_flatten (base n m : ℕ) :
    ((List.range m).map fun i => regRange (base + i * n) n).flatten = regRange base (m * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, List.map_singleton,
      List.flatten_singleton, Nat.succ_mul, regRange_append]

private theorem xCopyRegs_length {n : ℕ} (hn : 1 ≤ n) : (xCopyRegs n).length = n := by
  simp [xCopyRegs]; omega

private theorem yCopyRegs_length {n : ℕ} (hn : 1 ≤ n) : (yCopyRegs n).length = n := by
  simp [yCopyRegs]; omega

private theorem partialProdRegs_length (n : ℕ) : (partialProdRegs n).length = n := by
  simp [partialProdRegs]

private theorem xCopyRegs_elem_length (n : ℕ) : ∀ r ∈ xCopyRegs n, r.length = n := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr'
  · exact length_regRange 0 n
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr'
    exact length_regRange _ n

private theorem yCopyRegs_elem_length (n : ℕ) : ∀ r ∈ yCopyRegs n, r.length = n := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr'
  · exact length_regRange n n
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr'
    exact length_regRange _ n

private theorem partialProdRegs_elem_length (n : ℕ) : ∀ r ∈ partialProdRegs n, r.length = n := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  rw [partialProdReg_eq]
  exact length_regRange _ n

private theorem xCopyRegs_flatten (n : ℕ) :
    (xCopyRegs n).flatten = regRange 0 n ++ regRange (4 * n) ((n - 1) * n) := by
  rw [xCopyRegs, List.flatten_cons, xReg, range_regRange_flatten]

private theorem yCopyRegs_flatten (n : ℕ) :
    (yCopyRegs n).flatten = regRange n n ++ regRange (3 * n + n ^ 2) ((n - 1) * n) := by
  rw [yCopyRegs, List.flatten_cons, yReg, range_regRange_flatten]

private theorem partialProdRegs_flatten (n : ℕ) :
    (partialProdRegs n).flatten = regRange (2 * n + 2 * n ^ 2) (n * n) := by
  unfold partialProdRegs
  have hmap : (List.range n).map (partialProdReg n) =
      (List.range n).map fun i => regRange (2 * n + 2 * n ^ 2 + i * n) n :=
    List.map_congr_left fun i _ => partialProdReg_eq n i
  rw [hmap, range_regRange_flatten]

private theorem mem_xCopyRegs_flatten {n w : ℕ} (hn : 1 ≤ n) :
    w ∈ (xCopyRegs n).flatten ↔ w < n ∨ (4 * n ≤ w ∧ w < 3 * n + n ^ 2) := by
  rw [xCopyRegs_flatten, List.mem_append, mem_regRange, mem_regRange]
  have h1 : 4 * n + (n - 1) * n = 3 * n + n ^ 2 := by
    have : (n - 1) * n + n = n * n := by
      calc (n - 1) * n + n = (n - 1 + 1) * n := by ring
        _ = n * n := by rw [Nat.sub_add_cancel hn]
    rw [sq]; omega
  omega

private theorem mem_yCopyRegs_flatten {n w : ℕ} (hn : 1 ≤ n) :
    w ∈ (yCopyRegs n).flatten ↔
      (n ≤ w ∧ w < 2 * n) ∨ (3 * n + n ^ 2 ≤ w ∧ w < 2 * n + 2 * n ^ 2) := by
  rw [yCopyRegs_flatten, List.mem_append, mem_regRange, mem_regRange]
  have h1 : 3 * n + n ^ 2 + (n - 1) * n = 2 * n + 2 * n ^ 2 := by
    have : (n - 1) * n + n = n * n := by
      calc (n - 1) * n + n = (n - 1 + 1) * n := by ring
        _ = n * n := by rw [Nat.sub_add_cancel hn]
    rw [sq]; omega
  omega

private theorem mem_partialProdRegs_flatten {n w : ℕ} :
    w ∈ (partialProdRegs n).flatten ↔ 2 * n + 2 * n ^ 2 ≤ w ∧ w < totalWires n := by
  rw [partialProdRegs_flatten, mem_regRange, totalWires_eq, sq]
  omega

private theorem xCopyRegs_flatten_nodup {n : ℕ} (hn : 1 ≤ n) : (xCopyRegs n).flatten.Nodup := by
  rw [xCopyRegs_flatten, List.nodup_append]
  refine ⟨nodup_regRange _ _, nodup_regRange _ _, fun a ha b hb => ?_⟩
  rw [mem_regRange] at ha hb
  omega

private theorem yCopyRegs_flatten_nodup (n : ℕ) : (yCopyRegs n).flatten.Nodup := by
  rw [yCopyRegs_flatten, List.nodup_append]
  refine ⟨nodup_regRange _ _, nodup_regRange _ _, fun a ha b hb => ?_⟩
  rw [mem_regRange] at ha hb
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  omega

private theorem all_copy_prod_nodup {n : ℕ} (hn : 1 ≤ n) :
    ((yCopyRegs n).flatten ++ (xCopyRegs n).flatten ++ (partialProdRegs n).flatten).Nodup := by
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  have hyx : ((yCopyRegs n).flatten ++ (xCopyRegs n).flatten).Nodup := by
    refine List.nodup_append.mpr ⟨yCopyRegs_flatten_nodup n, xCopyRegs_flatten_nodup hn,
      fun a ha b hb => ?_⟩
    rw [mem_yCopyRegs_flatten hn] at ha
    rw [mem_xCopyRegs_flatten hn] at hb
    omega
  refine List.nodup_append.mpr ⟨hyx,
    partialProdRegs_flatten n ▸ nodup_regRange _ _, fun a ha b hb => ?_⟩
  rw [List.mem_append, mem_yCopyRegs_flatten hn, mem_xCopyRegs_flatten hn] at ha
  rw [mem_partialProdRegs_flatten] at hb
  omega

private theorem all_copy_prod_lt {n : ℕ} (hn : 1 ≤ n) :
    ∀ w ∈ (yCopyRegs n).flatten ++ (xCopyRegs n).flatten ++ (partialProdRegs n).flatten,
      w < totalWires n := by
  intro w hw
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  rw [List.mem_append, List.mem_append, mem_yCopyRegs_flatten hn, mem_xCopyRegs_flatten hn,
    mem_partialProdRegs_flatten] at hw
  rw [totalWires_eq]
  rcases hw with (hy | hx) | hp
  · rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hx with _ | ⟨_, _⟩ <;> omega
  · rw [totalWires_eq] at hp; omega

private theorem step1FastCopy_wires_subset {n : ℕ} (hn : 1 ≤ n) :
    ∀ w ∈ LayeredCircuit.wires (step1FastCopy n),
      w < 2 * n ∨ (4 * n ≤ w ∧ w < 2 * n + 2 * n ^ 2) := by
  intro w hw
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  rcases LayeredCircuit.wires_parTwo_subset _ _ w hw with hx | hy
  · have hmx := fastCopyCircuit_wires_subset (xCopyRegs n) (xCopyRegs_elem_length n) w hx
    rw [mem_xCopyRegs_flatten hn] at hmx
    rcases hmx with _ | ⟨_, _⟩
    · left; omega
    · right; omega
  · have hmy := fastCopyCircuit_wires_subset (yCopyRegs n) (yCopyRegs_elem_length n) w hy
    rw [mem_yCopyRegs_flatten hn] at hmy
    rcases hmy with ⟨_, _⟩ | ⟨_, _⟩
    · left; omega
    · right; omega

private theorem step2PartialProds_wires_subset {n : ℕ} (hn : 1 ≤ n) :
    ∀ w ∈ LayeredCircuit.wires (step2PartialProds n),
      w < 2 * n ∨ (4 * n ≤ w ∧ w < totalWires n) := by
  intro w hw
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  have hm := partialProductsCircuit_wires_subset (yCopyRegs_elem_length n)
    (yCopyRegs_length hn) (xCopyRegs_length hn) (partialProdRegs_length n) w hw
  rw [List.mem_append, List.mem_append, mem_yCopyRegs_flatten hn, mem_xCopyRegs_flatten hn,
    mem_partialProdRegs_flatten] at hm
  rcases hm with (hy | hx) | hp
  · rcases hy with ⟨_, _⟩ | ⟨_, _⟩
    · left; omega
    · right; rw [totalWires_eq]; omega
  · rcases hx with _ | ⟨_, _⟩
    · left; omega
    · right; rw [totalWires_eq]; omega
  · right; omega

private theorem step1FastCopy_valid {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.Valid (totalWires n) (step1FastCopy n) := by
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  refine LayeredCircuit.parTwo_valid ?_ ?_ ?_
  · exact fastCopyCircuit_valid (xCopyRegs_elem_length n) (xCopyRegs_flatten_nodup hn)
      fun w hw => all_copy_prod_lt hn w (List.mem_append_left _ (List.mem_append_right _ hw))
  · exact fastCopyCircuit_valid (yCopyRegs_elem_length n) (yCopyRegs_flatten_nodup n)
      fun w hw => all_copy_prod_lt hn w (List.mem_append_left _ (List.mem_append_left _ hw))
  · intro w hwx hwy
    have hx := fastCopyCircuit_wires_subset (xCopyRegs n) (xCopyRegs_elem_length n) w hwx
    have hy := fastCopyCircuit_wires_subset (yCopyRegs n) (yCopyRegs_elem_length n) w hwy
    rw [mem_xCopyRegs_flatten hn] at hx
    rw [mem_yCopyRegs_flatten hn] at hy
    omega

private theorem step2PartialProds_valid {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.Valid (totalWires n) (step2PartialProds n) :=
  partialProductsCircuit_valid (yCopyRegs_elem_length n) (yCopyRegs_length hn)
    (xCopyRegs_elem_length n) (xCopyRegs_length hn)
    (partialProdRegs_elem_length n) (partialProdRegs_length n)
    (all_copy_prod_nodup hn) (all_copy_prod_lt hn)

/-- Validity of Algorithm 3 (`fastQuantumMultiplier n`) on `totalWires n = 2n + 3n^2` qubits. -/
theorem fastQuantumMultiplier_valid {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.Valid (totalWires n) (fastQuantumMultiplier n) := by
  have h1 := step1FastCopy_valid hn
  have h2 := step2PartialProds_valid hn
  have h4 := parallelAdderTree_valid hn
  unfold fastQuantumMultiplier
  exact (((((h1.append h2).append h1.rev).append h4).append h1).append h2.rev).append h1.rev

/-- Validity of the exact Clifford+$T$ compilation of Algorithm 3 on `totalWires n` qubits. -/
theorem fastQuantumMultiplierCliffordT_valid {n : ℕ} (hn : 1 ≤ n) :
    CliffordTCircuit.Valid (totalWires n) (fastQuantumMultiplierCliffordT n) :=
  compileCliffordT_valid (fastQuantumMultiplier_valid hn)

/-! ### Exact basis-state correctness of Algorithm 3 -/

private theorem mem_wires_rev_mult {C : LayeredCircuit} {w : ℕ} :
    w ∈ LayeredCircuit.wires C.rev ↔ w ∈ LayeredCircuit.wires C := by
  induction C with
  | nil =>
    have hnil : LayeredCircuit.rev [] = [] := by
      have : (LayeredCircuit.rev []).length = 0 := by
        rw [← LayeredCircuit.depth_eq_length, LayeredCircuit.depth_rev]; simp
      exact List.eq_nil_of_length_eq_zero this
    rw [hnil]
  | cons L Cs ih =>
    rw [LayeredCircuit.rev_cons, LayeredCircuit.wires_append, LayeredCircuit.wires_cons,
      List.mem_append, List.mem_append, ih]
    simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.mem_append,
      List.not_mem_nil, or_false, RevLayer.mem_wires_iff, List.mem_reverse]
    exact or_comm

private theorem exec_agree_on_wires_mult {W : ℕ} (C : LayeredCircuit) (u v : Fin W → Bool)
    (h : ∀ w ∈ LayeredCircuit.wires C, readBit u w = readBit v w) :
    ∀ w ∈ LayeredCircuit.wires C,
      readBit (LayeredCircuit.exec C u) w = readBit (LayeredCircuit.exec C v) w := by
  have hall : ∀ (ls : List ℕ) (u v : Fin W → Bool),
      (∀ c ∈ ls, readBit u c = readBit v c) →
      ls.all (readBit u) = ls.all (readBit v) := by
    intro ls u v hls
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp [hls a (List.mem_cons_self ..), ih fun c hc => hls c (List.mem_cons_of_mem _ hc)]
  have hgate : ∀ (g : RevGate) (u v : Fin W → Bool),
      (∀ w ∈ g.wires, readBit u w = readBit v w) →
      ∀ w ∈ g.wires, readBit (g.step u) w = readBit (g.step v) w := by
    intro g u v huv w hw
    rw [RevGate.readBit_step, RevGate.readBit_step, huv w hw]
    congr 2
    exact hall g.controls u v fun c hc =>
      huv c (by rw [RevGate.wires_eq]; exact List.mem_cons_of_mem _ hc)
  have hlist : ∀ (gs : List RevGate) (u v : Fin W → Bool),
      (∀ w ∈ RevLayer.wires gs, readBit u w = readBit v w) →
      ∀ w ∈ RevLayer.wires gs,
        readBit (LayeredCircuit.exec [gs] u) w = readBit (LayeredCircuit.exec [gs] v) w := by
    intro gs
    induction gs with
    | nil => intro u v _ w hw; simp at hw
    | cons g gs ih =>
      intro u v huv w hw
      rw [LayeredCircuit.exec_singleton_cons, LayeredCircuit.exec_singleton_cons]
      have hstep_eq : ∀ w' ∈ RevLayer.wires (g :: gs),
          readBit (g.step u) w' = readBit (g.step v) w' := by
        intro w' hw'
        by_cases hwg : w' ∈ g.wires
        · exact hgate g u v (fun z hz =>
            huv z (by rw [RevLayer.wires_cons]; exact List.mem_append_left _ hz)) w' hwg
        · have hne : w' ≠ g.target := fun he =>
            hwg (by rw [RevGate.wires_eq, he]; exact List.mem_cons_self ..)
          rw [RevGate.readBit_step, RevGate.readBit_step]
          simp only [hne, false_and, decide_false, Bool.false_and, Bool.xor_false]
          exact huv w' hw'
      by_cases hgs : w ∈ RevLayer.wires gs
      · exact ih (g.step u) (g.step v) (fun w' hw' =>
          hstep_eq w' (by rw [RevLayer.wires_cons]; exact List.mem_append_right _ hw')) w hgs
      · rw [LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hgs),
          LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hgs)]
        exact hstep_eq w hw
  revert u v
  induction C with
  | nil => intro u v _ w hw; simp [LayeredCircuit.wires_nil] at hw
  | cons L' Cs ih =>
    intro u v huv w hw
    rw [LayeredCircuit.exec_cons L' Cs u, LayeredCircuit.exec_cons L' Cs v]
    have hL_eq : ∀ w' ∈ LayeredCircuit.wires (L' :: Cs),
        readBit (LayeredCircuit.exec [L'] u) w' = readBit (LayeredCircuit.exec [L'] v) w' := by
      intro w' hw'
      by_cases hwL : w' ∈ RevLayer.wires L'
      · exact hlist L' u v (fun z hz =>
          huv z (by rw [LayeredCircuit.wires_cons]; exact List.mem_append_left _ hz)) w' hwL
      · rw [LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hwL),
          LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hwL)]
        exact huv w' hw'
    by_cases hCs : w ∈ LayeredCircuit.wires Cs
    · exact ih _ _ (fun w' hw' =>
        hL_eq w' (by rw [LayeredCircuit.wires_cons]; exact List.mem_append_right _ hw')) w hCs
    · rw [LayeredCircuit.readBit_exec_of_notMem_wires hCs,
        LayeredCircuit.readBit_exec_of_notMem_wires hCs]
      exact hL_eq w hw

/-- **Exact basis-state correctness of Algorithm 3 (`fastQuantumMultiplier`)**: for every `n ≥ 1`
and `n`-bit integers `x, y < 2 ^ n`, executing `fastQuantumMultiplier n` maps
`multiplierInitState n x y` to `multiplierFinalState n x y` (writing `x * y` into `outputReg n`,
preserving `xReg n` and `yReg n`, and restoring all `3n^2 - 2n` ancillas to `false`). -/
theorem fastQuantumMultiplier_exec {n x y : ℕ} (hn : 1 ≤ n) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    LayeredCircuit.exec (fastQuantumMultiplier n) (multiplierInitState n x y) =
      multiplierFinalState n x y := by
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  set s0 := multiplierInitState n x y
  set C1 := step1FastCopy n
  set C2 := step2PartialProds n
  set C4 := parallelAdderTree n
  set s1 := LayeredCircuit.exec C1 s0
  set s2 := LayeredCircuit.exec C2 s1
  set s3 := LayeredCircuit.exec C1.rev s2
  set s4 := LayeredCircuit.exec C4 s3
  set s5 := LayeredCircuit.exec C1 s4
  set s6 := LayeredCircuit.exec C2.rev s5
  set s7 := LayeredCircuit.exec C1.rev s6
  have hfin_eq : LayeredCircuit.exec (fastQuantumMultiplier n) s0 = s7 := by
    simp only [fastQuantumMultiplier, LayeredCircuit.exec_append, C1, C2, C4,
      s1, s2, s3, s4, s5, s6, s7]
  -- Helper: reading s0 at any wire
  have hs0_bit (w : ℕ) (hw : w < totalWires n) :
      readBit s0 w =
        if w < n then x.testBit w
        else if w < 2 * n then y.testBit (w - n)
        else false := by
    rw [readBit_of_lt s0 hw]; rfl
  have hs0_zero (w : ℕ) (hw : 2 * n ≤ w) : readBit s0 w = false := by
    by_cases hlt : w < totalWires n
    · rw [hs0_bit w hlt]; split_ifs <;> first | omega | rfl
    · exact readBit_of_le s0 (not_lt.mp hlt)
  -- Step 1: parallel fastCopy of x and y
  have hdisj_xy : ∀ w ∈ LayeredCircuit.wires (fastCopyCircuit (xCopyRegs n)),
      w ∉ LayeredCircuit.wires (fastCopyCircuit (yCopyRegs n)) := fun w hwx hwy => by
    have hx' := fastCopyCircuit_wires_subset (xCopyRegs n) (xCopyRegs_elem_length n) w hwx
    have hy' := fastCopyCircuit_wires_subset (yCopyRegs n) (yCopyRegs_elem_length n) w hwy
    rw [mem_xCopyRegs_flatten hn] at hx'
    rw [mem_yCopyRegs_flatten hn] at hy'
    omega
  have hs1_eq : s1 = LayeredCircuit.exec (fastCopyCircuit (yCopyRegs n))
      (LayeredCircuit.exec (fastCopyCircuit (xCopyRegs n)) s0) :=
    LayeredCircuit.exec_parTwo hdisj_xy s0
  set s1x := LayeredCircuit.exec (fastCopyCircuit (xCopyRegs n)) s0
  obtain ⟨hs1x_copies, hs1x_out⟩ := fastCopyCircuit_exec (xCopyRegs_elem_length n)
    (xCopyRegs_flatten_nodup hn)
    (fun w hw => all_copy_prod_lt hn w (List.mem_append_left _ (List.mem_append_right _ hw)))
    (by rw [xCopyRegs_length hn]; omega) s0
    (fun j hj hjpos q hq => by
      have hj' : j - 1 < n - 1 := by rw [xCopyRegs_length hn] at hj; omega
      have hreg : (xCopyRegs n)[j]'hj = regRange (4 * n + (j - 1) * n) n := by
        cases j with
        | zero => omega
        | succ j' => simp [xCopyRegs]
      rw [hreg, mem_regRange] at hq
      exact hs0_zero q (by omega))
  obtain ⟨hs1y_copies, hs1y_out⟩ := fastCopyCircuit_exec (yCopyRegs_elem_length n)
    (yCopyRegs_flatten_nodup n)
    (fun w hw => all_copy_prod_lt hn w (List.mem_append_left _ (List.mem_append_left _ hw)))
    (by rw [yCopyRegs_length hn]; omega) s1x
    (fun j hj hjpos q hq => by
      have hj' : j - 1 < n - 1 := by rw [yCopyRegs_length hn] at hj; omega
      have hreg : (yCopyRegs n)[j]'hj = regRange (3 * n + n ^ 2 + (j - 1) * n) n := by
        cases j with
        | zero => omega
        | succ j' => simp [yCopyRegs]
      rw [hreg, mem_regRange] at hq
      have hnotx : q ∉ (xCopyRegs n).flatten := by
        rw [mem_xCopyRegs_flatten hn]; omega
      rw [hs1x_out q hnotx]
      exact hs0_zero q (by omega))
  have hs1_readX : ∀ i < n, ∀ k < n,
      readBit s1 (((xCopyRegs n).getD i []).getD k 0) = x.testBit k := by
    intro i hi k hk
    have hi' : i < (xCopyRegs n).length := by rw [xCopyRegs_length hn]; exact hi
    have hget : (xCopyRegs n).getD i [] = (xCopyRegs n)[i]'hi' := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [hget]
    have hlen_i : ((xCopyRegs n)[i]'hi').length = n :=
      xCopyRegs_elem_length n _ (List.getElem_mem hi')
    have hmem_x : ((xCopyRegs n)[i]'hi').getD k 0 ∈ (xCopyRegs n).flatten := by
      have hk' : k < ((xCopyRegs n)[i]'hi').length := by omega
      have hg : ((xCopyRegs n)[i]'hi').getD k 0 = ((xCopyRegs n)[i]'hi')[k]'hk' := by
        simp [List.getD_eq_getElem?_getD, hk']
      rw [hg]
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hi', List.getElem_mem hk'⟩
    have hnoty : ((xCopyRegs n)[i]'hi').getD k 0 ∉ (yCopyRegs n).flatten := by
      rw [mem_xCopyRegs_flatten hn] at hmem_x
      rw [mem_yCopyRegs_flatten hn]; omega
    rw [hs1_eq, hs1y_out _ hnoty, hs1x_copies i hi' k hk]
    have h0 : ((xCopyRegs n)[0]'(by rw [xCopyRegs_length hn]; omega)).getD k 0 = k := by
      have hreg0 : (xCopyRegs n)[0]'(by rw [xCopyRegs_length hn]; omega) = regRange 0 n := rfl
      rw [hreg0]
      have hk' : k < (regRange 0 n).length := by simp [hk]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
        getElem_regRange]
      omega
    rw [h0, hs0_bit k (by rw [totalWires_eq]; omega)]
    simp [hk]
  have hs1_readY : ∀ k < n, ∀ i < n,
      readBit s1 (((yCopyRegs n).getD k []).getD i 0) = y.testBit i := by
    intro k hk i hi
    have hk' : k < (yCopyRegs n).length := by rw [yCopyRegs_length hn]; exact hk
    have hget : (yCopyRegs n).getD k [] = (yCopyRegs n)[k]'hk' := by
      simp [List.getD_eq_getElem?_getD, hk']
    rw [hget, hs1_eq, hs1y_copies k hk' i hi]
    have h0 : ((yCopyRegs n)[0]'(by rw [yCopyRegs_length hn]; omega)).getD i 0 = n + i := by
      have hreg0 : (yCopyRegs n)[0]'(by rw [yCopyRegs_length hn]; omega) = regRange n n := rfl
      rw [hreg0]
      have hi' : i < (regRange n n).length := by simp [hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        getElem_regRange]
    have hnotx : n + i ∉ (xCopyRegs n).flatten := by
      rw [mem_xCopyRegs_flatten hn]; omega
    rw [h0, hs1x_out _ hnotx, hs0_bit (n + i) (by rw [totalWires_eq]; omega)]
    have h1 : ¬(n + i < n) := by omega
    have h2 : n + i < 2 * n := by omega
    simp [h1, h2]
  have hs1_zeroA : ∀ w ∈ (partialProdRegs n).flatten, readBit s1 w = false := by
    intro w hw
    rw [mem_partialProdRegs_flatten] at hw
    have hnot1 : w ∉ LayeredCircuit.wires C1 := fun hm => by
      have hb := step1FastCopy_wires_subset hn w hm; omega
    rw [LayeredCircuit.readBit_exec_of_notMem_wires hnot1 s0]
    exact hs0_zero w (by omega)
  -- Step 2: partial products
  obtain ⟨hs2_pp, hs2_out⟩ := partialProductsCircuit_exec (yCopyRegs_elem_length n)
    (yCopyRegs_length hn) (xCopyRegs_elem_length n) (xCopyRegs_length hn)
    (partialProdRegs_elem_length n) (partialProdRegs_length n)
    (all_copy_prod_nodup hn) (all_copy_prod_lt hn) hx s1 hs1_readX hs1_readY hs1_zeroA
  change ∀ i < n, readReg s2 ((partialProdRegs n).getD i []) = partialProd x y i at hs2_pp
  change ∀ q ∉ (partialProdRegs n).flatten, readBit s2 q = readBit s1 q at hs2_out
  -- Step 3: uncompute fastCopy
  have hC1_disj_A : ∀ w ∈ LayeredCircuit.wires C1, w ∉ (partialProdRegs n).flatten := by
    intro w hw hm
    have hb := step1FastCopy_wires_subset hn w hw
    rw [mem_partialProdRegs_flatten] at hm
    omega
  have hs2_eq_s1_on_C1 : ∀ w ∈ LayeredCircuit.wires C1.rev, readBit s2 w = readBit s1 w := by
    intro w hw
    exact hs2_out w (hC1_disj_A w (mem_wires_rev_mult.mp hw))
  have hs3_leaves : ∀ r < n, readReg s3 (partialProdReg n r) = partialProd x y r := by
    intro r hr
    have hr' : r < (partialProdRegs n).length := by rw [partialProdRegs_length]; exact hr
    have hreg : (partialProdRegs n).getD r [] = partialProdReg n r := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
      simp [partialProdRegs]
    have hnotC1 : ∀ w ∈ partialProdReg n r, w ∉ LayeredCircuit.wires C1.rev := fun w hw hm => by
      have hm1 := mem_wires_rev_mult.mp hm
      have hmemA : w ∈ (partialProdRegs n).flatten :=
        List.mem_flatten.mpr ⟨partialProdReg n r,
          List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, hw⟩
      exact hC1_disj_A w hm1 hmemA
    rw [readReg_congr fun w hw => LayeredCircuit.readBit_exec_of_notMem_wires (hnotC1 w hw) s2,
      ← hreg]
    exact hs2_pp r hr
  have hs3_eq_s0_outside_A :
      ∀ w, w ∉ (partialProdRegs n).flatten → readBit s3 w = readBit s0 w := by
    intro w hw
    by_cases hmem : w ∈ LayeredCircuit.wires C1.rev
    · rw [exec_agree_on_wires_mult C1.rev s2 s1 hs2_eq_s1_on_C1 w hmem,
        (step1FastCopy_valid hn).exec_rev_exec]
    · have hnot1 : w ∉ LayeredCircuit.wires C1 := fun h => hmem (mem_wires_rev_mult.mpr h)
      rw [LayeredCircuit.readBit_exec_of_notMem_wires hmem s2, hs2_out w hw,
        LayeredCircuit.readBit_exec_of_notMem_wires hnot1 s0]
  have hs3_clean : ∀ w, 2 * n ≤ w → w < 2 * n + 2 * n ^ 2 → readBit s3 w = false := by
    intro w hw1 hw2
    have hnotA : w ∉ (partialProdRegs n).flatten := by rw [mem_partialProdRegs_flatten]; omega
    rw [hs3_eq_s0_outside_A w hnotA]
    exact hs0_zero w hw1
  -- Step 4: parallel adder tree
  obtain ⟨hs4_prod, hs4_out⟩ := parallelAdderTree_exec hn hx hy s3 hs3_leaves hs3_clean
  -- Steps 5-7: Binv := C1 ++ C2.rev ++ C1.rev avoids outputReg n and inverts Steps 1-3 on s3
  set Binv := C1 ++ C2.rev ++ C1.rev
  have hs7_eq_Binv : s7 = LayeredCircuit.exec Binv s4 := by
    simp only [Binv, LayeredCircuit.exec_append, s5, s6, s7]
  have hBinv_not_out : ∀ w ∈ outputReg n, w ∉ LayeredCircuit.wires Binv := by
    intro w hw hm
    rw [outputReg_eq, mem_regRange] at hw
    simp only [Binv, LayeredCircuit.wires_append, List.mem_append, mem_wires_rev_mult] at hm
    rcases hm with (h1 | h2) | h3
    · have := step1FastCopy_wires_subset hn w h1; omega
    · have := step2PartialProds_wires_subset hn w h2; omega
    · have := step1FastCopy_wires_subset hn w h3; omega
  have hBinv_on_s3 : LayeredCircuit.exec Binv s3 = s0 := by
    have hC1_s3 : LayeredCircuit.exec C1 s3 = s2 := by
      apply funext_readBit
      intro w
      by_cases hmem : w ∈ LayeredCircuit.wires C1
      · have hag : ∀ z ∈ LayeredCircuit.wires C1, readBit s3 z = readBit s0 z := fun z hz =>
          hs3_eq_s0_outside_A z (hC1_disj_A z hz)
        rw [exec_agree_on_wires_mult C1 s3 s0 hag w hmem,
          hs2_out w (hC1_disj_A w hmem)]
      · rw [LayeredCircuit.readBit_exec_of_notMem_wires hmem s3,
          LayeredCircuit.readBit_exec_of_notMem_wires (fun h => hmem (mem_wires_rev_mult.mp h)) s2]
    have hstep : LayeredCircuit.exec Binv s3 =
        LayeredCircuit.exec C1.rev (LayeredCircuit.exec C2.rev s2) := by
      simp only [Binv, LayeredCircuit.exec_append, hC1_s3]
    rw [hstep]
    change LayeredCircuit.exec C1.rev
      (LayeredCircuit.exec C2.rev (LayeredCircuit.exec C2 (LayeredCircuit.exec C1 s0))) = s0
    rw [(step2PartialProds_valid hn).exec_rev_exec, (step1FastCopy_valid hn).exec_rev_exec]
  have hs4_eq_s3_on_Binv : ∀ w ∈ LayeredCircuit.wires Binv, readBit s4 w = readBit s3 w := by
    intro w hw
    exact hs4_out w fun hout => hBinv_not_out w hout hw
  have hs7_prod : readReg s7 (outputReg n) = x * y := by
    rw [hs7_eq_Binv, readReg_congr fun w hw =>
      LayeredCircuit.readBit_exec_of_notMem_wires (hBinv_not_out w hw) s4]
    exact hs4_prod
  have hs7_outside_out : ∀ w, w ∉ outputReg n → readBit s7 w = readBit s0 w := by
    intro w hw
    rw [hs7_eq_Binv]
    by_cases hmem : w ∈ LayeredCircuit.wires Binv
    · rw [exec_agree_on_wires_mult Binv s4 s3 hs4_eq_s3_on_Binv w hmem, hBinv_on_s3]
    · have hnot1 : w ∉ LayeredCircuit.wires C1 := fun h =>
        hmem (by
          simp only [Binv, LayeredCircuit.wires_append, List.mem_append]
          exact Or.inl (Or.inl h))
      have hnot2 : w ∉ LayeredCircuit.wires C2 := fun h =>
        hmem (by
          simp only [Binv, LayeredCircuit.wires_append, List.mem_append, mem_wires_rev_mult]
          exact Or.inl (Or.inr h))
      have hnot1r : w ∉ LayeredCircuit.wires C1.rev := fun h => hnot1 (mem_wires_rev_mult.mp h)
      rw [LayeredCircuit.readBit_exec_of_notMem_wires hmem s4, hs4_out w hw,
        LayeredCircuit.readBit_exec_of_notMem_wires hnot1r s2,
        LayeredCircuit.readBit_exec_of_notMem_wires hnot2 s1,
        LayeredCircuit.readBit_exec_of_notMem_wires hnot1 s0]
  -- Assemble full state equality
  rw [hfin_eq]
  apply funext_readBit
  intro w
  by_cases hw_lt : w < totalWires n
  · by_cases hout : w ∈ outputReg n
    · rw [outputReg_eq, mem_regRange] at hout
      have hidx : w - 2 * n < (outputReg n).length := by rw [outputReg_eq, length_regRange]; omega
      have htb := congrArg (fun m => m.testBit (w - 2 * n)) hs7_prod
      rw [testBit_readReg] at htb
      simp only [hidx, ↓reduceDIte] at htb
      have hget : (outputReg n)[w - 2 * n]'hidx = w := by
        simp [outputReg_eq]; omega
      rw [hget] at htb
      rw [htb, readBit_of_lt _ hw_lt]
      simp only [multiplierFinalState]
      have h1 : ¬(w < n) := by omega
      have h2 : ¬(w < 2 * n) := by omega
      have h3 : w < 4 * n := by omega
      simp [h1, h2, h3]
    · rw [hs7_outside_out w hout, readBit_of_lt _ hw_lt, readBit_of_lt _ hw_lt]
      dsimp only [s0, multiplierInitState, multiplierFinalState]
      have hnot_range : ¬(2 * n ≤ w ∧ w < 4 * n) := fun h =>
        hout (by rw [outputReg_eq, mem_regRange]; omega)
      split_ifs <;> first | rfl | omega
  · rw [readBit_of_le _ (not_lt.mp hw_lt), readBit_of_le _ (not_lt.mp hw_lt)]

/-! ### Exact Table 2 & Table 3 resource bounds -/

private theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  by_cases hn : 2 ≤ n
  · have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hlin : Nat.clog 2 n - 1 < 2 ^ (Nat.clog 2 n - 1) := Nat.lt_two_pow_self
    omega
  · interval_cases n <;> decide

private theorem step1FastCopy_depth {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.depth (step1FastCopy n) = Nat.clog 2 n := by
  unfold step1FastCopy
  rw [LayeredCircuit.depth_parTwo, fastCopyCircuit_depth, fastCopyCircuit_depth,
    xCopyRegs_length hn, yCopyRegs_length hn, max_self]

private theorem step1FastCopy_toffoliDepth (n : ℕ) :
    LayeredCircuit.toffoliDepth (step1FastCopy n) = 0 := by
  unfold step1FastCopy
  refine Nat.le_zero.mp (LayeredCircuit.toffoliDepth_le_of_forall_ge fun i hi _ => ?_)
  exact LayeredCircuit.hasToffoli_parTwo_eq_false
    (fun j hj _ => fastCopyCircuit_hasToffoli_false _ _ (List.getElem_mem hj))
    (fun j hj _ => fastCopyCircuit_hasToffoli_false _ _ (List.getElem_mem hj))
    i hi (Nat.zero_le i)

private theorem step1FastCopy_toffoliCount (n : ℕ) :
    LayeredCircuit.toffoliCount (step1FastCopy n) = 0 := by
  unfold step1FastCopy
  rw [LayeredCircuit.toffoliCount_parTwo, fastCopyCircuit_toffoliCount,
    fastCopyCircuit_toffoliCount]

private theorem step1FastCopy_gateCount {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.gateCount (step1FastCopy n) = 2 * ((n - 1) * n) := by
  unfold step1FastCopy
  rw [LayeredCircuit.gateCount_parTwo, fastCopyCircuit_gateCount (xCopyRegs_elem_length n),
    fastCopyCircuit_gateCount (yCopyRegs_elem_length n), xCopyRegs_length hn, yCopyRegs_length hn]
  ring

/-- Exact ancilla qubit count (`main.tex:1177, 1202`): `3n^2 - 2n` (`< 3n^2`). -/
theorem fastQuantumMultiplier_ancillaCount {n : ℕ} (hn : 1 ≤ n) :
    totalWires n - 4 * n = 3 * n ^ 2 - 2 * n := by
  rw [totalWires_eq]
  have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  omega

/-- Exact circuit depth bound for Algorithm 3:
`≤ 6 * (Nat.clog 2 n) ^ 2 + 20 * Nat.clog 2 n + 3` for all `n ≥ 1`. -/
theorem fastQuantumMultiplier_depth_le {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.depth (fastQuantumMultiplier n) ≤
      6 * (Nat.clog 2 n) ^ 2 + 20 * Nat.clog 2 n + 3 := by
  unfold fastQuantumMultiplier
  simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_rev, step1FastCopy_depth hn,
    step2PartialProds, partialProductsCircuit_depth]
  have h4 := parallelAdderTree_depth_le n
  omega

/-- Exact Toffoli-depth bound for Algorithm 3:
`≤ 6 * (Nat.clog 2 n) ^ 2 + 4 * Nat.clog 2 n + 2` for all `n ≥ 1`. -/
theorem fastQuantumMultiplier_toffoliDepth_le {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.toffoliDepth (fastQuantumMultiplier n) ≤
      6 * (Nat.clog 2 n) ^ 2 + 4 * Nat.clog 2 n + 2 := by
  unfold fastQuantumMultiplier
  simp only [LayeredCircuit.toffoliDepth_append, LayeredCircuit.toffoliDepth_rev,
    step1FastCopy_toffoliDepth]
  have h2 : LayeredCircuit.toffoliDepth (step2PartialProds n) = 1 :=
    partialProductsCircuit_toffoliDepth (by omega) _ _ _ (xCopyRegs_elem_length n)
      (xCopyRegs_length hn) (partialProdRegs_elem_length n) (partialProdRegs_length n)
  have h4 := parallelAdderTree_toffoliDepth_le n
  rw [h2]
  omega

/-- Exact Table 2/3 Toffoli-count bound for Algorithm 3:
`≤ 12 * n ^ 2 - n * Nat.clog 2 n` for all `n ≥ 1`. -/
theorem fastQuantumMultiplier_toffoliCount_le {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.toffoliCount (fastQuantumMultiplier n) ≤
      12 * n ^ 2 - n * Nat.clog 2 n := by
  unfold fastQuantumMultiplier
  simp only [LayeredCircuit.toffoliCount_append, LayeredCircuit.toffoliCount_rev,
    step1FastCopy_toffoliCount]
  have h2 : LayeredCircuit.toffoliCount (step2PartialProds n) = n * n :=
    (partialProductsCircuit_counts (xCopyRegs_elem_length n) (xCopyRegs_length hn)
      (partialProdRegs_elem_length n) (partialProdRegs_length n)).2
  have h4 := parallelAdderTree_toffoliCount_le hn
  have hnk : n * Nat.clog 2 n ≤ n ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left n (clog_two_le_self n)
  rw [h2, ← sq]
  omega

/-- Exact Table 2/3 elementary gate-count bound for Algorithm 3:
`≤ 26 * n ^ 2 + 2 * n * Nat.clog 2 n` for all `n ≥ 1`. -/
theorem fastQuantumMultiplier_gateCount_le {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.gateCount (fastQuantumMultiplier n) ≤
      26 * n ^ 2 + 2 * n * Nat.clog 2 n := by
  unfold fastQuantumMultiplier
  simp only [LayeredCircuit.gateCount_append, LayeredCircuit.gateCount_rev,
    step1FastCopy_gateCount hn]
  have h2 : LayeredCircuit.gateCount (step2PartialProds n) = n * n :=
    (partialProductsCircuit_counts (xCopyRegs_elem_length n) (xCopyRegs_length hn)
      (partialProdRegs_elem_length n) (partialProdRegs_length n)).1
  have h4 := parallelAdderTree_gateCount_le hn
  have hle : (n - 1) * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n (Nat.sub_le n 1)
  rw [h2, ← sq]
  omega

/-- Exact Clifford+$T$ `T`-depth bound for Algorithm 3:
`≤ 18 * (Nat.clog 2 n) ^ 2 + 12 * Nat.clog 2 n + 6` for all `n ≥ 1`. -/
theorem fastQuantumMultiplierCliffordT_tDepth_le {n : ℕ} (hn : 1 ≤ n) :
    CliffordTCircuit.tDepth (fastQuantumMultiplierCliffordT n) ≤
      18 * (Nat.clog 2 n) ^ 2 + 12 * Nat.clog 2 n + 6 := by
  rw [fastQuantumMultiplierCliffordT, compileCliffordT_tDepth]
  have h := fastQuantumMultiplier_toffoliDepth_le hn
  omega

/-- Exact Clifford+$T$ `T`-count bound for Algorithm 3:
`≤ 84 * n ^ 2 - 7 * n * Nat.clog 2 n` for all `n ≥ 1`. -/
theorem fastQuantumMultiplierCliffordT_tCount_le {n : ℕ} (hn : 1 ≤ n) :
    CliffordTCircuit.tCount (fastQuantumMultiplierCliffordT n) ≤
      84 * n ^ 2 - 7 * n * Nat.clog 2 n := by
  rw [fastQuantumMultiplierCliffordT, compileCliffordT_tCount]
  have h := fastQuantumMultiplier_toffoliCount_le hn
  have hnk : n * Nat.clog 2 n ≤ 12 * n ^ 2 := by
    have : n * Nat.clog 2 n ≤ n ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left n (clog_two_le_self n)
    omega
  have hmul : 7 * (12 * n ^ 2 - n * Nat.clog 2 n) = 84 * n ^ 2 - 7 * n * Nat.clog 2 n := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : 7 * (12 * n ^ 2) = 84 * n ^ 2 := by ring
    have h2 : 7 * (n * Nat.clog 2 n) = 7 * n * Nat.clog 2 n := by ring
    rw [h1, h2]
  exact le_trans (Nat.mul_le_mul_left 7 h) (le_of_eq hmul)

/-- Exact Clifford+$T$ total circuit-depth bound for Algorithm 3:
`≤ 78 * (Nat.clog 2 n) ^ 2 + 68 * Nat.clog 2 n + 27` for all `n ≥ 1`. -/
theorem fastQuantumMultiplierCliffordT_depth_le {n : ℕ} (hn : 1 ≤ n) :
    CliffordTCircuit.depth (fastQuantumMultiplierCliffordT n) ≤
      78 * (Nat.clog 2 n) ^ 2 + 68 * Nat.clog 2 n + 27 := by
  rw [fastQuantumMultiplierCliffordT, compileCliffordT_depth]
  have ht := fastQuantumMultiplier_toffoliDepth_le hn
  have hd := fastQuantumMultiplier_depth_le hn
  omega

/-! ### Claim 2 (`main.tex:1201-1203`) and linearity on quantum superpositions -/

/-- **Claim 2 (`main.tex:1201-1203`)**: Given `|x⟩|y⟩|0⟩^{⊗2n}|0⟩^{⊗(3n²-2n)}` for `n`-bit
integers `x, y < 2 ^ n` (`n ≥ 1`), Algorithm 3 (`fastQuantumMultiplier n`) and its exact
zero-ancilla Clifford+$T$ compilation (`fastQuantumMultiplierCliffordT n`) output
`|x⟩|y⟩|xy⟩|0⟩^{⊗(3n²-2n)}` on `totalWires n = 2n + 3n^2` qubits (`3n^2 - 2n` ancillas) with
explicit `O(log² n)` circuit depth / Toffoli depth / `T`-depth and `O(n²)` gate / Toffoli /
`T`-counts. -/
theorem claim_fast_quantum_multiplication {n x y : ℕ} (hn : 1 ≤ n)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    LayeredCircuit.Valid (totalWires n) (fastQuantumMultiplier n) ∧
    CliffordTCircuit.Valid (totalWires n) (fastQuantumMultiplierCliffordT n) ∧
    (LayeredCircuit.toCircuit (totalWires n) (fastQuantumMultiplier n)).eval
      (ket (multiplierInitState n x y)) = ket (multiplierFinalState n x y) ∧
    (CliffordTCircuit.toCircuit (totalWires n) (fastQuantumMultiplierCliffordT n)).eval
      (ket (multiplierInitState n x y)) = ket (multiplierFinalState n x y) ∧
    totalWires n - 4 * n = 3 * n ^ 2 - 2 * n ∧
    LayeredCircuit.depth (fastQuantumMultiplier n) ≤
      6 * (Nat.clog 2 n) ^ 2 + 20 * Nat.clog 2 n + 3 ∧
    LayeredCircuit.toffoliDepth (fastQuantumMultiplier n) ≤
      6 * (Nat.clog 2 n) ^ 2 + 4 * Nat.clog 2 n + 2 ∧
    CliffordTCircuit.tDepth (fastQuantumMultiplierCliffordT n) ≤
      18 * (Nat.clog 2 n) ^ 2 + 12 * Nat.clog 2 n + 6 ∧
    LayeredCircuit.toffoliCount (fastQuantumMultiplier n) ≤ 12 * n ^ 2 - n * Nat.clog 2 n ∧
    CliffordTCircuit.tCount (fastQuantumMultiplierCliffordT n) ≤
      84 * n ^ 2 - 7 * n * Nat.clog 2 n ∧
    LayeredCircuit.gateCount (fastQuantumMultiplier n) ≤ 26 * n ^ 2 + 2 * n * Nat.clog 2 n := by
  have hv := fastQuantumMultiplier_valid hn
  have heval : (LayeredCircuit.toCircuit (totalWires n) (fastQuantumMultiplier n)).eval
      (ket (multiplierInitState n x y)) = ket (multiplierFinalState n x y) := by
    rw [hv.eval_ket, fastQuantumMultiplier_exec hn hx hy]
  have hevalCT : (CliffordTCircuit.toCircuit (totalWires n) (fastQuantumMultiplierCliffordT n)).eval
      (ket (multiplierInitState n x y)) = ket (multiplierFinalState n x y) := by
    rw [fastQuantumMultiplierCliffordT, compileCliffordT_eval_ket hv, heval]
  exact ⟨hv, fastQuantumMultiplierCliffordT_valid hn, heval, hevalCT,
    fastQuantumMultiplier_ancillaCount hn, fastQuantumMultiplier_depth_le hn,
    fastQuantumMultiplier_toffoliDepth_le hn, fastQuantumMultiplierCliffordT_tDepth_le hn,
    fastQuantumMultiplier_toffoliCount_le hn, fastQuantumMultiplierCliffordT_tCount_le hn,
    fastQuantumMultiplier_gateCount_le hn⟩

/-- **Quantum superposition linearity**: both the `{CNOT, Toffoli}` and Clifford+$T$ multiplier
circuits act coherently on any quantum superposition
`∑ x, ∑ y, α x y • |x⟩|y⟩|0⟩^{⊗2n}|0⟩^{⊗(3n²-2n)}`. -/
theorem claim_fast_quantum_multiplication_superposition {n : ℕ} (hn : 1 ≤ n)
    (α : Fin (2 ^ n) → Fin (2 ^ n) → ℂ) :
    let ψ_in : Qubits (totalWires n) :=
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), α x y • ket (multiplierInitState n x.val y.val)
    let ψ_out : Qubits (totalWires n) :=
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), α x y • ket (multiplierFinalState n x.val y.val)
    (LayeredCircuit.toCircuit (totalWires n) (fastQuantumMultiplier n)).eval ψ_in = ψ_out ∧
    (CliffordTCircuit.toCircuit (totalWires n) (fastQuantumMultiplierCliffordT n)).eval ψ_in =
      ψ_out := by
  have hv := fastQuantumMultiplier_valid hn
  have h1 : (LayeredCircuit.toCircuit (totalWires n) (fastQuantumMultiplier n)).eval
      (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), α x y • ket (multiplierInitState n x.val y.val)) =
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), α x y • ket (multiplierFinalState n x.val y.val) := by
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hv.eval_ket, fastQuantumMultiplier_exec hn x.isLt y.isLt]
  refine ⟨h1, ?_⟩
  rw [fastQuantumMultiplierCliffordT, compileCliffordT_eval hv, h1]

/-! ### Asymptotic `IsBigO` complexity bounds (Abstract, Table 1, Claims 1 & 2) -/

private theorem clog_two_real_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hlt_r : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hlt
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n - 1) := by positivity
  have h1 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpow_pos hlt_r
  have h2 : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hk_cast : (Nat.clog 2 n : ℝ) = ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
    have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
    exact_mod_cast this
  have hmul : (Nat.clog 2 n : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    rw [hk_cast, add_mul, one_mul]; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

private theorem isBigO_log_sq_of_quad_clog {f : ℕ → ℕ} {a b c : ℕ}
    (hf : ∀ n, 2 ≤ n → f n ≤ a * (Nat.clog 2 n) ^ 2 + b * Nat.clog 2 n + c) :
    (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) := by
  set C1 : ℝ := 2 / Real.log 2
  set C0 : ℝ := 1 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : 0 ≤ C1 := div_nonneg (by norm_num) (le_of_lt hlog2)
  have hC0 : 0 ≤ C0 := div_nonneg (by norm_num) (le_of_lt hlog2)
  refine IsBigO.of_bound ((a : ℝ) * C1 ^ 2 + (b : ℝ) * (C1 * C0) + (c : ℝ) * C0 ^ 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := le_trans (le_of_lt hlog2) hlogn_ge
  have hone_le : 1 ≤ C0 * Real.log (n : ℝ) := by
    rw [show C0 * Real.log (n : ℝ) = Real.log (n : ℝ) / Real.log 2 by
      simp only [C0]; ring]
    exact (one_le_div hlog2).mpr hlogn_ge
  have hk_le : (Nat.clog 2 n : ℝ) ≤ C1 * Real.log (n : ℝ) := clog_two_real_le hn
  have hk_nn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
  have hsq_le : (Nat.clog 2 n : ℝ) ^ 2 ≤ C1 ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have := mul_le_mul hk_le hk_le hk_nn (mul_nonneg hC1 hlogn_nn)
    nlinarith
  have hlin_le : (Nat.clog 2 n : ℝ) ≤ C1 * C0 * (Real.log (n : ℝ)) ^ 2 := by
    have := mul_le_mul hk_le hone_le (by norm_num) (mul_nonneg hC1 hlogn_nn)
    nlinarith
  have hconst_le : (1 : ℝ) ≤ C0 ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have := mul_le_mul hone_le hone_le (by norm_num) (mul_nonneg hC0 hlogn_nn)
    nlinarith
  have hfn : (f n : ℝ) ≤ (a : ℝ) * (Nat.clog 2 n : ℝ) ^ 2 + (b : ℝ) * (Nat.clog 2 n : ℝ) +
      (c : ℝ) := by
    exact_mod_cast hf n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Claim 1 asymptotic depth: `fast_copy` depth is `O(log n)`. -/
theorem fastCopy_depth_isBigO :
    (fun n : ℕ => (LayeredCircuit.depth (fastCopyCircuit (fastCopyRegs 0 n)) : ℝ)) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine IsBigO.of_bound (2 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    le_trans (le_of_lt hlog2) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  rw [fastCopyCircuit_depth, fastCopyRegs_length, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hlogn_nn]
  exact clog_two_real_le hn

/-- Claim 2 asymptotic circuit depth: `fastQuantumMultiplier` depth is `O(log² n)`. -/
theorem fastQuantumMultiplier_depth_isBigO :
    (fun n : ℕ => (LayeredCircuit.depth (fastQuantumMultiplier n) : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) :=
  isBigO_log_sq_of_quad_clog fun n hn => fastQuantumMultiplier_depth_le (by omega)

/-- Claim 2 asymptotic Toffoli depth: `fastQuantumMultiplier` Toffoli depth is `O(log² n)`. -/
theorem fastQuantumMultiplier_toffoliDepth_isBigO :
    (fun n : ℕ => (LayeredCircuit.toffoliDepth (fastQuantumMultiplier n) : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) :=
  isBigO_log_sq_of_quad_clog fun n hn => fastQuantumMultiplier_toffoliDepth_le (by omega)

/-- Abstract & Table 1 asymptotic `T`-depth: Clifford+$T$ `T`-depth is `O(log² n)`. -/
theorem fastQuantumMultiplierCliffordT_tDepth_isBigO :
    (fun n : ℕ => (CliffordTCircuit.tDepth (fastQuantumMultiplierCliffordT n) : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) :=
  isBigO_log_sq_of_quad_clog fun n hn => fastQuantumMultiplierCliffordT_tDepth_le (by omega)

/-- Abstract asymptotic Clifford+$T$ circuit depth: total Clifford+$T$ depth is `O(log² n)`. -/
theorem fastQuantumMultiplierCliffordT_depth_isBigO :
    (fun n : ℕ => (CliffordTCircuit.depth (fastQuantumMultiplierCliffordT n) : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) :=
  isBigO_log_sq_of_quad_clog fun n hn => fastQuantumMultiplierCliffordT_depth_le (by omega)

/-- Asymptotic gate count: total `{CNOT, Toffoli}` gate count is `O(n²)`. -/
theorem fastQuantumMultiplier_gateCount_isBigO :
    (fun n : ℕ => (LayeredCircuit.gateCount (fastQuantumMultiplier n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 28 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := fastQuantumMultiplier_gateCount_le hn
  have hnk : n * Nat.clog 2 n ≤ n ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left n (clog_two_le_self n)
  have h2nk : 2 * n * Nat.clog 2 n = 2 * (n * Nat.clog 2 n) := by ring
  have hle : LayeredCircuit.gateCount (fastQuantumMultiplier n) ≤ 28 * n ^ 2 := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast hle

/-- Table 1 asymptotic `T`-count: Clifford+$T$ `T`-count is `O(n²)`. -/
theorem fastQuantumMultiplierCliffordT_tCount_isBigO :
    (fun n : ℕ => (CliffordTCircuit.tCount (fastQuantumMultiplierCliffordT n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 84 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := fastQuantumMultiplierCliffordT_tCount_le hn
  have hle : CliffordTCircuit.tCount (fastQuantumMultiplierCliffordT n) ≤ 84 * n ^ 2 := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast hle

/-- Table 1 asymptotic ancilla count: ancillary qubit count `3n^2 - 2n` is `O(n²)`. -/
theorem fastQuantumMultiplier_ancillaCount_isBigO :
    (fun n : ℕ => ((totalWires n - 4 * n : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := fastQuantumMultiplier_ancillaCount hn
  have hle : totalWires n - 4 * n ≤ 3 * n ^ 2 := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast hle

/-! ### Non-degenerate 4-bit ground witness (`11 * 13 = 143`) -/

/-- Concrete non-degenerate intended-domain witness: for `n = 4`, `x = 11`, `y = 13`, Algorithm 3
runs on `totalWires 4 = 56` qubits (`40` ancillas), computes `11 * 13 = 143` into `outputReg 4`,
preserves `xReg 4 = 11` and `yReg 4 = 13`, and restores all `40` ancillas to `false`. -/
theorem fastQuantumMultiplier_witness_4bit :
    let final := LayeredCircuit.exec (fastQuantumMultiplier 4) (multiplierInitState 4 11 13)
    totalWires 4 = 56 ∧
    totalWires 4 - 4 * 4 = 40 ∧
    readReg final (xReg 4) = 11 ∧
    readReg final (yReg 4) = 13 ∧
    readReg final (outputReg 4) = 143 ∧
    (∀ w, 16 ≤ w → w < 56 → readBit final w = false) := by
  have hexec : LayeredCircuit.exec (fastQuantumMultiplier 4) (multiplierInitState 4 11 13) =
      multiplierFinalState 4 11 13 :=
    fastQuantumMultiplier_exec (by omega) (by norm_num) (by norm_num)
  have hW : totalWires 4 = 56 := by rw [totalWires_eq]; norm_num
  refine ⟨hW, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hexec]
    refine readReg_eq_of_testBit _ _ 11 (by rw [xReg, length_regRange]; norm_num) fun k hk => ?_
    rw [xReg, length_regRange] at hk
    simp only [xReg, getElem_regRange]
    rw [readBit_of_lt _ (by omega)]
    simp [multiplierFinalState, hk]
  · rw [hexec]
    refine readReg_eq_of_testBit _ _ 13 (by rw [yReg, length_regRange]; norm_num) fun k hk => ?_
    rw [yReg, length_regRange] at hk
    simp only [yReg, getElem_regRange]
    rw [readBit_of_lt _ (by omega)]
    have h1 : ¬(4 + k < 4) := by omega
    have h2 : 4 + k < 2 * 4 := by omega
    simp [multiplierFinalState, h1, h2]
  · rw [hexec]
    refine readReg_eq_of_testBit _ _ 143 (by rw [outputReg_eq, length_regRange]; norm_num)
      fun k hk => ?_
    rw [outputReg_eq, length_regRange] at hk
    simp only [outputReg_eq, getElem_regRange]
    rw [readBit_of_lt _ (by omega)]
    have h1 : ¬(2 * 4 + k < 4) := by omega
    have h2 : ¬(2 * 4 + k < 2 * 4) := by omega
    have h3 : 2 * 4 + k < 4 * 4 := by omega
    simp [multiplierFinalState, h1, h2, h3]
  · intro w hw1 hw2
    rw [hexec, readBit_of_lt _ (by omega)]
    simp only [multiplierFinalState]
    have h1 : ¬(w < 4) := by omega
    have h2 : ¬(w < 2 * 4) := by omega
    have h3 : ¬(w < 4 * 4) := by omega
    simp [h1, h2, h3]

end Papers.arxiv_2604_09847
