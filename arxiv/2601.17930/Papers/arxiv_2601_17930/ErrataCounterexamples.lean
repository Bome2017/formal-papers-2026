module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17930.GrayCodeTranspilation

/-!
# Formalization Notes Counterexamples and Repaired Statements

Formal counterexamples on genuine carriers (satisfying every standing and local hypothesis of the
manuscript) and verified repairs for the remaining statement discrepancy in
Falco, Falco-Pomares, and Matthies, *A Rigorous and Self-Contained Proof of the Grover-Rudolph
State Preparation Algorithm* (`arXiv:2601.17930v2`).

(The two earlier discrepancies in `arXiv:2601.17930v1` — the zero-mass angle convention in
Section 3.1 and the bit-reversed flip tuples in Example 6.1 — were fixed by the authors in
`arXiv:2601.17930v2`.)

## Summary of source erratum

- **Section 6.2, Proposition 6.2 (`prop:ucr_gray_ladder`, Eq. (6.4)) & Algorithm 1
  (`alg:ucry_gray_ladder`)**:
  Along the open Gray walk $\mathbf{g}_0, \dots, \mathbf{g}_{2^m - 1}$, the cumulative toggle
  parity before step $k$ is $S_k(\mathbf{u}) = \langle \mathbf{u}, \mathbf{g}_k \rangle$
  (not $S_{k-1}(\mathbf{u})$), and the most-significant control bit $u_m$ flips once (oddly
  many times), so $S_{2^m - 1}(\mathbf{u}) = u_m \not\equiv 0 \pmod 2$. Consequently, for every
  $m \ge 1$ (including $m = 1$ and $m \ge 2$), the $(2^m - 1)$-CNOT ladder `ucryGrayLadderRaw`
  differs from $\mathrm{UCRY}(\bm{\phi})$ by a trailing $\mathrm{CNOT}(q_{1+m} \to q_1)$
  (`erratum_ucry_raw_ladder_ne`, `erratum_ucry_raw_ladder_m1_ne`,
  `erratum_ucry_raw_ladder_ne_forall`), as does the literal Algorithm 1 circuit
  `ucryGrayLadderCircuitRaw` in temporal execution order (`erratum_ucry_raw_circuit_ne`). Appending
  that single closing $\mathrm{CNOT}(q_{1+m} \to q_1)$ recovers $\mathrm{UCRY}(\bm{\phi})$
  identically (`repaired_ucry_gray_ladder`, `repaired_ucry_gray_ladder_circuit`) using $2^m$
  $\mathrm{RY}$ gates and $2^m$ $\mathrm{CNOT}$ gates.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2601_17930

/-! ### Proposition 6.2 (`prop:ucr_gray_ladder`) and Algorithm 1 (`alg:ucry_gray_ladder`) -/

section GrayLadderErratum

private theorem cnotGate_last_entry_witness (m : ℕ) (hm : 0 < m) :
    let c : Fin (m + 1) := ⟨m, by omega⟩
    let x : Fin (m + 1) → Fin 2 := Pi.single c 1
    let y : Fin (m + 1) → Fin 2 := cnotBitPerm c 0 x
    cnotGate (m + 1) c 0 y x = 1 ∧ (1 : QubitMatrix (m + 1)) y x = 0 := by
  intro c x y
  have hcm : c ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [c] at hv
    omega
  have hyx_ne : y ≠ x := by
    intro heq
    have h0 := congrFun heq 0
    have hy0 : y 0 = 1 := by
      simp [y, x, cnotBitPerm_self, Pi.single_eq_of_ne hcm.symm, Pi.single_eq_same]
    have hx0 : x 0 = 0 := by
      simp [x, Pi.single_eq_of_ne hcm.symm]
    rw [hy0, hx0] at h0
    exact one_ne_zero h0
  refine ⟨?_, Matrix.one_apply_ne hyx_ne⟩
  rw [cnotGate_apply]
  simp [y]

private theorem cnotGate_last_ne_one (m : ℕ) (hm : 0 < m) :
    cnotGate (m + 1) ⟨m, by omega⟩ 0 ≠ 1 := by
  intro heq
  have hw := cnotGate_last_entry_witness m hm
  dsimp only at hw
  have hentry := congrFun
    (congrFun heq (cnotBitPerm ⟨m, by omega⟩ 0 (Pi.single ⟨m, by omega⟩ 1)))
    (Pi.single ⟨m, by omega⟩ 1)
  rw [hw.1, hw.2] at hentry
  exact one_ne_zero hentry

/-- Erratum counterexamples (Proposition 6.2, Eq. (6.4), and Algorithm 1):
1. At `m = 2`, `k = 1`, `u = ![1, 0]`, the cumulative toggle parity before step `k` is
   `S_0(u) = 0 ≠ 1 = ⟨u, g_1⟩`.
2. At `m = 2`, `u = ![0, 1]`, the total toggle parity over `k = 1, 2, 3` is `S_3(u) = 1 ≠ 0`.
3. On `3` active qubits (`m = 2`) with zero angles `φ = 0`, the raw `(2^2 - 1)`-CNOT ladder
   `ucryGrayLadderRaw 2 _ 0` does not equal `ucryGate 0` (acting as `CNOT(q_3 → q_1) ≠ I_8` on
   computational basis state `![0, 0, 1]`). -/
theorem erratum_ucry_raw_ladder_ne :
    let u₁ : Fin 2 → Fin 2 := ![1, 0]
    let u₂ : Fin 2 → Fin 2 := ![0, 1]
    let φ₀ : (Fin 2 → Fin 2) → ℝ := fun _ ↦ 0
    let x : Fin 3 → Fin 2 := ![0, 0, 1]
    let y : Fin 3 → Fin 2 := ![1, 0, 1]
    (∑ ℓ ∈ Finset.Icc 1 0, u₁ (grayFlipIdx 2 ℓ (by decide))) ≠
        bitDot u₁ (grayCode 2 1) ∧
      (∑ ℓ ∈ Finset.Icc 1 3, u₂ (grayFlipIdx 2 ℓ (by decide))) ≠ 0 ∧
      ucryGrayLadderRaw 2 (by decide) φ₀ y x = 1 ∧
      ucryGate φ₀ y x = 0 ∧
      ucryGrayLadderRaw 2 (by decide) φ₀ ≠ ucryGate φ₀ := by
  have h1 : (∑ ℓ ∈ Finset.Icc 1 0, (![1, 0] : Fin 2 → Fin 2) (grayFlipIdx 2 ℓ (by decide))) ≠
      bitDot ![1, 0] (grayCode 2 1) := by
    decide
  have h2 : (∑ ℓ ∈ Finset.Icc 1 3, (![0, 1] : Fin 2 → Fin 2) (grayFlipIdx 2 ℓ (by decide))) ≠
      0 := by
    decide
  have hraw_eq := ucryGrayLadderRaw_eq 2 (by decide) (fun _ : Fin 2 → Fin 2 ↦ (0 : ℝ))
  have hucry1 : ucryGate (fun _ : Fin 2 → Fin 2 ↦ (0 : ℝ)) = 1 := by
    rw [ucryGate_eq_branchOp]
    simp
  let x : Fin 3 → Fin 2 := ![0, 0, 1]
  let y : Fin 3 → Fin 2 := ![1, 0, 1]
  have hyx : y = cnotBitPerm (⟨2, by decide⟩ : Fin 3) 0 x := by
    decide
  have hraw_val : ucryGrayLadderRaw 2 (by decide) (fun _ ↦ 0) y x = 1 := by
    rw [hraw_eq, hucry1, one_mul, cnotGate_apply]
    simp [hyx]
  have hucry_val : ucryGate (fun _ : Fin 2 → Fin 2 ↦ (0 : ℝ)) y x = 0 := by
    rw [hucry1, Matrix.one_apply_ne (by decide)]
  have hne : ucryGrayLadderRaw 2 (by decide) (fun _ ↦ 0) ≠ ucryGate (fun _ ↦ 0) := by
    intro heq
    have hentry := congrFun (congrFun heq y) x
    rw [hraw_val, hucry_val] at hentry
    exact one_ne_zero hentry
  exact ⟨h1, h2, hraw_val, hucry_val, hne⟩

/-- Explicit `m = 1` counterexample refuting the `m = 1` two-gate reduction claim in the proof
of Proposition 6.2 (`prop:ucr_gray_ladder`): on `2` active qubits (`m = 1`) with zero angles
`φ = 0`, the raw `1`-CNOT ladder `ucryGrayLadderRaw 1 _ 0` equals `CNOT(q_2 → q_1) ≠ I_4`,
mapping `![0, 1]` to `![1, 1]`. -/
theorem erratum_ucry_raw_ladder_m1_ne :
    let φ₀ : (Fin 1 → Fin 2) → ℝ := fun _ ↦ 0
    let x : Fin 2 → Fin 2 := ![0, 1]
    let y : Fin 2 → Fin 2 := ![1, 1]
    ucryGrayLadderRaw 1 (by decide) φ₀ y x = 1 ∧
      ucryGate φ₀ y x = 0 ∧
      ucryGrayLadderRaw 1 (by decide) φ₀ ≠ ucryGate φ₀ := by
  have hraw_eq := ucryGrayLadderRaw_eq 1 (by decide) (fun _ : Fin 1 → Fin 2 ↦ (0 : ℝ))
  have hucry1 : ucryGate (fun _ : Fin 1 → Fin 2 ↦ (0 : ℝ)) = 1 := by
    rw [ucryGate_eq_branchOp]
    simp
  let x : Fin 2 → Fin 2 := ![0, 1]
  let y : Fin 2 → Fin 2 := ![1, 1]
  have hyx : y = cnotBitPerm (⟨1, by decide⟩ : Fin 2) 0 x := by
    decide
  have hraw_val : ucryGrayLadderRaw 1 (by decide) (fun _ ↦ 0) y x = 1 := by
    rw [hraw_eq, hucry1, one_mul, cnotGate_apply]
    simp [hyx]
  have hucry_val : ucryGate (fun _ : Fin 1 → Fin 2 ↦ (0 : ℝ)) y x = 0 := by
    rw [hucry1, Matrix.one_apply_ne (by decide)]
  have hne : ucryGrayLadderRaw 1 (by decide) (fun _ ↦ 0) ≠ ucryGate (fun _ ↦ 0) := by
    intro heq
    have hentry := congrFun (congrFun heq y) x
    rw [hraw_val, hucry_val] at hentry
    exact one_ne_zero hentry
  exact ⟨hraw_val, hucry_val, hne⟩

/-- For every `m ≥ 1` and every angle family `φ : (Fin m → Fin 2) → ℝ`, the raw
`(2^m - 1)`-CNOT ladder `ucryGrayLadderRaw m hm φ` differs from `ucryGate φ`. -/
theorem ucryGrayLadderRaw_ne_ucryGate (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    ucryGrayLadderRaw m hm φ ≠ ucryGate φ := by
  intro heq
  rw [ucryGrayLadderRaw_eq m hm φ] at heq
  have hu : ucryGate φ ∈ Matrix.unitaryGroup (Fin (m + 1) → Fin 2) ℂ :=
    ucryGate_mem_unitaryGroup φ
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  have hmul :
      star (ucryGate φ) * (ucryGate φ * cnotGate (m + 1) ⟨m, by omega⟩ 0) =
        star (ucryGate φ) * ucryGate φ :=
    congrArg (star (ucryGate φ) * ·) heq
  rw [← Matrix.mul_assoc, hu, one_mul] at hmul
  exact cnotGate_last_ne_one m hm hmul

/-- Universal counterexample for all `m ≥ 1` refuting the parity-cancellation claim and
Eq. (6.4) in Proposition 6.2 (`prop:ucr_gray_ladder`):
1. For zero angles `φ = 0`, `ucryGrayLadderRaw m hm (fun _ ↦ 0) ≠ ucryGate (fun _ ↦ 0)`.
2. For the most-significant basis control vector `e_m = Pi.single ⟨m - 1, _⟩ 1`, the total
   toggle parity `S_{2^m-1}(e_m)` along `k = 1, ..., 2^m - 1` equals `1 ≠ 0` in `Fin 2`. -/
theorem erratum_ucry_raw_ladder_ne_forall (m : ℕ) (hm : 0 < m) :
    ucryGrayLadderRaw m hm (fun _ ↦ 0) ≠ ucryGate (fun _ ↦ 0) ∧
      (∑ ℓ ∈ Finset.Icc 1 (2 ^ m - 1),
        (Pi.single (M := fun _ : Fin m ↦ Fin 2) ⟨m - 1, by omega⟩ (1 : Fin 2))
          (grayFlipIdx m ℓ hm)) = 1 := by
  refine ⟨ucryGrayLadderRaw_ne_ucryGate m hm (fun _ ↦ 0), ?_⟩
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsingle : ∀ ℓ : ℕ,
      (Pi.single (M := fun _ : Fin m ↦ Fin 2) ⟨m - 1, by omega⟩ (1 : Fin 2))
          (grayFlipIdx m ℓ hm) =
        (Pi.single (M := fun _ : Fin m ↦ Fin 2) (grayFlipIdx m ℓ hm) (1 : Fin 2))
          ⟨m - 1, by omega⟩ := by
    intro ℓ
    simp [Pi.single_apply, eq_comm]
  simp_rw [hsingle]
  rw [← Finset.sum_apply, sum_single_grayFlipIdx_eq_grayCode hm (by omega), grayCode_last m hm,
    Pi.single_eq_same]

/-- Literal Algorithm 1 (`alg:ucry_gray_ladder`) native gate list without the closing
$\mathrm{CNOT}(q_{1+m} \to q_1)$ gate, in temporal circuit execution order (first gate applied at
the head of the list). -/
noncomputable def ucryGrayLadderCircuitRaw (m : ℕ) (hm : 0 < m)
    (φ : (Fin m → Fin 2) → ℝ) : List (NativeGate m) :=
  [NativeGate.ry (walshHadamard m φ (grayCode m 0))] ++
    ((List.range (2 ^ m - 1)).flatMap fun i ↦
      let k := i + 1
      [NativeGate.cnot (grayFlipIdx m k hm),
        NativeGate.ry (walshHadamard m φ (grayCode m k))])

/-- Definitional expansion of `ucryGrayLadderCircuitRaw`. -/
theorem ucryGrayLadderCircuitRaw_def (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    ucryGrayLadderCircuitRaw m hm φ =
      [NativeGate.ry (walshHadamard m φ (grayCode m 0))] ++
        ((List.range (2 ^ m - 1)).flatMap fun i ↦
          let k := i + 1
          [NativeGate.cnot (grayFlipIdx m k hm),
            NativeGate.ry (walshHadamard m φ (grayCode m k))]) := rfl

/-- Appending the closing `CNOT(q_{1+m} → q_1)` gate to `ucryGrayLadderCircuitRaw m hm φ`
yields `ucryGrayLadderCircuit m hm φ`. -/
theorem ucryGrayLadderCircuit_eq_raw_append (m : ℕ) (hm : 0 < m)
    (φ : (Fin m → Fin 2) → ℝ) :
    ucryGrayLadderCircuit m hm φ =
      ucryGrayLadderCircuitRaw m hm φ ++ [NativeGate.cnot ⟨m - 1, by omega⟩] := rfl

/-- Exact temporal-order matrix product of the raw Algorithm 1 circuit
`ucryGrayLadderCircuitRaw m hm φ`: omitting the closing $\mathrm{CNOT}(q_{1+m} \to q_1)$ gate
leaves a trailing factor `cnotGate (m + 1) ⟨m, _⟩ 0` on the left of `ucryGate φ`. -/
theorem ucryGrayLadderCircuitRaw_prod_eq (m : ℕ) (hm : 0 < m)
    (φ : (Fin m → Fin 2) → ℝ) :
    ((ucryGrayLadderCircuitRaw m hm φ).reverse.map NativeGate.toMatrix).prod =
      cnotGate (m + 1) ⟨m, by omega⟩ 0 * ucryGate φ := by
  have hprod := ucryGrayLadderCircuit_prod_eq_ucryGate m hm φ
  rw [ucryGrayLadderCircuit_eq_raw_append, List.reverse_append, List.map_append,
    List.prod_append, List.reverse_singleton, List.map_singleton, List.prod_singleton] at hprod
  have hmat : NativeGate.toMatrix (NativeGate.cnot ⟨m - 1, by omega⟩) =
      cnotGate (m + 1) ⟨m, by omega⟩ 0 := by
    have hidx : (⟨(⟨m - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ : Fin (m + 1)) =
        ⟨m, by omega⟩ := by
      ext
      simp
      omega
    exact congrArg (fun idx ↦ cnotGate (m + 1) idx 0) hidx
  rw [hmat] at hprod
  have hct : (⟨m, by omega⟩ : Fin (m + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hmul := congrArg (cnotGate (m + 1) ⟨m, by omega⟩ 0 * ·) hprod
  rwa [← Matrix.mul_assoc, cnotGate_mul_self_of_ne hct, one_mul] at hmul

/-- Erratum counterexample for raw Algorithm 1 (`alg:ucry_gray_ladder`) in temporal circuit
execution order:
1. For every `m ≥ 1` and every angle family `φ : (Fin m → Fin 2) → ℝ`, executing
   `ucryGrayLadderCircuitRaw m hm φ` fails to realize `ucryGate φ`.
2. Concrete `m = 2` witness with zero angles `φ₀ = 0`: the compiled raw circuit maps
   `|001⟩` to `|101⟩` (`prod y x = 1 ≠ 0 = ucryGate φ₀ y x`). -/
theorem erratum_ucry_raw_circuit_ne :
    (∀ (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ),
      ((ucryGrayLadderCircuitRaw m hm φ).reverse.map NativeGate.toMatrix).prod ≠
        ucryGate φ) ∧
      let φ₀ : (Fin 2 → Fin 2) → ℝ := fun _ ↦ 0
      let x : Fin 3 → Fin 2 := ![0, 0, 1]
      let y : Fin 3 → Fin 2 := ![1, 0, 1]
      ((ucryGrayLadderCircuitRaw 2 (by decide) φ₀).reverse.map NativeGate.toMatrix).prod y x =
          1 ∧
        ucryGate φ₀ y x = 0 ∧
        ((ucryGrayLadderCircuitRaw 2 (by decide) φ₀).reverse.map NativeGate.toMatrix).prod ≠
          ucryGate φ₀ := by
  have hall : ∀ (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ),
      ((ucryGrayLadderCircuitRaw m hm φ).reverse.map NativeGate.toMatrix).prod ≠
        ucryGate φ := by
    intro m hm φ heq
    rw [ucryGrayLadderCircuitRaw_prod_eq m hm φ] at heq
    have hu : ucryGate φ ∈ Matrix.unitaryGroup (Fin (m + 1) → Fin 2) ℂ :=
      ucryGate_mem_unitaryGroup φ
    rw [Matrix.mem_unitaryGroup_iff] at hu
    have hmul := congrArg (· * star (ucryGate φ)) heq
    rw [Matrix.mul_assoc, hu, mul_one] at hmul
    exact cnotGate_last_ne_one m hm hmul
  let φ₀ : (Fin 2 → Fin 2) → ℝ := fun _ ↦ 0
  let x : Fin 3 → Fin 2 := ![0, 0, 1]
  let y : Fin 3 → Fin 2 := ![1, 0, 1]
  have hucry1 : ucryGate φ₀ = 1 := by
    rw [ucryGate_eq_branchOp]
    simp [φ₀]
  have hyx : y = cnotBitPerm (⟨2, by decide⟩ : Fin 3) 0 x := by
    decide
  have hraw_val :
      ((ucryGrayLadderCircuitRaw 2 (by decide) φ₀).reverse.map NativeGate.toMatrix).prod y x =
        1 := by
    rw [ucryGrayLadderCircuitRaw_prod_eq 2 (by decide) φ₀, hucry1, mul_one, cnotGate_apply]
    simp [hyx]
  have hucry_val : ucryGate φ₀ y x = 0 := by
    rw [hucry1, Matrix.one_apply_ne (by decide)]
  exact ⟨hall, hraw_val, hucry_val, hall 2 (by decide) φ₀⟩

/-- Repair for Proposition 6.2 (`prop:ucr_gray_ladder`): appending the closing
`CNOT(q_{1+m} → q_1)` gate yields `ucryGrayLadder m hm φ = ucryGate φ` for all `m ≥ 1` and all
`φ`. -/
theorem repaired_ucry_gray_ladder (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    ucryGrayLadder m hm φ = ucryGate φ :=
  ucryGrayLadder_eq_ucryGate m hm φ

/-- Repair for Algorithm 1 (`alg:ucry_gray_ladder`): appending the closing `CNOT(q_{1+m} → q_1)`
gate produces `ucryGrayLadderCircuit m hm φ`, whose temporal matrix product equals `ucryGate φ`
using `2 ^ m` `RY` gates and `2 ^ m` `CNOT` gates. -/
theorem repaired_ucry_gray_ladder_circuit (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    ((ucryGrayLadderCircuit m hm φ).reverse.map NativeGate.toMatrix).prod = ucryGate φ ∧
      (ucryGrayLadderCircuit m hm φ).countP NativeGate.isRy = 2 ^ m ∧
      (ucryGrayLadderCircuit m hm φ).countP NativeGate.isCnot = 2 ^ m :=
  ⟨ucryGrayLadderCircuit_prod_eq_ucryGate m hm φ,
    (ucryGrayLadderCircuit_gateCounts m hm φ).1,
    (ucryGrayLadderCircuit_gateCounts m hm φ).2.1⟩

end GrayLadderErratum

end Papers.arxiv_2601_17930
