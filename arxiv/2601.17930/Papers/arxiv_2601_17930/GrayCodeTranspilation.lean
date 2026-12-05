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

public import Papers.arxiv_2601_17930.GroverRudolph

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Uniformly Controlled Rotations and Ancilla-Free Gray-Code Ladder Transpilation

Formalization of Section 6.2 (`subsec:transpilation_compilation`), Example 6.1 (`ex:graycode_m3`),
Proposition 6.2 (`prop:ucr_gray_ladder`), Remark 6.3 (`rem:compile_stage`), and Algorithm 1
(`alg:ucry_gray_ladder`) of Falco, Falco-Pomares, and Matthies, *A Rigorous and Self-Contained
Proof of the Grover-Rudolph State Preparation Algorithm* (`arXiv:2601.17930v2`).

## Main declarations

- **Uniformly controlled $y$-rotations & stage identification**: `ucryGate`, `ucryGate_eq_branchOp`,
  `ucryGate_mem_unitaryGroup`, `grActiveStageUnitary_eq_ucryGate`,
  `grStageUnitary_eq_activeEmbed_ucryGate`.
- **Binary-reflected Gray code**: `grayCode`, `grayCodeNat`, `grayMap`, `grayInv`,
  `grayCodeEquiv`, `grayFlipMask`, `grayFlipIdx`, `grayFlipIndex`,
  `grayCode_succ_eq_add_single`, `grayFlipMask_eq_two_pow`, `sum_single_grayFlipIdx_eq_grayCode`,
  `grayCode_last`, and `grayCode_m3_example` (`ex:graycode_m3`).
- **Walsh--Hadamard transform**: `bitDot`, `walshHadamard`, `sum_neg_one_bitDot`,
  `walshHadamard_inv`, `sum_grayCode_walshHadamard`.
- **Gray-code ladder decomposition & Algorithm 1**: `ucryGrayLadderRaw`, `ucryGrayLadderRaw_eq`,
  `ucryGrayLadder`, `ucryGrayLadder_eq_ucryGate` (`prop:ucr_gray_ladder`), `ucryGrayLadderCircuit`,
  `ucryGrayLadderCircuit_prod_eq_ucryGate`, `ucryGrayLadderCircuit_gateCounts`
  (`alg:ucry_gray_ladder`), `grStageUnitary_eq_activeEmbed_ucryGrayLadder`, and
  `grStageUnitary_eq_activeEmbed_ucryGrayLadderCircuit` (`rem:compile_stage`).

## Source correspondence

- `arXiv:2601.17930v2`, Section 6.2 & Algorithm 1:
  - `ucryGate` and stage-as-$\mathrm{UCRY}$ identification: Eq. (6.2), `ucryGate`,
    `grActiveStageUnitary_eq_ucryGate`, `grStageUnitary_eq_activeEmbed_ucryGate`.
  - Binary-reflected Gray code & Example 6.1 (`ex:graycode_m3`): `grayCode`, `grayCodeNat`,
    `grayCodeEquiv`, `grayFlipMask`, `grayFlipIdx`, `grayFlipIndex`, `grayCode_m3_example`.
  - Walsh--Hadamard angle transform & Proposition 6.2 (`prop:ucr_gray_ladder`):
    `walshHadamard`, `walshHadamard_inv`, `ucryGrayLadderRaw_eq`, `ucryGrayLadder_eq_ucryGate`.
  - Remark 6.3 (`rem:compile_stage`) & Algorithm 1 (`alg:ucry_gray_ladder`):
    `ucryGrayLadderCircuit`, `ucryGrayLadderCircuit_prod_eq_ucryGate`,
    `ucryGrayLadderCircuit_gateCounts`, `grStageUnitary_eq_activeEmbed_ucryGrayLadderCircuit`.

## Formalization Notes

- Proposition 6.2 (`prop:ucr_gray_ladder`, Eq. (6.4)) and Algorithm 1 (`alg:ucry_gray_ladder`):
  along the open Gray path $\mathbf{g}_0, \dots, \mathbf{g}_{2^m-1}$, the cumulative toggle parity
  before step $k$ is $S_k(\mathbf{u}) = \langle \mathbf{u}, \mathbf{g}_k \rangle$ (not
  $S_{k-1}(\mathbf{u})$), and the most-significant control bit $u_m$ flips once (an odd number
  of times), leaving a trailing $\mathrm{CNOT}(q_{1+m} \to q_1)$ factor in the $(2^m - 1)$-CNOT
  ladder (`ucryGrayLadderRaw_eq`); appending that single closing $\mathrm{CNOT}(q_{1+m} \to q_1)$
  (`ucryGrayLadder_eq_ucryGate`, using $2^m$ $\mathrm{RY}$ gates and $2^m$ $\mathrm{CNOT}$ gates)
  recovers $\mathrm{UCRY}(\bm{\phi})$ for every $m \ge 1$.
-/

@[expose] public section

open scoped BigOperators Function Matrix

namespace Papers.arxiv_2601_17930

/-! ### 1. Uniformly Controlled `RY` Gate and Stage-as-`UCRY` Identification -/

section UniformlyControlledRY

/-- Uniformly controlled single-qubit $y$-rotation
$\mathrm{UCRY}(\bm{\phi}) := \prod_{w \in \mathbb{Z}_2^m}
\mathrm{CC}_w^{(1)}(\mathrm{RY}(\phi_w)) \in \mathrm{U}(2^{m+1})$ acting on target qubit `0`
conditioned on control qubits `1, ..., m`. -/
noncomputable def ucryGate {m : ℕ} (φ : (Fin m → Fin 2) → ℝ) : QubitMatrix (m + 1) :=
  Finset.univ.noncommProd
    (fun w : Fin m → Fin 2 ↦ controlledGate (0 : Fin (m + 1)) w (ryMat (φ w)))
    (pairwise_commute_controlledGate (0 : Fin (m + 1)) (fun w ↦ ryMat (φ w)) Finset.univ)

/-- Definitional expansion of `ucryGate`. -/
theorem ucryGate_def {m : ℕ} (φ : (Fin m → Fin 2) → ℝ) :
    ucryGate φ =
      Finset.univ.noncommProd
        (fun w : Fin m → Fin 2 ↦ controlledGate (0 : Fin (m + 1)) w (ryMat (φ w)))
        (pairwise_commute_controlledGate (0 : Fin (m + 1)) (fun w ↦ ryMat (φ w)) Finset.univ) :=
  rfl

/-- Branch-diagonal characterization of `ucryGate φ`. -/
theorem ucryGate_eq_branchOp {m : ℕ} (φ : (Fin m → Fin 2) → ℝ) :
    ucryGate φ = branchOp (fun w : Fin m → Fin 2 ↦ ryMat (φ w)) :=
  univ_prod_controlledGate_zero_eq_branchOp (fun w ↦ ryMat (φ w))
    (pairwise_commute_controlledGate (0 : Fin (m + 1)) (fun w ↦ ryMat (φ w)) Finset.univ)

/-- Every `ucryGate φ` is unitary in $\mathrm{U}(2^{m+1})$. -/
theorem ucryGate_mem_unitaryGroup {m : ℕ} (φ : (Fin m → Fin 2) → ℝ) :
    ucryGate φ ∈ Matrix.unitaryGroup (Fin (m + 1) → Fin 2) ℂ :=
  univ_prod_controlledGate_mem_unitaryGroup (0 : Fin (m + 1)) (fun w ↦ ryMat (φ w))
    (pairwise_commute_controlledGate (0 : Fin (m + 1)) (fun w ↦ ryMat (φ w)) Finset.univ)
    (fun w ↦ ryMat_mem_unitaryGroup (φ w))

/-- Every Grover--Rudolph active stage unitary `grActiveStageUnitary ϱ (m + 1)` equals
`ucryGate (fun w ↦ 2 * grAngle ϱ w)`. -/
theorem grActiveStageUnitary_eq_ucryGate (ϱ : ℝ → ℝ) (m : ℕ) :
    grActiveStageUnitary ϱ (m + 1) =
      ucryGate (fun w : Fin m → Fin 2 ↦ 2 * grAngle ϱ w) := by
  rw [grActiveStageUnitary_eq_branchOp, ucryGate_eq_branchOp]
  refine congrArg branchOp (funext fun w ↦ rotMat_eq_ryMat (grAngle ϱ w))

/-- Full-register Grover--Rudolph stage unitary `grStageUnitary ϱ n (m + 1) hj` as an active
embedding of `ucryGate`. -/
theorem grStageUnitary_eq_activeEmbed_ucryGate (ϱ : ℝ → ℝ) (n m : ℕ) (hj : m + 1 ≤ n) :
    grStageUnitary ϱ n (m + 1) hj =
      activeEmbed n (m + 1) hj (ucryGate (fun w : Fin m → Fin 2 ↦ 2 * grAngle ϱ w)) := by
  rw [grStageUnitary_def, grActiveStageUnitary_eq_ucryGate]

end UniformlyControlledRY

/-! ### 2. Binary-Reflected Gray Code, Bijection, and Single-Bit Flips -/

section GrayCode

/-- Standard binary-reflected Gray code word
$\mathbf{g}_k := b_m(k) \oplus b_m(\lfloor k / 2 \rfloor) \in
\mathrm{Fin}\,m \to \mathrm{Fin}\,2$. -/
def grayCode (m k : ℕ) : Fin m → Fin 2 :=
  natToBits m k + natToBits m (k / 2)

/-- Definitional expansion of `grayCode`. -/
theorem grayCode_def (m k : ℕ) :
    grayCode m k = natToBits m k + natToBits m (k / 2) := rfl

/-- Coordinate evaluation of `grayCode m k`. -/
@[simp, grind =]
theorem grayCode_apply (m k : ℕ) (i : Fin m) :
    grayCode m k i = natToBits m k i + natToBits m (k / 2) i := rfl

/-- At `k = 0`, `grayCode m 0` is the all-zeros word. -/
@[simp]
theorem grayCode_zero (m : ℕ) : grayCode m 0 = 0 := by
  ext i
  simp

/-- Little-endian integer value $\gamma(k) := b_m^{-1}(\mathbf{g}_k)$ of the $k$-th Gray code
word. -/
def grayCodeNat (m k : ℕ) : ℕ :=
  bitsToNat (grayCode m k)

/-- Definitional expansion of `grayCodeNat`. -/
theorem grayCodeNat_def (m k : ℕ) : grayCodeNat m k = bitsToNat (grayCode m k) := rfl

/-- At `k = 0`, `grayCodeNat m 0 = 0`. -/
@[simp]
theorem grayCodeNat_zero (m : ℕ) : grayCodeNat m 0 = 0 := by
  simp [grayCodeNat_def]

/-- Every Gray code integer `grayCodeNat m k` is strictly less than `2 ^ m`. -/
theorem grayCodeNat_lt (m k : ℕ) : grayCodeNat m k < 2 ^ m :=
  bitsToNat_lt (grayCode m k)

/-- Linear Gray-code map on `Fin m → Fin 2` sending `b` to `i ↦ b i + b (i + 1)`
(with `b m = 0`). -/
def grayMap (m : ℕ) (b : Fin m → Fin 2) : Fin m → Fin 2 :=
  fun i ↦ b i + if h : i.1 + 1 < m then b ⟨i.1 + 1, h⟩ else 0

/-- Suffix-sum inverse of `grayMap m` sending a Gray word `g` to `i ↦ ∑ s ≥ i, g s`. -/
def grayInv (m : ℕ) (g : Fin m → Fin 2) : Fin m → Fin 2 :=
  fun i ↦ ∑ s : Fin m, if i ≤ s then g s else 0

private theorem fin2_add_self (x : Fin 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem fin2_add_cancel_right (a x : Fin 2) : (a + x) + x = a := by
  rw [add_assoc, fin2_add_self, add_zero]

private theorem grayCode_eq_grayMap {m k : ℕ} (hk : k < 2 ^ m) :
    grayCode m k = grayMap m (natToBits m k) := by
  funext i
  rw [grayCode_apply, grayMap]
  congr 1
  by_cases h : i.1 + 1 < m
  · rw [dite_eq_left h]
    ext
    simp only [natToBits_apply, Nat.div_div_eq_div_mul]
    rw [← pow_succ']
  · rw [dite_eq_right h]
    have hm : m ≤ i.1 + 1 := by omega
    have hpow : 2 ^ m ≤ 2 ^ (i.1 + 1) := Nat.pow_le_pow_right (by decide) hm
    have hdiv : (k / 2) / 2 ^ i.1 = 0 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hk hpow)
    ext
    simp [natToBits_apply, hdiv]

/-- `grayInv m` is a right inverse to `grayMap m`. -/
theorem grayMap_grayInv (m : ℕ) (g : Fin m → Fin 2) : grayMap m (grayInv m g) = g := by
  funext i
  rw [grayMap]
  by_cases h : i.1 + 1 < m
  · rw [dite_eq_left h]
    let i' : Fin m := ⟨i.1 + 1, h⟩
    have hsplit : grayInv m g i = g i + grayInv m g i' := by
      rw [grayInv, grayInv,
        ← Finset.add_sum_erase Finset.univ (fun s : Fin m ↦ if i ≤ s then g s else 0)
          (Finset.mem_univ i),
        ite_eq_left le_rfl]
      congr 1
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext s
      have hne : (s ≠ i) ↔ s.1 ≠ i.1 :=
        ⟨fun h1 h2 ↦ h1 (Fin.ext h2), fun h1 h2 ↦ h1 (congrArg Fin.val h2)⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, i',
        Fin.le_def, hne]
      omega
    rw [hsplit]
    exact fin2_add_cancel_right (g i) (grayInv m g i')
  · rw [dite_eq_right h, add_zero, grayInv]
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left le_rfl
    · intro s _ hs
      have hnot : ¬ (i ≤ s) := by
        intro hle
        have hs_ne : s.1 ≠ i.1 := fun h' ↦ hs (Fin.ext h')
        have h1 : i.1 ≤ s.1 := hle
        have h2 : s.1 < m := s.isLt
        have h3 : m ≤ i.1 + 1 := by omega
        omega
      exact ite_eq_right hnot
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))

/-- `grayInv m` is a left inverse to `grayMap m`. -/
theorem grayInv_grayMap (m : ℕ) (b : Fin m → Fin 2) : grayInv m (grayMap m b) = b := by
  have hsurj : Function.Surjective (grayMap m) := fun g ↦ ⟨grayInv m g, grayMap_grayInv m g⟩
  have hinj : Function.Injective (grayMap m) := Finite.injective_iff_surjective.mpr hsurj
  exact hinj (grayMap_grayInv m (grayMap m b))

/-- Canonical bijection `Fin (2 ^ m) ≃ (Fin m → Fin 2)` induced by the binary-reflected Gray
code `k ↦ grayCode m k`. -/
def grayCodeEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Fin 2) where
  toFun k := grayCode m k.1
  invFun g := ⟨bitsToNat (grayInv m g), bitsToNat_lt (grayInv m g)⟩
  left_inv k := Fin.ext (by
    dsimp
    rw [grayCode_eq_grayMap k.isLt, grayInv_grayMap, bitsToNat_natToBits k.isLt])
  right_inv g := by
    dsimp
    rw [grayCode_eq_grayMap (bitsToNat_lt (grayInv m g)), natToBits_bitsToNat, grayMap_grayInv]

/-- Definitional evaluation of `grayCodeEquiv m`. -/
@[simp, grind =]
theorem grayCodeEquiv_apply (m : ℕ) (k : Fin (2 ^ m)) :
    grayCodeEquiv m k = grayCode m k.1 := rfl

/-- Integer XOR flip mask $d_k := \gamma(k) \oplus \gamma(k - 1)$. -/
def grayFlipMask (m k : ℕ) : ℕ :=
  grayCodeNat m k ^^^ grayCodeNat m (k - 1)

/-- Definitional expansion of `grayFlipMask`. -/
theorem grayFlipMask_def (m k : ℕ) :
    grayFlipMask m k = grayCodeNat m k ^^^ grayCodeNat m (k - 1) := rfl

/-- Zero-based control bit index $j(k) - 1 \in \mathrm{Fin}\,m$ that flips between
$\mathbf{g}_{k-1}$ and $\mathbf{g}_k$. -/
def grayFlipIdx (m k : ℕ) (hm : 0 < m := by omega) : Fin m :=
  ⟨min (Nat.log2 (grayFlipMask m k)) (m - 1), by omega⟩

/-- One-based control bit position $j(k) \in \{1, \dots, m\}$ that flips between
$\mathbf{g}_{k-1}$ and $\mathbf{g}_k$. -/
def grayFlipIndex (m k : ℕ) (hm : 0 < m := by omega) : ℕ :=
  (grayFlipIdx m k hm).1 + 1

private theorem natToBits_two_pow_mul_odd_lt {v q s : ℕ} (hsv : s < v) :
    ((2 ^ v * (2 * q + 1)) / 2 ^ s) % 2 = 0 ∧
      (((2 ^ v * (2 * q + 1) - 1) / 2 ^ s) % 2 = 1) := by
  have hvs : 1 ≤ v - s := by omega
  have hv_split : 2 ^ v = 2 ^ s * 2 ^ (v - s) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hsv)]
  have hpow_s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hpow_vs : 2 ≤ 2 ^ (v - s) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (v - s) := Nat.pow_le_pow_right (by decide) hvs
    simpa using h1
  have hmul_pos : 1 ≤ 2 ^ (v - s) * (2 * q + 1) := by nlinarith
  constructor
  · have hdiv : (2 ^ v * (2 * q + 1)) / 2 ^ s = 2 ^ (v - s) * (2 * q + 1) := by
      rw [hv_split, mul_assoc, Nat.mul_div_right _ (by positivity)]
    rw [hdiv]
    have hpow_vs_even : 2 ^ (v - s) = 2 * 2 ^ (v - s - 1) := by
      conv_lhs => rw [show v - s = (v - s - 1) + 1 by omega, pow_succ']
    rw [hpow_vs_even, mul_assoc]
    omega
  · have hsub : 2 ^ v * (2 * q + 1) - 1 =
        2 ^ s * (2 ^ (v - s) * (2 * q + 1) - 1) + (2 ^ s - 1) := by
      have hmul : 2 ^ s * (2 ^ (v - s) * (2 * q + 1) - 1) =
          2 ^ s * (2 ^ (v - s) * (2 * q + 1)) - 2 ^ s := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle1 : 2 ^ s ≤ 2 ^ s * (2 ^ (v - s) * (2 * q + 1)) :=
        Nat.le_mul_of_pos_right _ hmul_pos
      have hprod_eq : 2 ^ s * (2 ^ (v - s) * (2 * q + 1)) = 2 ^ v * (2 * q + 1) := by
        rw [← mul_assoc, ← hv_split]
      omega
    have hrem : 2 ^ s - 1 < 2 ^ s := Nat.sub_lt (by positivity) (by decide)
    have hdiv : (2 ^ v * (2 * q + 1) - 1) / 2 ^ s = 2 ^ (v - s) * (2 * q + 1) - 1 := by
      rw [hsub, add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem,
        zero_add]
    rw [hdiv]
    have hpow_vs_even : 2 ^ (v - s) = 2 * 2 ^ (v - s - 1) := by
      conv_lhs => rw [show v - s = (v - s - 1) + 1 by omega, pow_succ']
    have hpow_sub_pos : 1 ≤ 2 ^ (v - s - 1) := Nat.one_le_two_pow
    have hhalf_pos : 1 ≤ 2 ^ (v - s - 1) * (2 * q + 1) := by nlinarith
    rw [hpow_vs_even, mul_assoc]
    omega

private theorem natToBits_two_pow_mul_odd_eq (v q : ℕ) :
    ((2 ^ v * (2 * q + 1)) / 2 ^ v) % 2 = 1 ∧
      (((2 ^ v * (2 * q + 1) - 1) / 2 ^ v) % 2 = 0) := by
  have hpow_v : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  constructor
  · rw [Nat.mul_div_right _ (by positivity)]
    omega
  · have hsub : 2 ^ v * (2 * q + 1) - 1 = 2 ^ v * (2 * q) + (2 ^ v - 1) := by
      have hexp : 2 ^ v * (2 * q + 1) = 2 ^ v * (2 * q) + 2 ^ v := by ring
      omega
    have hrem : 2 ^ v - 1 < 2 ^ v := Nat.sub_lt (by positivity) (by decide)
    have hdiv : (2 ^ v * (2 * q + 1) - 1) / 2 ^ v = 2 * q := by
      rw [hsub, add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem,
        zero_add]
    rw [hdiv]
    omega

private theorem natToBits_two_pow_mul_odd_gt {v q s : ℕ} (hvs : v < s) :
    ((2 ^ v * (2 * q + 1)) / 2 ^ s) % 2 =
      (((2 ^ v * (2 * q + 1) - 1) / 2 ^ s) % 2) := by
  have hpow_v : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  have hpow_v1 : 2 ^ v < 2 ^ (v + 1) := by
    rw [pow_succ']
    omega
  have hs_split : 2 ^ s = 2 ^ (v + 1) * 2 ^ (s - (v + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have h1 : (2 ^ v * (2 * q + 1)) / 2 ^ (v + 1) = q := by
    have hexp : 2 ^ v * (2 * q + 1) = 2 ^ v + 2 ^ (v + 1) * q := by
      rw [pow_succ']
      ring
    rw [hexp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hpow_v1, zero_add]
  have h2 : (2 ^ v * (2 * q + 1) - 1) / 2 ^ (v + 1) = q := by
    have hexp : 2 ^ v * (2 * q + 1) - 1 = (2 ^ v - 1) + 2 ^ (v + 1) * q := by
      have hexp0 : 2 ^ v * (2 * q + 1) = 2 ^ v + 2 ^ (v + 1) * q := by
        rw [pow_succ']
        ring
      omega
    have hlt : 2 ^ v - 1 < 2 ^ (v + 1) := by omega
    rw [hexp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  rw [hs_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1, h2]

private theorem testBit_bitsToNat {m : ℕ} (z : Fin m → Fin 2) (i : ℕ) :
    (bitsToNat z).testBit i = if h : i < m then decide (z ⟨i, h⟩ = 1) else false := by
  induction m generalizing i with
  | zero =>
    simp [bitsToNat_fin_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail z, bitsToNat_cons]
    cases i with
    | zero =>
      rw [dite_eq_left (Nat.zero_lt_succ m), Nat.testBit_zero]
      have hmod : ((z 0).val + 2 * bitsToNat (Fin.tail z)) % 2 = (z 0).val := by
        have hlt : (z 0).val < 2 := (z 0).isLt
        omega
      rw [hmod]
      have hz0 : z 0 = 0 ∨ z 0 = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
      rcases hz0 with hz0 | hz0 <;> simp [hz0]
    | succ i =>
      rw [Nat.testBit_succ]
      have hdiv : ((z 0).val + 2 * bitsToNat (Fin.tail z)) / 2 = bitsToNat (Fin.tail z) := by
        have hlt : (z 0).val < 2 := (z 0).isLt
        omega
      rw [hdiv, ih (Fin.tail z) i]
      by_cases hi : i < m
      · rw [dite_eq_left hi, dite_eq_left (Nat.succ_lt_succ hi)]
        rfl
      · rw [dite_eq_right hi, dite_eq_right (by omega)]

private theorem bitsToNat_add_single_xor {m : ℕ} (g : Fin m → Fin 2) (v : Fin m) :
    bitsToNat (g + Pi.single v 1) ^^^ bitsToNat g = 2 ^ v.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_bitsToNat, testBit_bitsToNat, Nat.testBit_two_pow]
  by_cases hi : i < m
  · rw [dite_eq_left hi, dite_eq_left hi, Pi.add_apply]
    by_cases hiv : i = v.1
    · have hv_eq : (⟨i, hi⟩ : Fin m) = v := Fin.ext hiv
      rw [hv_eq, Pi.single_eq_same]
      have hgv : g v = 0 ∨ g v = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
      rcases hgv with h0 | h1
      · simp [h0, hiv.symm]
      · simp [h1, hiv.symm]
    · have hv_ne : (⟨i, hi⟩ : Fin m) ≠ v := fun h ↦ hiv (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hv_ne, add_zero]
      have hiv' : v.1 ≠ i := Ne.symm hiv
      simp [hiv']
  · rw [dite_eq_right hi, dite_eq_right hi]
    have hiv' : v.1 ≠ i := fun h ↦ hi (h ▸ v.isLt)
    simp [hiv']

private theorem grayCode_step_exists {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m) :
    ∃ v : Fin m, grayCode m k = grayCode m (k - 1) + Pi.single v 1 := by
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨v₀, m', hm'_odd, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd hk_ne
  obtain ⟨q, rfl⟩ := hm'_odd
  have hv_lt : v₀ < m := by
    have hle : 2 ^ v₀ ≤ k := by
      rw [hk_eq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hpow_lt : 2 ^ v₀ < 2 ^ m := lt_of_le_of_lt hle hk2
    exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow_lt
  let v : Fin m := ⟨v₀, hv_lt⟩
  refine ⟨v, funext fun i ↦ ?_⟩
  rw [Pi.add_apply, grayCode_apply, grayCode_apply]
  have hbit_k : ∀ s : ℕ,
      (⟨(k / 2 ^ s) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        if s < v₀ then 0
        else if s = v₀ then 1
        else ⟨((2 ^ v₀ * (2 * q + 1)) / 2 ^ s) % 2, Nat.mod_lt _ (by decide)⟩ := by
    intro s
    rw [hk_eq]
    rcases lt_trichotomy s v₀ with hsv | hsv_eq | hvs
    · rw [ite_eq_left hsv]
      exact Fin.ext (natToBits_two_pow_mul_odd_lt hsv).1
    · subst hsv_eq
      rw [ite_eq_right (lt_irrefl s), ite_eq_left rfl]
      exact Fin.ext (natToBits_two_pow_mul_odd_eq s q).1
    · rw [ite_eq_right (not_lt_of_gt hvs), ite_eq_right (ne_of_gt hvs)]
  have hbit_km1 : ∀ s : ℕ,
      (⟨((k - 1) / 2 ^ s) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        if s < v₀ then 1
        else if s = v₀ then 0
        else ⟨((2 ^ v₀ * (2 * q + 1)) / 2 ^ s) % 2, Nat.mod_lt _ (by decide)⟩ := by
    intro s
    rw [hk_eq]
    rcases lt_trichotomy s v₀ with hsv | hsv_eq | hvs
    · rw [ite_eq_left hsv]
      exact Fin.ext (natToBits_two_pow_mul_odd_lt hsv).2
    · subst hsv_eq
      rw [ite_eq_right (lt_irrefl s), ite_eq_left rfl]
      exact Fin.ext (natToBits_two_pow_mul_odd_eq s q).2
    · rw [ite_eq_right (not_lt_of_gt hvs), ite_eq_right (ne_of_gt hvs)]
      exact Fin.ext (natToBits_two_pow_mul_odd_gt hvs).symm
  have hk_i : natToBits m k i = ⟨(k / 2 ^ i.1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
  have hk_i1 : natToBits m (k / 2) i =
      ⟨(k / 2 ^ (i.1 + 1)) % 2, Nat.mod_lt _ (by decide)⟩ := by
    ext; simp [natToBits_apply, Nat.div_div_eq_div_mul, ← pow_succ']
  have hkm1_i : natToBits m (k - 1) i =
      ⟨((k - 1) / 2 ^ i.1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
  have hkm1_i1 : natToBits m ((k - 1) / 2) i =
      ⟨((k - 1) / 2 ^ (i.1 + 1)) % 2, Nat.mod_lt _ (by decide)⟩ := by
    ext; simp [natToBits_apply, Nat.div_div_eq_div_mul, ← pow_succ']
  rw [hk_i, hk_i1, hkm1_i, hkm1_i1, hbit_k i.1, hbit_k (i.1 + 1),
    hbit_km1 i.1, hbit_km1 (i.1 + 1)]
  rcases lt_trichotomy i.1 v₀ with hiv | hiv | hvi
  · have hiv_ne : i ≠ v := fun h ↦ absurd (congrArg Fin.val h) (ne_of_lt hiv)
    rw [Pi.single_eq_of_ne hiv_ne, add_zero, ite_eq_left hiv, ite_eq_left hiv]
    rcases eq_or_ne (i.1 + 1) v₀ with heq | hne
    · rw [ite_eq_right (by omega), ite_eq_left heq,
        ite_eq_right (by omega), ite_eq_left heq]
      decide
    · have hlt1 : i.1 + 1 < v₀ := by omega
      rw [ite_eq_left hlt1, ite_eq_left hlt1]
      decide
  · have hiv_eq : i = v := Fin.ext hiv
    have hpi : Pi.single (M := fun _ : Fin m ↦ Fin 2) v 1 i = 1 := by
      rw [← hiv_eq, Pi.single_eq_same]
    rw [hpi]
    simp only [hiv]
    have hlt1 : ¬ (v₀ < v₀) := lt_irrefl v₀
    have hlt2 : ¬ (v₀ + 1 < v₀) := by omega
    have hne2 : v₀ + 1 ≠ v₀ := by omega
    simp only [hlt1, hlt2, hne2, ↓reduceIte]
    ext
    simp [Fin.add_def]
    omega
  · have hiv_ne : i ≠ v := fun h ↦ absurd (congrArg Fin.val h) (ne_of_gt hvi)
    rw [Pi.single_eq_of_ne hiv_ne, add_zero]
    have h1 : ¬ (i.1 < v₀) := by omega
    have h2 : i.1 ≠ v₀ := by omega
    have h3 : ¬ (i.1 + 1 < v₀) := by omega
    have h4 : i.1 + 1 ≠ v₀ := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]

/-- Single-bit flip theorem for `grayCode`: for every `1 ≤ k < 2 ^ m`, `grayCode m k` differs
from `grayCode m (k - 1)` solely at `grayFlipIdx m k hm`. -/
theorem grayCode_succ_eq_add_single {m k : ℕ} (hm : 0 < m) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m) :
    grayCode m k = grayCode m (k - 1) + Pi.single (grayFlipIdx m k hm) 1 := by
  obtain ⟨v, hv⟩ := grayCode_step_exists hk1 hk2
  have hmask : grayFlipMask m k = 2 ^ v.1 := by
    rw [grayFlipMask_def, grayCodeNat_def, grayCodeNat_def, hv]
    exact bitsToNat_add_single_xor (grayCode m (k - 1)) v
  have hidx : grayFlipIdx m k hm = v := by
    ext
    simp only [grayFlipIdx]
    rw [hmask, Nat.log2_two_pow]
    exact Nat.min_eq_left (by omega)
  rw [hidx]
  exact hv

/-- For every `1 ≤ k < 2 ^ m`, the XOR flip mask `grayFlipMask m k` is the power of two
`2 ^ (grayFlipIdx m k hm).1`. -/
theorem grayFlipMask_eq_two_pow {m k : ℕ} (hm : 0 < m) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m) :
    grayFlipMask m k = 2 ^ (grayFlipIdx m k hm).1 := by
  rw [grayFlipMask_def, grayCodeNat_def, grayCodeNat_def, grayCode_succ_eq_add_single hm hk1 hk2]
  exact bitsToNat_add_single_xor (grayCode m (k - 1)) (grayFlipIdx m k hm)

/-- The 1-based flip index `grayFlipIndex m k hm` always lies in `{1, ..., m}`. -/
theorem grayFlipIndex_mem_Icc (m k : ℕ) (hm : 0 < m) :
    grayFlipIndex m k hm ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc, grayFlipIndex]
  exact ⟨by omega, by omega⟩

/-- Cumulative XOR telescoping along the Gray code:
$\sum_{\ell=1}^K \mathbf{e}_{j(\ell)-1} = \mathbf{g}_K$ for every $0 \le K < 2^m$. -/
theorem sum_single_grayFlipIdx_eq_grayCode {m K : ℕ} (hm : 0 < m) (hK : K < 2 ^ m) :
    (∑ ℓ ∈ Finset.Icc 1 K, Pi.single (grayFlipIdx m ℓ hm) (1 : Fin 2)) = grayCode m K := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    exact (grayCode_succ_eq_add_single hm (by omega) hK).symm

/-- Terminal Gray code word: at $k = 2^m - 1$, $\mathbf{g}_{2^m - 1}$ is the weight-1 vector
with a single `1` in the most-significant coordinate `⟨m - 1, _⟩`. -/
theorem grayCode_last (m : ℕ) (hm : 0 < m) :
    grayCode m (2 ^ m - 1) = Pi.single ⟨m - 1, by omega⟩ (1 : Fin 2) := by
  funext i
  rw [grayCode_apply]
  have h1 : (natToBits m (2 ^ m - 1) i).val = 1 := by
    rw [natToBits_apply]
    have hsplit : 2 ^ m - 1 = 2 ^ i.1 * (2 ^ (m - i.1) - 1) + (2 ^ i.1 - 1) := by
      have h1' : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
      have h2' : 1 ≤ 2 ^ (m - i.1) := Nat.one_le_two_pow
      have hexp : 2 ^ i.1 * 2 ^ (m - i.1) = 2 ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.isLt)]
      have hmul : 2 ^ i.1 * (2 ^ (m - i.1) - 1) = 2 ^ m - 2 ^ i.1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, hexp]
      have hle : 2 ^ i.1 ≤ 2 ^ m := by nlinarith
      omega
    have hrem : 2 ^ i.1 - 1 < 2 ^ i.1 := Nat.sub_lt (by positivity) (by decide)
    have hdiv : (2 ^ m - 1) / 2 ^ i.1 = 2 ^ (m - i.1) - 1 := by
      rw [hsplit, add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem,
        zero_add]
    rw [hdiv]
    have hmi : 1 ≤ m - i.1 := by omega
    have heven : 2 ^ (m - i.1) = 2 * 2 ^ (m - i.1 - 1) := by
      conv_lhs => rw [show m - i.1 = (m - i.1 - 1) + 1 by omega, pow_succ']
    have hpos : 2 ≤ 2 ^ (m - i.1) := by
      have hp : 2 ^ 1 ≤ 2 ^ (m - i.1) := Nat.pow_le_pow_right (by decide) hmi
      simpa using hp
    omega
  have hb1 : natToBits m (2 ^ m - 1) i = 1 := Fin.ext h1
  rw [hb1]
  by_cases him : i.1 = m - 1
  · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext him
    rw [hieq, Pi.single_eq_same]
    have hdiv0 : ((2 ^ m - 1) / 2) / 2 ^ (m - 1) = 0 := by
      rw [Nat.div_div_eq_div_mul]
      have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [h2m]
      exact Nat.div_eq_of_lt (Nat.sub_lt (by positivity) (by decide))
    have hb2 : natToBits m ((2 ^ m - 1) / 2) ⟨m - 1, by omega⟩ = 0 := by
      ext; simp [natToBits_apply, hdiv0]
    rw [hb2, add_zero]
  · have hine : i ≠ ⟨m - 1, by omega⟩ := fun h ↦ him (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hine]
    have h2 : (natToBits m ((2 ^ m - 1) / 2) i).val = 1 := by
      rw [natToBits_apply, Nat.div_div_eq_div_mul, ← pow_succ']
      have hi1 : i.1 + 1 < m := by omega
      have hsplit : 2 ^ m - 1 = 2 ^ (i.1 + 1) * (2 ^ (m - (i.1 + 1)) - 1) +
          (2 ^ (i.1 + 1) - 1) := by
        have h1' : 1 ≤ 2 ^ (i.1 + 1) := Nat.one_le_two_pow
        have h2' : 1 ≤ 2 ^ (m - (i.1 + 1)) := Nat.one_le_two_pow
        have hexp : 2 ^ (i.1 + 1) * 2 ^ (m - (i.1 + 1)) = 2 ^ m := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi1)]
        have hmul : 2 ^ (i.1 + 1) * (2 ^ (m - (i.1 + 1)) - 1) = 2 ^ m - 2 ^ (i.1 + 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, hexp]
        have hle : 2 ^ (i.1 + 1) ≤ 2 ^ m := by nlinarith
        omega
      have hrem : 2 ^ (i.1 + 1) - 1 < 2 ^ (i.1 + 1) := Nat.sub_lt (by positivity) (by decide)
      have hdiv : (2 ^ m - 1) / 2 ^ (i.1 + 1) = 2 ^ (m - (i.1 + 1)) - 1 := by
        rw [hsplit, add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem,
          zero_add]
      rw [hdiv]
      have heven : 2 ^ (m - (i.1 + 1)) = 2 * 2 ^ (m - (i.1 + 1) - 1) := by
        conv_lhs => rw [show m - (i.1 + 1) = (m - (i.1 + 1) - 1) + 1 by omega, pow_succ']
      have hpos : 2 ≤ 2 ^ (m - (i.1 + 1)) := by
        have hp : 2 ^ 1 ≤ 2 ^ (m - (i.1 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using hp
      omega
    have hb2 : natToBits m ((2 ^ m - 1) / 2) i = 1 := Fin.ext h2
    rw [hb2]
    decide

/-- Example 6.1 (`ex:graycode_m3`): explicit `m = 3` Gray-code integer sequence
`γ = (0, 1, 3, 2, 6, 7, 5, 4)`, flip masks `(d_1, ..., d_7) = (1, 2, 1, 4, 1, 2, 1)`, and
1-based flip bit positions `(j(1), ..., j(7)) = (1, 2, 1, 3, 1, 2, 1)`. -/
theorem grayCode_m3_example :
    (List.range 8).map (grayCodeNat 3) = [0, 1, 3, 2, 6, 7, 5, 4] ∧
      ((List.range 7).map (fun i ↦ grayFlipMask 3 (i + 1))) = [1, 2, 1, 4, 1, 2, 1] ∧
      ((List.range 7).map (fun i ↦ grayFlipIndex 3 (i + 1) (by decide))) =
        [1, 2, 1, 3, 1, 2, 1] := by
  decide

end GrayCode

/-! ### 3. Walsh--Hadamard Transform and Character Orthogonality on `Fin m → Fin 2` -/

section WalshHadamard

/-- $\mathbb{Z}_2$-valued dot product
$\langle u, v \rangle := \sum_{r=0}^{m-1} u_r v_r \in \mathrm{Fin}\,2$ on bitstrings
`Fin m → Fin 2`. -/
def bitDot {m : ℕ} (u v : Fin m → Fin 2) : Fin 2 :=
  ∑ r : Fin m, u r * v r

/-- Definitional expansion of `bitDot`. -/
theorem bitDot_def {m : ℕ} (u v : Fin m → Fin 2) :
    bitDot u v = ∑ r : Fin m, u r * v r := rfl

/-- `bitDot` with `0` on the left vanishes. -/
@[simp]
theorem bitDot_zero_left {m : ℕ} (v : Fin m → Fin 2) : bitDot (0 : Fin m → Fin 2) v = 0 := by
  simp [bitDot_def]

/-- `bitDot` with `0` on the right vanishes. -/
@[simp]
theorem bitDot_zero_right {m : ℕ} (u : Fin m → Fin 2) : bitDot u (0 : Fin m → Fin 2) = 0 := by
  simp [bitDot_def]

/-- Symmetry of `bitDot`. -/
theorem bitDot_comm {m : ℕ} (u v : Fin m → Fin 2) : bitDot u v = bitDot v u := by
  simp only [bitDot_def, mul_comm]

/-- Left additivity of `bitDot`. -/
theorem bitDot_add_left {m : ℕ} (u₁ u₂ v : Fin m → Fin 2) :
    bitDot (u₁ + u₂) v = bitDot u₁ v + bitDot u₂ v := by
  simp only [bitDot_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `bitDot`. -/
theorem bitDot_add_right {m : ℕ} (u v₁ v₂ : Fin m → Fin 2) :
    bitDot u (v₁ + v₂) = bitDot u v₁ + bitDot u v₂ := by
  simp only [bitDot_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Inner product with a standard basis bitvector `Pi.single r 1` extracts coordinate `r`. -/
@[simp]
theorem bitDot_single_right {m : ℕ} (u : Fin m → Fin 2) (r : Fin m) :
    bitDot u (Pi.single r (1 : Fin 2)) = u r := by
  rw [bitDot_def, Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ r))

private theorem neg_one_pow_fin2_add (a b : Fin 2) :
    (-1 : ℝ) ^ (a + b).1 = (-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b.1 := by
  fin_cases a <;> fin_cases b <;> norm_num

/-- Character orthogonality on $(\mathbb{Z}_2^m, +)$:
$\sum_{v \in \mathbb{Z}_2^m} (-1)^{\langle a, v \rangle}$ equals $2^m$ if $a = 0$, and $0$ if
$a \ne 0$. -/
theorem sum_neg_one_bitDot (m : ℕ) (a : Fin m → Fin 2) :
    (∑ v : Fin m → Fin 2, (-1 : ℝ) ^ (bitDot a v).1) =
      if a = 0 then (2 : ℝ) ^ m else 0 := by
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl]
    simp only [bitDot_zero_left, Fin.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right ha]
    have hex : ∃ r : Fin m, a r ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact ha (funext hnot)
    obtain ⟨r, har⟩ := hex
    have har1 : a r = 1 := by
      have h01 : a r = 0 ∨ a r = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
      exact h01.resolve_left har
    let flip : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
      { toFun := fun v ↦ v + Pi.single r 1
        invFun := fun v ↦ v + Pi.single r 1
        left_inv := fun v ↦ by
          funext s
          simp [fin2_add_cancel_right]
        right_inv := fun v ↦ by
          funext s
          simp [fin2_add_cancel_right] }
    have hsum_eq :
        (∑ v : Fin m → Fin 2, (-1 : ℝ) ^ (bitDot a v).1) =
          ∑ v : Fin m → Fin 2, (-1 : ℝ) ^ (bitDot a (flip v)).1 :=
      (Fintype.sum_equiv flip (fun v ↦ (-1 : ℝ) ^ (bitDot a (flip v)).1)
        (fun v ↦ (-1 : ℝ) ^ (bitDot a v).1) (fun v ↦ by simp [flip])).symm
    have hneg : ∀ v : Fin m → Fin 2,
        (-1 : ℝ) ^ (bitDot a (flip v)).1 = - ((-1 : ℝ) ^ (bitDot a v).1) := by
      intro v
      change (-1 : ℝ) ^ (bitDot a (v + Pi.single r 1)).1 = - ((-1 : ℝ) ^ (bitDot a v).1)
      rw [bitDot_add_right, bitDot_single_right, har1, neg_one_pow_fin2_add]
      norm_num
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    linarith

/-- Walsh--Hadamard angle transform (Eq. (6.3)):
$\alpha_v := 2^{-m} \sum_{w \in \mathbb{Z}_2^m} (-1)^{\langle v, w \rangle} \phi_w$. -/
noncomputable def walshHadamard (m : ℕ) (φ : (Fin m → Fin 2) → ℝ) (v : Fin m → Fin 2) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Fin 2, (-1 : ℝ) ^ (bitDot v w).1 * φ w

/-- Definitional expansion of `walshHadamard`. -/
theorem walshHadamard_def (m : ℕ) (φ : (Fin m → Fin 2) → ℝ) (v : Fin m → Fin 2) :
    walshHadamard m φ v =
      (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Fin 2, (-1 : ℝ) ^ (bitDot v w).1 * φ w := rfl

/-- Walsh--Hadamard inversion formula:
$\sum_{v \in \mathbb{Z}_2^m} (-1)^{\langle u, v \rangle} \alpha_v = \phi_u$. -/
theorem walshHadamard_inv (m : ℕ) (φ : (Fin m → Fin 2) → ℝ) (u : Fin m → Fin 2) :
    (∑ v : Fin m → Fin 2, (-1 : ℝ) ^ (bitDot u v).1 * walshHadamard m φ v) = φ u := by
  simp only [walshHadamard_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ w : Fin m → Fin 2,
      (∑ v : Fin m → Fin 2,
        (-1 : ℝ) ^ (bitDot u v).1 * ((1 / (2 : ℝ) ^ m) * ((-1 : ℝ) ^ (bitDot v w).1 * φ w))) =
        if w = u then φ u else 0 := by
    intro w
    have hrearr : ∀ v : Fin m → Fin 2,
        (-1 : ℝ) ^ (bitDot u v).1 * ((1 / (2 : ℝ) ^ m) * ((-1 : ℝ) ^ (bitDot v w).1 * φ w)) =
          ((1 / (2 : ℝ) ^ m) * φ w) * (-1 : ℝ) ^ (bitDot (u + w) v).1 := by
      intro v
      rw [bitDot_add_left, neg_one_pow_fin2_add, bitDot_comm v w]
      ring
    simp_rw [hrearr, ← Finset.mul_sum, sum_neg_one_bitDot]
    have huw : u + w = 0 ↔ w = u := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · funext i
        have hi := congrFun h i
        rw [Pi.add_apply, Pi.zero_apply] at hi
        have hu0 : u i = 0 ∨ u i = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
        have hw0 : w i = 0 ∨ w i = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
        rcases hu0 with hu0 | hu1 <;> rcases hw0 with hw0 | hw1 <;> simp_all
      · subst h
        funext i
        exact fin2_add_self (w i)
    by_cases hwu : w = u
    · rw [ite_eq_left (huw.mpr hwu), ite_eq_left hwu, hwu]
      have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hpow_ne]
    · rw [ite_eq_right (mt huw.mp hwu), ite_eq_right hwu, mul_zero]
  simp_rw [hterm]
  simp

/-- Walsh--Hadamard inversion indexed along the Gray-code enumeration `k ↦ grayCode m k`:
$\sum_{k=0}^{2^m - 1} (-1)^{\langle u, \mathbf{g}_k \rangle} \alpha_{\mathbf{g}_k} = \phi_u$. -/
theorem sum_grayCode_walshHadamard (m : ℕ) (φ : (Fin m → Fin 2) → ℝ) (u : Fin m → Fin 2) :
    (∑ k : Fin (2 ^ m),
      (-1 : ℝ) ^ (bitDot u (grayCode m k.1)).1 * walshHadamard m φ (grayCode m k.1)) =
      φ u := by
  have heq := Fintype.sum_equiv (grayCodeEquiv m)
    (fun k : Fin (2 ^ m) ↦
      (-1 : ℝ) ^ (bitDot u (grayCode m k.1)).1 * walshHadamard m φ (grayCode m k.1))
    (fun v : Fin m → Fin 2 ↦ (-1 : ℝ) ^ (bitDot u v).1 * walshHadamard m φ v)
    (fun _ ↦ rfl)
  rw [heq, walshHadamard_inv]

end WalshHadamard

/-! ### 4. Gray-Code Ladder Decomposition and Algorithm 1 Circuit Compiler -/

section GrayCodeLadder

/-- Raw $(2^m - 1)$-CNOT Gray-code ladder unitary (Eq. (6.4)):
$\mathrm{RY}(\alpha_{\mathbf{g}_0})_{q_1}
\prod_{k=1}^{2^m - 1} \bigl[\mathrm{CNOT}(q_{1+j(k)} \to q_1)\,
\mathrm{RY}(\alpha_{\mathbf{g}_k})_{q_1}\bigr]$. -/
noncomputable def ucryGrayLadderRaw (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    QubitMatrix (m + 1) :=
  singleQubitEmbed (0 : Fin (m + 1)) (ryMat (walshHadamard m φ (grayCode m 0))) *
    ((List.range (2 ^ m - 1)).map fun i ↦
      let k := i + 1
      cnotGate (m + 1) ⟨(grayFlipIdx m k hm).1 + 1, by omega⟩ 0 *
        singleQubitEmbed (0 : Fin (m + 1)) (ryMat (walshHadamard m φ (grayCode m k)))).prod

/-- Complete ancilla-free Gray-code ladder unitary (with the closing
$\mathrm{CNOT}(q_{1+m} \to q_1)$ gate that cancels the terminal toggle on the most-significant
control qubit). -/
noncomputable def ucryGrayLadder (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    QubitMatrix (m + 1) :=
  ucryGrayLadderRaw m hm φ * cnotGate (m + 1) ⟨m, by omega⟩ 0

private theorem pauliXMatC_pow_fin2_add (a b : Fin 2) :
    pauliXMatC ^ (a + b).1 = pauliXMatC ^ a.1 * pauliXMatC ^ b.1 := by
  fin_cases a <;> fin_cases b <;> simp

private theorem ucryGrayLadder_prefix_eq (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ)
    (K : ℕ) (hK : K < 2 ^ m) :
    singleQubitEmbed (0 : Fin (m + 1)) (ryMat (walshHadamard m φ (grayCode m 0))) *
      ((List.range K).map fun i ↦
        let k := i + 1
        cnotGate (m + 1) ⟨(grayFlipIdx m k hm).1 + 1, by omega⟩ 0 *
          singleQubitEmbed (0 : Fin (m + 1))
            (ryMat (walshHadamard m φ (grayCode m k)))).prod =
      branchOp (fun u : Fin m → Fin 2 ↦
        ryMat (∑ k ∈ Finset.Icc 0 K,
          (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) *
          pauliXMatC ^ (bitDot u (grayCode m K)).1) := by
  induction K with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil, mul_one,
      singleQubitEmbed_zero_eq_branchOp, Finset.Icc_self, Finset.sum_singleton, grayCode_zero,
      bitDot_zero_right, Fin.val_zero, pow_zero, one_mul, mul_one]
  | succ K ih =>
    have hK' : K < 2 ^ m := by omega
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ← mul_assoc, ih hK']
    dsimp only
    rw [cnotGate_eq_branchOp (grayFlipIdx m (K + 1) hm), singleQubitEmbed_zero_eq_branchOp,
      branchOp_mul, branchOp_mul]
    refine congrArg branchOp (funext fun u ↦ ?_)
    have hstep := grayCode_succ_eq_add_single hm (by omega : 1 ≤ K + 1) hK
    simp only [Nat.add_sub_cancel] at hstep
    have hdot : bitDot u (grayCode m (K + 1)) =
        bitDot u (grayCode m K) + u (grayFlipIdx m (K + 1) hm) := by
      rw [hstep, bitDot_add_right, bitDot_single_right]
    rw [Finset.sum_Icc_succ_top (by omega)]
    calc
      ryMat (∑ k ∈ Finset.Icc 0 K,
            (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) *
          pauliXMatC ^ (bitDot u (grayCode m K)).1 *
          (pauliXMatC ^ (u (grayFlipIdx m (K + 1) hm)).1 *
            ryMat (walshHadamard m φ (grayCode m (K + 1))))
          = ryMat (∑ k ∈ Finset.Icc 0 K,
              (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) *
            (pauliXMatC ^ (bitDot u (grayCode m (K + 1))).1 *
              ryMat (walshHadamard m φ (grayCode m (K + 1)))) := by
            rw [hdot, pauliXMatC_pow_fin2_add]
            simp only [Matrix.mul_assoc]
      _ = ryMat (∑ k ∈ Finset.Icc 0 K,
              (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) *
            (ryMat ((-1 : ℝ) ^ (bitDot u (grayCode m (K + 1))).1 *
                walshHadamard m φ (grayCode m (K + 1))) *
              pauliXMatC ^ (bitDot u (grayCode m (K + 1))).1) := by
            rw [pauliXMatC_pow_mul_ryMat]
      _ = ryMat ((∑ k ∈ Finset.Icc 0 K,
              (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) +
              (-1 : ℝ) ^ (bitDot u (grayCode m (K + 1))).1 *
                walshHadamard m φ (grayCode m (K + 1))) *
            pauliXMatC ^ (bitDot u (grayCode m (K + 1))).1 := by
            rw [← Matrix.mul_assoc, ← ryMat_add]

/-- Exact branch-by-branch operator identity for the raw $(2^m - 1)$-CNOT ladder (Eq. (6.4)):
without the closing $\mathrm{CNOT}(q_{1+m} \to q_1)$ gate, `ucryGrayLadderRaw m hm φ` equals
`ucryGate φ * cnotGate (m + 1) ⟨m, by omega⟩ 0`. -/
theorem ucryGrayLadderRaw_eq (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    ucryGrayLadderRaw m hm φ = ucryGate φ * cnotGate (m + 1) ⟨m, by omega⟩ 0 := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [ucryGrayLadderRaw, ucryGrayLadder_prefix_eq m hm φ (2 ^ m - 1) (by omega),
    ucryGate_eq_branchOp]
  have hidx_eq : (⟨m, by omega⟩ : Fin (m + 1)) =
      ⟨(⟨m - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ := by
    ext; simp; omega
  rw [hidx_eq, cnotGate_eq_branchOp ⟨m - 1, by omega⟩, branchOp_mul]
  refine congrArg branchOp (funext fun u ↦ ?_)
  have hIcc : Finset.Icc 0 (2 ^ m - 1) = Finset.range (2 ^ m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
    omega
  have hsum_eq :
      (∑ k ∈ Finset.Icc 0 (2 ^ m - 1),
        (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) = φ u := by
    rw [hIcc, ← Fin.sum_univ_eq_sum_range, sum_grayCode_walshHadamard]
  have hlast : bitDot u (grayCode m (2 ^ m - 1)) = u ⟨m - 1, by omega⟩ := by
    rw [grayCode_last m hm, bitDot_single_right]
  rw [hsum_eq, hlast]

/-- Proposition 6.2 (`prop:ucr_gray_ladder`), exact operator decomposition: for every $m \ge 1$
and every angle family $\phi : (\mathrm{Fin}\,m \to \mathrm{Fin}\,2) \to \mathbb{R}$,
`ucryGrayLadder m hm φ = ucryGate φ`. -/
theorem ucryGrayLadder_eq_ucryGate (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    ucryGrayLadder m hm φ = ucryGate φ := by
  have hct : (⟨m, by omega⟩ : Fin (m + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [ucryGrayLadder, ucryGrayLadderRaw_eq m hm φ, mul_assoc, cnotGate_mul_self_of_ne hct, mul_one]

/-- Elementary native gate in the $\{\mathrm{RY}(\cdot), X, \mathrm{CNOT}(\cdot \to \cdot)\}$
dictionary on an `(m + 1)`-qubit active register. -/
inductive NativeGate (m : ℕ) : Type
  | ry (α : ℝ) : NativeGate m
  | pauliX : NativeGate m
  | cnot (control : Fin m) : NativeGate m

/-- Matrix semantics of a `NativeGate m` on the `(m + 1)`-qubit active register (target qubit `0`,
control qubits `1, ..., m`). -/
noncomputable def NativeGate.toMatrix {m : ℕ} : NativeGate m → QubitMatrix (m + 1)
  | .ry α => singleQubitEmbed (0 : Fin (m + 1)) (ryMat α)
  | .pauliX => singleQubitEmbed (0 : Fin (m + 1)) pauliXMatC
  | .cnot c => cnotGate (m + 1) ⟨c.1 + 1, by omega⟩ 0

/-- Predicate identifying `RY` gates in a `NativeGate m` list. -/
def NativeGate.isRy {m : ℕ} : NativeGate m → Bool
  | .ry _ => true
  | _ => false

/-- Predicate identifying `CNOT` gates in a `NativeGate m` list. -/
def NativeGate.isCnot {m : ℕ} : NativeGate m → Bool
  | .cnot _ => true
  | _ => false

/-- Algorithm 1 (`alg:ucry_gray_ladder`): temporal gate list (first gate applied at the head of
the list) implementing `ucryGate φ` over $\{\mathrm{RY}(\cdot), \mathrm{CNOT}(\cdot \to \cdot)\}$
without ancillas, using $2^m$ $\mathrm{RY}$ gates and $2^m$ $\mathrm{CNOT}$ gates. -/
noncomputable def ucryGrayLadderCircuit (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    List (NativeGate m) :=
  [NativeGate.ry (walshHadamard m φ (grayCode m 0))] ++
    ((List.range (2 ^ m - 1)).flatMap fun i ↦
      let k := i + 1
      [NativeGate.cnot (grayFlipIdx m k hm),
        NativeGate.ry (walshHadamard m φ (grayCode m k))]) ++
    [NativeGate.cnot ⟨m - 1, by omega⟩]

private theorem ucryGrayLadderCircuit_prefix_prod (m : ℕ) (hm : 0 < m)
    (φ : (Fin m → Fin 2) → ℝ) (K : ℕ) (hK : K < 2 ^ m) :
    (([NativeGate.ry (walshHadamard m φ (grayCode m 0))] ++
        ((List.range K).flatMap fun i ↦
          let k := i + 1
          [NativeGate.cnot (grayFlipIdx m k hm),
            NativeGate.ry (walshHadamard m φ (grayCode m k))])).reverse.map
        NativeGate.toMatrix).prod =
      branchOp (fun u : Fin m → Fin 2 ↦
        pauliXMatC ^ (bitDot u (grayCode m K)).1 *
          ryMat (∑ k ∈ Finset.Icc 0 K,
            (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k))) := by
  induction K with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.reverse_singleton,
      List.map_singleton, List.prod_singleton, NativeGate.toMatrix,
      singleQubitEmbed_zero_eq_branchOp, Finset.Icc_self, Finset.sum_singleton, grayCode_zero,
      bitDot_zero_right, Fin.val_zero, pow_zero, one_mul]
  | succ K ih =>
    have hK' : K < 2 ^ m := by omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
      List.reverse_append, List.map_append, List.prod_append, ih hK']
    have hpair :
        (([NativeGate.cnot (grayFlipIdx m (K + 1) hm),
            NativeGate.ry (walshHadamard m φ (grayCode m (K + 1)))].reverse).map
            NativeGate.toMatrix).prod =
          singleQubitEmbed (0 : Fin (m + 1)) (ryMat (walshHadamard m φ (grayCode m (K + 1)))) *
            cnotGate (m + 1) ⟨(grayFlipIdx m (K + 1) hm).1 + 1, by omega⟩ 0 := by
      simp [NativeGate.toMatrix]
    rw [hpair, cnotGate_eq_branchOp (grayFlipIdx m (K + 1) hm), singleQubitEmbed_zero_eq_branchOp,
      branchOp_mul, branchOp_mul]
    refine congrArg branchOp (funext fun u ↦ ?_)
    have hstep := grayCode_succ_eq_add_single hm (by omega : 1 ≤ K + 1) hK
    simp only [Nat.add_sub_cancel] at hstep
    have hdot : bitDot u (grayCode m (K + 1)) =
        bitDot u (grayCode m K) + u (grayFlipIdx m (K + 1) hm) := by
      rw [hstep, bitDot_add_right, bitDot_single_right]
    rw [Finset.sum_Icc_succ_top (by omega)]
    calc
      ryMat (walshHadamard m φ (grayCode m (K + 1))) *
          pauliXMatC ^ (u (grayFlipIdx m (K + 1) hm)).1 *
          (pauliXMatC ^ (bitDot u (grayCode m K)).1 *
            ryMat (∑ k ∈ Finset.Icc 0 K,
              (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)))
          = (ryMat (walshHadamard m φ (grayCode m (K + 1))) *
              pauliXMatC ^ (bitDot u (grayCode m (K + 1))).1) *
            ryMat (∑ k ∈ Finset.Icc 0 K,
              (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) := by
            rw [hdot, add_comm (bitDot u (grayCode m K)), pauliXMatC_pow_fin2_add]
            simp only [Matrix.mul_assoc]
      _ = pauliXMatC ^ (bitDot u (grayCode m (K + 1))).1 *
            (ryMat ((-1 : ℝ) ^ (bitDot u (grayCode m (K + 1))).1 *
                walshHadamard m φ (grayCode m (K + 1))) *
              ryMat (∑ k ∈ Finset.Icc 0 K,
                (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k))) := by
            rw [ryMat_mul_pauliXMatC_pow, Matrix.mul_assoc]
      _ = pauliXMatC ^ (bitDot u (grayCode m (K + 1))).1 *
            ryMat ((∑ k ∈ Finset.Icc 0 K,
              (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) +
              (-1 : ℝ) ^ (bitDot u (grayCode m (K + 1))).1 *
                walshHadamard m φ (grayCode m (K + 1))) := by
            rw [add_comm (∑ k ∈ Finset.Icc 0 K,
              (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)),
              ← ryMat_add]

/-- Correctness of Algorithm 1 (`alg:ucry_gray_ladder`) in temporal circuit execution order:
applying the compiled gate list `ucryGrayLadderCircuit m hm φ` sequentially to a quantum state
implements `ucryGate φ`. -/
theorem ucryGrayLadderCircuit_prod_eq_ucryGate (m : ℕ) (hm : 0 < m)
    (φ : (Fin m → Fin 2) → ℝ) :
    ((ucryGrayLadderCircuit m hm φ).reverse.map NativeGate.toMatrix).prod = ucryGate φ := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [ucryGrayLadderCircuit, List.reverse_append, List.map_append, List.prod_append,
    List.reverse_singleton, List.map_singleton, List.prod_singleton,
    ucryGrayLadderCircuit_prefix_prod m hm φ (2 ^ m - 1) (by omega),
    ucryGate_eq_branchOp, NativeGate.toMatrix, cnotGate_eq_branchOp ⟨m - 1, by omega⟩, branchOp_mul]
  refine congrArg branchOp (funext fun u ↦ ?_)
  have hIcc : Finset.Icc 0 (2 ^ m - 1) = Finset.range (2 ^ m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
    omega
  have hsum_eq :
      (∑ k ∈ Finset.Icc 0 (2 ^ m - 1),
        (-1 : ℝ) ^ (bitDot u (grayCode m k)).1 * walshHadamard m φ (grayCode m k)) = φ u := by
    rw [hIcc, ← Fin.sum_univ_eq_sum_range, sum_grayCode_walshHadamard]
  have hlast : bitDot u (grayCode m (2 ^ m - 1)) = u ⟨m - 1, by omega⟩ := by
    rw [grayCode_last m hm, bitDot_single_right]
  rw [hsum_eq, hlast, ← Matrix.mul_assoc, ← pow_add]
  have heven :
      (u ⟨m - 1, by omega⟩).1 + (u ⟨m - 1, by omega⟩).1 = 2 * (u ⟨m - 1, by omega⟩).1 := by
    ring
  rw [heven, pow_mul, pauliXMatC_sq, one_pow, one_mul]

/-- Gate-count theorem for `ucryGrayLadderCircuit`: the compiled circuit contains `2 ^ m` `RY`
gates, `2 ^ m` `CNOT` gates, and `2 ^ (m + 1)` total native gates. -/
theorem ucryGrayLadderCircuit_gateCounts (m : ℕ) (hm : 0 < m) (φ : (Fin m → Fin 2) → ℝ) :
    (ucryGrayLadderCircuit m hm φ).countP NativeGate.isRy = 2 ^ m ∧
      (ucryGrayLadderCircuit m hm φ).countP NativeGate.isCnot = 2 ^ m ∧
      (ucryGrayLadderCircuit m hm φ).length = 2 ^ (m + 1) := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hflat : ∀ (K : ℕ) (p : NativeGate m → Bool) (a b : Bool)
      (f : ℕ → List (NativeGate m)),
      (∀ i, (f i).countP p = (if a then 1 else 0) + (if b then 1 else 0)) →
      ((List.range K).flatMap f).countP p =
        K * ((if a then 1 else 0) + (if b then 1 else 0)) := by
    intro K p a b f hf
    induction K with
    | zero => simp
    | succ K ih =>
      rw [List.range_succ, List.flatMap_append, List.countP_append, ih, List.flatMap_singleton,
        hf K]
      ring
  have hry_mid :
      ((List.range (2 ^ m - 1)).flatMap fun i ↦
        [NativeGate.cnot (grayFlipIdx m (i + 1) hm),
          NativeGate.ry (walshHadamard m φ (grayCode m (i + 1)))]).countP NativeGate.isRy =
        2 ^ m - 1 := by
    have h := hflat (2 ^ m - 1) NativeGate.isRy false true
      (fun i ↦ [NativeGate.cnot (grayFlipIdx m (i + 1) hm),
        NativeGate.ry (walshHadamard m φ (grayCode m (i + 1)))])
      (fun i ↦ by rfl)
    simpa using h
  have hcnot_mid :
      ((List.range (2 ^ m - 1)).flatMap fun i ↦
        [NativeGate.cnot (grayFlipIdx m (i + 1) hm),
          NativeGate.ry (walshHadamard m φ (grayCode m (i + 1)))]).countP NativeGate.isCnot =
        2 ^ m - 1 := by
    have h := hflat (2 ^ m - 1) NativeGate.isCnot true false
      (fun i ↦ [NativeGate.cnot (grayFlipIdx m (i + 1) hm),
        NativeGate.ry (walshHadamard m φ (grayCode m (i + 1)))])
      (fun i ↦ by rfl)
    simpa using h
  have hlen_mid :
      ((List.range (2 ^ m - 1)).flatMap fun i ↦
        [NativeGate.cnot (grayFlipIdx m (i + 1) hm),
          NativeGate.ry (walshHadamard m φ (grayCode m (i + 1)))]).length =
        2 * (2 ^ m - 1) := by
    have h := List.length_flatMap (l := List.range (2 ^ m - 1))
      (f := fun i ↦ [NativeGate.cnot (grayFlipIdx m (i + 1) hm),
        NativeGate.ry (walshHadamard m φ (grayCode m (i + 1)))])
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [ucryGrayLadderCircuit, List.countP_append, List.countP_append, hry_mid]
    simp [NativeGate.isRy]
    omega
  · rw [ucryGrayLadderCircuit, List.countP_append, List.countP_append, hcnot_mid]
    simp [NativeGate.isCnot]
    omega
  · rw [ucryGrayLadderCircuit, List.length_append, List.length_append, hlen_mid]
    simp only [List.length_cons, List.length_nil, zero_add]
    rw [pow_succ']
    omega

/-- Transpilation of Grover--Rudolph active stage `j = m + 1 ≥ 2` into the Gray-code ladder
`ucryGrayLadder m hm`. -/
theorem grActiveStageUnitary_eq_ucryGrayLadder (ϱ : ℝ → ℝ) (m : ℕ) (hm : 0 < m) :
    grActiveStageUnitary ϱ (m + 1) =
      ucryGrayLadder m hm (fun w : Fin m → Fin 2 ↦ 2 * grAngle ϱ w) := by
  rw [grActiveStageUnitary_eq_ucryGate, ucryGrayLadder_eq_ucryGate]

/-- Transpilation of full-register Grover--Rudolph stage `j = m + 1 ≥ 2` into the active embedding
of `ucryGrayLadder m hm`. -/
theorem grStageUnitary_eq_activeEmbed_ucryGrayLadder (ϱ : ℝ → ℝ) (n m : ℕ) (hm : 0 < m)
    (hj : m + 1 ≤ n) :
    grStageUnitary ϱ n (m + 1) hj =
      activeEmbed n (m + 1) hj
        (ucryGrayLadder m hm (fun w : Fin m → Fin 2 ↦ 2 * grAngle ϱ w)) := by
  rw [grStageUnitary_def, grActiveStageUnitary_eq_ucryGrayLadder]

/-- Remark 6.3 (`rem:compile_stage`) & Algorithm 1 (`alg:ucry_gray_ladder`): compiling full-register
Grover--Rudolph stage `j = m + 1 ≥ 2` as a single uniformly controlled `RY` multiplexor yields the
active embedding of the native gate list `ucryGrayLadderCircuit m hm (fun w ↦ 2 * grAngle ϱ w)`
with `2 ^ m` `RY` gates and `2 ^ m` `CNOT` gates. -/
theorem grStageUnitary_eq_activeEmbed_ucryGrayLadderCircuit (ϱ : ℝ → ℝ) (n m : ℕ) (hm : 0 < m)
    (hj : m + 1 ≤ n) :
    let circuit := ucryGrayLadderCircuit m hm (fun w : Fin m → Fin 2 ↦ 2 * grAngle ϱ w)
    grStageUnitary ϱ n (m + 1) hj =
      activeEmbed n (m + 1) hj ((circuit.reverse.map NativeGate.toMatrix).prod) ∧
      circuit.countP NativeGate.isRy = 2 ^ m ∧
      circuit.countP NativeGate.isCnot = 2 ^ m := by
  refine ⟨?_, (ucryGrayLadderCircuit_gateCounts m hm _).1,
    (ucryGrayLadderCircuit_gateCounts m hm _).2.1⟩
  rw [grStageUnitary_eq_activeEmbed_ucryGate, ucryGrayLadderCircuit_prod_eq_ucryGate]

end GrayCodeLadder

end Papers.arxiv_2601_17930
