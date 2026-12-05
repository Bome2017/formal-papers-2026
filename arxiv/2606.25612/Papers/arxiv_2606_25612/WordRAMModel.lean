module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.Defs
public import CslibFrontier.Computability.WordRAM.CountingLoop
public import CslibFrontier.Computability.WordRAM.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Rectangular Matrix Multiplication Model and Exponent `ω(σ)`

This file formalizes rectangular integer matrix multiplication on the standard deterministic,
width-blind Word-RAM (`Cslib.WordRAM.Code .standard`), defines the rectangular matrix
multiplication exponent `ω(σ)` (`rectMatMulExponent`), and establishes the unconditional bounds
`2 ≤ ω(σ) ≤ 2 + σ` (via a compiled schoolbook `Code .standard` subroutine and a cell-read
locality lower bound on `Cslib.WordRAM.Exec`).

## Main definitions

* `Papers.arxiv_2606_25612.MatAt`, `Papers.arxiv_2606_25612.BoolMatAt`,
  `Papers.arxiv_2606_25612.WitnessMatAt`: row-major Word-RAM matrix memory predicates.
* `Papers.arxiv_2606_25612.RectMatMulSubroutine`: calling convention and specification for a
  deterministic, width-blind Word-RAM subroutine multiplying `a × n` (`1 ≤ a ≤ ⌈n^σ⌉`) by `n × n`
  matrices with entries in `[0, n]`.
* `Papers.arxiv_2606_25612.AdmissibleRectExponent`,
  `Papers.arxiv_2606_25612.rectMatMulExponent`: the rectangular matrix multiplication exponent
  `ω(σ)`.
* `Papers.arxiv_2606_25612.schoolbookMatMul`: compiled `Code .standard 17` triple-loop matrix
  multiplication subroutine witnessing `AdmissibleRectExponent σ (2 + σ)`.

## Main results

* `Papers.arxiv_2606_25612.exec_memory_locality`: any `t`-step `Cslib.WordRAM.Exec` touches at
  most `t` memory cells.
* `Papers.arxiv_2606_25612.sq_le_time_of_rectMatMul`: every `RectMatMulSubroutine` takes at
  least `n * n` instructions on `n × n` right operands.
* `Papers.arxiv_2606_25612.two_le_rectMatMulExponent`,
  `Papers.arxiv_2606_25612.rectMatMulExponent_le_two_add`: `2 ≤ ω(σ) ≤ 2 + σ` for `0 ≤ σ ≤ 1`.
* `Papers.arxiv_2606_25612.exists_subroutine_of_rectMatMulExponent_add`: extracts a concrete
  `RectMatMulSubroutine` with runtime and workspace `O(n ^ τ)` for `τ < ω(σ) + ε`.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM

/-! ### Row-major matrix predicates in Word-RAM memory -/

/-- Row-major layout of a `ℕ`-valued `a × b` matrix `M` starting at address `base`. -/
@[expose] def MatAt {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℕ) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin a) (j : Fin b), mem (base + i.val * b + j.val) = M i j

/-- Row-major layout of a Boolean `a × b` matrix `M` (`false ↦ 0`, `true ↦ 1`) at `base`. -/
@[expose] def BoolMatAt {a b : ℕ} (M : Matrix (Fin a) (Fin b) Bool) (base : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  MatAt (boolMatrixToNat M) base mem

/-- Row-major layout of an `Option (Fin n)` witness matrix (`none ↦ n`, `some k ↦ k.val`). -/
@[expose] def WitnessMatAt {a n b : ℕ} (W : Matrix (Fin a) (Fin b) (Option (Fin n))) (base : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin a) (j : Fin b),
    mem (base + i.val * b + j.val) =
      match W i j with
      | none => n
      | some k => k.val

/-- Disjointness of two memory intervals `[lo₁, lo₁ + len₁)` and `[lo₂, lo₂ + len₂)`. -/
@[expose] def DisjointRange (lo₁ len₁ lo₂ len₂ : ℕ) : Prop :=
  lo₁ + len₁ ≤ lo₂ ∨ lo₂ + len₂ ≤ lo₁

theorem DisjointRange.symm {a b c d : ℕ} (h : DisjointRange a b c d) : DisjointRange c d a b :=
  h.elim Or.inr Or.inl

theorem DisjointRange.not_mem_of_mem {a b c d x : ℕ} (h : DisjointRange a b c d)
    (hx : a ≤ x ∧ x < a + b) : ¬ (c ≤ x ∧ x < c + d) := by
  rcases h with h1 | h2 <;> omega

/-! ### Rectangular matrix multiplication subroutine contract -/

/-- Standard Word-RAM subroutine multiplying any `a × n` matrix `A` (`1 ≤ a ≤ ⌈n^σ⌉`) by any
`n × n` matrix `B`, with integer entries in `[0, n]`.

Register calling convention (`6 ≤ r`):
* `reg 0`: `a`, `reg 1`: `n`, `reg 2`: `baseA`, `reg 3`: `baseB`, `reg 4`: `baseC`,
  `reg 5`: `baseScr`.

The subroutine writes `A * B` into `[baseC, baseC + a * n)`, uses at most `scratch n` words of
scratch memory at `[baseScr, baseScr + scratch n)`, and leaves all other memory cells unchanged. -/
structure RectMatMulSubroutine (σ : ℝ) (T : ℕ → ℕ) (r : ℕ) where
  /-- At least the 6 parameter registers exist. -/
  hr : 6 ≤ r
  /-- The compiled structured Word-RAM code. -/
  code : Code .standard r
  /-- Deterministic (`rand`-free). -/
  randFree : code.IsRandFree
  /-- Width-blind (independent of word width `w`). -/
  widthBlind : ¬ code.ReadsWidth
  /-- Scratch workspace size as a function of `n`. -/
  scratch : ℕ → ℕ
  /-- Functional correctness, time bound `T n`, and memory frame. -/
  spec :
    ∀ {a n w : ℕ} (_ha : 1 ≤ a) (_hn : 1 ≤ n) (_ha_le : a ≤ Nat.ceil ((n : ℝ) ^ σ))
      (A : Matrix (Fin a) (Fin n) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
      (_hA_bd : ∀ i k, A i k ≤ n) (_hB_bd : ∀ k j, B k j ≤ n)
      (baseA baseB baseC baseScr : ℕ)
      (_hdCA : DisjointRange baseC (a * n) baseA (a * n))
      (_hdCB : DisjointRange baseC (a * n) baseB (n * n))
      (_hdSA : DisjointRange baseScr (scratch n) baseA (a * n))
      (_hdSB : DisjointRange baseScr (scratch n) baseB (n * n))
      (_hdSC : DisjointRange baseScr (scratch n) baseC (a * n))
      (_hfit : Fits w (max (max (baseA + a * n) (baseB + n * n))
        (max (baseC + a * n) (baseScr + scratch n)) + n ^ 3 + 16))
      {x : Data r},
      x.regs ⟨0, by omega⟩ = a →
      x.regs ⟨1, by omega⟩ = n →
      x.regs ⟨2, by omega⟩ = baseA →
      x.regs ⟨3, by omega⟩ = baseB →
      x.regs ⟨4, by omega⟩ = baseC →
      x.regs ⟨5, by omega⟩ = baseScr →
      MatAt A baseA x.mem →
      MatAt B baseB x.mem →
      ∃ y : Data r,
        ExecWithin w code x y (T n) ∧
        MatAt (A * B) baseC y.mem ∧
        ∀ addr, ¬ (baseC ≤ addr ∧ addr < baseC + a * n) →
          ¬ (baseScr ≤ addr ∧ addr < baseScr + scratch n) →
          y.mem addr = x.mem addr

/-- `τ` is an admissible Word-RAM rectangular matrix multiplication exponent for aspect `σ`:
there exists a deterministic width-blind `RectMatMulSubroutine σ T r` with both runtime `T n` and
scratch workspace `scratch n` bounded by `c * n ^ τ` for all `n ≥ 1`. -/
@[expose] def AdmissibleRectExponent (σ τ : ℝ) : Prop :=
  ∃ (r : ℕ) (T : ℕ → ℕ) (mm : RectMatMulSubroutine σ T r) (c : ℝ),
    0 < c ∧
    (∀ n : ℕ, 1 ≤ n → (T n : ℝ) ≤ c * (n : ℝ) ^ τ) ∧
    (∀ n : ℕ, 1 ≤ n → (mm.scratch n : ℝ) ≤ c * (n : ℝ) ^ τ)

/-- The Word-RAM rectangular matrix multiplication exponent `ω(σ)` (`main.tex:372`). -/
@[expose] noncomputable def rectMatMulExponent (σ : ℝ) : ℝ :=
  sInf { τ : ℝ | AdmissibleRectExponent σ τ }

/-! ### Compiled schoolbook rectangular matrix multiplication (`Code .standard 17`) -/

namespace SchoolbookReg
private abbrev rA : Fin 17 := ⟨0, by decide⟩
private abbrev rN : Fin 17 := ⟨1, by decide⟩
private abbrev rBaseA : Fin 17 := ⟨2, by decide⟩
private abbrev rBaseB : Fin 17 := ⟨3, by decide⟩
private abbrev rBaseC : Fin 17 := ⟨4, by decide⟩
private abbrev rBaseScr : Fin 17 := ⟨5, by decide⟩
private abbrev rOne : Fin 17 := ⟨6, by decide⟩
private abbrev rI : Fin 17 := ⟨7, by decide⟩
private abbrev rJ : Fin 17 := ⟨8, by decide⟩
private abbrev rK : Fin 17 := ⟨9, by decide⟩
private abbrev rAcc : Fin 17 := ⟨10, by decide⟩
private abbrev rRowA : Fin 17 := ⟨11, by decide⟩
private abbrev rRowC : Fin 17 := ⟨12, by decide⟩
private abbrev rAddrA : Fin 17 := ⟨13, by decide⟩
private abbrev rAddrB : Fin 17 := ⟨14, by decide⟩
private abbrev rValA : Fin 17 := ⟨15, by decide⟩
private abbrev rValB : Fin 17 := ⟨16, by decide⟩
end SchoolbookReg

section Schoolbook

open SchoolbookReg

/-- Inner `k`-loop body of schoolbook matrix multiplication (`9` instructions). -/
private def schoolbookInnerBody : Code .standard 17 :=
  ram[
    rAddrA ← rRowA + rK;
    rValA ← *rAddrA;
    rAddrB ← rK * rN;
    rAddrB ← rAddrB + rJ;
    rAddrB ← rBaseB + rAddrB;
    rValB ← *rAddrB;
    rValA ← rValA * rValB;
    rAcc ← rAcc + rValA;
    rK ← rK + rOne
  ]

/-- Middle `j`-loop body of schoolbook matrix multiplication. -/
private def schoolbookMidBody : Code .standard 17 :=
  ram[
    rAcc ← #0;
    rK ← #0;
    while rK < rN do [ ⟪schoolbookInnerBody⟫ ];
    rAddrA ← rRowC + rJ;
    *rAddrA ← rAcc;
    rJ ← rJ + rOne
  ]

/-- Outer `i`-loop body of schoolbook matrix multiplication. -/
private def schoolbookOuterBody : Code .standard 17 :=
  ram[
    rJ ← #0;
    while rJ < rN do [ ⟪schoolbookMidBody⟫ ];
    rRowA ← rRowA + rN;
    rRowC ← rRowC + rN;
    rI ← rI + rOne
  ]

/-- Complete compiled schoolbook rectangular matrix multiplication (`Code .standard 17`). -/
def schoolbookCode : Code .standard 17 :=
  ram[
    rOne ← #1;
    rI ← #0;
    rRowA ← rBaseA;
    rRowC ← rBaseC;
    while rI < rA do [ ⟪schoolbookOuterBody⟫ ]
  ]

theorem isRandFree_schoolbookCode : schoolbookCode.IsRandFree := by decide +kernel

theorem not_readsWidth_schoolbookCode : ¬ schoolbookCode.ReadsWidth := by decide +kernel

private theorem partialSum_le_cube {a n : ℕ} (A : Matrix (Fin a) (Fin n) ℕ)
    (B : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i k, A i k ≤ n) (hB : ∀ k j, B k j ≤ n)
    (i : Fin a) (j : Fin n) (k : ℕ) (hk : k ≤ n) :
    (∑ t ∈ Finset.range k, if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0) ≤ n ^ 3 := by
  calc ∑ t ∈ Finset.range k, (if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0)
      ≤ ∑ _t ∈ Finset.range k, n * n := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        split_ifs with ht
        · exact Nat.mul_le_mul (hA i ⟨t, ht⟩) (hB ⟨t, ht⟩ j)
        · exact Nat.zero_le _
    _ = k * (n * n) := by simp
    _ ≤ n * (n * n) := Nat.mul_le_mul_right _ hk
    _ = n ^ 3 := by ring

private theorem schoolbookInner_spec {a n w : ℕ} (A : Matrix (Fin a) (Fin n) ℕ)
    (B : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i k, A i k ≤ n) (hB : ∀ k j, B k j ≤ n)
    (baseA baseB baseC : ℕ) (i : Fin a) (j : Fin n)
    (hfit : Fits w (max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) + n ^ 3 + 16))
    {x : Data 17}
    (hregs : x.regs rA = a ∧ x.regs rN = n ∧ x.regs rBaseA = baseA ∧ x.regs rBaseB = baseB ∧
      x.regs rBaseC = baseC ∧ x.regs rOne = 1 ∧ x.regs rI = i.val ∧ x.regs rJ = j.val ∧
      x.regs rK = 0 ∧ x.regs rAcc = 0 ∧
      x.regs rRowA = baseA + i.val * n ∧ x.regs rRowC = baseC + i.val * n)
    (hMatA : MatAt A baseA x.mem) (hMatB : MatAt B baseB x.mem) :
    ∃ y : Data 17,
      ExecWithin w (.loop (.lt rK rN) schoolbookInnerBody) x y (n * 11 + 2) ∧
      y.regs rA = a ∧ y.regs rN = n ∧ y.regs rBaseA = baseA ∧ y.regs rBaseB = baseB ∧
      y.regs rBaseC = baseC ∧ y.regs rOne = 1 ∧ y.regs rI = i.val ∧ y.regs rJ = j.val ∧
      y.regs rRowA = baseA + i.val * n ∧ y.regs rRowC = baseC + i.val * n ∧
      y.regs rAcc = (A * B) i j ∧ y.mem = x.mem := by
  let P : ℕ → Data 17 → Prop := fun k s ↦
    s.regs rA = a ∧ s.regs rN = n ∧ s.regs rBaseA = baseA ∧ s.regs rBaseB = baseB ∧
    s.regs rBaseC = baseC ∧ s.regs rOne = 1 ∧ s.regs rI = i.val ∧ s.regs rJ = j.val ∧
    s.regs rRowA = baseA + i.val * n ∧ s.regs rRowC = baseC + i.val * n ∧
    s.regs rAcc = (∑ t ∈ Finset.range k, if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0) ∧
    s.mem = x.mem
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := 9)
    (index := rK) (limit := rN) (body := schoolbookInnerBody) P
    (fun s hs ↦ hs.2.1)
    (fun s hs hlt ↦ by
      set k := s.regs rK with hk
      have hkn : k < n := hlt
      have hk1 : k + 1 ≤ n := hkn
      have hmaxA : baseA + a * n ≤ max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hmaxB : baseB + n * n ≤ max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hfit_addrA : Fits w (baseA + i.val * n + k) := hfit.of_le (by
        have h1 : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
        have h2 : i.val * n + n = (i.val + 1) * n := by ring
        omega)
      have hfit_kn : Fits w (k * n) := hfit.of_le (by
        have : k * n ≤ n * n := Nat.mul_le_mul_right n (le_of_lt hkn)
        omega)
      have hfit_knj : Fits w (k * n + j.val) := hfit.of_le (by
        have h1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk1
        have h2 : k * n + n = (k + 1) * n := by ring
        have h3 := j.isLt
        omega)
      have hfit_addrB : Fits w (baseB + (k * n + j.val)) := hfit.of_le (by
        have h1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk1
        have h2 : k * n + n = (k + 1) * n := by ring
        have h3 := j.isLt
        omega)
      have hprod_le : A i ⟨k, hkn⟩ * B ⟨k, hkn⟩ j ≤ n * n :=
        Nat.mul_le_mul (hA i ⟨k, hkn⟩) (hB ⟨k, hkn⟩ j)
      have hfit_prod : Fits w (A i ⟨k, hkn⟩ * B ⟨k, hkn⟩ j) := hfit.of_le (by
        have : n * n ≤ n ^ 3 := by
          have hn1 : 1 ≤ n := by omega
          calc n * n = 1 * (n * n) := by ring
            _ ≤ n * (n * n) := Nat.mul_le_mul_right _ hn1
            _ = n ^ 3 := by ring
        omega)
      have hsum_step :
          (∑ t ∈ Finset.range k, if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0) +
            A i ⟨k, hkn⟩ * B ⟨k, hkn⟩ j =
          ∑ t ∈ Finset.range (k + 1), if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0 := by
        rw [Finset.sum_range_succ]
        simp only [hkn, dite_true]
      have hfit_acc : Fits w
          ((∑ t ∈ Finset.range k, if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0) +
            A i ⟨k, hkn⟩ * B ⟨k, hkn⟩ j) := hfit.of_le (by
        rw [hsum_step]
        have := partialSum_le_cube A B hA hB i j (k + 1) hk1
        omega)
      have hfit_k1 : Fits w (k + 1) := hfit.of_le (by
        have hn1 : 1 ≤ n := by omega
        have : n ≤ n ^ 3 := by
          calc n = n * 1 * 1 := by ring
            _ ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul_left n hn1) hn1
            _ = n ^ 3 := by ring
        omega)
      have hmemA : s.mem (baseA + i.val * n + k) = A i ⟨k, hkn⟩ := by
        rw [hs.2.2.2.2.2.2.2.2.2.2.2]; exact hMatA i ⟨k, hkn⟩
      have hmemB : s.mem (baseB + (k * n + j.val)) = B ⟨k, hkn⟩ j := by
        rw [hs.2.2.2.2.2.2.2.2.2.2.2, ← Nat.add_assoc]; exact hMatB ⟨k, hkn⟩ j
      unfold schoolbookInnerBody
      wram_exec [hk.symm, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.2.1, hmemA, hmemB, hfit_addrA, hfit_kn, hfit_knj, hfit_addrB,
        hfit_prod, hfit_acc, hfit_k1]
      refine ⟨⟨by wram_simp [hs.1], by wram_simp [hs.2.1], by wram_simp [hs.2.2.1],
        by wram_simp [hs.2.2.2.1], by wram_simp [hs.2.2.2.2.1], by wram_simp [hs.2.2.2.2.2.1],
        by wram_simp [hs.2.2.2.2.2.2.1], by wram_simp [hs.2.2.2.2.2.2.2.1],
        by wram_simp [hs.2.2.2.2.2.2.2.2.1], by wram_simp [hs.2.2.2.2.2.2.2.2.2.1],
        ?_, by wram_simp [hs.2.2.2.2.2.2.2.2.2.2.2]⟩, by wram_simp [hk.symm]⟩
      wram_simp [hk.symm, hmemA, hmemB, hsum_step])
    (by omega)
    ⟨hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
      hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.2.1,
      hregs.2.2.2.2.2.2.2.2.2.2.2, by simp [hregs.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.1],
      rfl⟩
  have hmul_eq : (∑ t ∈ Finset.range n, if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0) =
      (A * B) i j := by
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range
      (fun t ↦ if h : t < n then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp
  refine ⟨y, hy_ex.mono (by simp [hregs.2.2.2.2.2.2.2.2.1]), hyP.1, hyP.2.1, hyP.2.2.1,
    hyP.2.2.2.1, hyP.2.2.2.2.1, hyP.2.2.2.2.2.1, hyP.2.2.2.2.2.2.1, hyP.2.2.2.2.2.2.2.1,
    hyP.2.2.2.2.2.2.2.2.1, hyP.2.2.2.2.2.2.2.2.2.1, hyP.2.2.2.2.2.2.2.2.2.2.1.trans hmul_eq,
    hyP.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem schoolbookMid_spec {a n w : ℕ} (A : Matrix (Fin a) (Fin n) ℕ)
    (B : Matrix (Fin n) (Fin n) ℕ) (hA : ∀ i k, A i k ≤ n) (hB : ∀ k j, B k j ≤ n)
    (baseA baseB baseC : ℕ) (i : Fin a)
    (hdCA : DisjointRange baseC (a * n) baseA (a * n))
    (hdCB : DisjointRange baseC (a * n) baseB (n * n))
    (hfit : Fits w (max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) + n ^ 3 + 16))
    {x : Data 17}
    (hregs : x.regs rA = a ∧ x.regs rN = n ∧ x.regs rBaseA = baseA ∧ x.regs rBaseB = baseB ∧
      x.regs rBaseC = baseC ∧ x.regs rOne = 1 ∧ x.regs rI = i.val ∧ x.regs rJ = 0 ∧
      x.regs rRowA = baseA + i.val * n ∧ x.regs rRowC = baseC + i.val * n)
    (hMatA : MatAt A baseA x.mem) (hMatB : MatAt B baseB x.mem) :
    ∃ y : Data 17,
      ExecWithin w (.loop (.lt rJ rN) schoolbookMidBody) x y (n * (n * 11 + 9) + 2) ∧
      y.regs rA = a ∧ y.regs rN = n ∧ y.regs rBaseA = baseA ∧ y.regs rBaseB = baseB ∧
      y.regs rBaseC = baseC ∧ y.regs rOne = 1 ∧ y.regs rI = i.val ∧
      y.regs rRowA = baseA + i.val * n ∧ y.regs rRowC = baseC + i.val * n ∧
      (∀ j : Fin n, y.mem (baseC + i.val * n + j.val) = (A * B) i j) ∧
      (∀ addr, ¬ (baseC + i.val * n ≤ addr ∧ addr < baseC + i.val * n + n) →
        y.mem addr = x.mem addr) := by
  let P : ℕ → Data 17 → Prop := fun j s ↦
    s.regs rA = a ∧ s.regs rN = n ∧ s.regs rBaseA = baseA ∧ s.regs rBaseB = baseB ∧
    s.regs rBaseC = baseC ∧ s.regs rOne = 1 ∧ s.regs rI = i.val ∧
    s.regs rRowA = baseA + i.val * n ∧ s.regs rRowC = baseC + i.val * n ∧
    (∀ t (ht : t < j), (ht' : t < n) → s.mem (baseC + i.val * n + t) = (A * B) i ⟨t, ht'⟩) ∧
    (∀ addr, ¬ (baseC + i.val * n ≤ addr ∧ addr < baseC + i.val * n + j) →
      s.mem addr = x.mem addr)
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := n * 11 + 7)
    (index := rJ) (limit := rN) (body := schoolbookMidBody) P
    (fun s hs ↦ hs.2.1)
    (fun s hs hlt ↦ by
      set j := s.regs rJ with hj
      have hjn : j < n := hlt
      have hMatA_s : MatAt A baseA s.mem := by
        intro r c
        rw [hs.2.2.2.2.2.2.2.2.2.2]
        · exact hMatA r c
        · intro hmem
          have h1 : baseC ≤ baseA + r.val * n + c.val ∧
              baseA + r.val * n + c.val < baseC + a * n := by
            have hmul : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
            have hadd : i.val * n + n = (i.val + 1) * n := by ring
            omega
          have h2 : baseA ≤ baseA + r.val * n + c.val ∧
              baseA + r.val * n + c.val < baseA + a * n := by
            have hmul : (r.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n r.isLt
            have hadd : r.val * n + n = (r.val + 1) * n := by ring
            have hc := c.isLt
            omega
          exact hdCA.not_mem_of_mem h1 h2
      have hMatB_s : MatAt B baseB s.mem := by
        intro r c
        rw [hs.2.2.2.2.2.2.2.2.2.2]
        · exact hMatB r c
        · intro hmem
          have h1 : baseC ≤ baseB + r.val * n + c.val ∧
              baseB + r.val * n + c.val < baseC + a * n := by
            have hmul : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
            have hadd : i.val * n + n = (i.val + 1) * n := by ring
            omega
          have h2 : baseB ≤ baseB + r.val * n + c.val ∧
              baseB + r.val * n + c.val < baseB + n * n := by
            have hmul : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r.isLt
            have hadd : r.val * n + n = (r.val + 1) * n := by ring
            have hc := c.isLt
            omega
          exact hdCB.not_mem_of_mem h1 h2
      have hfit0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
      have hmaxC : baseC + a * n ≤ max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) :=
        le_max_right _ _
      have hfit_addrC : Fits w (baseC + i.val * n + j) := hfit.of_le (by
        have hmul : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
        have hadd : i.val * n + n = (i.val + 1) * n := by ring
        omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by
        have hn1 : 1 ≤ n := by omega
        have : n ≤ n ^ 3 := by
          calc n = n * 1 * 1 := by ring
            _ ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul_left n hn1) hn1
            _ = n ^ 3 := by ring
        omega)
      let s1 := (s.set rAcc 0).set rK 0
      have hstep1 : ExecWithin (B := .standard) w (ram[ rAcc ← #0 ]) s (s.set rAcc 0) 1 :=
        (Exec.const hfit0).within
      have hstep2 : ExecWithin (B := .standard) w (ram[ rK ← #0 ]) (s.set rAcc 0) s1 1 :=
        (Exec.const hfit0).within
      obtain ⟨s2, hs2_ex, hs2_rA, hs2_rN, hs2_bA, hs2_bB, hs2_bC, hs2_one, hs2_i, hs2_j,
        hs2_rowA, hs2_rowC, hs2_acc, hs2_mem⟩ :=
        schoolbookInner_spec A B hA hB baseA baseB baseC i ⟨j, hjn⟩ hfit
          (x := s1)
          ⟨by wram_simp [s1, hs.1], by wram_simp [s1, hs.2.1], by wram_simp [s1, hs.2.2.1],
            by wram_simp [s1, hs.2.2.2.1], by wram_simp [s1, hs.2.2.2.2.1],
            by wram_simp [s1, hs.2.2.2.2.2.1], by wram_simp [s1, hs.2.2.2.2.2.2.1],
            by wram_simp [s1, hj.symm], by wram_simp [s1], by wram_simp [s1],
            by wram_simp [s1, hs.2.2.2.2.2.2.2.1], by wram_simp [s1, hs.2.2.2.2.2.2.2.2.1]⟩
          (by simpa [s1] using hMatA_s) (by simpa [s1] using hMatB_s)
      set prodVal := (A * B) i ⟨j, hjn⟩
      let s2a := s2.set rAddrA (baseC + i.val * n + j)
      have hs3_step1 : ExecWithin (B := .standard) w (ram[ rAddrA ← rRowC + rJ ]) s2 s2a 1 := by
        have h : s2.regs rRowC + s2.regs rJ = baseC + i.val * n + j := by rw [hs2_rowC, hs2_j]
        have hex := (Exec.bin (f := .add) (d := rAddrA) (i := rRowC) (j := rJ)
          (x := s2) (by dsimp only [BinOp.eval]; rwa [h])).within
        dsimp only [BinOp.eval] at hex
        rwa [h] at hex
      let s2b := s2a.write (baseC + i.val * n + j) prodVal
      have hs3_step2 : ExecWithin (B := .standard) w (ram[ *rAddrA ← rAcc ]) s2a s2b 1 := by
        have ha_eq : s2a.regs rAddrA = baseC + i.val * n + j := by wram_simp [s2a]
        have hv_eq : s2a.regs rAcc = prodVal := by wram_simp [s2a, hs2_acc]
        have hex := (Exec.store (B := .standard) (w := w) (a := rAddrA) (s := rAcc)
          (x := s2a)).within
        rwa [ha_eq, hv_eq] at hex
      let s3 := s2b.set rJ (j + 1)
      have hs3_step3 : ExecWithin (B := .standard) w (ram[ rJ ← rJ + rOne ]) s2b s3 1 := by
        have h : s2b.regs rJ + s2b.regs rOne = j + 1 := by wram_simp [s2b, s2a, hs2_j, hs2_one]
        have hex := (Exec.bin (f := .add) (d := rJ) (i := rJ) (j := rOne)
          (x := s2b) (by dsimp only [BinOp.eval]; rwa [h])).within
        dsimp only [BinOp.eval] at hex
        rwa [h] at hex
      refine ⟨s3, ?_, ?_, by wram_simp [s3, s2b, s2a]⟩
      · exact (hstep1.seq (hstep2.seq (hs2_ex.seq
          (hs3_step1.seq (hs3_step2.seq hs3_step3))))).mono (by omega)
      · refine ⟨by wram_simp [s3, s2b, s2a, hs2_rA], by wram_simp [s3, s2b, s2a, hs2_rN],
          by wram_simp [s3, s2b, s2a, hs2_bA], by wram_simp [s3, s2b, s2a, hs2_bB],
          by wram_simp [s3, s2b, s2a, hs2_bC], by wram_simp [s3, s2b, s2a, hs2_one],
          by wram_simp [s3, s2b, s2a, hs2_i], by wram_simp [s3, s2b, s2a, hs2_rowA],
          by wram_simp [s3, s2b, s2a, hs2_rowC], fun t ht ht' ↦ ?_, fun addr haddr ↦ ?_⟩
        · by_cases htj : t = j
          · subst htj
            simp [s3, s2b, prodVal]
          · have hne : baseC + i.val * n + t ≠ baseC + i.val * n + j := by omega
            simp only [s3, s2b, s2a, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
              hs2_mem, s1]
            exact hs.2.2.2.2.2.2.2.2.2.1 t (by omega) ht'
        · have hne : addr ≠ baseC + i.val * n + j := by omega
          simp only [s3, s2b, s2a, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
            hs2_mem, s1]
          exact hs.2.2.2.2.2.2.2.2.2.2 addr (by omega))
    (by omega)
    ⟨hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
      hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2,
      fun _ ht _ ↦ by omega, fun _ _ ↦ rfl⟩
  refine ⟨y, hy_ex.mono (by simp [hregs.2.2.2.2.2.2.2.1]), hyP.1, hyP.2.1, hyP.2.2.1, hyP.2.2.2.1,
    hyP.2.2.2.2.1, hyP.2.2.2.2.2.1, hyP.2.2.2.2.2.2.1, hyP.2.2.2.2.2.2.2.1,
    hyP.2.2.2.2.2.2.2.2.1, fun j ↦ hyP.2.2.2.2.2.2.2.2.2.1 j.val j.isLt j.isLt,
    hyP.2.2.2.2.2.2.2.2.2.2⟩

/-- Full specification of `schoolbookCode`: multiplies any `a × n` matrix `A` by any `n × n` matrix
`B` (entries `≤ n`) in `a * (n * (n * 11 + 9) + 8) + 6` Word-RAM instructions with zero scratch
memory. -/
theorem schoolbookCode_spec {a n w : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin a) (Fin n) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ i k, A i k ≤ n) (hB : ∀ k j, B k j ≤ n)
    (baseA baseB baseC : ℕ)
    (hdCA : DisjointRange baseC (a * n) baseA (a * n))
    (hdCB : DisjointRange baseC (a * n) baseB (n * n))
    (hfit : Fits w (max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) + n ^ 3 + 16))
    {x : Data 17}
    (h0 : x.regs 0 = a) (h1 : x.regs 1 = n)
    (h2 : x.regs 2 = baseA) (h3 : x.regs 3 = baseB) (h4 : x.regs 4 = baseC)
    (hMatA : MatAt A baseA x.mem) (hMatB : MatAt B baseB x.mem) :
    ∃ y : Data 17,
      ExecWithin w schoolbookCode x y (a * (n * (n * 11 + 9) + 8) + 6) ∧
      MatAt (A * B) baseC y.mem ∧
      ∀ addr, ¬ (baseC ≤ addr ∧ addr < baseC + a * n) → y.mem addr = x.mem addr := by
  have h0' : x.regs rA = a := h0
  have h1' : x.regs rN = n := h1
  have h2' : x.regs rBaseA = baseA := h2
  have h3' : x.regs rBaseB = baseB := h3
  have h4' : x.regs rBaseC = baseC := h4
  have hfit0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  let s0a := x.set rOne 1
  let s0b := s0a.set rI 0
  let s0c := s0b.set rRowA baseA
  let s0 := s0c.set rRowC baseC
  have hs1 : ExecWithin (B := .standard) w (ram[ rOne ← #1 ]) x s0a 1 :=
    (Exec.const hfit1).within
  have hs2 : ExecWithin (B := .standard) w (ram[ rI ← #0 ]) s0a s0b 1 :=
    (Exec.const hfit0).within
  have hs3 : ExecWithin (B := .standard) w (ram[ rRowA ← rBaseA ]) s0b s0c 1 := by
    have hr : s0b.regs rBaseA = baseA := by wram_simp [s0b, s0a, h2']
    have hex := (Exec.copy (B := .standard) (w := w) (d := rRowA) (s := rBaseA) (x := s0b)).within
    rwa [hr] at hex
  have hs4 : ExecWithin (B := .standard) w (ram[ rRowC ← rBaseC ]) s0c s0 1 := by
    have hr : s0c.regs rBaseC = baseC := by wram_simp [s0c, s0b, s0a, h4']
    have hex := (Exec.copy (B := .standard) (w := w) (d := rRowC) (s := rBaseC) (x := s0c)).within
    rwa [hr] at hex
  let P : ℕ → Data 17 → Prop := fun i s ↦
    s.regs rA = a ∧ s.regs rN = n ∧ s.regs rBaseA = baseA ∧ s.regs rBaseB = baseB ∧
    s.regs rBaseC = baseC ∧ s.regs rOne = 1 ∧
    s.regs rRowA = baseA + i * n ∧ s.regs rRowC = baseC + i * n ∧
    (∀ r (hr : r < i), (hr' : r < a) → ∀ j : Fin n,
      s.mem (baseC + r * n + j.val) = (A * B) ⟨r, hr'⟩ j) ∧
    (∀ addr, ¬ (baseC ≤ addr ∧ addr < baseC + i * n) → s.mem addr = x.mem addr)
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a) (T := n * (n * 11 + 9) + 6)
    (index := rI) (limit := rA) (body := schoolbookOuterBody) (x := s0) P
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set i := s.regs rI with hi_eq
      have hia : i < a := hlt
      have hMatA_s : MatAt A baseA s.mem := by
        intro r c
        rw [hs.2.2.2.2.2.2.2.2.2]
        · exact hMatA r c
        · intro hmem
          have h1' : baseC ≤ baseA + r.val * n + c.val ∧
              baseA + r.val * n + c.val < baseC + a * n := by
            have : i * n ≤ a * n := Nat.mul_le_mul_right n (le_of_lt hia)
            omega
          have h2' : baseA ≤ baseA + r.val * n + c.val ∧
              baseA + r.val * n + c.val < baseA + a * n := by
            have hmul : (r.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n r.isLt
            have hadd : r.val * n + n = (r.val + 1) * n := by ring
            have hc := c.isLt
            omega
          exact hdCA.not_mem_of_mem h1' h2'
      have hMatB_s : MatAt B baseB s.mem := by
        intro r c
        rw [hs.2.2.2.2.2.2.2.2.2]
        · exact hMatB r c
        · intro hmem
          have h1' : baseC ≤ baseB + r.val * n + c.val ∧
              baseB + r.val * n + c.val < baseC + a * n := by
            have : i * n ≤ a * n := Nat.mul_le_mul_right n (le_of_lt hia)
            omega
          have h2' : baseB ≤ baseB + r.val * n + c.val ∧
              baseB + r.val * n + c.val < baseB + n * n := by
            have hmul : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r.isLt
            have hadd : r.val * n + n = (r.val + 1) * n := by ring
            have hc := c.isLt
            omega
          exact hdCB.not_mem_of_mem h1' h2'
      let s1 := s.set rJ 0
      have hs1_ex : ExecWithin (B := .standard) w (ram[ rJ ← #0 ]) s s1 1 :=
        (Exec.const hfit0).within
      obtain ⟨s2, hs2_ex, hs2_rA, hs2_rN, hs2_bA, hs2_bB, hs2_bC, hs2_one, hs2_i,
        hs2_rowA, hs2_rowC, hs2_row, hs2_frame⟩ :=
        schoolbookMid_spec A B hA hB baseA baseB baseC ⟨i, hia⟩ hdCA hdCB hfit (x := s1)
          ⟨by wram_simp [s1, hs.1], by wram_simp [s1, hs.2.1], by wram_simp [s1, hs.2.2.1],
            by wram_simp [s1, hs.2.2.2.1], by wram_simp [s1, hs.2.2.2.2.1],
            by wram_simp [s1, hs.2.2.2.2.2.1], by wram_simp [s1, hi_eq.symm], by wram_simp [s1],
            by wram_simp [s1, hs.2.2.2.2.2.2.1], by wram_simp [s1, hs.2.2.2.2.2.2.2.1]⟩
          (by simpa [s1] using hMatA_s) (by simpa [s1] using hMatB_s)
      have hmaxA : baseA + a * n ≤ max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hmaxC : baseC + a * n ≤ max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) :=
        le_max_right _ _
      have hfit_rA1 : Fits w (baseA + (i + 1) * n) := hfit.of_le (by
        have : (i + 1) * n ≤ a * n := Nat.mul_le_mul_right n hia
        omega)
      have hfit_rC1 : Fits w (baseC + (i + 1) * n) := hfit.of_le (by
        have : (i + 1) * n ≤ a * n := Nat.mul_le_mul_right n hia
        omega)
      have hfit_i1 : Fits w (i + 1) := hfit.of_le (by
        have : a ≤ a * n := Nat.le_mul_of_pos_right a hn
        omega)
      let s3a := s2.set rRowA (baseA + (i + 1) * n)
      let s3b := s3a.set rRowC (baseC + (i + 1) * n)
      let s3 := s3b.set rI (i + 1)
      have hs3_step1 : ExecWithin (B := .standard) w (ram[ rRowA ← rRowA + rN ]) s2 s3a 1 := by
        have h : s2.regs rRowA + s2.regs rN = baseA + (i + 1) * n := by
          rw [hs2_rowA, hs2_rN]; ring
        have hex := (Exec.bin (f := .add) (d := rRowA) (i := rRowA) (j := rN)
          (x := s2) (by dsimp only [BinOp.eval]; rwa [h])).within
        dsimp only [BinOp.eval] at hex
        rwa [h] at hex
      have hs3_step2 : ExecWithin (B := .standard) w (ram[ rRowC ← rRowC + rN ]) s3a s3b 1 := by
        have h : s3a.regs rRowC + s3a.regs rN = baseC + (i + 1) * n := by
          have hrC : s3a.regs rRowC = baseC + i * n := by wram_simp [s3a, hs2_rowC]
          have hrN : s3a.regs rN = n := by wram_simp [s3a, hs2_rN]
          rw [hrC, hrN]; ring
        have hex := (Exec.bin (f := .add) (d := rRowC) (i := rRowC) (j := rN)
          (x := s3a) (by dsimp only [BinOp.eval]; rwa [h])).within
        dsimp only [BinOp.eval] at hex
        rwa [h] at hex
      have hs3_step3 : ExecWithin (B := .standard) w (ram[ rI ← rI + rOne ]) s3b s3 1 := by
        have h : s3b.regs rI + s3b.regs rOne = i + 1 := by
          wram_simp [s3b, s3a, hs2_i, hs2_one]
        have hex := (Exec.bin (f := .add) (d := rI) (i := rI) (j := rOne)
          (x := s3b) (by dsimp only [BinOp.eval]; rwa [h])).within
        dsimp only [BinOp.eval] at hex
        rwa [h] at hex
      have hs3_ex : ExecWithin (B := .standard) w
          (ram[ rRowA ← rRowA + rN; rRowC ← rRowC + rN; rI ← rI + rOne ]) s2 s3 3 :=
        (hs3_step1.seq (hs3_step2.seq hs3_step3)).mono (by omega)
      refine ⟨s3, ?_, ?_, by wram_simp [s3, s3b, s3a]⟩
      · exact (hs1_ex.seq (hs2_ex.seq hs3_ex)).mono (by omega)
      · refine ⟨by wram_simp [s3, s3b, s3a, hs2_rA], by wram_simp [s3, s3b, s3a, hs2_rN],
          by wram_simp [s3, s3b, s3a, hs2_bA], by wram_simp [s3, s3b, s3a, hs2_bB],
          by wram_simp [s3, s3b, s3a, hs2_bC], by wram_simp [s3, s3b, s3a, hs2_one],
          by wram_simp [s3, s3b, s3a], by wram_simp [s3, s3b, s3a],
          fun r hr hr' j ↦ ?_, fun addr haddr ↦ ?_⟩
        · by_cases hri : r = i
          · subst hri
            simpa [s3, s3b, s3a] using hs2_row j
          · simp only [s3, s3b, s3a, Data.set_mem]
            rw [hs2_frame]
            · exact hs.2.2.2.2.2.2.2.2.1 r (by omega) hr' j
            · dsimp only
              have hmul : (r + 1) * n ≤ i * n := Nat.mul_le_mul_right n (by omega)
              have hadd : r * n + n = (r + 1) * n := by ring
              have hj := j.isLt
              omega
        · simp only [s3, s3b, s3a, Data.set_mem]
          have hadd : baseC + i * n + n = baseC + (i + 1) * n := by ring
          rw [hs2_frame]
          · exact hs.2.2.2.2.2.2.2.2.2 addr (by omega)
          · dsimp only; omega)
    (by wram_simp [s0, s0c, s0b, s0a]; exact Nat.zero_le a)
    ⟨by wram_simp [s0, s0c, s0b, s0a, h0'], by wram_simp [s0, s0c, s0b, s0a, h1'],
      by wram_simp [s0, s0c, s0b, s0a, h2'], by wram_simp [s0, s0c, s0b, s0a, h3'],
      by wram_simp [s0, s0c, s0b, s0a, h4'], by wram_simp [s0, s0c, s0b, s0a],
      by wram_simp [s0, s0c, s0b, s0a]; simp, by wram_simp [s0, s0c, s0b, s0a]; simp,
      fun _ hr _ _ ↦ by wram_simp [s0, s0c, s0b, s0a] at hr,
      fun _ _ ↦ by simp [s0, s0c, s0b, s0a]⟩
  refine ⟨y, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hy_ex)))).mono ?_,
    fun i j ↦ hyP.2.2.2.2.2.2.2.2.1 i.val i.isLt i.isLt j, hyP.2.2.2.2.2.2.2.2.2⟩
  have hs0i : s0.regs rI = 0 := by wram_simp [s0, s0c, s0b, s0a]
  rw [hs0i, Nat.sub_zero, show n * (n * 11 + 9) + 6 + 2 = n * (n * 11 + 9) + 8 by omega]
  omega

/-- Compiled schoolbook `RectMatMulSubroutine` running in `28 * ⌈n^σ⌉ * n^2 + 6` instructions. -/
@[expose] noncomputable def schoolbookMatMul (σ : ℝ) :
    RectMatMulSubroutine σ (fun n ↦ 28 * Nat.ceil ((n : ℝ) ^ σ) * n ^ 2 + 6) 17 where
  hr := by decide
  code := schoolbookCode
  randFree := isRandFree_schoolbookCode
  widthBlind := not_readsWidth_schoolbookCode
  scratch := fun _ ↦ 0
  spec := fun {a n w} ha hn ha_le A B hA hB baseA baseB baseC baseScr hdCA hdCB _ _ _ hfit
      {x} h0 h1 h2 h3 h4 _ hMatA hMatB ↦ by
    have hfit' : Fits w (max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) + n ^ 3 + 16) :=
      hfit.of_le (by
        have h1' : baseC + a * n ≤ max (baseC + a * n) (baseScr + 0) := le_max_left _ _
        have h2' : max (max (baseA + a * n) (baseB + n * n)) (baseC + a * n) ≤
            max (max (baseA + a * n) (baseB + n * n)) (max (baseC + a * n) (baseScr + 0)) :=
          max_le_max_left _ h1'
        omega)
    obtain ⟨y, hy_ex, hy_mat, hy_frame⟩ :=
      schoolbookCode_spec hn A B hA hB baseA baseB baseC hdCA hdCB hfit' h0 h1 h2 h3 h4
        hMatA hMatB
    refine ⟨y, hy_ex.mono ?_, hy_mat, fun addr hC _ ↦ hy_frame addr hC⟩
    have hinner : n * (n * 11 + 9) + 8 ≤ 28 * n ^ 2 := by nlinarith
    calc a * (n * (n * 11 + 9) + 8) + 6
        ≤ a * (28 * n ^ 2) + 6 := Nat.add_le_add_right (Nat.mul_le_mul_left a hinner) 6
      _ ≤ Nat.ceil ((n : ℝ) ^ σ) * (28 * n ^ 2) + 6 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (28 * n ^ 2) ha_le) 6
      _ = 28 * Nat.ceil ((n : ℝ) ^ σ) * n ^ 2 + 6 := by ring

end Schoolbook

/-! ### Word-RAM memory locality and information-theoretic `n²` lower bound -/

/-- **Word-RAM memory locality**: any `t`-step execution `Exec w c x y t` reads or writes a set `S`
of at most `t` memory addresses, leaves memory outside `S` unchanged, and behaves identically on
every initial memory agreeing with `x.mem` on `S`. -/
theorem exec_memory_locality {B : Basis} {r w t : ℕ} {c : Code B r} {x y : Data r}
    (h : Exec w c x y t) :
    ∃ S : Finset ℕ, S.card ≤ t ∧
      (∀ a, a ∉ S → y.mem a = x.mem a) ∧
      ∀ x' : Data r, x'.regs = x.regs → (∀ a ∈ S, x'.mem a = x.mem a) →
        ∃ y' : Data r, Exec w c x' y' t ∧ y'.regs = y.regs ∧
          (∀ a ∈ S, y'.mem a = y.mem a) ∧ (∀ a, a ∉ S → y'.mem a = x'.mem a) := by
  induction h with
  | @op o x y ho =>
    cases o with
    | const d v =>
      obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp ho
      refine ⟨∅, by simp, fun _ _ ↦ rfl, fun x' hregs _ ↦
        ⟨x'.set d v, .op (Data.put_of_fits hf), by simp [hregs], fun _ h ↦ by simp at h,
          fun _ _ ↦ rfl⟩⟩
    | alu f d args =>
      obtain ⟨v, hf, hfit, rfl⟩ := Op.eval_alu_eq_some.mp ho
      refine ⟨∅, by simp, fun _ _ ↦ rfl, fun x' hregs _ ↦
        ⟨x'.set d v, .op (by rw [Op.eval_alu, hregs, hf]; exact Data.put_of_fits hfit),
          by simp [hregs], fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩⟩
    | copy d s =>
      cases ho
      refine ⟨∅, by simp, fun _ _ ↦ rfl, fun x' hregs _ ↦
        ⟨x'.set d (x'.regs s), .op rfl, by simp [hregs], fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩⟩
    | load d a =>
      cases ho
      refine ⟨{x.regs a}, by simp, fun _ _ ↦ rfl, fun x' hregs hmem ↦ ?_⟩
      refine ⟨x'.set d (x'.mem (x'.regs a)), .op rfl, ?_, fun b hb ↦ ?_, fun _ _ ↦ rfl⟩
      · simp [hregs, hmem (x.regs a) (Finset.mem_singleton_self _)]
      · exact hmem b hb
    | store a s =>
      cases ho
      refine ⟨{x.regs a}, by simp, fun b hb ↦ by
          simp [Data.write, Function.update_of_ne (Finset.mem_singleton.not.mp hb)],
        fun x' hregs _ ↦ ?_⟩
      refine ⟨x'.write (x'.regs a) (x'.regs s), .op rfl, by simp [hregs], fun b hb ↦ ?_,
        fun b hb ↦ ?_⟩
      · rw [Finset.mem_singleton.mp hb]; simp [Data.write, hregs]
      · simp [Data.write, hregs, Function.update_of_ne (Finset.mem_singleton.not.mp hb)]
  | @seq c₁ c₂ x y z m n _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hcard₁, hout₁, hrun₁⟩ := ih₁
    obtain ⟨S₂, hcard₂, hout₂, hrun₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, le_trans (Finset.card_union_le S₁ S₂) (Nat.add_le_add hcard₁ hcard₂),
      fun a ha ↦ ?_, fun x' hregs hmem ↦ ?_⟩
    · rw [Finset.mem_union, not_or] at ha
      exact (hout₂ a ha.2).trans (hout₁ a ha.1)
    · obtain ⟨y', hy'_ex, hy'_regs, hy'_in, hy'_out⟩ :=
        hrun₁ x' hregs (fun a ha ↦ hmem a (Finset.mem_union_left S₂ ha))
      have hy'_S₂ : ∀ a ∈ S₂, y'.mem a = y.mem a := by
        intro a ha
        by_cases ha₁ : a ∈ S₁
        · exact hy'_in a ha₁
        · rw [hy'_out a ha₁, hmem a (Finset.mem_union_right S₁ ha), hout₁ a ha₁]
      obtain ⟨z', hz'_ex, hz'_regs, hz'_in, hz'_out⟩ := hrun₂ y' hy'_regs hy'_S₂
      refine ⟨z', .seq hy'_ex hz'_ex, hz'_regs, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · rcases Finset.mem_union.mp ha with ha₁ | ha₂
        · by_cases ha₂ : a ∈ S₂
          · exact hz'_in a ha₂
          · rw [hz'_out a ha₂, hy'_in a ha₁, hout₂ a ha₂]
        · exact hz'_in a ha₂
      · rw [Finset.mem_union, not_or] at ha
        rw [hz'_out a ha.2, hy'_out a ha.1]
  | @branch_pos cond pos neg x y n hc _ ih =>
    obtain ⟨S, hcard, hout, hrun⟩ := ih
    refine ⟨S, le_trans hcard (Nat.le_succ n), hout, fun x' hregs hmem ↦ ?_⟩
    obtain ⟨y', hy'_ex, hy'_regs, hy'_in, hy'_out⟩ := hrun x' hregs hmem
    have hc' : cond.Holds x' := by cases cond <;> simpa [Cond.Holds, hregs] using hc
    exact ⟨y', .branch_pos hc' hy'_ex, hy'_regs, hy'_in, hy'_out⟩
  | @branch_neg cond pos neg x y n hc _ ih =>
    obtain ⟨S, hcard, hout, hrun⟩ := ih
    refine ⟨S, by omega, hout, fun x' hregs hmem ↦ ?_⟩
    obtain ⟨y', hy'_ex, hy'_regs, hy'_in, hy'_out⟩ := hrun x' hregs hmem
    have hc' : ¬ cond.Holds x' := by cases cond <;> simpa [Cond.Holds, hregs] using hc
    exact ⟨y', .branch_neg hc' hy'_ex, hy'_regs, hy'_in, hy'_out⟩
  | @loop_exit cond body x hc =>
    refine ⟨∅, by simp, fun _ _ ↦ rfl, fun x' hregs _ ↦ ?_⟩
    have hc' : ¬ cond.Holds x' := by cases cond <;> simpa [Cond.Holds, hregs] using hc
    exact ⟨x', .loop_exit hc', hregs, fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩
  | @loop_iter cond body x y z m n hc _ _ ihb ihl =>
    obtain ⟨S₁, hcard₁, hout₁, hrun₁⟩ := ihb
    obtain ⟨S₂, hcard₂, hout₂, hrun₂⟩ := ihl
    refine ⟨S₁ ∪ S₂, le_trans (Finset.card_union_le S₁ S₂) (by omega),
      fun a ha ↦ ?_, fun x' hregs hmem ↦ ?_⟩
    · rw [Finset.mem_union, not_or] at ha
      exact (hout₂ a ha.2).trans (hout₁ a ha.1)
    · have hc' : cond.Holds x' := by cases cond <;> simpa [Cond.Holds, hregs] using hc
      obtain ⟨y', hy'_ex, hy'_regs, hy'_in, hy'_out⟩ :=
        hrun₁ x' hregs (fun a ha ↦ hmem a (Finset.mem_union_left S₂ ha))
      have hy'_S₂ : ∀ a ∈ S₂, y'.mem a = y.mem a := by
        intro a ha
        by_cases ha₁ : a ∈ S₁
        · exact hy'_in a ha₁
        · rw [hy'_out a ha₁, hmem a (Finset.mem_union_right S₁ ha), hout₁ a ha₁]
      obtain ⟨z', hz'_ex, hz'_regs, hz'_in, hz'_out⟩ := hrun₂ y' hy'_regs hy'_S₂
      refine ⟨z', .loop_iter hc' hy'_ex hz'_ex, hz'_regs, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · rcases Finset.mem_union.mp ha with ha₁ | ha₂
        · by_cases ha₂ : a ∈ S₂
          · exact hz'_in a ha₂
          · rw [hz'_out a ha₂, hy'_in a ha₁, hout₂ a ha₂]
        · exact hz'_in a ha₂
      · rw [Finset.mem_union, not_or] at ha
        rw [hz'_out a ha.2, hy'_out a ha.1]

/-- **Information-theoretic `n²` lower bound on Word-RAM rectangular matrix multiplication**: every
`RectMatMulSubroutine σ T r` executes at least `n * n` instructions on every `n ≥ 1` (since it must
inspect every entry of the `n × n` right operand `B`). -/
theorem sq_le_time_of_rectMatMul {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    {n : ℕ} (hn : 1 ≤ n) : n * n ≤ T n := by
  have hceil : 1 ≤ Nat.ceil ((n : ℝ) ^ σ) := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hn) σ
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  let A : Matrix (Fin 1) (Fin n) ℕ := Matrix.of fun _ _ ↦ 1
  let B₀ : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun _ _ ↦ 0
  let baseA := 0
  let baseB := n
  let baseC := n + n * n
  let baseScr := n + n * n + n
  let Mmax := max (max (baseA + 1 * n) (baseB + n * n))
    (max (baseC + 1 * n) (baseScr + mm.scratch n)) + n ^ 3 + 16
  let w := Nat.log 2 Mmax + 1
  have hfit : Fits w Mmax := Nat.lt_pow_succ_log_self (by omega) Mmax
  let regs : Fin r → ℕ := fun i ↦
    if i.val = 0 then 1
    else if i.val = 1 then n
    else if i.val = 2 then baseA
    else if i.val = 3 then baseB
    else if i.val = 4 then baseC
    else if i.val = 5 then baseScr
    else 0
  let mem₀ : ℕ → ℕ := fun addr ↦ if addr < n then 1 else 0
  let x₀ : Data r := ⟨regs, mem₀⟩
  have hMatA₀ : MatAt A baseA x₀.mem := fun i k ↦ by
    simp [x₀, mem₀, baseA, A, Fin.eq_zero i, k.isLt]
  have hMatB₀ : MatAt B₀ baseB x₀.mem := fun k j ↦ by
    have : ¬ (baseB + k.val * n + j.val < n) := by dsimp only [baseB]; omega
    simp [x₀, mem₀, B₀, this]
  obtain ⟨y₀, ⟨t, ht_le, hy₀_ex⟩, hy₀_mat, _⟩ := mm.spec (a := 1) (n := n) (w := w)
    le_rfl hn hceil A B₀ (fun _ _ ↦ hn) (fun _ _ ↦ Nat.zero_le n)
    baseA baseB baseC baseScr
    (Or.inr (by dsimp only [baseA, baseC]; omega))
    (Or.inr (by dsimp only [baseB, baseC]; omega))
    (Or.inr (by dsimp only [baseA, baseScr]; omega))
    (Or.inr (by dsimp only [baseB, baseScr]; omega))
    (Or.inr (by dsimp only [baseC, baseScr]; omega))
    hfit (x := x₀) (by simp [x₀, regs]) (by simp [x₀, regs]) (by simp [x₀, regs])
    (by simp [x₀, regs]) (by simp [x₀, regs]) (by simp [x₀, regs]) hMatA₀ hMatB₀
  obtain ⟨S, hScard, hSout, hSrun⟩ := exec_memory_locality hy₀_ex
  by_contra hlt
  push Not at hlt
  have hSlt : S.card < n * n := by omega
  let cellsB : Finset ℕ := (Finset.range (n * n)).image (fun d ↦ baseB + d)
  have hcellsB_card : cellsB.card = n * n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  have hdiff : (cellsB \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨addr₀, haddr₀⟩ := hdiff
  obtain ⟨hmemB, hnotS⟩ := Finset.mem_sdiff.mp haddr₀
  rw [Finset.mem_image] at hmemB
  obtain ⟨d₀, hd₀_lt, rfl⟩ := hmemB
  rw [Finset.mem_range] at hd₀_lt
  let k₀ : Fin n := ⟨d₀ / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let j₀ : Fin n := ⟨d₀ % n, Nat.mod_lt d₀ (by omega)⟩
  have hd₀_eq : k₀.val * n + j₀.val = d₀ := by
    dsimp only [k₀, j₀]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod d₀ n
  let B₁ : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun k j ↦ if k = k₀ ∧ j = j₀ then 1 else 0
  let mem₁ : ℕ → ℕ := Function.update mem₀ (baseB + d₀) 1
  let x₁ : Data r := ⟨regs, mem₁⟩
  have hMatA₁ : MatAt A baseA x₁.mem := fun i k ↦ by
    have hne : baseA + i.val * n + k.val ≠ baseB + d₀ := by
      rw [Fin.eq_zero i]; dsimp only [baseA, baseB]; omega
    simp only [x₁, mem₁, Function.update_of_ne hne]
    exact hMatA₀ i k
  have hMatB₁ : MatAt B₁ baseB x₁.mem := fun k j ↦ by
    simp only [x₁, mem₁, B₁, Matrix.of_apply]
    by_cases hkj : k = k₀ ∧ j = j₀
    · rcases hkj with ⟨rfl, rfl⟩
      have heq : baseB + k₀.val * n + j₀.val = baseB + d₀ := by omega
      rw [heq]; simp
    · have hne : baseB + k.val * n + j.val ≠ baseB + d₀ := by
        intro heq
        have hkn : k.val * n + j.val = k₀.val * n + j₀.val := by omega
        have hdiv : k.val = k₀.val := by
          have h1 : (k.val * n + j.val) / n = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have h2 : (k₀.val * n + j₀.val) / n = k₀.val := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₀.isLt, Nat.add_zero]
          rw [← h1, ← h2, hkn]
        have hmod : j.val = j₀.val := by rw [hdiv] at hkn; omega
        exact hkj ⟨Fin.ext hdiv, Fin.ext hmod⟩
      rw [Function.update_of_ne hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
      exact hMatB₀ k j
  have hagree : ∀ a ∈ S, x₁.mem a = x₀.mem a := fun a ha ↦
    Function.update_of_ne (fun heq ↦ hnotS (by rwa [← heq])) _ _
  obtain ⟨y₁', hy₁'_ex, _, hy₁'_in, hy₁'_out⟩ := hSrun x₁ rfl hagree
  obtain ⟨y₁, ⟨t₁, _, hy₁_ex⟩, hy₁_mat, _⟩ := mm.spec (a := 1) (n := n) (w := w)
    le_rfl hn hceil A B₁ (fun _ _ ↦ hn)
    (fun k j ↦ by simp only [B₁, Matrix.of_apply]; split_ifs <;> omega)
    baseA baseB baseC baseScr
    (Or.inr (by dsimp only [baseA, baseC]; omega))
    (Or.inr (by dsimp only [baseB, baseC]; omega))
    (Or.inr (by dsimp only [baseA, baseScr]; omega))
    (Or.inr (by dsimp only [baseB, baseScr]; omega))
    (Or.inr (by dsimp only [baseC, baseScr]; omega))
    hfit (x := x₁) (by simp [x₁, regs]) (by simp [x₁, regs]) (by simp [x₁, regs])
    (by simp [x₁, regs]) (by simp [x₁, regs]) (by simp [x₁, regs]) hMatA₁ hMatB₁
  have hy₁_eq : y₁ = y₁' := (hy₁_ex.unique hy₁'_ex).1
  have hprod₁ : (A * B₁) 0 j₀ = 1 := by
    simp only [Matrix.mul_apply, A, B₁, Matrix.of_apply, one_mul]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hprod₀ : (A * B₀) 0 j₀ = 0 := by simp [Matrix.mul_apply, B₀]
  have hout_eq : y₁'.mem (baseC + 0 * n + j₀.val) = y₀.mem (baseC + 0 * n + j₀.val) := by
    by_cases hmem : baseC + 0 * n + j₀.val ∈ S
    · exact hy₁'_in _ hmem
    · rw [hy₁'_out _ hmem, hSout _ hmem]
      have hne : baseC + 0 * n + j₀.val ≠ baseB + d₀ := by dsimp only [baseB, baseC]; omega
      exact Function.update_of_ne hne _ _
  have h1 : y₁.mem (baseC + 0 * n + j₀.val) = 1 := by
    have := hy₁_mat 0 j₀
    rw [hprod₁] at this
    simpa only [Fin.val_zero] using this
  have h0 : y₀.mem (baseC + 0 * n + j₀.val) = 0 := by
    have := hy₀_mat 0 j₀
    rw [hprod₀] at this
    simpa only [Fin.val_zero] using this
  rw [hy₁_eq, hout_eq, h0] at h1
  omega

/-! ### Exponent bounds: `2 ≤ ω(σ) ≤ 2 + σ` -/

/-- `2 + σ` is an admissible Word-RAM rectangular matrix multiplication exponent for every
`0 ≤ σ ≤ 1`, witnessed by the compiled schoolbook subroutine `schoolbookMatMul`. -/
theorem admissibleRectExponent_two_add {σ : ℝ} (hσ0 : 0 ≤ σ) :
    AdmissibleRectExponent σ (2 + σ) := by
  refine ⟨17, _, schoolbookMatMul σ, 64, by norm_num, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ σ := Real.one_le_rpow hn1 hσ0
    have hceil_le : (Nat.ceil ((n : ℝ) ^ σ) : ℝ) ≤ 2 * (n : ℝ) ^ σ := by
      have hlt : (Nat.ceil ((n : ℝ) ^ σ) : ℝ) < (n : ℝ) ^ σ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hpow_split : (n : ℝ) ^ (2 + σ) = (n : ℝ) ^ 2 * (n : ℝ) ^ σ := by
      rw [Real.rpow_add (by positivity), Real.rpow_two]
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 + σ) := Real.one_le_rpow hn1 (by linarith)
    push_cast
    have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    calc 28 * (Nat.ceil ((n : ℝ) ^ σ) : ℝ) * (n : ℝ) ^ 2 + 6
        ≤ 28 * (2 * (n : ℝ) ^ σ) * (n : ℝ) ^ 2 + 6 * (n : ℝ) ^ (2 + σ) := by
          have : 28 * (Nat.ceil ((n : ℝ) ^ σ) : ℝ) * (n : ℝ) ^ 2 ≤
              28 * (2 * (n : ℝ) ^ σ) * (n : ℝ) ^ 2 := by nlinarith
          linarith
      _ = 62 * (n : ℝ) ^ (2 + σ) := by rw [hpow_split]; ring
      _ ≤ 64 * (n : ℝ) ^ (2 + σ) := by linarith
  · simp only [schoolbookMatMul, Nat.cast_zero]
    positivity

/-- Every admissible Word-RAM rectangular matrix multiplication exponent satisfies `2 ≤ τ`. -/
theorem two_le_of_admissibleRectExponent {σ τ : ℝ} (h : AdmissibleRectExponent σ τ) : 2 ≤ τ := by
  obtain ⟨r, T, mm, c, hc, hT, _⟩ := h
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 - τ := by linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 - τ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend (c + 1)).exists_forall_of_atTop
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hge : c + 1 ≤ (n : ℝ) ^ (2 - τ) := hN n (le_max_left N 1)
  have hlb : (n : ℝ) ^ (2 : ℝ) ≤ (T n : ℝ) := by
    have := sq_le_time_of_rectMatMul mm hn1
    rw [Real.rpow_two]
    exact_mod_cast (by simpa [sq] using this : n ^ 2 ≤ T n)
  have hub : (T n : ℝ) ≤ c * (n : ℝ) ^ τ := hT n hn1
  have hpow : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 - τ) * (n : ℝ) ^ τ := by
    rw [← Real.rpow_add hnR]; ring_nf
  have hntau_pos : (0 : ℝ) < (n : ℝ) ^ τ := Real.rpow_pos_of_pos hnR τ
  have hstrict : c * (n : ℝ) ^ τ < (n : ℝ) ^ (2 - τ) * (n : ℝ) ^ τ :=
    mul_lt_mul_of_pos_right (by linarith) hntau_pos
  linarith

/-- `2 ≤ rectMatMulExponent σ` for every `0 ≤ σ`. -/
theorem two_le_rectMatMulExponent {σ : ℝ} (hσ0 : 0 ≤ σ) : 2 ≤ rectMatMulExponent σ :=
  le_csInf ⟨2 + σ, admissibleRectExponent_two_add hσ0⟩ fun _ h ↦ two_le_of_admissibleRectExponent h

/-- `rectMatMulExponent σ ≤ 2 + σ` for every `0 ≤ σ`. -/
theorem rectMatMulExponent_le_two_add {σ : ℝ} (hσ0 : 0 ≤ σ) :
    rectMatMulExponent σ ≤ 2 + σ :=
  csInf_le ⟨2, fun _ h ↦ two_le_of_admissibleRectExponent h⟩ (admissibleRectExponent_two_add hσ0)

/-- For every `0 ≤ σ` and `ε > 0`, there exists an admissible exponent `τ` with
`2 ≤ τ < rectMatMulExponent σ + ε` realized by a concrete deterministic width-blind
`RectMatMulSubroutine`. -/
theorem exists_subroutine_of_rectMatMulExponent_add {σ ε : ℝ} (hσ0 : 0 ≤ σ) (hε : 0 < ε) :
    ∃ (τ : ℝ) (r : ℕ) (T : ℕ → ℕ) (mm : RectMatMulSubroutine σ T r) (c : ℝ),
      2 ≤ τ ∧ τ < rectMatMulExponent σ + ε ∧ 0 < c ∧
      (∀ n : ℕ, 1 ≤ n → (T n : ℝ) ≤ c * (n : ℝ) ^ τ) ∧
      (∀ n : ℕ, 1 ≤ n → (mm.scratch n : ℝ) ≤ c * (n : ℝ) ^ τ) := by
  have hne : { τ : ℝ | AdmissibleRectExponent σ τ }.Nonempty :=
    ⟨2 + σ, admissibleRectExponent_two_add hσ0⟩
  obtain ⟨τ, hτ_adm, hτ_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  obtain ⟨r, T, mm, c, hc, hT, hS⟩ := hτ_adm
  exact ⟨τ, r, T, mm, c, two_le_of_admissibleRectExponent ⟨r, T, mm, c, hc, hT, hS⟩,
    hτ_lt, hc, hT, hS⟩

end Papers.arxiv_2606_25612
