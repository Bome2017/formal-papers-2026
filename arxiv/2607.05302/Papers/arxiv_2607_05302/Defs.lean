module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Clausecker, Florian Schintke,
   "Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort", arXiv:2607.05302,
   https://arxiv.org/abs/2607.05302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Basic

/-!
# Radsort data structures, `blockat`, `sizeOfNextBlock`, and `setup` (Sections 2.1–2.2)

This module formalizes Radsort's memory layout and state representation from Sections 2.1–2.2 of
Clausecker & Schintke (`arXiv:2607.05302`, `main.tex:166-435`):

* Equation (1) (`blockat`, `main.tex:176-182`) mapping physical block indices `0 .. n_π - 1` into
  the scratch array `T` (indices `< 2σ`) and input array `A` (indices `2σ .. n_π - 1`).
* Algorithm 3 (`sizeOfNextBlock`, `main.tex:208-220`), together with public counterexamples
  (`sizeOfNextBlockLiteral_counterexample`, `sizeOfNextBlockLiteral_false_positive_counterexample`)
  showing that the literal test `π[i] = i_{i_P}` on `main.tex:213` fails on post-`setup` states
  because `P` stores logical indices rather than physical block indices, and the repaired
  logical-index test `i = i_{i_P}`.
* The five data invariants (`DataInvariant`, `main.tex:412-419`).
* Algorithm 4 (`setup`, `main.tex:421-435`) and the proof that `setup` establishes all five data
  invariants (`setup_dataInvariant`).

## Main definitions

* `Papers.arxiv_2607_05302.numBlocks`: total physical block count `n_π = ⌊n / b⌋ + 2σ`.
* `Papers.arxiv_2607_05302.Memory`: paired arrays `(A, T)` with `readBlockAt`, `writeBlockAt`,
  `copyBlock`, and `readBlockPrefix`.
* `Papers.arxiv_2607_05302.RadsortState`: state `(mem, f, perm, partialBlocks)`.
* `Papers.arxiv_2607_05302.sizeOfNextBlockLiteral` and `sizeOfNextBlock`: Algorithm 3.
* `Papers.arxiv_2607_05302.logicalElements`: elements obtained by traversing logical blocks
  `σ .. f - 1` with `sizeOfNextBlock`.
* `Papers.arxiv_2607_05302.PartialTableValidAt` and `DataInvariant`: the five data invariants.
* `Papers.arxiv_2607_05302.setup`: Algorithm 4.

## Main results

* `Papers.arxiv_2607_05302.sizeOfNextBlockLiteral_counterexample`: refutation of literal
  `π[i] = i_{i_P}` in Algorithm 3 (`main.tex:213`).
* `Papers.arxiv_2607_05302.PartialTableValidAt.logicalElements_eq_flatMap`: characterization of
  the stateful `sizeOfNextBlock` traversal via per-block lengths `blockLenAt`.
* `Papers.arxiv_2607_05302.DataInvariant.fill_ge_min`: `σ + ⌊n / b⌋ + 1 ≤ f`.
* `Papers.arxiv_2607_05302.setup_dataInvariant`: Algorithm 4 establishes all five invariants.
-/

public section

namespace Papers.arxiv_2607_05302

/-- Total number of physical blocks `n_π = ⌊n / b⌋ + 2σ` (`main.tex:245`). -/
@[expose] def numBlocks (n σ b : ℕ) : ℕ := n / b + 2 * σ

/-- Expansion of `numBlocks n σ b` into full input blocks plus `2σ` scratch blocks. -/
theorem numBlocks_eq_div_add (n σ b : ℕ) : numBlocks n σ b = n / b + 2 * σ := by rfl

/-- Physical memory backing Radsort: input/output array `A` of length `n` and scratch buffer `T`
of length `2σb` (`main.tex:240,246`). -/
@[ext] structure Memory (α : Type*) (n σ b : ℕ) where
  /-- Input/output array `A` of length `n`. -/
  A : Fin n → α
  /-- Scratch array `T` holding `2σ` blocks of `b` elements each. -/
  T : Fin (2 * σ * b) → α

section MemoryOps

variable {α : Type*} {n σ b : ℕ}

/-- In-bounds proof for scratch buffer access `T[p * b + j]` when `p < 2σ` and `j < b`. -/
theorem scratch_index_lt {p j : ℕ} (hp : p < 2 * σ) (hj : j < b) :
    p * b + j < 2 * σ * b := by
  have h1 : (p + 1) * b ≤ 2 * σ * b := Nat.mul_le_mul_right b hp
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- In-bounds proof for array block access `A[(p - 2σ) * b + j]` when `2σ ≤ p < n_π` and
`j < b`. -/
theorem array_block_index_lt {p j : ℕ} (hpLo : 2 * σ ≤ p) (hpHi : p < numBlocks n σ b)
    (hj : j < b) : (p - 2 * σ) * b + j < n := by
  have hq : p - 2 * σ + 1 ≤ n / b := by
    unfold numBlocks at hpHi
    omega
  have h1 : (p - 2 * σ + 1) * b ≤ (n / b) * b := Nat.mul_le_mul_right b hq
  have h2 : (n / b) * b ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le n b
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Read element `j` of physical block `p` via `blockat(p)[j]` (Equation (1), `main.tex:176-182`).
Indices `p < 2σ` read from `T[p * b + j]`; indices `2σ ≤ p < n_π` read from
`A[(p - 2σ) * b + j]`. -/
def readBlockAt (mem : Memory α n σ b) (p : Fin (numBlocks n σ b)) (j : Fin b) : α :=
  if hp : p.val < 2 * σ then
    mem.T ⟨p.val * b + j.val, scratch_index_lt hp j.isLt⟩
  else
    mem.A ⟨(p.val - 2 * σ) * b + j.val, array_block_index_lt (Nat.le_of_not_lt hp) p.isLt j.isLt⟩

/-- Write value `v` to element `j` of physical block `p` via `blockat(p)[j]` (Equation (1)). -/
def writeBlockAt (mem : Memory α n σ b) (p : Fin (numBlocks n σ b)) (j : Fin b) (v : α) :
    Memory α n σ b :=
  if hp : p.val < 2 * σ then
    { mem with
      T := Function.update mem.T ⟨p.val * b + j.val, scratch_index_lt hp j.isLt⟩ v }
  else
    { mem with
      A := Function.update mem.A
        ⟨(p.val - 2 * σ) * b + j.val, array_block_index_lt (Nat.le_of_not_lt hp) p.isLt j.isLt⟩ v }

/-- Copy all `b` elements of physical block `src` into physical block `dst`. -/
def copyBlock (mem : Memory α n σ b) (src dst : Fin (numBlocks n σ b)) : Memory α n σ b :=
  (List.finRange b).foldl (fun m j => writeBlockAt m dst j (readBlockAt mem src j)) mem

/-- Read the first `min l b` elements of physical block `p` in order `0 .. min l b - 1`. -/
def readBlockPrefix (mem : Memory α n σ b) (p : Fin (numBlocks n σ b)) (l : ℕ) : List α :=
  ((List.finRange b).take l).map (readBlockAt mem p)

/-- Reading a block in `T` (`p < 2σ`) accesses `T[p * b + j]`. -/
theorem readBlockAt_in_T (mem : Memory α n σ b) {p : Fin (numBlocks n σ b)} (hp : p.val < 2 * σ)
    (j : Fin b) :
    readBlockAt mem p j = mem.T ⟨p.val * b + j.val, scratch_index_lt hp j.isLt⟩ := by
  simp [readBlockAt, hp]

/-- Reading a block in `A` (`2σ ≤ p`) accesses `A[(p - 2σ) * b + j]`. -/
theorem readBlockAt_in_A (mem : Memory α n σ b) {p : Fin (numBlocks n σ b)} (hp : 2 * σ ≤ p.val)
    (j : Fin b) :
    readBlockAt mem p j =
      mem.A ⟨(p.val - 2 * σ) * b + j.val, array_block_index_lt hp p.isLt j.isLt⟩ := by
  have hnot : ¬p.val < 2 * σ := Nat.not_lt.mpr hp
  simp [readBlockAt, hnot]

/-- Reading at the exact `(p, j)` just written returns the written value. -/
@[simp]
theorem readBlockAt_writeBlockAt_self (mem : Memory α n σ b) (p : Fin (numBlocks n σ b))
    (j : Fin b) (v : α) :
    readBlockAt (writeBlockAt mem p j v) p j = v := by
  unfold readBlockAt writeBlockAt
  split_ifs with hp
  · simp
  · simp

private theorem block_offset_ne_of_ne {p₁ p₂ j₁ j₂ b : ℕ} (hj₁ : j₁ < b) (hj₂ : j₂ < b)
    (hne : p₁ ≠ p₂ ∨ j₁ ≠ j₂) : p₁ * b + j₁ ≠ p₂ * b + j₂ := by
  intro heq
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hj₁
  have hdiv : (p₁ * b + j₁) / b = (p₂ * b + j₂) / b := congrArg (· / b) heq
  have hmod : (p₁ * b + j₁) % b = (p₂ * b + j₂) % b := congrArg (· % b) heq
  rw [Nat.mul_comm p₁ b, Nat.mul_comm p₂ b] at hdiv hmod
  rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂,
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
  rcases hne with hp | hj
  · exact hp hdiv
  · exact hj hmod

/-- Writing to `(p₁, j₁)` leaves any distinct position `(p₂, j₂)` unchanged. -/
theorem readBlockAt_writeBlockAt_of_ne (mem : Memory α n σ b) {p₁ p₂ : Fin (numBlocks n σ b)}
    {j₁ j₂ : Fin b} (v : α) (hne : p₁ ≠ p₂ ∨ j₁ ≠ j₂) :
    readBlockAt (writeBlockAt mem p₁ j₁ v) p₂ j₂ = readBlockAt mem p₂ j₂ := by
  unfold readBlockAt writeBlockAt
  by_cases hp₁ : p₁.val < 2 * σ <;> by_cases hp₂ : p₂.val < 2 * σ
  · simp only [hp₁, hp₂, ↓reduceDIte]
    have hidx : (⟨p₂.val * b + j₂.val, scratch_index_lt hp₂ j₂.isLt⟩ : Fin (2 * σ * b)) ≠
        ⟨p₁.val * b + j₁.val, scratch_index_lt hp₁ j₁.isLt⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      exact block_offset_ne_of_ne j₂.isLt j₁.isLt
        (hne.imp (fun h => fun hval => h (Fin.ext hval.symm))
          (fun h => fun hval => h (Fin.ext hval.symm))) hv
    exact Function.update_of_ne hidx v mem.T
  · simp [hp₁, hp₂]
  · simp [hp₁, hp₂]
  · simp only [hp₁, hp₂, ↓reduceDIte]
    have hidx :
        (⟨(p₂.val - 2 * σ) * b + j₂.val,
          array_block_index_lt (Nat.le_of_not_lt hp₂) p₂.isLt j₂.isLt⟩ : Fin n) ≠
        ⟨(p₁.val - 2 * σ) * b + j₁.val,
          array_block_index_lt (Nat.le_of_not_lt hp₁) p₁.isLt j₁.isLt⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      have hne' : p₂.val - 2 * σ ≠ p₁.val - 2 * σ ∨ j₂.val ≠ j₁.val := by
        rcases hne with hp | hj
        · left
          intro hsub
          apply hp
          apply Fin.ext
          omega
        · right
          intro hval
          exact hj (Fin.ext hval.symm)
      exact block_offset_ne_of_ne j₂.isLt j₁.isLt hne' hv
    exact Function.update_of_ne hidx v mem.A

/-- Writing to physical block `p₁` does not affect any other physical block `p₂ ≠ p₁`. -/
theorem readBlockAt_writeBlockAt_of_ne_block (mem : Memory α n σ b)
    {p₁ p₂ : Fin (numBlocks n σ b)} (hne : p₁ ≠ p₂) (j₁ j₂ : Fin b) (v : α) :
    readBlockAt (writeBlockAt mem p₁ j₁ v) p₂ j₂ = readBlockAt mem p₂ j₂ :=
  readBlockAt_writeBlockAt_of_ne mem v (Or.inl hne)

/-- Writing to any physical block leaves the tail elements `A[b * ⌊n / b⌋ .. n - 1]` unchanged. -/
theorem writeBlockAt_A_tail (mem : Memory α n σ b) (p : Fin (numBlocks n σ b)) (j : Fin b)
    (v : α) (k : Fin n) (hk : (n / b) * b ≤ k.val) :
    (writeBlockAt mem p j v).A k = mem.A k := by
  unfold writeBlockAt
  split_ifs with hp
  · rfl
  · have hne : k ≠ ⟨(p.val - 2 * σ) * b + j.val,
        array_block_index_lt (Nat.le_of_not_lt hp) p.isLt j.isLt⟩ := by
      intro heq
      have hv : k.val = (p.val - 2 * σ) * b + j.val := congrArg Fin.val heq
      have hlt : (p.val - 2 * σ) * b + j.val < (n / b) * b := by
        have hq : p.val - 2 * σ + 1 ≤ n / b := by
          have hpHi := p.isLt
          unfold numBlocks at hpHi
          omega
        have hmul : (p.val - 2 * σ + 1) * b ≤ (n / b) * b := Nat.mul_le_mul_right b hq
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      omega
    exact Function.update_of_ne hne v mem.A

/-- Writing to a physical block in `T` (`p < 2σ`) leaves the entire array `A` unchanged. -/
theorem writeBlockAt_A_of_lt (mem : Memory α n σ b) {p : Fin (numBlocks n σ b)}
    (hp : p.val < 2 * σ) (j : Fin b) (v : α) :
    (writeBlockAt mem p j v).A = mem.A := by
  simp [writeBlockAt, hp]

/-- Writing to physical block `p₁` leaves `A[k]` unchanged whenever `k < (p₁ - 2σ) * b`. -/
theorem writeBlockAt_A_of_lt_block (mem : Memory α n σ b) {p : Fin (numBlocks n σ b)}
    (j : Fin b) (v : α) (k : Fin n) (hk : 2 * σ ≤ p.val → k.val < (p.val - 2 * σ) * b) :
    (writeBlockAt mem p j v).A k = mem.A k := by
  unfold writeBlockAt
  split_ifs with hp
  · rfl
  · have hlt := hk (Nat.le_of_not_lt hp)
    have hne : k ≠ ⟨(p.val - 2 * σ) * b + j.val,
        array_block_index_lt (Nat.le_of_not_lt hp) p.isLt j.isLt⟩ := by
      intro heq
      have hv : k.val = (p.val - 2 * σ) * b + j.val := congrArg Fin.val heq
      omega
    exact Function.update_of_ne hne v mem.A

private theorem copyBlock_foldl_prefix (mem : Memory α n σ b) (src dst : Fin (numBlocks n σ b))
    (m : ℕ) (hm : m ≤ b) :
    let m' := ((List.finRange b).take m).foldl
      (fun acc j => writeBlockAt acc dst j (readBlockAt mem src j)) mem
    (∀ (j : Fin b), j.val < m → readBlockAt m' dst j = readBlockAt mem src j) ∧
    (∀ (p : Fin (numBlocks n σ b)) (j : Fin b),
      p ≠ dst → readBlockAt m' p j = readBlockAt mem p j) ∧
    (∀ (k : Fin n), (2 * σ ≤ dst.val → k.val < (dst.val - 2 * σ) * b) → m'.A k = mem.A k) := by
  induction m with
  | zero =>
      refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ m ih =>
      have hm' : m < b := Nat.lt_of_succ_le hm
      obtain ⟨ihSelf, ihOther, ihA⟩ := ih (Nat.le_of_lt hm')
      have htake : (List.finRange b).take (m + 1) =
          (List.finRange b).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm'])]
        simp
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        by_cases hjm : j.val = m
        · have hfin : j = ⟨m, hm'⟩ := Fin.ext hjm
          rw [hfin, readBlockAt_writeBlockAt_self]
        · have hne : (⟨m, hm'⟩ : Fin b) ≠ j := fun h => hjm (congrArg Fin.val h).symm
          rw [readBlockAt_writeBlockAt_of_ne _ _ (Or.inr hne)]
          exact ihSelf j (by omega)
      · intro p j hne
        rw [readBlockAt_writeBlockAt_of_ne_block _ hne.symm]
        exact ihOther p j hne
      · intro k hk
        rw [writeBlockAt_A_of_lt_block _ _ _ k hk]
        exact ihA k hk

/-- After `copyBlock mem src dst`, reading block `dst` returns block `src` of `mem`. -/
theorem readBlockAt_copyBlock_self (mem : Memory α n σ b) (src dst : Fin (numBlocks n σ b))
    (j : Fin b) :
    readBlockAt (copyBlock mem src dst) dst j = readBlockAt mem src j := by
  have h := (copyBlock_foldl_prefix mem src dst b (le_refl b)).1 j j.isLt
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- `copyBlock mem src dst` leaves every physical block `p ≠ dst` unchanged. -/
theorem readBlockAt_copyBlock_of_ne (mem : Memory α n σ b) (src dst p : Fin (numBlocks n σ b))
    (hne : p ≠ dst) (j : Fin b) :
    readBlockAt (copyBlock mem src dst) p j = readBlockAt mem p j := by
  have h := (copyBlock_foldl_prefix mem src dst b (le_refl b)).2.1 p j hne
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- `copyBlock mem src dst` leaves `A[k]` unchanged for all `k` strictly before block `dst`. -/
theorem copyBlock_A_of_lt_block (mem : Memory α n σ b) (src dst : Fin (numBlocks n σ b))
    (k : Fin n) (hk : 2 * σ ≤ dst.val → k.val < (dst.val - 2 * σ) * b) :
    (copyBlock mem src dst).A k = mem.A k := by
  have h := (copyBlock_foldl_prefix mem src dst b (le_refl b)).2.2 k hk
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- Length of `readBlockPrefix mem p l` is `min l b`. -/
@[simp]
theorem length_readBlockPrefix (mem : Memory α n σ b) (p : Fin (numBlocks n σ b)) (l : ℕ) :
    (readBlockPrefix mem p l).length = min l b := by
  simp [readBlockPrefix]

/-- `readBlockPrefix` of zero elements is empty. -/
@[simp]
theorem readBlockPrefix_zero (mem : Memory α n σ b) (p : Fin (numBlocks n σ b)) :
    readBlockPrefix mem p 0 = [] := by
  simp [readBlockPrefix]

/-- Extending `readBlockPrefix` by one element appends `readBlockAt mem p j`. -/
theorem readBlockPrefix_succ (mem : Memory α n σ b) (p : Fin (numBlocks n σ b)) (j : Fin b) :
    readBlockPrefix mem p (j.val + 1) =
      readBlockPrefix mem p j.val ++ [readBlockAt mem p j] := by
  unfold readBlockPrefix
  have htake : (List.finRange b).take (j.val + 1) = (List.finRange b).take j.val ++ [j] := by
    rw [List.take_succ_eq_append_getElem (by simp [j.isLt])]
    simp
  rw [htake, List.map_append, List.map_cons, List.map_nil]

/-- The `i`-th element of `readBlockPrefix mem p l` is `readBlockAt mem p ⟨i, _⟩`. -/
theorem getElem_readBlockPrefix (mem : Memory α n σ b) (p : Fin (numBlocks n σ b))
    (l i : ℕ) (hi : i < (readBlockPrefix mem p l).length) :
    (readBlockPrefix mem p l)[i]'hi =
      readBlockAt mem p ⟨i, by simp only [length_readBlockPrefix] at hi; omega⟩ := by
  simp only [readBlockPrefix, List.getElem_map, List.getElem_take, List.getElem_finRange]
  rfl

/-- Two memories agreeing pointwise on physical block `p` have equal `readBlockPrefix`. -/
theorem readBlockPrefix_congr {mem₁ mem₂ : Memory α n σ b} {p₁ p₂ : Fin (numBlocks n σ b)}
    (h : ∀ j : Fin b, readBlockAt mem₁ p₁ j = readBlockAt mem₂ p₂ j) (l : ℕ) :
    readBlockPrefix mem₁ p₁ l = readBlockPrefix mem₂ p₂ l := by
  unfold readBlockPrefix
  apply List.map_congr_left
  intro j _
  exact h j

/-- Writing to a different physical block leaves `readBlockPrefix` unchanged. -/
theorem readBlockPrefix_writeBlockAt_of_ne (mem : Memory α n σ b)
    {p₁ p₂ : Fin (numBlocks n σ b)} (hne : p₁ ≠ p₂) (j : Fin b) (v : α) (l : ℕ) :
    readBlockPrefix (writeBlockAt mem p₁ j v) p₂ l = readBlockPrefix mem p₂ l := by
  unfold readBlockPrefix
  apply List.map_congr_left
  intro j' _
  exact readBlockAt_writeBlockAt_of_ne_block mem hne j j' v

/-- Writing at offset `l` of physical block `p` extends `readBlockPrefix mem p l` by `[v]`. -/
theorem readBlockPrefix_writeBlockAt_succ (mem : Memory α n σ b) (p : Fin (numBlocks n σ b))
    (j : Fin b) (v : α) :
    readBlockPrefix (writeBlockAt mem p j v) p (j.val + 1) =
      readBlockPrefix mem p j.val ++ [v] := by
  unfold readBlockPrefix
  have htake : (List.finRange b).take (j.val + 1) = (List.finRange b).take j.val ++ [j] := by
    rw [List.take_succ_eq_append_getElem (by simp [j.isLt])]
    simp
  rw [htake, List.map_append, List.map_cons, List.map_nil, readBlockAt_writeBlockAt_self]
  congr 1
  apply List.map_congr_left
  intro j' hj'
  have hj'_lt : j'.val < j.val := by
    rw [List.mem_iff_getElem] at hj'
    rcases hj' with ⟨idx, hidx, rfl⟩
    simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
    simp [hidx.1]
  have hne : j ≠ j' := fun h => by omega
  exact readBlockAt_writeBlockAt_of_ne mem v (Or.inr hne)

/-- Copying block `src` to `dst` transfers its prefix of any length `l`. -/
theorem readBlockPrefix_copyBlock_self (mem : Memory α n σ b) (src dst : Fin (numBlocks n σ b))
    (l : ℕ) :
    readBlockPrefix (copyBlock mem src dst) dst l = readBlockPrefix mem src l := by
  unfold readBlockPrefix
  apply List.map_congr_left
  intro j _
  exact readBlockAt_copyBlock_self mem src dst j

/-- Copying block `src` to `dst` preserves `readBlockPrefix` of any block `p ≠ dst`. -/
theorem readBlockPrefix_copyBlock_of_ne (mem : Memory α n σ b)
    (src dst p : Fin (numBlocks n σ b)) (hne : p ≠ dst) (l : ℕ) :
    readBlockPrefix (copyBlock mem src dst) p l = readBlockPrefix mem p l := by
  unfold readBlockPrefix
  apply List.map_congr_left
  intro j _
  exact readBlockAt_copyBlock_of_ne mem src dst p hne j

end MemoryOps

/-- Full persistent state of Radsort between rounds (`main.tex:238-251`). -/
@[ext] structure RadsortState (α : Type*) (n σ b : ℕ) where
  /-- Physical memory `(A, T)`. -/
  mem : Memory α n σ b
  /-- Fill level `f`: allocated blocks occupy logical indices `σ .. f - 1`. -/
  f : ℕ
  /-- Block permutation `π` mapping logical index to physical block index. -/
  perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)
  /-- Partial-block table `P` storing up to `σ` pairs `(logicalIndex, length)`. -/
  partialBlocks : Fin σ → ℕ × ℕ

section StateAndInvariants

variable {α : Type*} {n σ b : ℕ}

/-- Literal Algorithm 3 (`sizeOfNextBlock`, `main.tex:208-220`) with the source condition
`π[i] = i_{i_P}` (`main.tex:213`). See `sizeOfNextBlockLiteral_counterexample` showing that
comparing the physical index `π[i]` against the logical index stored in `P[i_P]` fails on
post-`setup` states. -/
def sizeOfNextBlockLiteral (st : RadsortState α n σ b) (i iP : ℕ) : ℕ × ℕ :=
  if h : iP < σ ∧ i < numBlocks n σ b then
    let entry := st.partialBlocks ⟨iP, h.1⟩
    if (st.perm ⟨i, h.2⟩).val = entry.1 then (entry.2, iP + 1) else (b, iP)
  else
    (b, iP)

/-- Repaired Algorithm 3 (`sizeOfNextBlock`, `main.tex:208-220`): tests logical index equality
`i = i_{i_P}`, consistent with Section 2.1 (`main.tex:202`), Algorithm 4 (`main.tex:431`),
Algorithm 6 (`main.tex:573`), Section 4 (`main.tex:724`), and Algorithm 8 (`main.tex:786`). -/
def sizeOfNextBlock (st : RadsortState α n σ b) (i iP : ℕ) : ℕ × ℕ :=
  if h : iP < σ then
    let entry := st.partialBlocks ⟨iP, h⟩
    if i = entry.1 then (entry.2, iP + 1) else (b, iP)
  else
    (b, iP)

/-- Stateful traversal of `k` consecutive logical blocks starting at logical index `start` with
partial-block cursor `iP`, using `sizeOfNextBlock`. -/
def logicalElementsFrom (st : RadsortState α n σ b) : ℕ → ℕ → ℕ → List α
  | _, 0, _ => []
  | start, k + 1, iP =>
      let res := sizeOfNextBlock st start iP
      let blk :=
        if h : start < numBlocks n σ b then
          readBlockPrefix st.mem (st.perm ⟨start, h⟩) res.1
        else
          []
      blk ++ logicalElementsFrom st (start + 1) k res.2

/-- Logical element sequence represented by `st`: concatenation of the used elements of logical
blocks `σ .. f - 1` traversed using `sizeOfNextBlock` starting at `i_P = 0`. -/
def logicalElements (st : RadsortState α n σ b) : List α :=
  logicalElementsFrom st σ (st.f - σ) 0

/-- Direct length of logical block `i` determined by searching `st.partialBlocks` for `i`. -/
def blockLenAt (st : RadsortState α n σ b) (i : ℕ) : ℕ :=
  match (List.finRange σ).find? (fun r => decide ((st.partialBlocks r).1 = i)) with
  | some r => (st.partialBlocks r).2
  | none => b

/-- Validity of the partial-block table `P` with `k` active entries (`1 ≤ k ≤ σ`), corresponding
to Data Invariants (2) and (3) (`main.tex:414-415`) and Section 2.1 (`main.tex:201-206`). -/
structure PartialTableValidAt (st : RadsortState α n σ b) (k : ℕ) : Prop where
  /-- At least one active partial block (`f - 1` is always partial). -/
  active_pos : 1 ≤ k
  /-- At most `σ` active partial blocks. -/
  active_le : k ≤ σ
  /-- Active partial blocks are listed in strictly ascending order of logical index. -/
  strictMono : ∀ (r₁ r₂ : Fin σ), r₁.val < r₂.val → r₂.val < k →
    (st.partialBlocks r₁).1 < (st.partialBlocks r₂).1
  /-- Every active partial block lies at an allocated logical index `≥ σ`. -/
  active_ge : ∀ (r : Fin σ), r.val < k → σ ≤ (st.partialBlocks r).1
  /-- Every active partial block has used length strictly less than `b`. -/
  active_len_lt : ∀ (r : Fin σ), r.val < k → (st.partialBlocks r).2 < b
  /-- Data Invariant (3): the final allocated logical block `f - 1` is the last active entry. -/
  last_eq : ∀ (h : k - 1 < σ), (st.partialBlocks ⟨k - 1, h⟩).1 = st.f - 1
  /-- Any unused tail entries in `P` carry sentinel logical indices `≥ f`. -/
  inactive_ge : ∀ (r : Fin σ), k ≤ r.val → st.f ≤ (st.partialBlocks r).1

/-- All five Data Invariants of Radsort (`main.tex:412-419`):
1. `π` is a permutation of `0 .. n_π - 1`;
2. `P` tracks partial blocks in strictly ascending order of logical index;
3. logical block `f - 1` is a partial block;
4. logical indices `0 .. σ - 1` and `f .. n_π - 1` are unallocated;
5. logical indices `σ .. f - 1` concatenate to `expected` of length `n`. -/
structure DataInvariant (st : RadsortState α n σ b) (expected : List α) : Prop where
  /-- Data Invariant (1): `π` is a bijection on `Fin n_π`. -/
  perm_bijective : Function.Bijective st.perm
  /-- Lower fill bound: at least one allocated block (`σ < f`). -/
  sigma_lt_f : σ < st.f
  /-- Upper fill bound: allocated blocks fit inside `0 .. n_π - 1` (`f ≤ n_π`). -/
  f_le_numBlocks : st.f ≤ numBlocks n σ b
  /-- Data Invariants (2) and (3): valid partial-block table `P`. -/
  exists_partial : ∃ k, PartialTableValidAt st k
  /-- Data Invariant (5): used elements of logical blocks `σ .. f - 1` equal `expected`. -/
  logical_eq : logicalElements st = expected
  /-- The expected logical sequence has total length `n`. -/
  expected_length : expected.length = n

/-- Strictly ascending active entries imply that every active index is `< f`. -/
theorem PartialTableValidAt.active_lt {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) (r : Fin σ) (hr : r.val < k) :
    (st.partialBlocks r).1 < st.f := by
  have hk1 := hp.active_pos
  have hk2 := hp.active_le
  have hk_last : k - 1 < σ := by omega
  have hlast := hp.last_eq hk_last
  by_cases heq : r.val = k - 1
  · have hfin : r = ⟨k - 1, hk_last⟩ := Fin.ext heq
    rw [hfin, hlast]
    omega
  · have hlt := hp.strictMono r ⟨k - 1, hk_last⟩ (by dsimp only; omega) (by dsimp only; omega)
    rw [hlast] at hlt
    omega

/-- In a valid partial table, `blockLenAt st i` is always `≤ b`. -/
theorem PartialTableValidAt.blockLenAt_le {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (i : ℕ) (hi : i < st.f) :
    blockLenAt st i ≤ b := by
  unfold blockLenAt
  cases hfind : (List.finRange σ).find? (fun r => decide ((st.partialBlocks r).1 = i)) with
  | none => exact le_refl b
  | some r =>
      have hpred := List.find?_some hfind
      rw [decide_eq_true_eq] at hpred
      by_cases hr : r.val < k
      · exact Nat.le_of_lt (hp.active_len_lt r hr)
      · have hge := hp.inactive_ge r (Nat.le_of_not_lt hr)
        omega

/-- In a valid partial table, logical block `f - 1` has `blockLenAt st (f - 1) < b`. -/
theorem PartialTableValidAt.blockLenAt_last_lt {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) :
    blockLenAt st (st.f - 1) < b := by
  unfold blockLenAt
  have hk1 := hp.active_pos
  have hk2 := hp.active_le
  have hlast_lt : k - 1 < σ := by omega
  have hlast_eq : (st.partialBlocks ⟨k - 1, hlast_lt⟩).1 = st.f - 1 := hp.last_eq hlast_lt
  cases hfind : (List.finRange σ).find? (fun r => decide ((st.partialBlocks r).1 = st.f - 1)) with
  | none =>
      have hmem := List.mem_finRange (⟨k - 1, hlast_lt⟩ : Fin σ)
      have hfalse := List.find?_eq_none.mp hfind ⟨k - 1, hlast_lt⟩ hmem
      simp [hlast_eq] at hfalse
  | some r =>
      have hpred := List.find?_some hfind
      rw [decide_eq_true_eq] at hpred
      by_cases hr : r.val < k
      · exact hp.active_len_lt r hr
      · have hge := hp.inactive_ge r (Nat.le_of_not_lt hr)
        omega

/-- In a valid partial table, `blockLenAt st i` equals `(P[r]).2` when `r < k` matches `i`. -/
theorem PartialTableValidAt.blockLenAt_of_active {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) (r : Fin σ) (hr : r.val < k) :
    blockLenAt st (st.partialBlocks r).1 = (st.partialBlocks r).2 := by
  unfold blockLenAt
  cases hfind : (List.finRange σ).find?
      (fun q => decide ((st.partialBlocks q).1 = (st.partialBlocks r).1)) with
  | none =>
      have hfalse := List.find?_eq_none.mp hfind r (List.mem_finRange r)
      simp at hfalse
  | some q =>
      have hpred := List.find?_some hfind
      rw [decide_eq_true_eq] at hpred
      have hq_lt : q.val < k := by
        by_contra hge
        have h1 := hp.inactive_ge q (Nat.le_of_not_lt hge)
        have h2 := hp.active_lt hσf r hr
        omega
      have hqr : q = r := by
        rcases lt_trichotomy q.val r.val with hlt | heq | hgt
        · exact absurd (hp.strictMono q r hlt hr) (by omega)
        · exact Fin.ext heq
        · exact absurd (hp.strictMono r q hgt hq_lt) (by omega)
      rw [hqr]

/-- In a valid partial table, `blockLenAt st i = b` if `i < f` does not match any active entry. -/
theorem PartialTableValidAt.blockLenAt_of_not_active {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) {i : ℕ} (hi : i < st.f)
    (hnone : ∀ (r : Fin σ), r.val < k → (st.partialBlocks r).1 ≠ i) :
    blockLenAt st i = b := by
  unfold blockLenAt
  cases hfind : (List.finRange σ).find? (fun r => decide ((st.partialBlocks r).1 = i)) with
  | none => rfl
  | some r =>
      have hpred := List.find?_some hfind
      rw [decide_eq_true_eq] at hpred
      by_cases hr : r.val < k
      · exact absurd hpred (hnone r hr)
      · have hge := hp.inactive_ge r (Nat.le_of_not_lt hr)
        omega

/-- Cursor invariant: `iP` is the exact position in `P[0..k-1]` of the first active partial block
at logical index `≥ start`. -/
def PartialCursorValid (st : RadsortState α n σ b) (k start iP : ℕ) : Prop :=
  iP ≤ k ∧
    (∀ (r : Fin σ), r.val < iP → (st.partialBlocks r).1 < start) ∧
    (∀ (r : Fin σ), iP ≤ r.val → r.val < k → start ≤ (st.partialBlocks r).1)

/-- At the start of traversal (`start = σ`, `iP = 0`), the cursor invariant holds. -/
theorem PartialTableValidAt.cursor_init {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) :
    PartialCursorValid st k σ 0 :=
  ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun r _ hr => hp.active_ge r hr⟩

/-- One step of `sizeOfNextBlock` returns `(blockLenAt st i, iP')` and advances
`PartialCursorValid` from `i` to `i + 1`. -/
theorem PartialTableValidAt.sizeOfNextBlock_step {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) {i iP : ℕ} (hi : i < st.f)
    (hcur : PartialCursorValid st k i iP) :
    (sizeOfNextBlock st i iP).1 = blockLenAt st i ∧
      PartialCursorValid st k (i + 1) (sizeOfNextBlock st i iP).2 := by
  obtain ⟨hiPk, hlt_i, hge_i⟩ := hcur
  unfold sizeOfNextBlock
  by_cases hiP_lt : iP < k
  · have hiP_σ : iP < σ := Nat.lt_of_lt_of_le hiP_lt hp.active_le
    simp only [hiP_σ, ↓reduceDIte]
    have hge_self : i ≤ (st.partialBlocks ⟨iP, hiP_σ⟩).1 :=
      hge_i ⟨iP, hiP_σ⟩ (by dsimp only; exact le_refl _) hiP_lt
    by_cases heq : i = (st.partialBlocks ⟨iP, hiP_σ⟩).1
    · simp only [heq, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (hp.blockLenAt_of_active hσf ⟨iP, hiP_σ⟩ hiP_lt).symm
      · omega
      · intro r hr
        by_cases hriP : r.val = iP
        · have hfin : r = ⟨iP, hiP_σ⟩ := Fin.ext hriP
          rw [hfin]
          omega
        · have hlt := hlt_i r (by omega)
          omega
      · intro r hr1 hr2
        have hstrict := hp.strictMono ⟨iP, hiP_σ⟩ r (by dsimp only; omega) hr2
        omega
    · simp only [heq, ↓reduceIte]
      have hgt_self : i < (st.partialBlocks ⟨iP, hiP_σ⟩).1 := Nat.lt_of_le_of_ne hge_self heq
      refine ⟨?_, hiPk, ?_, ?_⟩
      · refine (hp.blockLenAt_of_not_active hi ?_).symm
        intro r hr
        by_cases hr1 : r.val < iP
        · have := hlt_i r hr1
          omega
        · by_cases hr2 : r.val = iP
          · have hfin : r = ⟨iP, hiP_σ⟩ := Fin.ext hr2
            rw [hfin]
            exact Ne.symm heq
          · have := hp.strictMono ⟨iP, hiP_σ⟩ r (by dsimp only; omega) hr
            omega
      · intro r hr
        exact Nat.lt_succ_of_lt (hlt_i r hr)
      · intro r hr1 hr2
        by_cases hr_eq : r.val = iP
        · have hfin : r = ⟨iP, hiP_σ⟩ := Fin.ext hr_eq
          rw [hfin]
          omega
        · have := hp.strictMono ⟨iP, hiP_σ⟩ r (by dsimp only; omega) hr2
          omega
  · have hiP_eq : iP = k := by omega
    have hnone : ∀ (r : Fin σ), r.val < k → (st.partialBlocks r).1 ≠ i := by
      intro r hr
      have := hlt_i r (by omega)
      omega
    have hlen : blockLenAt st i = b := hp.blockLenAt_of_not_active hi hnone
    by_cases hiP_σ : iP < σ
    · have hge_inact : st.f ≤ (st.partialBlocks ⟨iP, hiP_σ⟩).1 :=
        hp.inactive_ge ⟨iP, hiP_σ⟩ (by dsimp only; omega)
      have hne : i ≠ (st.partialBlocks ⟨iP, hiP_σ⟩).1 := by omega
      simp only [hiP_σ, ↓reduceDIte, hne, ↓reduceIte]
      exact ⟨hlen.symm, hiPk, fun r hr => Nat.lt_succ_of_lt (hlt_i r hr),
        fun _ hr1 hr2 => by omega⟩
    · simp only [hiP_σ, ↓reduceDIte]
      exact ⟨hlen.symm, hiPk, fun r hr => Nat.lt_succ_of_lt (hlt_i r hr),
        fun _ hr1 hr2 => by omega⟩

/-- Expressing `logicalElementsFrom` as a `flatMap` over block indices using `blockLenAt`. -/
theorem PartialTableValidAt.logicalElementsFrom_eq_flatMap {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) :
    ∀ (len start iP : ℕ), start + len ≤ st.f → PartialCursorValid st k start iP →
      logicalElementsFrom st start len iP =
        (List.range len).flatMap fun m =>
          if h : start + m < numBlocks n σ b then
            readBlockPrefix st.mem (st.perm ⟨start + m, h⟩) (blockLenAt st (start + m))
          else [] := by
  intro len
  induction len with
  | zero =>
      intro start iP _ _
      simp [logicalElementsFrom]
  | succ len ih =>
      intro start iP hle hcur
      have hstart_lt : start < st.f := by omega
      obtain ⟨hlen, hcur'⟩ := hp.sizeOfNextBlock_step hσf hstart_lt hcur
      simp only [logicalElementsFrom]
      rw [hlen, ih (start + 1) (sizeOfNextBlock st start iP).2 (by omega) hcur',
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h0 : start + 0 = start := Nat.add_zero start
      simp only [h0]
      congr 1
      apply List.flatMap_congr
      intro m _
      have hadd : start + 1 + m = start + (m + 1) := by omega
      simp [hadd]

/-- Characterization of `logicalElements st` as a flatMap over logical blocks `σ .. f - 1`
with per-block lengths `blockLenAt st`. -/
theorem PartialTableValidAt.logicalElements_eq_flatMap {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) :
    logicalElements st =
      (List.range (st.f - σ)).flatMap fun m =>
        if h : σ + m < numBlocks n σ b then
          readBlockPrefix st.mem (st.perm ⟨σ + m, h⟩) (blockLenAt st (σ + m))
        else [] :=
  hp.logicalElementsFrom_eq_flatMap hσf (st.f - σ) σ 0 (by omega) hp.cursor_init

/-- Length of `logicalElements st` equals the sum of `blockLenAt st (σ + m)` over `m < f - σ`. -/
theorem PartialTableValidAt.length_logicalElements {st : RadsortState α n σ b} {k : ℕ}
    (hp : PartialTableValidAt st k) (hσf : σ < st.f) (hf : st.f ≤ numBlocks n σ b) :
    (logicalElements st).length =
      ((List.range (st.f - σ)).map fun m => blockLenAt st (σ + m)).sum := by
  rw [hp.logicalElements_eq_flatMap hσf, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range] at hm
  have hlt : σ + m < numBlocks n σ b := by omega
  simp only [hlt, ↓reduceDIte, length_readBlockPrefix]
  exact Nat.min_eq_left (hp.blockLenAt_le (σ + m) (by omega))

/-- Every state satisfying `DataInvariant` has fill level `f ≥ σ + ⌊n / b⌋ + 1` (needed by
`finalize`, Algorithm 7, `main.tex:596,611`). -/
theorem DataInvariant.fill_ge_min {st : RadsortState α n σ b} {expected : List α}
    (hb : 0 < b) (hinv : DataInvariant st expected) :
    σ + n / b + 1 ≤ st.f := by
  obtain ⟨k, hp⟩ := hinv.exists_partial
  have hlen : ((List.range (st.f - σ)).map fun m => blockLenAt st (σ + m)).sum = n := by
    calc
      ((List.range (st.f - σ)).map fun m => blockLenAt st (σ + m)).sum
          = (logicalElements st).length :=
        (hp.length_logicalElements hinv.sigma_lt_f hinv.f_le_numBlocks).symm
      _ = expected.length := congrArg List.length hinv.logical_eq
      _ = n := hinv.expected_length
  have hσf := hinv.sigma_lt_f
  have hsplit : st.f - σ = (st.f - σ - 1) + 1 := by omega
  have hsum_le :
      ((List.range (st.f - σ)).map fun m => blockLenAt st (σ + m)).sum <
        (st.f - σ) * b := by
    rw [hsplit, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hpref : ∀ t, t ≤ st.f - σ - 1 →
        ((List.range t).map fun m => blockLenAt st (σ + m)).sum ≤ t * b := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_mul, Nat.one_mul]
          have h1 := ih (by omega)
          have h2 := hp.blockLenAt_le (σ + t) (by omega)
          omega
    have h1 := hpref (st.f - σ - 1) (le_refl _)
    have hidx : σ + (st.f - σ - 1) = st.f - 1 := by omega
    have h2 : blockLenAt st (σ + (st.f - σ - 1)) < b := by
      rw [hidx]
      exact hp.blockLenAt_last_lt hinv.sigma_lt_f
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hlen] at hsum_le
  have hdiv : n / b < st.f - σ := (Nat.div_lt_iff_lt_mul hb).mpr hsum_le
  omega

end StateAndInvariants

section Setup

variable {α : Type*} {n σ b : ℕ}

/-- Initial permutation `π` constructed by Algorithm 4 (`setup`, `main.tex:426-428`):
- `π[0 .. σ - 1] = 0 .. σ - 1` (head start);
- `π[σ .. σ + ⌊n / b⌋ - 1] = 2σ .. n_π - 1` (full blocks of `A`);
- `π[σ + ⌊n / b⌋ .. n_π - 1] = σ .. 2σ - 1` (remaining scratch blocks). -/
def setupPerm (n σ b : ℕ) (i : Fin (numBlocks n σ b)) : Fin (numBlocks n σ b) :=
  if h1 : i.val < σ then
    ⟨i.val, by unfold numBlocks; have := Nat.zero_le (n / b); omega⟩
  else if h2 : i.val < σ + n / b then
    ⟨i.val + σ, by unfold numBlocks; have := Nat.zero_le (n / b); omega⟩
  else
    ⟨i.val - n / b, by
      have hi : i.val < n / b + 2 * σ := i.isLt
      have := Nat.zero_le (n / b)
      unfold numBlocks
      omega⟩

/-- Inverse of `setupPerm`, witnessing that `setupPerm` is a bijection on `Fin n_π`. -/
def setupPermInv (n σ b : ℕ) (j : Fin (numBlocks n σ b)) : Fin (numBlocks n σ b) :=
  if h1 : j.val < σ then
    ⟨j.val, by unfold numBlocks; have := Nat.zero_le (n / b); omega⟩
  else if h2 : j.val < 2 * σ then
    ⟨j.val + n / b, by unfold numBlocks; have := Nat.zero_le (n / b); omega⟩
  else
    ⟨j.val - σ, by
      have hj : j.val < n / b + 2 * σ := j.isLt
      have := Nat.zero_le (n / b)
      unfold numBlocks
      omega⟩

/-- `setupPerm` is a bijection on `Fin (numBlocks n σ b)` (Data Invariant (1)). -/
theorem setupPerm_bijective (n σ b : ℕ) : Function.Bijective (setupPerm n σ b) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨setupPermInv n σ b, ?_, ?_⟩
  · intro i
    apply Fin.ext
    have hi : i.val < n / b + 2 * σ := i.isLt
    have hq : 0 ≤ n / b := Nat.zero_le _
    by_cases h1 : i.val < σ
    · simp only [setupPerm, setupPermInv, h1, ↓reduceDIte]
    · by_cases h2 : i.val < σ + n / b
      · have ha : ¬i.val + σ < σ := by omega
        have hb : ¬i.val + σ < 2 * σ := by omega
        simp only [setupPerm, setupPermInv, h1, h2, ha, hb, ↓reduceDIte]
        omega
      · have ha : ¬i.val - n / b < σ := by omega
        have hb : i.val - n / b < 2 * σ := by omega
        simp only [setupPerm, setupPermInv, h1, h2, ha, hb, ↓reduceDIte]
        omega
  · intro j
    apply Fin.ext
    have hj : j.val < n / b + 2 * σ := j.isLt
    have hq : 0 ≤ n / b := Nat.zero_le _
    by_cases h1 : j.val < σ
    · simp only [setupPerm, setupPermInv, h1, ↓reduceDIte]
    · by_cases h2 : j.val < 2 * σ
      · have ha : ¬j.val + n / b < σ := by omega
        have hb : ¬j.val + n / b < σ + n / b := by omega
        simp only [setupPerm, setupPermInv, h1, h2, ha, hb, ↓reduceDIte]
        omega
      · have ha : ¬j.val - σ < σ := by omega
        have hb : j.val - σ < σ + n / b := by omega
        simp only [setupPerm, setupPermInv, h1, h2, ha, hb, ↓reduceDIte]
        omega

/-- Algorithm 4 (`setup`, `main.tex:421-435`): initializes `f`, `π`, copies the `n mod b` tail
elements of `A` into physical block `σ` (`blockat(σ)` in `T`), and sets `P[0] = (f - 1, n mod b)`
with sentinel entries `(n_π, 0)` in `P[1 .. σ - 1]`. -/
def setup (A : Fin n → α) (initT : Fin (2 * σ * b) → α) : RadsortState α n σ b :=
  let fVal := σ + n / b + 1
  let tailT : Fin (2 * σ * b) → α := fun idx =>
    if h : σ * b ≤ idx.val ∧ idx.val < σ * b + n % b then
      let j := idx.val - σ * b
      A ⟨b * (n / b) + j, by
        have hdiv : b * (n / b) + n % b = n := Nat.div_add_mod n b
        omega⟩
    else
      initT idx
  { mem := { A := A, T := tailT }
    f := fVal
    perm := setupPerm n σ b
    partialBlocks := fun r =>
      if r.val = 0 then (fVal - 1, n % b) else (numBlocks n σ b, 0) }

/-- In `setup`, logical block `σ + m` (`m < ⌊n / b⌋`) holds `A[m * b .. m * b + b - 1]`. -/
private theorem setup_readBlockPrefix_full (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) (m : ℕ) (hm : m < n / b) :
    readBlockPrefix (setup A initT).mem
      (setupPerm n σ b ⟨σ + m, by unfold numBlocks; omega⟩) b =
      (List.ofFn A).extract (m * b) (m * b + b) := by
  have hperm : setupPerm n σ b ⟨σ + m, by unfold numBlocks; omega⟩ =
      ⟨2 * σ + m, by unfold numBlocks; omega⟩ := by
    apply Fin.ext
    unfold setupPerm
    dsimp only
    split_ifs <;> dsimp only <;> omega
  rw [hperm, List.extract_eq_take_drop]
  have hmul : (m + 1) * b ≤ (n / b) * b := Nat.mul_le_mul_right b hm
  have hle : (n / b) * b ≤ n := by rw [Nat.mul_comm]; exact Nat.mul_div_le n b
  rw [Nat.add_mul, Nat.one_mul] at hmul
  apply List.ext_getElem
  · simp only [length_readBlockPrefix, Nat.min_self, List.length_take, List.length_drop,
      List.length_ofFn]
    omega
  · intro idx h1 h2
    simp only [length_readBlockPrefix, Nat.min_self] at h1
    simp only [readBlockPrefix, List.getElem_map, List.getElem_take, List.getElem_finRange,
      List.getElem_drop, List.getElem_ofFn]
    rw [readBlockAt_in_A _ (by dsimp only; omega)]
    simp only [setup]
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast]
    have hsub : 2 * σ + m - 2 * σ = m := by omega
    rw [hsub]

/-- In `setup`, the final logical block `f - 1 = σ + ⌊n / b⌋` holds the `n mod b` tail elements
`A[b * ⌊n / b⌋ .. n - 1]`. -/
private theorem setup_readBlockPrefix_tail (hσ : 0 < σ) (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) :
    readBlockPrefix (setup A initT).mem
      (setupPerm n σ b ⟨σ + n / b, by unfold numBlocks; have := Nat.zero_le (n / b); omega⟩)
      (n % b) =
      (List.ofFn A).extract (b * (n / b)) n := by
  have hq : 0 ≤ n / b := Nat.zero_le _
  have hσ_lt : σ < numBlocks n σ b := by unfold numBlocks; omega
  have hperm :
      setupPerm n σ b ⟨σ + n / b, by unfold numBlocks; omega⟩ = ⟨σ, hσ_lt⟩ := by
    apply Fin.ext
    have h1 : ¬σ + n / b < σ := by omega
    have h2 : ¬σ + n / b < σ + n / b := by omega
    simp only [setupPerm, h1, h2, ↓reduceDIte]
    omega
  have hmod_lt : n % b < b := Nat.mod_lt n hb
  have hdiv_mod : b * (n / b) + n % b = n := Nat.div_add_mod n b
  rw [hperm, List.extract_eq_take_drop]
  apply List.ext_getElem
  · simp only [length_readBlockPrefix, List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro idx h1 h2
    have hidx_lt : idx < n % b := by
      simpa only [length_readBlockPrefix, Nat.min_eq_left (Nat.le_of_lt hmod_lt)] using h1
    simp only [readBlockPrefix, List.getElem_map, List.getElem_take, List.getElem_finRange,
      List.getElem_drop, List.getElem_ofFn]
    rw [readBlockAt_in_T _ (by dsimp only; omega)]
    have hcond : σ * b ≤ σ * b + idx ∧ σ * b + idx < σ * b + n % b := by omega
    simp only [setup, Fin.val_cast, hcond, and_self, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private theorem flatMap_extract_blocks (l : List α) (b : ℕ) :
    ∀ k, ((List.range k).flatMap fun m => l.extract (m * b) (m * b + b)) =
      l.extract 0 (k * b) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Nat.add_mul, Nat.one_mul]
      simp only [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      have hsub : k * b + b - k * b = b := by omega
      rw [hsub]
      by_cases hlen : k * b ≤ l.length
      · exact (List.take_add (l := l) (i := k * b) (j := b)).symm
      · have hgt : l.length ≤ k * b := Nat.le_of_not_le hlen
        rw [List.take_of_length_le hgt, List.drop_of_length_le hgt, List.take_nil,
          List.append_nil, List.take_of_length_le (by omega)]

/-- Algorithm 4 (`setup`, `main.tex:421-435`) establishes all five Data Invariants with logical
element sequence equal to `List.ofFn A`. -/
theorem setup_dataInvariant (hσ : 0 < σ) (hb : 0 < b) (A : Fin n → α)
    (initT : Fin (2 * σ * b) → α) :
    DataInvariant (setup A initT) (List.ofFn A) := by
  have hp : PartialTableValidAt (setup A initT) 1 :=
    { active_pos := le_refl 1
      active_le := hσ
      strictMono := fun _ _ h1 h2 => by omega
      active_ge := fun r hr => by
        have hr0 : r.val = 0 := by omega
        simp [setup, hr0]
      active_len_lt := fun r hr => by
        have hr0 : r.val = 0 := by omega
        simp [setup, hr0, Nat.mod_lt n hb]
      last_eq := fun _ => by simp [setup]
      inactive_ge := fun r hr => by
        have hne : r.val ≠ 0 := by omega
        simp only [setup, hne, ↓reduceIte, numBlocks]
        omega }
  have hσf : σ < (setup A initT).f := by
    simp only [setup]
    generalize n / b = q
    omega
  have hf_le : (setup A initT).f ≤ numBlocks n σ b := by
    simp only [setup, numBlocks]
    generalize n / b = q
    omega
  refine
    { perm_bijective := setupPerm_bijective n σ b
      sigma_lt_f := hσf
      f_le_numBlocks := hf_le
      exists_partial := ⟨1, hp⟩
      logical_eq := ?_
      expected_length := List.length_ofFn }
  rw [hp.logicalElements_eq_flatMap hσf]
  have hfsub : (setup A initT).f - σ = n / b + 1 := by
    simp only [setup]
    generalize n / b = q
    omega
  rw [hfsub, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  have hfull :
      ((List.range (n / b)).flatMap fun m =>
        if h : σ + m < numBlocks n σ b then
          readBlockPrefix (setup A initT).mem ((setup A initT).perm ⟨σ + m, h⟩)
            (blockLenAt (setup A initT) (σ + m))
        else []) =
      (List.ofFn A).extract 0 ((n / b) * b) := by
    rw [← flatMap_extract_blocks (List.ofFn A) b (n / b)]
    apply List.flatMap_congr
    intro m hm
    rw [List.mem_range] at hm
    have hlt : σ + m < numBlocks n σ b := by unfold numBlocks; omega
    have hbl : blockLenAt (setup A initT) (σ + m) = b := by
      apply hp.blockLenAt_of_not_active (by simp only [setup]; omega)
      intro r hr
      have hr0 : r.val = 0 := by omega
      simp only [setup, hr0, ↓reduceIte]
      omega
    simp only [hlt, ↓reduceDIte, hbl]
    exact setup_readBlockPrefix_full hb A initT m hm
  have htail :
      (if h : σ + n / b < numBlocks n σ b then
        readBlockPrefix (setup A initT).mem ((setup A initT).perm ⟨σ + n / b, h⟩)
          (blockLenAt (setup A initT) (σ + n / b))
      else []) =
      (List.ofFn A).extract (b * (n / b)) n := by
    have hlt : σ + n / b < numBlocks n σ b := by
      unfold numBlocks
      generalize n / b = q
      omega
    have hbl : blockLenAt (setup A initT) (σ + n / b) = n % b := by
      have h0 := hp.blockLenAt_of_active hσf ⟨0, hσ⟩ (by dsimp only; omega)
      simpa [setup] using h0
    simp only [hlt, ↓reduceDIte, hbl]
    exact setup_readBlockPrefix_tail hσ hb A initT
  rw [hfull, htail]
  have hmul_le : b * (n / b) ≤ n := Nat.mul_div_le n b
  have hcomm : (n / b) * b = b * (n / b) := Nat.mul_comm _ _
  rw [hcomm, List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  have htake_all : ((List.ofFn A).drop (b * (n / b))).take (n - b * (n / b)) =
      (List.ofFn A).drop (b * (n / b)) := by
    apply List.take_of_length_le
    simp
  rw [htake_all, List.take_append_drop]

end Setup

section LiteralAlg3Counterexample

/-- Concrete counterexample to the literal condition `π[i] = i_{i_P}` in Algorithm 3
(`sizeOfNextBlock`, `main.tex:213`): for `n = 5`, `σ = 2`, `b = 4`, after `setup` the state
satisfies all five Data Invariants with partial tail block `P[0] = (3, 1)` at logical index
`f - 1 = 3` (whose physical block is `π[3] = 2 ≠ 3`). Calling `sizeOfNextBlockLiteral` at
`(i = 3, i_P = 0)` erroneously returns length `4` instead of `1`, while repaired
`sizeOfNextBlock` returns `(1, 1)`. -/
theorem sizeOfNextBlockLiteral_counterexample :
    ∃ (A : Fin 5 → ℕ) (initT : Fin (2 * 2 * 4) → ℕ),
      let st := setup A initT
      DataInvariant st (List.ofFn A) ∧
      (sizeOfNextBlockLiteral st (st.f - 1) 0).1 = 4 ∧
      (sizeOfNextBlock st (st.f - 1) 0).1 = 1 ∧
      (sizeOfNextBlockLiteral st (st.f - 1) 0).1 ≠ (sizeOfNextBlock st (st.f - 1) 0).1 := by
  refine ⟨fun i => i.val, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · exact setup_dataInvariant (by decide) (by decide) _ _
  · decide
  · decide
  · decide

/-- Second counterexample to literal Algorithm 3 (`main.tex:213`): for `n = 9`, `σ = 2`, `b = 4`,
after `setup` we have `P[0] = (4, 1)` and `π[2] = 4`, so `sizeOfNextBlockLiteral` misclassifies
the full input block at logical index `i = 2` as partial (returning length `1` instead of `4`). -/
theorem sizeOfNextBlockLiteral_false_positive_counterexample :
    ∃ (A : Fin 9 → ℕ) (initT : Fin (2 * 2 * 4) → ℕ),
      let st := setup A initT
      DataInvariant st (List.ofFn A) ∧
      (sizeOfNextBlockLiteral st 2 0).1 = 1 ∧
      (sizeOfNextBlock st 2 0).1 = 4 := by
  refine ⟨fun i => i.val, fun _ => 0, ?_, ?_, ?_⟩
  · exact setup_dataInvariant (by decide) (by decide) _ _
  · decide
  · decide

end LiteralAlg3Counterexample

end Papers.arxiv_2607_05302
