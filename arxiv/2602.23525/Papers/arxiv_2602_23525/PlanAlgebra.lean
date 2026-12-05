module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven G. Johnson and Matteo Frigo, "Implementing FFTs in Practice", arXiv:2602.23525 (2026-02-26;
originally Ch. 11 in Fast Fourier Transforms, ed. C. S. Burrus, Rice Univ.: Connexions, 2008),
https://arxiv.org/abs/2602.23525. Original paper copyright (c) 2008 Steven G. Johnson and Matteo
Frigo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FastFourier.Factorization
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FFTW I/O Tensors and Adaptive Plan Algebra

This module formalizes the I/O tensor representation of multi-dimensional strided DFT problems
and the compositional plan algebra of FFTW from Section 4 of Johnson and Frigo,
"Implementing FFTs in Practice" (`arXiv:2602.23525`).

## Main declarations

* **I/O dimensions, I/O tensors, and DFT problems**:
  `Papers.arxiv_2602_23525.Plans.IODim`, `Papers.arxiv_2602_23525.Plans.IOTensor`,
  `Papers.arxiv_2602_23525.Plans.tensorRank`, `Papers.arxiv_2602_23525.Plans.copyI`,
  `Papers.arxiv_2602_23525.Plans.copyO`, `Papers.arxiv_2602_23525.Plans.DFTProblem`.
* **Strided multi-dimensional DFT evaluation and buffer semantics**:
  `Papers.arxiv_2602_23525.Plans.evalTensorDFT`, `Papers.arxiv_2602_23525.Plans.inOffset`,
  `Papers.arxiv_2602_23525.Plans.outOffset`, `Papers.arxiv_2602_23525.Plans.InBoundsTensor`,
  `Papers.arxiv_2602_23525.Plans.SolvesDFTProblem`,
  `Papers.arxiv_2602_23525.Plans.OutputInjective`,
  `Papers.arxiv_2602_23525.Plans.execDFTProblem`.
* **DFT problem instances**:
  `Papers.arxiv_2602_23525.Plans.problem1D_spec`,
  `Papers.arxiv_2602_23525.Plans.problemRowDFT_spec`,
  `Papers.arxiv_2602_23525.Plans.problemColDFT_spec`,
  `Papers.arxiv_2602_23525.Plans.problemCopy_spec`,
  `Papers.arxiv_2602_23525.Plans.problemTranspose_spec`,
  `Papers.arxiv_2602_23525.Plans.problemTranspose_involutive`.
* **Plan decomposition and loop transformation theorems**:
  `Papers.arxiv_2602_23525.Plans.solvesDFTProblem_vrank_cons`,
  `Papers.arxiv_2602_23525.Plans.solvesDFTProblem_vrank_swap`,
  `Papers.arxiv_2602_23525.Plans.cooleyTukey_dit_plan_correct`,
  `Papers.arxiv_2602_23525.Plans.cooleyTukey_dif_plan_correct`,
  `Papers.arxiv_2602_23525.Plans.indirect_plan_correct`,
  `Papers.arxiv_2602_23525.Plans.inplace_dit_dif_indirect_plan`,
  `Papers.arxiv_2602_23525.Plans.witness_size30_depth_vs_breadth`.

## Source correspondence

Formalizes Section 4 of
`ffts-in-practice.tex`:
* `\label{sec:struct}`: `IODim`, `IOTensor`, `tensorRank`, `DFTProblem`, `evalTensorDFT`,
  `SolvesDFTProblem`, `execDFTProblem`.
* Problem examples: `problem1D_spec`, `problemRowDFT_spec`, `problemColDFT_spec`,
  `problemCopy_spec`, `problemTranspose_spec`, `problemTranspose_involutive`.
* `\label{sec:struct:vrankr}` and `\label{sec:struct:discussion}`: `solvesDFTProblem_vrank_cons`,
  `solvesDFTProblem_vrank_append`, `solvesDFTProblem_vrank_swap`, `solvesDFTProblem_size_swap`.
* `\label{sec:struct:rank1:Cooley--Tukey}`: `twiddleScaleDIT`, `cooleyTukey_dit_plan_correct`,
  `twiddleScaleDIF`, `cooleyTukey_dif_plan_correct`.
* `\label{sec:struct:indirect}`: `copyI`, `copyO`, `indirect_plan_correct`.
* `\label{sec:struct:discussion}` and `\label{fig:x-first}`: `inplace_dit_dif_indirect_plan`,
  `witness_size30_depth_vs_breadth`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_23525.Plans

/-! ### I/O Dimensions, I/O Tensors, and DFT Problems -/

/-- An I/O dimension $d = (n, \iota, o)$ with length $n \in \mathbb{N}$, input stride
$\iota \in \mathbb{Z}$, and output stride $o \in \mathbb{Z}$. -/
@[ext]
structure IODim where
  /-- Length of the dimension. -/
  n : ℕ
  /-- Input stride in buffer elements. -/
  is : ℤ
  /-- Output stride in buffer elements. -/
  os : ℤ
  deriving DecidableEq

/-- An I/O tensor $t = \{d_1, \ldots, d_\rho\}$ represented as a list of I/O dimensions. -/
abbrev IOTensor := List IODim

/-- The rank $\rho = |t|$ of an I/O tensor. -/
def tensorRank (t : IOTensor) : ℕ := t.length

theorem tensorRank_def (t : IOTensor) : tensorRank t = t.length := rfl
@[simp] theorem tensorRank_nil : tensorRank [] = 0 := rfl
@[simp] theorem tensorRank_cons (d : IODim) (t : IOTensor) :
    tensorRank (d :: t) = tensorRank t + 1 := rfl
@[simp] theorem tensorRank_append (t₁ t₂ : IOTensor) :
    tensorRank (t₁ ++ t₂) = tensorRank t₁ + tensorRank t₂ := List.length_append

/-- Replace output strides with input strides:
$\mathrm{copy-i}(t) = \{(n, \iota, \iota) \mid (n, \iota, o) \in t\}$. -/
def copyI (t : IOTensor) : IOTensor := t.map fun d ↦ ⟨d.n, d.is, d.is⟩

theorem copyI_def (t : IOTensor) : copyI t = t.map fun d ↦ ⟨d.n, d.is, d.is⟩ := rfl
@[simp] theorem copyI_nil : copyI [] = [] := rfl
@[simp] theorem copyI_cons (d : IODim) (t : IOTensor) :
    copyI (d :: t) = ⟨d.n, d.is, d.is⟩ :: copyI t := rfl
@[simp] theorem copyI_append (t₁ t₂ : IOTensor) : copyI (t₁ ++ t₂) = copyI t₁ ++ copyI t₂ :=
  List.map_append
@[simp] theorem copyI_copyI (t : IOTensor) : copyI (copyI t) = copyI t := by
  induction t with | nil => rfl | cons d t ih => simp [ih]
@[simp] theorem length_copyI (t : IOTensor) : (copyI t).length = t.length := List.length_map _

/-- Replace input strides with output strides:
$\mathrm{copy-o}(t) = \{(n, o, o) \mid (n, \iota, o) \in t\}$. -/
def copyO (t : IOTensor) : IOTensor := t.map fun d ↦ ⟨d.n, d.os, d.os⟩

theorem copyO_def (t : IOTensor) : copyO t = t.map fun d ↦ ⟨d.n, d.os, d.os⟩ := rfl
@[simp] theorem copyO_nil : copyO [] = [] := rfl
@[simp] theorem copyO_cons (d : IODim) (t : IOTensor) :
    copyO (d :: t) = ⟨d.n, d.os, d.os⟩ :: copyO t := rfl
@[simp] theorem copyO_append (t₁ t₂ : IOTensor) : copyO (t₁ ++ t₂) = copyO t₁ ++ copyO t₂ :=
  List.map_append
@[simp] theorem copyO_copyO (t : IOTensor) : copyO (copyO t) = copyO t := by
  induction t with | nil => rfl | cons d t ih => simp [ih]
@[simp] theorem length_copyO (t : IOTensor) : (copyO t).length = t.length := List.length_map _

/-- A generalized DFT problem $\mathrm{dft}(\mathbf{N}, \mathbf{V}, \mathbf{I}, \mathbf{O})$
specifying $|\mathbf{V}|$ nested loops of $|\mathbf{N}|$-dimensional DFTs from input base pointer
$\mathbf{I}$ to output base pointer $\mathbf{O}$. -/
@[ext]
structure DFTProblem where
  /-- Transform size tensor $\mathbf{N}$. -/
  size : IOTensor
  /-- Vector loop tensor $\mathbf{V}$. -/
  vec : IOTensor
  /-- Input base pointer $\mathbf{I}$. -/
  inPtr : ℤ
  /-- Output base pointer $\mathbf{O}$. -/
  outPtr : ℤ
  deriving DecidableEq

/-- The transform rank $|\mathbf{N}|$ of a DFT problem. -/
def DFTProblem.rank (P : DFTProblem) : ℕ := P.size.length

/-- The vector rank $|\mathbf{V}|$ of a DFT problem. -/
def DFTProblem.vecRank (P : DFTProblem) : ℕ := P.vec.length

@[simp] theorem DFTProblem.rank_mk (N V : IOTensor) (I O : ℤ) :
    (DFTProblem.mk N V I O).rank = N.length := rfl
@[simp] theorem DFTProblem.vecRank_mk (N V : IOTensor) (I O : ℤ) :
    (DFTProblem.mk N V I O).vecRank = V.length := rfl

/-! ### Multi-Dimensional Strided DFT Evaluation and Buffer Semantics -/

/-- Recursive evaluation of a multi-dimensional strided DFT over transform tensor `N` at input
pointer `ptr` and output frequency tuple `k : ℕ → ℕ`. For `N = []`, this is the rank-0 point copy
`X ptr`. -/
noncomputable def evalTensorDFT : IOTensor → (ℤ → ℂ) → ℤ → (ℕ → ℕ) → ℂ
  | [], X, ptr, _ => X ptr
  | d :: N, X, ptr, k =>
    ∑ ℓ ∈ Finset.range d.n,
      evalTensorDFT N X (ptr + (ℓ : ℤ) * d.is) (fun r ↦ k (r + 1)) *
        FastFourier.omega d.n ^ (ℓ * k 0)

@[simp] theorem evalTensorDFT_nil (X : ℤ → ℂ) (ptr : ℤ) (k : ℕ → ℕ) :
    evalTensorDFT [] X ptr k = X ptr := rfl

@[simp] theorem evalTensorDFT_cons (d : IODim) (N : IOTensor) (X : ℤ → ℂ) (ptr : ℤ) (k : ℕ → ℕ) :
    evalTensorDFT (d :: N) X ptr k =
      ∑ ℓ ∈ Finset.range d.n,
        evalTensorDFT N X (ptr + (ℓ : ℤ) * d.is) (fun r ↦ k (r + 1)) *
          FastFourier.omega d.n ^ (ℓ * k 0) := rfl

/-- Rank-1 specialization of `evalTensorDFT`. -/
theorem evalTensorDFT_singleton (d : IODim) (X : ℤ → ℂ) (ptr : ℤ) (k : ℕ → ℕ) :
    evalTensorDFT [d] X ptr k =
      ∑ ℓ ∈ Finset.range d.n, X (ptr + (ℓ : ℤ) * d.is) * FastFourier.omega d.n ^ (ℓ * k 0) :=
  rfl

/-- `evalTensorDFT N X ptr k` depends only on the first `N.length` frequency coordinates of `k`. -/
theorem evalTensorDFT_congr_idx {N : IOTensor} {X : ℤ → ℂ} {ptr : ℤ} {k₁ k₂ : ℕ → ℕ}
    (hk : ∀ r < N.length, k₁ r = k₂ r) :
    evalTensorDFT N X ptr k₁ = evalTensorDFT N X ptr k₂ := by
  induction N generalizing ptr k₁ k₂ with
  | nil => rfl
  | cons d N ih =>
    simp only [evalTensorDFT_cons]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hk 0 (Nat.zero_lt_succ _), ih (fun r hr ↦ hk (r + 1) (Nat.succ_lt_succ hr))]

/-- Decomposition of a multi-dimensional DFT along tensor concatenation `N₁ ++ N₂`. -/
theorem evalTensorDFT_append (N₁ N₂ : IOTensor) (X : ℤ → ℂ) (ptr : ℤ) (k : ℕ → ℕ) :
    evalTensorDFT (N₁ ++ N₂) X ptr k =
      evalTensorDFT N₁
        (fun p ↦ evalTensorDFT N₂ X p (fun r ↦ k (r + N₁.length)))
        ptr k := by
  induction N₁ generalizing ptr k with
  | nil => rfl
  | cons d N₁ ih =>
    simp only [List.cons_append, evalTensorDFT_cons]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [ih (ptr + (ℓ : ℤ) * d.is) (fun r ↦ k (r + 1))]
    congr 2

/-- Transposition of the two leading frequency indices `0` and `1`. -/
def swap01 (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => k 1
  | 1 => k 0
  | r + 2 => k (r + 2)

@[simp] theorem swap01_zero (k : ℕ → ℕ) : swap01 k 0 = k 1 := rfl
@[simp] theorem swap01_one (k : ℕ → ℕ) : swap01 k 1 = k 0 := rfl
@[simp] theorem swap01_add_two (k : ℕ → ℕ) (r : ℕ) : swap01 k (r + 2) = k (r + 2) := rfl
@[simp] theorem swap01_swap01 (k : ℕ → ℕ) : swap01 (swap01 k) = k := by
  ext r; rcases r with _ | _ | r <;> rfl

/-- Commutativity of adjacent dimensions in `evalTensorDFT` under swapping the corresponding
output frequency coordinates. -/
theorem evalTensorDFT_swap_head (d₁ d₂ : IODim) (N : IOTensor)
    (X : ℤ → ℂ) (ptr : ℤ) (k : ℕ → ℕ) :
    evalTensorDFT (d₁ :: d₂ :: N) X ptr k =
      evalTensorDFT (d₂ :: d₁ :: N) X ptr (swap01 k) := by
  have hk : (fun r ↦ swap01 k (r + 1 + 1)) = (fun r ↦ k (r + 1 + 1)) := by ext r; rfl
  simp only [evalTensorDFT_cons, Finset.sum_mul, Nat.zero_add, swap01_zero, swap01_one, hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₂ _ ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
  have hptr : ptr + (ℓ₁ : ℤ) * d₁.is + (ℓ₂ : ℤ) * d₂.is =
      ptr + (ℓ₂ : ℤ) * d₂.is + (ℓ₁ : ℤ) * d₁.is := by ring
  rw [hptr]; ring

/-- Input address offset $\sum_r \mathrm{idx}(r) \cdot \iota_r$ for an I/O tensor. -/
def inOffset : IOTensor → (ℕ → ℕ) → ℤ
  | [], _ => 0
  | d :: t, v => (v 0 : ℤ) * d.is + inOffset t (fun r ↦ v (r + 1))

/-- Output address offset $\sum_r \mathrm{idx}(r) \cdot o_r$ for an I/O tensor. -/
def outOffset : IOTensor → (ℕ → ℕ) → ℤ
  | [], _ => 0
  | d :: t, v => (v 0 : ℤ) * d.os + outOffset t (fun r ↦ v (r + 1))

/-- Multi-index bounds predicate: `idx r < t[r].n` for all `r < t.length`. -/
def InBoundsTensor (t : IOTensor) (idx : ℕ → ℕ) : Prop :=
  ∀ r (hr : r < t.length), idx r < t[r].n

@[simp] theorem inOffset_nil (v : ℕ → ℕ) : inOffset [] v = 0 := rfl
@[simp] theorem inOffset_cons (d : IODim) (t : IOTensor) (v : ℕ → ℕ) :
    inOffset (d :: t) v = (v 0 : ℤ) * d.is + inOffset t (fun r ↦ v (r + 1)) := rfl
@[simp] theorem outOffset_nil (v : ℕ → ℕ) : outOffset [] v = 0 := rfl
@[simp] theorem outOffset_cons (d : IODim) (t : IOTensor) (v : ℕ → ℕ) :
    outOffset (d :: t) v = (v 0 : ℤ) * d.os + outOffset t (fun r ↦ v (r + 1)) := rfl

@[simp] theorem inOffset_copyO (t : IOTensor) (v : ℕ → ℕ) :
    inOffset (copyO t) v = outOffset t v := by
  induction t generalizing v with | nil => rfl | cons d t ih => simp [ih]

@[simp] theorem outOffset_copyO (t : IOTensor) (v : ℕ → ℕ) :
    outOffset (copyO t) v = outOffset t v := by
  induction t generalizing v with | nil => rfl | cons d t ih => simp [ih]

@[simp] theorem inOffset_copyI (t : IOTensor) (v : ℕ → ℕ) :
    inOffset (copyI t) v = inOffset t v := by
  induction t generalizing v with | nil => rfl | cons d t ih => simp [ih]

@[simp] theorem outOffset_copyI (t : IOTensor) (v : ℕ → ℕ) :
    outOffset (copyI t) v = inOffset t v := by
  induction t generalizing v with | nil => rfl | cons d t ih => simp [ih]

theorem inOffset_append (t₁ t₂ : IOTensor) (v : ℕ → ℕ) :
    inOffset (t₁ ++ t₂) v = inOffset t₁ v + inOffset t₂ (fun r ↦ v (r + t₁.length)) := by
  induction t₁ generalizing v with
  | nil => simp
  | cons d t₁ ih =>
    simp only [List.cons_append, inOffset_cons, ih, List.length_cons]
    have hidx : (fun r ↦ v (r + t₁.length + 1)) = (fun r ↦ v (r + (t₁.length + 1))) := by
      ext r; congr 1
    rw [hidx]; ring

theorem outOffset_append (t₁ t₂ : IOTensor) (v : ℕ → ℕ) :
    outOffset (t₁ ++ t₂) v = outOffset t₁ v + outOffset t₂ (fun r ↦ v (r + t₁.length)) := by
  induction t₁ generalizing v with
  | nil => simp
  | cons d t₁ ih =>
    simp only [List.cons_append, outOffset_cons, ih, List.length_cons]
    have hidx : (fun r ↦ v (r + t₁.length + 1)) = (fun r ↦ v (r + (t₁.length + 1))) := by
      ext r; congr 1
    rw [hidx]; ring

@[simp] theorem inBoundsTensor_nil (idx : ℕ → ℕ) : InBoundsTensor [] idx := by
  intro r hr; simp at hr

theorem inBoundsTensor_cons (d : IODim) (t : IOTensor) (idx : ℕ → ℕ) :
    InBoundsTensor (d :: t) idx ↔ idx 0 < d.n ∧ InBoundsTensor t (fun r ↦ idx (r + 1)) := by
  constructor
  · intro h; exact ⟨h 0 (Nat.zero_lt_succ _), fun r hr ↦ h (r + 1) (Nat.succ_lt_succ hr)⟩
  · rintro ⟨h0, ht⟩ r hr
    rcases r with _ | r
    · exact h0
    · exact ht r (Nat.lt_of_succ_lt_succ hr)

@[simp] theorem inBoundsTensor_copyO (t : IOTensor) (idx : ℕ → ℕ) :
    InBoundsTensor (copyO t) idx ↔ InBoundsTensor t idx := by simp [InBoundsTensor, copyO]

@[simp] theorem inBoundsTensor_copyI (t : IOTensor) (idx : ℕ → ℕ) :
    InBoundsTensor (copyI t) idx ↔ InBoundsTensor t idx := by simp [InBoundsTensor, copyI]

theorem inBoundsTensor_append (t₁ t₂ : IOTensor) (idx : ℕ → ℕ) :
    InBoundsTensor (t₁ ++ t₂) idx ↔
      InBoundsTensor t₁ idx ∧ InBoundsTensor t₂ (fun r ↦ idx (r + t₁.length)) := by
  induction t₁ generalizing idx with
  | nil => simp
  | cons d t₁ ih =>
    simp only [List.cons_append, inBoundsTensor_cons, ih, List.length_cons]
    have hidx : (fun r ↦ idx (r + t₁.length + 1)) = (fun r ↦ idx (r + (t₁.length + 1))) := by
      ext r; congr 1
    rw [hidx, and_assoc]

/-- Buffer congruence for `evalTensorDFT`: two buffers agreeing on all in-bounds input offsets
yield identical multi-dimensional DFT outputs. -/
theorem evalTensorDFT_congr_buf {N : IOTensor} {X₁ X₂ : ℤ → ℂ} {ptr : ℤ} {k : ℕ → ℕ}
    (hX : ∀ ℓ : ℕ → ℕ, InBoundsTensor N ℓ →
      X₁ (ptr + inOffset N ℓ) = X₂ (ptr + inOffset N ℓ)) :
    evalTensorDFT N X₁ ptr k = evalTensorDFT N X₂ ptr k := by
  induction N generalizing ptr k with
  | nil => simpa using hX (fun _ ↦ 0) (inBoundsTensor_nil _)
  | cons d N ih =>
    simp only [evalTensorDFT_cons]
    refine Finset.sum_congr rfl fun ℓ₀ hℓ₀ ↦ ?_
    congr 1
    refine ih fun ℓ' hℓ' ↦ ?_
    let ℓ : ℕ → ℕ := fun | 0 => ℓ₀ | r + 1 => ℓ' r
    have hℓ : InBoundsTensor (d :: N) ℓ :=
      (inBoundsTensor_cons d N ℓ).mpr ⟨Finset.mem_range.mp hℓ₀, hℓ'⟩
    simpa [ℓ, add_assoc] using hX ℓ hℓ

/-- Relational buffer semantics of a DFT problem: `outBuf` holds the exact strided DFT of `inBuf`
at every valid vector index `v` and frequency index `k`. -/
def SolvesDFTProblem (P : DFTProblem) (inBuf outBuf : ℤ → ℂ) : Prop :=
  ∀ (v k : ℕ → ℕ), InBoundsTensor P.vec v → InBoundsTensor P.size k →
    outBuf (P.outPtr + outOffset P.vec v + outOffset P.size k) =
      evalTensorDFT P.size inBuf (P.inPtr + inOffset P.vec v) k

/-- Canonical zero-padded multi-index supported on `r < t.length`. -/
def CanonicalIdx (t : IOTensor) (idx : ℕ → ℕ) : Prop :=
  InBoundsTensor t idx ∧ ∀ r, t.length ≤ r → idx r = 0

/-- Truncation of an arbitrary index function `idx : ℕ → ℕ` to `r < t.length`. -/
def truncIdx (t : IOTensor) (idx : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < t.length then idx r else 0

private lemma truncIdx_canonical {t : IOTensor} {idx : ℕ → ℕ} (h : InBoundsTensor t idx) :
    CanonicalIdx t (truncIdx t idx) :=
  ⟨fun r hr ↦ by simpa [truncIdx, hr] using h r hr,
   fun r hr ↦ by simp [truncIdx, not_lt.mpr hr]⟩

private lemma inOffset_truncIdx (t : IOTensor) (idx : ℕ → ℕ) :
    inOffset t (truncIdx t idx) = inOffset t idx := by
  induction t generalizing idx with
  | nil => rfl
  | cons d t ih =>
    simp only [inOffset_cons, truncIdx, List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
    congr 1
    have hshift : (fun r ↦ if r + 1 < t.length + 1 then idx (r + 1) else 0) =
        truncIdx t (fun r ↦ idx (r + 1)) := by ext r; simp [truncIdx]
    rw [hshift, ih]

private lemma outOffset_truncIdx (t : IOTensor) (idx : ℕ → ℕ) :
    outOffset t (truncIdx t idx) = outOffset t idx := by
  induction t generalizing idx with
  | nil => rfl
  | cons d t ih =>
    simp only [outOffset_cons, truncIdx, List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
    congr 1
    have hshift : (fun r ↦ if r + 1 < t.length + 1 then idx (r + 1) else 0) =
        truncIdx t (fun r ↦ idx (r + 1)) := by ext r; simp [truncIdx]
    rw [hshift, ih]

private lemma evalTensorDFT_truncIdx (N : IOTensor) (X : ℤ → ℂ) (ptr : ℤ) (k : ℕ → ℕ) :
    evalTensorDFT N X ptr (truncIdx N k) = evalTensorDFT N X ptr k :=
  evalTensorDFT_congr_idx fun r hr ↦ by simp [truncIdx, hr]

/-- Non-aliasing condition on the output addresses of a DFT problem. -/
def OutputInjective (P : DFTProblem) : Prop :=
  ∀ v₁ k₁ v₂ k₂ : ℕ → ℕ,
    CanonicalIdx P.vec v₁ → CanonicalIdx P.size k₁ →
    CanonicalIdx P.vec v₂ → CanonicalIdx P.size k₂ →
    P.outPtr + outOffset P.vec v₁ + outOffset P.size k₁ =
      P.outPtr + outOffset P.vec v₂ + outOffset P.size k₂ →
    v₁ = v₂ ∧ k₁ = k₂

/-- Set of output buffer addresses written by `P`. -/
def InOutputRange (P : DFTProblem) (addr : ℤ) : Prop :=
  ∃ v k : ℕ → ℕ, CanonicalIdx P.vec v ∧ CanonicalIdx P.size k ∧
    addr = P.outPtr + outOffset P.vec v + outOffset P.size k

/-- Constructive buffer transformer executing `P` on `inBuf` and updating `outBuf` on
`InOutputRange P`. -/
noncomputable def execDFTProblem (P : DFTProblem) (inBuf outBuf : ℤ → ℂ) (addr : ℤ) : ℂ := by
  classical
  exact if h : InOutputRange P addr then
    evalTensorDFT P.size inBuf (P.inPtr + inOffset P.vec (Classical.choose h))
      (Classical.choose (Classical.choose_spec h))
  else
    outBuf addr

/-- `execDFTProblem` leaves addresses outside `InOutputRange P` unchanged. -/
theorem execDFTProblem_of_not_mem (P : DFTProblem) (inBuf outBuf : ℤ → ℂ) {addr : ℤ}
    (haddr : ¬ InOutputRange P addr) :
    execDFTProblem P inBuf outBuf addr = outBuf addr := by
  classical
  simp [execDFTProblem, haddr]

/-- Whenever `P` has non-overlapping output addresses (`OutputInjective P`), `execDFTProblem`
satisfies `SolvesDFTProblem P`. -/
theorem execDFTProblem_solves {P : DFTProblem} (hinj : OutputInjective P)
    (inBuf outBuf : ℤ → ℂ) :
    SolvesDFTProblem P inBuf (execDFTProblem P inBuf outBuf) := by
  classical
  intro v k hv hk
  let v₀ := truncIdx P.vec v
  let k₀ := truncIdx P.size k
  have hr : InOutputRange P (P.outPtr + outOffset P.vec v + outOffset P.size k) :=
    ⟨v₀, k₀, truncIdx_canonical hv, truncIdx_canonical hk,
     by rw [outOffset_truncIdx, outOffset_truncIdx]⟩
  rw [execDFTProblem]
  split_ifs
  obtain ⟨hv₀, hk₀, haddr⟩ := Classical.choose_spec (Classical.choose_spec hr)
  obtain ⟨hveq, hkeq⟩ := hinj _ _ v₀ k₀ hv₀ hk₀
    (truncIdx_canonical hv) (truncIdx_canonical hk)
    (haddr.symm.trans (by rw [outOffset_truncIdx, outOffset_truncIdx]))
  rw [hkeq, hveq, inOffset_truncIdx, evalTensorDFT_truncIdx]

/-! ### Canonical DFT Problem Examples -/

/-- A single 1D DFT of size $n$ with unit strides:
$\mathrm{dft}(\{(n, 1, 1)\}, \{\}, \mathbf{I}, \mathbf{O})$. -/
theorem problem1D_spec (n : ℕ) (I O : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨[⟨n, 1, 1⟩], [], I, O⟩ X Y ↔
      ∀ k < n, Y (O + (k : ℤ)) =
        ∑ ℓ ∈ Finset.range n, X (I + (ℓ : ℤ)) * FastFourier.omega n ^ (ℓ * k) := by
  constructor
  · intro h k hk
    simpa [evalTensorDFT_singleton] using h (fun _ ↦ 0) (fun _ ↦ k) (inBoundsTensor_nil _)
      ((inBoundsTensor_cons _ _ _).mpr ⟨hk, inBoundsTensor_nil _⟩)
  · intro h v k _ hk
    simpa [evalTensorDFT_singleton] using h (k 0) ((inBoundsTensor_cons _ _ _).mp hk |>.1)

/-- Row-wise in-place DFTs of an $n_1 \times n_2$ row-major matrix:
$\mathrm{dft}(\{(n_2, 1, 1)\}, \{(n_1, n_2, n_2)\}, \mathbf{I}, \mathbf{I})$. -/
theorem problemRowDFT_spec (n₁ n₂ : ℕ) (I : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨[⟨n₂, 1, 1⟩], [⟨n₁, (n₂ : ℤ), (n₂ : ℤ)⟩], I, I⟩ X Y ↔
      ∀ i < n₁, ∀ k < n₂, Y (I + (i : ℤ) * (n₂ : ℤ) + (k : ℤ)) =
        ∑ j ∈ Finset.range n₂,
          X (I + (i : ℤ) * (n₂ : ℤ) + (j : ℤ)) * FastFourier.omega n₂ ^ (j * k) := by
  constructor
  · intro h i hi k hk
    simpa [evalTensorDFT_singleton] using h (fun _ ↦ i) (fun _ ↦ k)
      ((inBoundsTensor_cons _ _ _).mpr ⟨hi, inBoundsTensor_nil _⟩)
      ((inBoundsTensor_cons _ _ _).mpr ⟨hk, inBoundsTensor_nil _⟩)
  · intro h v k hv hk
    simpa [evalTensorDFT_singleton] using
      h (v 0) ((inBoundsTensor_cons _ _ _).mp hv |>.1)
        (k 0) ((inBoundsTensor_cons _ _ _).mp hk |>.1)

/-- Column-wise in-place DFTs of an $n_1 \times n_2$ row-major matrix:
$\mathrm{dft}(\{(n_1, n_2, n_2)\}, \{(n_2, 1, 1)\}, \mathbf{I}, \mathbf{I})$. -/
theorem problemColDFT_spec (n₁ n₂ : ℕ) (I : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨[⟨n₁, (n₂ : ℤ), (n₂ : ℤ)⟩], [⟨n₂, 1, 1⟩], I, I⟩ X Y ↔
      ∀ j < n₂, ∀ k < n₁, Y (I + (j : ℤ) + (k : ℤ) * (n₂ : ℤ)) =
        ∑ i ∈ Finset.range n₁,
          X (I + (j : ℤ) + (i : ℤ) * (n₂ : ℤ)) * FastFourier.omega n₁ ^ (i * k) := by
  constructor
  · intro h j hj k hk
    simpa [evalTensorDFT_singleton] using h (fun _ ↦ j) (fun _ ↦ k)
      ((inBoundsTensor_cons _ _ _).mpr ⟨hj, inBoundsTensor_nil _⟩)
      ((inBoundsTensor_cons _ _ _).mpr ⟨hk, inBoundsTensor_nil _⟩)
  · intro h v k hv hk
    simpa [evalTensorDFT_singleton] using
      h (v 0) ((inBoundsTensor_cons _ _ _).mp hv |>.1)
        (k 0) ((inBoundsTensor_cons _ _ _).mp hk |>.1)

/-- Contiguous length-$n$ array copy represented as a rank-0, vector-rank-1 problem:
$\mathrm{dft}(\{\}, \{(n, 1, 1)\}, \mathbf{I}, \mathbf{O})$. -/
theorem problemCopy_spec (n : ℕ) (I O : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨[], [⟨n, 1, 1⟩], I, O⟩ X Y ↔
      ∀ i < n, Y (O + (i : ℤ)) = X (I + (i : ℤ)) := by
  constructor
  · intro h i hi
    simpa using h (fun _ ↦ i) (fun _ ↦ 0)
      ((inBoundsTensor_cons _ _ _).mpr ⟨hi, inBoundsTensor_nil _⟩) (inBoundsTensor_nil _)
  · intro h v _ hv _
    simpa using h (v 0) ((inBoundsTensor_cons _ _ _).mp hv |>.1)

/-- In-place transpose of a row-major $n_1 \times n_2$ matrix represented as a rank-0,
vector-rank-2 problem:
$\mathrm{dft}(\{\}, \{(n_1, n_2, 1), (n_2, 1, n_1)\}, \mathbf{I}, \mathbf{I})$. -/
theorem problemTranspose_spec (n₁ n₂ : ℕ) (I : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨[], [⟨n₁, (n₂ : ℤ), 1⟩, ⟨n₂, 1, (n₁ : ℤ)⟩], I, I⟩ X Y ↔
      ∀ i < n₁, ∀ j < n₂, Y (I + (j : ℤ) * (n₁ : ℤ) + (i : ℤ)) =
        X (I + (i : ℤ) * (n₂ : ℤ) + (j : ℤ)) := by
  constructor
  · intro h i hi j hj
    let v : ℕ → ℕ := fun | 0 => i | _ => j
    have hv : InBoundsTensor [⟨n₁, (n₂ : ℤ), 1⟩, ⟨n₂, 1, (n₁ : ℤ)⟩] v :=
      (inBoundsTensor_cons _ _ _).mpr ⟨hi, (inBoundsTensor_cons _ _ _).mpr
        ⟨hj, inBoundsTensor_nil _⟩⟩
    have hrec := h v (fun _ ↦ 0) hv (inBoundsTensor_nil _)
    have ho : I + outOffset [⟨n₁, (n₂ : ℤ), 1⟩, ⟨n₂, 1, (n₁ : ℤ)⟩] v + outOffset [] (fun _ ↦ 0) =
        I + (j : ℤ) * (n₁ : ℤ) + (i : ℤ) := by simp only [outOffset_cons, outOffset_nil, v]; ring
    have hi' : I + inOffset [⟨n₁, (n₂ : ℤ), 1⟩, ⟨n₂, 1, (n₁ : ℤ)⟩] v =
        I + (i : ℤ) * (n₂ : ℤ) + (j : ℤ) := by simp only [inOffset_cons, inOffset_nil, v]; ring
    rw [ho, hi'] at hrec; exact hrec
  · intro h v k hv _
    obtain ⟨hv0, hv1⟩ := (inBoundsTensor_cons _ _ _).mp hv
    obtain ⟨hv1', _⟩ := (inBoundsTensor_cons _ _ _).mp hv1
    have ho : I + outOffset [⟨n₁, (n₂ : ℤ), 1⟩, ⟨n₂, 1, (n₁ : ℤ)⟩] v + outOffset [] k =
        I + (v 1 : ℤ) * (n₁ : ℤ) + (v 0 : ℤ) := by simp only [outOffset_cons, outOffset_nil]; ring
    have hi' : I + inOffset [⟨n₁, (n₂ : ℤ), 1⟩, ⟨n₂, 1, (n₁ : ℤ)⟩] v =
        I + (v 0 : ℤ) * (n₂ : ℤ) + (v 1 : ℤ) := by simp only [inOffset_cons, inOffset_nil]; ring
    rw [ho, hi', evalTensorDFT_nil]; exact h (v 0) hv0 (v 1) hv1'

/-- Applying a square $n \times n$ in-place transpose twice restores the input matrix. -/
theorem problemTranspose_involutive (n : ℕ) (I : ℤ) (X Y Z : ℤ → ℂ)
    (hXY : SolvesDFTProblem ⟨[], [⟨n, (n : ℤ), 1⟩, ⟨n, 1, (n : ℤ)⟩], I, I⟩ X Y)
    (hYZ : SolvesDFTProblem ⟨[], [⟨n, (n : ℤ), 1⟩, ⟨n, 1, (n : ℤ)⟩], I, I⟩ Y Z) :
    ∀ i < n, ∀ j < n, Z (I + (i : ℤ) * (n : ℤ) + (j : ℤ)) =
      X (I + (i : ℤ) * (n : ℤ) + (j : ℤ)) := by
  intro i hi j hj
  rw [(problemTranspose_spec n n I Y Z).mp hYZ j hj i hi,
    (problemTranspose_spec n n I X Y).mp hXY i hi j hj]

/-! ### Higher Vector-Rank Loop Extraction and Loop Interchange -/

/-- Recursive loop unfolding for vector rank:
$\mathrm{dft}(\mathbf{N}, \{(n, \iota, o)\} \cup \mathbf{V}, \mathbf{I}, \mathbf{O})$
is equivalent to $n$ subproblems
$\mathrm{dft}(\mathbf{N}, \mathbf{V}, \mathbf{I} + k\iota, \mathbf{O} + ko)$
for $0 \le k < n$. -/
theorem solvesDFTProblem_vrank_cons (N : IOTensor) (d : IODim) (V : IOTensor)
    (I O : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨N, d :: V, I, O⟩ X Y ↔
      ∀ k < d.n, SolvesDFTProblem ⟨N, V, I + (k : ℤ) * d.is, O + (k : ℤ) * d.os⟩ X Y := by
  constructor
  · intro h k hk v' idx hv' hidx
    let v : ℕ → ℕ := fun | 0 => k | r + 1 => v' r
    simpa [v, add_assoc] using
      h v idx ((inBoundsTensor_cons d V v).mpr ⟨hk, hv'⟩) hidx
  · intro h v idx hv hidx
    obtain ⟨hv0, hv'⟩ := (inBoundsTensor_cons d V v).mp hv
    simpa [add_assoc] using h (v 0) hv0 (fun r ↦ v (r + 1)) idx hv' hidx

/-- Multi-loop vector extraction along tensor concatenation `V₁ ++ V₂`. -/
theorem solvesDFTProblem_vrank_append (N V₁ V₂ : IOTensor) (I O : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨N, V₁ ++ V₂, I, O⟩ X Y ↔
      ∀ v₁ : ℕ → ℕ, InBoundsTensor V₁ v₁ →
        SolvesDFTProblem ⟨N, V₂, I + inOffset V₁ v₁, O + outOffset V₁ v₁⟩ X Y := by
  induction V₁ generalizing I O with
  | nil => simp [SolvesDFTProblem]
  | cons d V₁ ih =>
    simp only [List.cons_append, solvesDFTProblem_vrank_cons, ih, inOffset_cons, outOffset_cons,
      inBoundsTensor_cons]
    constructor
    · intro h v₁ ⟨hv0, hv'⟩
      simpa [add_assoc] using h (v₁ 0) hv0 (fun r ↦ v₁ (r + 1)) hv'
    · intro h k hk v' hv'
      let v₁ : ℕ → ℕ := fun | 0 => k | r + 1 => v' r
      simpa [v₁, add_assoc] using h v₁ ⟨hk, hv'⟩

/-- Loop interchange: adjacent vector loops in $\mathbf{V}$ commute without altering the DFT
problem semantics. -/
theorem solvesDFTProblem_vrank_swap (N : IOTensor) (d₁ d₂ : IODim) (V : IOTensor)
    (I O : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨N, d₁ :: d₂ :: V, I, O⟩ X Y ↔
      SolvesDFTProblem ⟨N, d₂ :: d₁ :: V, I, O⟩ X Y := by
  simp only [solvesDFTProblem_vrank_cons]
  constructor
  · intro h k₂ hk₂ k₁ hk₁
    have hI : I + (k₁ : ℤ) * d₁.is + (k₂ : ℤ) * d₂.is =
        I + (k₂ : ℤ) * d₂.is + (k₁ : ℤ) * d₁.is := by ring
    have hO : O + (k₁ : ℤ) * d₁.os + (k₂ : ℤ) * d₂.os =
        O + (k₂ : ℤ) * d₂.os + (k₁ : ℤ) * d₁.os := by ring
    rw [← hI, ← hO]; exact h k₁ hk₁ k₂ hk₂
  · intro h k₁ hk₁ k₂ hk₂
    have hI : I + (k₁ : ℤ) * d₁.is + (k₂ : ℤ) * d₂.is =
        I + (k₂ : ℤ) * d₂.is + (k₁ : ℤ) * d₁.is := by ring
    have hO : O + (k₁ : ℤ) * d₁.os + (k₂ : ℤ) * d₂.os =
        O + (k₂ : ℤ) * d₂.os + (k₁ : ℤ) * d₁.os := by ring
    rw [hI, hO]; exact h k₂ hk₂ k₁ hk₁

/-- Dimension interchange for multi-dimensional DFTs: adjacent transform dimensions in
$\mathbf{N}$ commute. -/
theorem solvesDFTProblem_size_swap (d₁ d₂ : IODim) (N V : IOTensor)
    (I O : ℤ) (X Y : ℤ → ℂ) :
    SolvesDFTProblem ⟨d₁ :: d₂ :: N, V, I, O⟩ X Y ↔
      SolvesDFTProblem ⟨d₂ :: d₁ :: N, V, I, O⟩ X Y := by
  have hk : ∀ k : ℕ → ℕ, (fun r ↦ swap01 k (r + 1 + 1)) = (fun r ↦ k (r + 1 + 1)) := by
    intro k; ext r; rfl
  have hswap_bounds (k : ℕ → ℕ) :
      InBoundsTensor (d₁ :: d₂ :: N) k ↔ InBoundsTensor (d₂ :: d₁ :: N) (swap01 k) := by
    simp only [inBoundsTensor_cons, Nat.zero_add, swap01_zero, swap01_one, hk]; tauto
  have hswap_off (k : ℕ → ℕ) :
      outOffset (d₁ :: d₂ :: N) k = outOffset (d₂ :: d₁ :: N) (swap01 k) := by
    simp only [outOffset_cons, Nat.zero_add, swap01_zero, swap01_one, hk]; ring
  constructor
  · intro h v k hv hk'
    have hk'' : InBoundsTensor (d₁ :: d₂ :: N) (swap01 k) := by
      rw [hswap_bounds, swap01_swap01]; exact hk'
    have hrec := h v (swap01 k) hv hk''
    rw [hswap_off, swap01_swap01, evalTensorDFT_swap_head, swap01_swap01] at hrec
    exact hrec
  · intro h v k hv hk'
    have hrec := h v (swap01 k) hv ((hswap_bounds k).mp hk')
    rw [← hswap_off, ← evalTensorDFT_swap_head] at hrec
    exact hrec

/-! ### Rank-1 Cooley--Tukey DIT and DIF Plans -/

private def appendIdx (V : IOTensor) (v : ℕ → ℕ) (ℓ : ℕ) (j : ℕ) : ℕ :=
  if j < V.length then v j else if j = V.length then ℓ else 0

private def singleIdx (k : ℕ) (j : ℕ) : ℕ := if j = 0 then k else 0

private lemma inBoundsTensor_appendIdx {V : IOTensor} {d : IODim} {v : ℕ → ℕ} {ℓ : ℕ}
    (hv : InBoundsTensor V v) (hℓ : ℓ < d.n) :
    InBoundsTensor (V ++ [d]) (appendIdx V v ℓ) := by
  rw [inBoundsTensor_append]
  refine ⟨fun j hj ↦ by simpa [appendIdx, hj] using hv j hj, fun j hj ↦ ?_⟩
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0; simpa [appendIdx] using hℓ

private lemma canonicalIdx_appendIdx {V : IOTensor} {d : IODim} {v : ℕ → ℕ} {ℓ : ℕ}
    (hv : CanonicalIdx V v) (hℓ : ℓ < d.n) :
    CanonicalIdx (V ++ [d]) (appendIdx V v ℓ) := by
  refine ⟨inBoundsTensor_appendIdx hv.1 hℓ, fun j hj ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hj
  simp [appendIdx, show ¬ (j < V.length) by omega, show j ≠ V.length by omega]

private lemma canonicalIdx_singleIdx {d : IODim} {k : ℕ} (hk : k < d.n) :
    CanonicalIdx [d] (singleIdx k) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simpa [singleIdx] using hk
  · simp only [List.length_singleton] at hj; simp [singleIdx, show j ≠ 0 by omega]

private lemma outOffset_appendIdx (V : IOTensor) (d : IODim) (v : ℕ → ℕ) (ℓ : ℕ) :
    outOffset (V ++ [d]) (appendIdx V v ℓ) = outOffset V v + (ℓ : ℤ) * d.os := by
  rw [outOffset_append]
  have hV : outOffset V (appendIdx V v ℓ) = outOffset V v := by
    have : truncIdx V (appendIdx V v ℓ) = truncIdx V v := by
      ext j; by_cases hj : j < V.length <;> simp [truncIdx, appendIdx, hj]
    rw [← outOffset_truncIdx V (appendIdx V v ℓ), this, outOffset_truncIdx]
  rw [hV]; simp [appendIdx]

private lemma inOffset_appendIdx (V : IOTensor) (d : IODim) (v : ℕ → ℕ) (ℓ : ℕ) :
    inOffset (V ++ [d]) (appendIdx V v ℓ) = inOffset V v + (ℓ : ℤ) * d.is := by
  rw [inOffset_append]
  have hV : inOffset V (appendIdx V v ℓ) = inOffset V v := by
    have : truncIdx V (appendIdx V v ℓ) = truncIdx V v := by
      ext j; by_cases hj : j < V.length <;> simp [truncIdx, appendIdx, hj]
    rw [← inOffset_truncIdx V (appendIdx V v ℓ), this, inOffset_truncIdx]
  rw [hV]; simp [appendIdx]

private lemma solves_append_singleton {d₀ d₁ : IODim} {V : IOTensor} {I O : ℤ} {X Y : ℤ → ℂ}
    (h : SolvesDFTProblem ⟨[d₀], V ++ [d₁], I, O⟩ X Y)
    {v : ℕ → ℕ} (hv : InBoundsTensor V v) {ℓ : ℕ} (hℓ : ℓ < d₁.n) {k : ℕ} (hk : k < d₀.n) :
    Y (O + outOffset V v + (ℓ : ℤ) * d₁.os + (k : ℤ) * d₀.os) =
      ∑ j ∈ Finset.range d₀.n,
        X (I + inOffset V v + (ℓ : ℤ) * d₁.is + (j : ℤ) * d₀.is) *
          FastFourier.omega d₀.n ^ (j * k) := by
  have hrec := h (appendIdx V v ℓ) (singleIdx k)
    (inBoundsTensor_appendIdx hv hℓ) (canonicalIdx_singleIdx hk).1
  rw [outOffset_appendIdx, inOffset_appendIdx] at hrec
  simpa [evalTensorDFT_singleton, singleIdx, add_assoc] using hrec

private lemma twiddleAddr_unique {n₀ n₁ : ℕ} {ι₀ o₀ ι₁ o₁ : ℤ} {V : IOTensor} {I O : ℤ}
    (hinj : OutputInjective ⟨[⟨n₀, ι₀, o₀⟩], V ++ [⟨n₁, ι₁, o₁⟩], I, O⟩)
    {v₁ v₂ : ℕ → ℕ} (hv₁ : CanonicalIdx V v₁) (hv₂ : CanonicalIdx V v₂)
    {a₁ a₂ : ℕ} (ha₁ : a₁ < n₁) (ha₂ : a₂ < n₁)
    {b₁ b₂ : ℕ} (hb₁ : b₁ < n₀) (hb₂ : b₂ < n₀)
    (heq : O + outOffset V v₁ + (a₁ : ℤ) * o₁ + (b₁ : ℤ) * o₀ =
      O + outOffset V v₂ + (a₂ : ℤ) * o₁ + (b₂ : ℤ) * o₀) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hoff {w : ℕ → ℕ} {a b : ℕ} :
      O + outOffset (V ++ [⟨n₁, ι₁, o₁⟩]) (appendIdx V w a) +
        outOffset [⟨n₀, ι₀, o₀⟩] (singleIdx b) =
      O + outOffset V w + (a : ℤ) * o₁ + (b : ℤ) * o₀ := by
    rw [outOffset_appendIdx]; simp [singleIdx]; ring
  obtain ⟨hvEq, hkEq⟩ := hinj _ _ _ _
    (canonicalIdx_appendIdx hv₁ ha₁) (canonicalIdx_singleIdx hb₁)
    (canonicalIdx_appendIdx hv₂ ha₂) (canonicalIdx_singleIdx hb₂)
    (by rw [hoff, hoff]; exact heq)
  exact ⟨by simpa [appendIdx] using congrFun hvEq V.length,
    by simpa [singleIdx] using congrFun hkEq 0⟩

private lemma cooleyTukey_sum_identity (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (X : ℕ → ℂ) (k₁ k₂ : ℕ) :
    ∑ ℓ₂ ∈ Finset.range a,
      (FastFourier.omega (a * b) ^ (ℓ₂ * k₁) *
        ∑ ℓ₁ ∈ Finset.range b, X (ℓ₁ * a + ℓ₂) * FastFourier.omega b ^ (ℓ₁ * k₁)) *
      FastFourier.omega a ^ (ℓ₂ * k₂) =
    ∑ ℓ ∈ Finset.range (a * b), X ℓ * FastFourier.omega (a * b) ^ (ℓ * (k₁ + k₂ * b)) := by
  have hprod :
      ∑ ℓ ∈ Finset.range (a * b), X ℓ * FastFourier.omega (a * b) ^ (ℓ * (k₁ + k₂ * b)) =
      ∑ p ∈ Finset.range a ×ˢ Finset.range b,
        X (p.2 * a + p.1) * FastFourier.omega (a * b) ^ ((p.2 * a + p.1) * (k₁ + k₂ * b)) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ p.2 * a + p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun ℓ hℓ ↦ ?_) (fun _ _ ↦ rfl)
    · have h1 : p.1 < a := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have h2 : p.2 < b := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      rw [Finset.mem_range]
      calc p.2 * a + p.1 < p.2 * a + a := Nat.add_lt_add_left h1 _
        _ = (p.2 + 1) * a := by ring
        _ ≤ b * a := Nat.mul_le_mul_right a h2
        _ = a * b := mul_comm b a
    · have h1 : p₁.1 < a := Finset.mem_range.mp (Finset.mem_product.mp hp₁).1
      have h2 : p₂.1 < a := Finset.mem_range.mp (Finset.mem_product.mp hp₂).1
      have hmod := congrArg (· % a) h
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      have hdiv := congrArg (· / a) h
      rw [mul_comm p₁.2 a, mul_comm p₂.2 a, Nat.mul_add_div ha, Nat.mul_add_div ha,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero, add_zero] at hdiv
      exact Prod.ext hmod hdiv
    · have hℓlt : ℓ < b * a := by simpa [mul_comm] using Finset.mem_range.mp hℓ
      exact ⟨(ℓ % a, ℓ / a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt ℓ ha),
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha).mpr hℓlt)⟩, Nat.div_add_mod' ℓ a⟩
  rw [hprod, Finset.sum_product]
  refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
  have hexp : (ℓ₁ * a + ℓ₂) * (k₁ + k₂ * b) =
      (a * b) * (ℓ₁ * k₂) + (a * (ℓ₁ * k₁) + (ℓ₂ * k₁ + b * (ℓ₂ * k₂))) := by ring
  rw [hexp, pow_add, pow_add, pow_add, pow_mul (FastFourier.omega (a * b)) (a * b),
    FastFourier.omega_pow_self (mul_ne_zero ha.ne' hb.ne'), one_pow, one_mul,
    FastFourier.omega_pow_mul_right ha.ne', FastFourier.omega_pow_mul_left hb.ne']
  ring

/-- Address predicate identifying intermediate DIT buffer entries at
$\mathbf{O} + \mathrm{outOffset}(\mathbf{V}, v) + (k_1 + \ell_2 m) o$. -/
def DITAddrMatch (r m : ℕ) (o : ℤ) (V : IOTensor) (O addr : ℤ) (k₁ ℓ₂ : ℕ) : Prop :=
  ∃ v : ℕ → ℕ, CanonicalIdx V v ∧ k₁ < m ∧ ℓ₂ < r ∧
    addr = O + outOffset V v + ((k₁ + ℓ₂ * m : ℕ) : ℤ) * o

/-- Twiddle-factor scaling $\omega_{r m}^{\ell_2 k_1}$ on the intermediate DIT buffer `B`. -/
noncomputable def twiddleScaleDIT (r m : ℕ) (o : ℤ) (V : IOTensor) (O : ℤ)
    (B : ℤ → ℂ) (addr : ℤ) : ℂ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, DITAddrMatch r m o V O addr p.1 p.2 then
    FastFourier.omega (r * m) ^ ((Classical.choose h).2 * (Classical.choose h).1) * B addr
  else
    B addr

private lemma twiddleScaleDIT_apply {r m : ℕ} {ι o : ℤ} {V : IOTensor} {I O : ℤ}
    (hinj : OutputInjective ⟨[⟨m, (r : ℤ) * ι, o⟩], V ++ [⟨r, ι, (m : ℤ) * o⟩], I, O⟩)
    (B : ℤ → ℂ) {v : ℕ → ℕ} (hv : InBoundsTensor V v)
    {k₁ ℓ₂ : ℕ} (hk₁ : k₁ < m) (hℓ₂ : ℓ₂ < r) :
    twiddleScaleDIT r m o V O B (O + outOffset V v + ((k₁ + ℓ₂ * m : ℕ) : ℤ) * o) =
      FastFourier.omega (r * m) ^ (ℓ₂ * k₁) *
        B (O + outOffset V v + ((k₁ + ℓ₂ * m : ℕ) : ℤ) * o) := by
  classical
  let addr := O + outOffset V v + ((k₁ + ℓ₂ * m : ℕ) : ℤ) * o
  have hex : ∃ p : ℕ × ℕ, DITAddrMatch r m o V O addr p.1 p.2 :=
    ⟨(k₁, ℓ₂), truncIdx V v, truncIdx_canonical hv, hk₁, hℓ₂, by simp [addr, outOffset_truncIdx]⟩
  simp only [twiddleScaleDIT]
  split_ifs with h
  swap; · exact absurd hex h
  obtain ⟨v', hv', hk₁', hℓ₂', haddr'⟩ := Classical.choose_spec h
  obtain ⟨h2, h1⟩ := twiddleAddr_unique hinj hv' (truncIdx_canonical hv) hℓ₂' hℓ₂ hk₁' hk₁
    (by have hot := outOffset_truncIdx V v
        calc O + outOffset V v' + (Classical.choose h).2 * ((m : ℤ) * o) +
              (Classical.choose h).1 * o
            = O + outOffset V v' +
                (((Classical.choose h).1 + (Classical.choose h).2 * m : ℕ) : ℤ) * o := by
              push_cast; ring
          _ = O + outOffset V v + ((k₁ + ℓ₂ * m : ℕ) : ℤ) * o := haddr'.symm
          _ = O + outOffset V (truncIdx V v) + (ℓ₂ : ℤ) * ((m : ℤ) * o) + (k₁ : ℤ) * o := by
              rw [hot]; push_cast; ring)
  rw [h1, h2]

/-- Correctness of the two-stage rank-1 Cooley--Tukey Decimation-in-Time (DIT) plan
decomposition for $n = r \cdot m$. -/
theorem cooleyTukey_dit_plan_correct (r m : ℕ) (ι o : ℤ) (V : IOTensor) (I O : ℤ)
    (X B₁ B₂ : ℤ → ℂ)
    (hinj : OutputInjective ⟨[⟨m, (r : ℤ) * ι, o⟩], V ++ [⟨r, ι, (m : ℤ) * o⟩], I, O⟩)
    (h₁ : SolvesDFTProblem ⟨[⟨m, (r : ℤ) * ι, o⟩], V ++ [⟨r, ι, (m : ℤ) * o⟩], I, O⟩ X B₁)
    (h₂ : SolvesDFTProblem ⟨[⟨r, (m : ℤ) * o, (m : ℤ) * o⟩],
      copyO V ++ [⟨m, o, o⟩], O, O⟩ (twiddleScaleDIT r m o V O B₁) B₂) :
    SolvesDFTProblem ⟨[⟨r * m, ι, o⟩], V, I, O⟩ X B₂ := by
  intro v k hv hk
  have hk0 : k 0 < r * m := (inBoundsTensor_cons _ _ _).mp hk |>.1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hk0
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hk0
  let k₁ := k 0 % m; let k₂ := k 0 / m
  have hk₁ : k₁ < m := Nat.mod_lt (k 0) hm_pos
  have hk₂ : k₂ < r := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by simpa [mul_comm] using hk0)
  have hk_decomp : k 0 = k₁ + k₂ * m := (Nat.mod_add_div' (k 0) m).symm
  have hLHS : O + outOffset V v + outOffset [⟨r * m, ι, o⟩] k =
      O + outOffset (copyO V) v + (k₁ : ℤ) * o + (k₂ : ℤ) * ((m : ℤ) * o) := by
    simp only [outOffset_cons, outOffset_nil, outOffset_copyO, hk_decomp, Nat.cast_add,
      Nat.cast_mul]; ring
  rw [hLHS, solves_append_singleton h₂ ((inBoundsTensor_copyO V v).mpr hv) hk₁ hk₂]
  simp only [evalTensorDFT_singleton, hk_decomp]
  have hsum2 :
      ∑ ℓ₂ ∈ Finset.range r,
        twiddleScaleDIT r m o V O B₁
          (O + inOffset (copyO V) v + (k₁ : ℤ) * o + (ℓ₂ : ℤ) * ((m : ℤ) * o)) *
          FastFourier.omega r ^ (ℓ₂ * k₂) =
      ∑ ℓ₂ ∈ Finset.range r,
        (FastFourier.omega (r * m) ^ (ℓ₂ * k₁) *
          ∑ ℓ₁ ∈ Finset.range m,
            X (I + inOffset V v + ((ℓ₁ * r + ℓ₂ : ℕ) : ℤ) * ι) *
              FastFourier.omega m ^ (ℓ₁ * k₁)) *
          FastFourier.omega r ^ (ℓ₂ * k₂) := by
    refine Finset.sum_congr rfl fun ℓ₂ hℓ₂ ↦ ?_
    have hℓ₂lt : ℓ₂ < r := Finset.mem_range.mp hℓ₂
    have haddr : O + inOffset (copyO V) v + (k₁ : ℤ) * o + (ℓ₂ : ℤ) * ((m : ℤ) * o) =
        O + outOffset V v + ((k₁ + ℓ₂ * m : ℕ) : ℤ) * o := by
      rw [inOffset_copyO]; push_cast; ring
    have haddr1 : O + outOffset V v + (ℓ₂ : ℤ) * ((m : ℤ) * o) + (k₁ : ℤ) * o =
        O + outOffset V v + ((k₁ + ℓ₂ * m : ℕ) : ℤ) * o := by push_cast; ring
    rw [haddr, twiddleScaleDIT_apply hinj B₁ hv hk₁ hℓ₂lt, ← haddr1,
      solves_append_singleton h₁ hv hℓ₂lt hk₁]
    congr 2; refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_; congr 2; push_cast; ring
  rw [hsum2]
  exact cooleyTukey_sum_identity r m hr_pos hm_pos
    (fun ℓ ↦ X (I + inOffset V v + (ℓ : ℤ) * ι)) k₁ k₂

/-- Address predicate identifying intermediate DIF buffer entries at
$\mathbf{O} + \mathrm{outOffset}(\mathbf{V}, v) + (\ell_2 + k_1 m) o$. -/
def DIFAddrMatch (r m : ℕ) (o : ℤ) (V : IOTensor) (O addr : ℤ) (ℓ₂ k₁ : ℕ) : Prop :=
  ∃ v : ℕ → ℕ, CanonicalIdx V v ∧ ℓ₂ < m ∧ k₁ < r ∧
    addr = O + outOffset V v + ((ℓ₂ + k₁ * m : ℕ) : ℤ) * o

/-- Twiddle-factor scaling $\omega_{r m}^{\ell_2 k_1}$ on the intermediate DIF buffer `B`. -/
noncomputable def twiddleScaleDIF (r m : ℕ) (o : ℤ) (V : IOTensor) (O : ℤ)
    (B : ℤ → ℂ) (addr : ℤ) : ℂ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, DIFAddrMatch r m o V O addr p.1 p.2 then
    FastFourier.omega (r * m) ^ ((Classical.choose h).1 * (Classical.choose h).2) * B addr
  else
    B addr

private lemma twiddleScaleDIF_apply {r m : ℕ} {ι o : ℤ} {V : IOTensor} {I O : ℤ}
    (hinj : OutputInjective ⟨[⟨r, (m : ℤ) * ι, (m : ℤ) * o⟩], V ++ [⟨m, ι, o⟩], I, O⟩)
    (B : ℤ → ℂ) {v : ℕ → ℕ} (hv : InBoundsTensor V v)
    {ℓ₂ k₁ : ℕ} (hℓ₂ : ℓ₂ < m) (hk₁ : k₁ < r) :
    twiddleScaleDIF r m o V O B (O + outOffset V v + ((ℓ₂ + k₁ * m : ℕ) : ℤ) * o) =
      FastFourier.omega (r * m) ^ (ℓ₂ * k₁) *
        B (O + outOffset V v + ((ℓ₂ + k₁ * m : ℕ) : ℤ) * o) := by
  classical
  let addr := O + outOffset V v + ((ℓ₂ + k₁ * m : ℕ) : ℤ) * o
  have hex : ∃ p : ℕ × ℕ, DIFAddrMatch r m o V O addr p.1 p.2 :=
    ⟨(ℓ₂, k₁), truncIdx V v, truncIdx_canonical hv, hℓ₂, hk₁, by simp [addr, outOffset_truncIdx]⟩
  simp only [twiddleScaleDIF]
  split_ifs with h
  swap; · exact absurd hex h
  obtain ⟨v', hv', hℓ₂', hk₁', haddr'⟩ := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := twiddleAddr_unique hinj hv' (truncIdx_canonical hv) hℓ₂' hℓ₂ hk₁' hk₁
    (by have hot := outOffset_truncIdx V v
        calc O + outOffset V v' + (Classical.choose h).1 * o +
              (Classical.choose h).2 * ((m : ℤ) * o)
            = O + outOffset V v' +
                (((Classical.choose h).1 + (Classical.choose h).2 * m : ℕ) : ℤ) * o := by
              push_cast; ring
          _ = O + outOffset V v + ((ℓ₂ + k₁ * m : ℕ) : ℤ) * o := haddr'.symm
          _ = O + outOffset V (truncIdx V v) + (ℓ₂ : ℤ) * o +
                (k₁ : ℤ) * ((m : ℤ) * o) := by
              rw [hot]; push_cast; ring)
  rw [h1, h2]

/-- Correctness of the two-stage rank-1 Cooley--Tukey Decimation-in-Frequency (DIF) plan
decomposition for $n = r \cdot m$. -/
theorem cooleyTukey_dif_plan_correct (r m : ℕ) (ι o : ℤ) (V : IOTensor) (I O : ℤ)
    (X B₁ B₂ : ℤ → ℂ)
    (hinj : OutputInjective ⟨[⟨r, (m : ℤ) * ι, (m : ℤ) * o⟩], V ++ [⟨m, ι, o⟩], I, O⟩)
    (h₁ : SolvesDFTProblem
      ⟨[⟨r, (m : ℤ) * ι, (m : ℤ) * o⟩], V ++ [⟨m, ι, o⟩], I, O⟩ X B₁)
    (h₂ : SolvesDFTProblem ⟨[⟨m, o, (r : ℤ) * o⟩],
      copyO V ++ [⟨r, (m : ℤ) * o, o⟩], O, O⟩ (twiddleScaleDIF r m o V O B₁) B₂) :
    SolvesDFTProblem ⟨[⟨r * m, ι, o⟩], V, I, O⟩ X B₂ := by
  intro v k hv hk
  have hk0 : k 0 < r * m := (inBoundsTensor_cons _ _ _).mp hk |>.1
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hk0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hk0
  let k₁ := k 0 % r; let k₂ := k 0 / r
  have hk₁ : k₁ < r := Nat.mod_lt (k 0) hr_pos
  have hk₂ : k₂ < m := (Nat.div_lt_iff_lt_mul hr_pos).mpr (by simpa [mul_comm] using hk0)
  have hk_decomp : k 0 = k₁ + k₂ * r := (Nat.mod_add_div' (k 0) r).symm
  have hLHS : O + outOffset V v + outOffset [⟨r * m, ι, o⟩] k =
      O + outOffset (copyO V) v + (k₁ : ℤ) * o + (k₂ : ℤ) * ((r : ℤ) * o) := by
    simp only [outOffset_cons, outOffset_nil, outOffset_copyO, hk_decomp, Nat.cast_add,
      Nat.cast_mul]; ring
  rw [hLHS, solves_append_singleton h₂ ((inBoundsTensor_copyO V v).mpr hv) hk₁ hk₂]
  simp only [evalTensorDFT_singleton, hk_decomp]
  have hsum2 :
      ∑ ℓ₂ ∈ Finset.range m,
        twiddleScaleDIF r m o V O B₁
          (O + inOffset (copyO V) v + (k₁ : ℤ) * ((m : ℤ) * o) + (ℓ₂ : ℤ) * o) *
          FastFourier.omega m ^ (ℓ₂ * k₂) =
      ∑ ℓ₂ ∈ Finset.range m,
        (FastFourier.omega (r * m) ^ (ℓ₂ * k₁) *
          ∑ ℓ₁ ∈ Finset.range r,
            X (I + inOffset V v + ((ℓ₁ * m + ℓ₂ : ℕ) : ℤ) * ι) *
              FastFourier.omega r ^ (ℓ₁ * k₁)) *
          FastFourier.omega m ^ (ℓ₂ * k₂) := by
    refine Finset.sum_congr rfl fun ℓ₂ hℓ₂ ↦ ?_
    have hℓ₂lt : ℓ₂ < m := Finset.mem_range.mp hℓ₂
    have haddr : O + inOffset (copyO V) v + (k₁ : ℤ) * ((m : ℤ) * o) + (ℓ₂ : ℤ) * o =
        O + outOffset V v + ((ℓ₂ + k₁ * m : ℕ) : ℤ) * o := by
      rw [inOffset_copyO]; push_cast; ring
    have haddr1 : O + outOffset V v + (ℓ₂ : ℤ) * o + (k₁ : ℤ) * ((m : ℤ) * o) =
        O + outOffset V v + ((ℓ₂ + k₁ * m : ℕ) : ℤ) * o := by push_cast; ring
    rw [haddr, twiddleScaleDIF_apply hinj B₁ hv hℓ₂lt hk₁, ← haddr1,
      solves_append_singleton h₁ hv hℓ₂lt hk₁]
    congr 2; refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_; congr 2; push_cast; ring
  rw [hsum2, mul_comm r m]
  exact cooleyTukey_sum_identity m r hm_pos hr_pos
    (fun ℓ ↦ X (I + inOffset V v + (ℓ : ℤ) * ι)) k₁ k₂

/-! ### Indirect Plans and In-Place DIT/DIF/Transpose Composition -/

/-- Correctness of indirect plans: solving the rank-0 permutation
$\mathrm{dft}(\{\}, \mathbf{N} \cup \mathbf{V}, \mathbf{I}, \mathbf{O})$ followed by the
in-place transform $\mathrm{dft}(\mathrm{copy-o}(\mathbf{N}),
\mathrm{copy-o}(\mathbf{V}), \mathbf{O}, \mathbf{O})$ solves
$\mathrm{dft}(\mathbf{N}, \mathbf{V}, \mathbf{I}, \mathbf{O})$. -/
theorem indirect_plan_correct (N V : IOTensor) (I O : ℤ) (X B₁ B₂ : ℤ → ℂ)
    (h₁ : SolvesDFTProblem ⟨[], N ++ V, I, O⟩ X B₁)
    (h₂ : SolvesDFTProblem ⟨copyO N, copyO V, O, O⟩ B₁ B₂) :
    SolvesDFTProblem ⟨N, V, I, O⟩ X B₂ := by
  intro v k hv hk
  have hstep2 := h₂ v k ((inBoundsTensor_copyO V v).mpr hv) ((inBoundsTensor_copyO N k).mpr hk)
  simp only [outOffset_copyO, inOffset_copyO] at hstep2
  rw [hstep2]
  have hperm : ∀ (M W : IOTensor) (I' O' : ℤ) (w idx : ℕ → ℕ), InBoundsTensor W w →
      SolvesDFTProblem ⟨[], M ++ W, I', O'⟩ X B₁ →
      evalTensorDFT (copyO M) B₁ (O' + outOffset W w) idx =
        evalTensorDFT M X (I' + inOffset W w) idx := by
    intro M
    induction M with
    | nil =>
      intro W I' O' w idx hw hM
      simpa using hM w (fun _ ↦ 0) hw (inBoundsTensor_nil _)
    | cons d M ih =>
      intro W I' O' w idx hw hM
      simp only [copyO_cons, evalTensorDFT_cons]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓlt : ℓ < d.n := Finset.mem_range.mp hℓ
      have hM' := ((solvesDFTProblem_vrank_cons [] d (M ++ W) I' O' X B₁).mp hM) ℓ hℓlt
      have hO : O' + (ℓ : ℤ) * d.os + outOffset W w = O' + outOffset W w + (ℓ : ℤ) * d.os := by
        ring
      have hI : I' + (ℓ : ℤ) * d.is + inOffset W w = I' + inOffset W w + (ℓ : ℤ) * d.is := by
        ring
      congr 1; rw [← hO, ← hI]
      exact ih W (I' + (ℓ : ℤ) * d.is) (O' + (ℓ : ℤ) * d.os) w (fun r ↦ idx (r + 1)) hw hM'
  exact hperm N V I O v k hv h₁

/-- In-place 1D transform of size $n = p \cdot q \cdot m$ without a separate bit-reversal pass:
combining a radix-$p$ DIT decomposition, a radix-$q$ DIF decomposition, an indirect rank-0
shuffle ($p$ in-place $q \times m$ transposes) followed by $pq$ in-place size-$m$ DFTs, and the
outer radix-$p$ DIT butterfly stage solves
$\mathrm{dft}(\{(p \cdot q \cdot m, \iota, \iota)\}, \mathbf{V}, \mathbf{I}, \mathbf{I})$
when $\mathrm{copy-o}(\mathbf{V}) = \mathbf{V}$. -/
theorem inplace_dit_dif_indirect_plan (p q m : ℕ) (ι : ℤ) (V : IOTensor) (I : ℤ)
    (hV : copyO V = V) (X B₁ B₂ B₃ B₄ : ℤ → ℂ)
    (hinjDIT : OutputInjective
      ⟨[⟨q * m, (p : ℤ) * ι, ι⟩], V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩], I, I⟩)
    (hinjDIF : OutputInjective
      ⟨[⟨q, (m : ℤ) * ((p : ℤ) * ι), (m : ℤ) * ι⟩],
        (V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩]) ++ [⟨m, (p : ℤ) * ι, ι⟩], I, I⟩)
    (hDIF1 : SolvesDFTProblem
      ⟨[⟨q, (m : ℤ) * ((p : ℤ) * ι), (m : ℤ) * ι⟩],
        (V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩]) ++ [⟨m, (p : ℤ) * ι, ι⟩], I, I⟩ X B₁)
    (hShuffle : SolvesDFTProblem
      ⟨[], [⟨m, ι, (q : ℤ) * ι⟩] ++
        ((V ++ [⟨p, ((q * m : ℕ) : ℤ) * ι, ((q * m : ℕ) : ℤ) * ι⟩]) ++ [⟨q, (m : ℤ) * ι, ι⟩]),
        I, I⟩
      (twiddleScaleDIF q m ι (V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩]) I B₁) B₂)
    (hSizeM : SolvesDFTProblem
      ⟨[⟨m, (q : ℤ) * ι, (q : ℤ) * ι⟩],
        (V ++ [⟨p, ((q * m : ℕ) : ℤ) * ι, ((q * m : ℕ) : ℤ) * ι⟩]) ++ [⟨q, ι, ι⟩], I, I⟩
      B₂ B₃)
    (hDIT2 : SolvesDFTProblem
      ⟨[⟨p, ((q * m : ℕ) : ℤ) * ι, ((q * m : ℕ) : ℤ) * ι⟩], V ++ [⟨q * m, ι, ι⟩], I, I⟩
      (twiddleScaleDIT p (q * m) ι V I B₃) B₄) :
    SolvesDFTProblem ⟨[⟨p * q * m, ι, ι⟩], V, I, I⟩ X B₄ := by
  have hcopyV : copyO (V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩]) =
      V ++ [⟨p, ((q * m : ℕ) : ℤ) * ι, ((q * m : ℕ) : ℤ) * ι⟩] := by
    simp [copyO_append, hV]
  have hB₂ : SolvesDFTProblem
      ⟨[⟨m, ι, (q : ℤ) * ι⟩],
        copyO (V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩]) ++ [⟨q, (m : ℤ) * ι, ι⟩], I, I⟩
      (twiddleScaleDIF q m ι (V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩]) I B₁) B₃ := by
    rw [hcopyV]
    exact indirect_plan_correct _ _ I I _ B₂ B₃ hShuffle (by simpa [copyO_append, hV] using hSizeM)
  have hA₁ : SolvesDFTProblem
      ⟨[⟨q * m, (p : ℤ) * ι, ι⟩], V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩], I, I⟩ X B₃ :=
    cooleyTukey_dif_plan_correct q m ((p : ℤ) * ι) ι
      (V ++ [⟨p, ι, ((q * m : ℕ) : ℤ) * ι⟩]) I I X B₁ B₃ hinjDIF hDIF1 hB₂
  rw [Nat.mul_assoc p q m]
  exact cooleyTukey_dit_plan_correct p (q * m) ι ι V I I X B₃ B₄ hinjDIT hA₁
    (by simpa [hV] using hDIT2)

/-! ### Concrete Size-30 Depth-First vs. Breadth-First Plan Equivalence Witness -/

/-- Size-30 radix-3 DIT Stage 1 problem:
$\mathrm{dft}(\{(10, 3, 1)\}, \{(3, 1, 10)\}, 0, 0)$. -/
def prob30Stage1 : DFTProblem := ⟨[⟨10, 3, 1⟩], [⟨3, 1, 10⟩], 0, 0⟩

/-- Size-30 radix-3 DIT Stage 2 problem:
$\mathrm{dft}(\{(3, 10, 10)\}, \{(10, 1, 1)\}, 0, 0)$. -/
def prob30Stage2 : DFTProblem := ⟨[⟨3, 10, 10⟩], [⟨10, 1, 1⟩], 0, 0⟩

/-- Breadth-first Stage 1a: loop 3 of size-5 direct codelets with vector size 2. -/
def prob30BF1a : DFTProblem := ⟨[⟨5, 6, 1⟩], [⟨3, 1, 10⟩, ⟨2, 3, 5⟩], 0, 0⟩

/-- Breadth-first Stage 1b: loop 3 of size-2 twiddle codelets with vector size 5. -/
def prob30BF1b : DFTProblem := ⟨[⟨2, 5, 5⟩], [⟨3, 10, 10⟩, ⟨5, 1, 1⟩], 0, 0⟩

/-- Depth-first branch $\ell_3 < 3$ Stage 1a: size-5 direct codelet with vector size 2. -/
def prob30DF1a (ℓ₃ : ℕ) : DFTProblem := ⟨[⟨5, 6, 1⟩], [⟨2, 3, 5⟩], (ℓ₃ : ℤ), (ℓ₃ : ℤ) * 10⟩

/-- Depth-first branch $\ell_3 < 3$ Stage 1b: size-2 twiddle codelet with vector size 5. -/
def prob30DF1b (ℓ₃ : ℕ) : DFTProblem := ⟨[⟨2, 5, 5⟩], [⟨5, 1, 1⟩], (ℓ₃ : ℤ) * 10, (ℓ₃ : ℤ) * 10⟩

private lemma outputInjective_vec1 {n₀ n₁ : ℕ} {ι₀ o₀ ι₁ o₁ I O : ℤ} (ho₀ : o₀ = 1)
    (ho₁ : o₁ = (n₀ : ℤ)) :
    OutputInjective ⟨[⟨n₀, ι₀, o₀⟩], [⟨n₁, ι₁, o₁⟩], I, O⟩ := by
  subst ho₀ ho₁
  intro v₁ k₁ v₂ k₂ ⟨hv1, hv1z⟩ ⟨hk1, hk1z⟩ ⟨hv2, hv2z⟩ ⟨hk2, hk2z⟩ heq
  have hv1_0 : v₁ 0 < n₁ := hv1 0 (Nat.zero_lt_succ _)
  have hv2_0 : v₂ 0 < n₁ := hv2 0 (Nat.zero_lt_succ _)
  have hk1_0 : k₁ 0 < n₀ := hk1 0 (Nat.zero_lt_succ _)
  have hk2_0 : k₂ 0 < n₀ := hk2 0 (Nat.zero_lt_succ _)
  have hn₀ : 0 < n₀ := Nat.zero_lt_of_lt hk1_0
  simp only [outOffset_cons, outOffset_nil] at heq
  have h1 : (v₁ 0 : ℤ) * (n₀ : ℤ) + (k₁ 0 : ℤ) = (v₂ 0 : ℤ) * (n₀ : ℤ) + (k₂ 0 : ℤ) := by
    linarith
  have hnat : v₁ 0 * n₀ + k₁ 0 = v₂ 0 * n₀ + k₂ 0 := by exact_mod_cast h1
  have hkEq0 : k₁ 0 = k₂ 0 := by
    have hmod := congrArg (· % n₀) hnat
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk1_0, Nat.mod_eq_of_lt hk2_0] at hmod
    exact hmod
  have hvEq0 : v₁ 0 = v₂ 0 := by
    have hdiv := congrArg (· / n₀) hnat
    rw [mul_comm (v₁ 0) n₀, mul_comm (v₂ 0) n₀, Nat.mul_add_div hn₀, Nat.mul_add_div hn₀,
      Nat.div_eq_of_lt hk1_0, Nat.div_eq_of_lt hk2_0, add_zero, add_zero] at hdiv
    exact hdiv
  refine ⟨?_, ?_⟩
  · ext r; rcases r with _ | r
    · exact hvEq0
    · rw [hv1z (r + 1) (Nat.succ_le_succ (Nat.zero_le _)),
        hv2z (r + 1) (Nat.succ_le_succ (Nat.zero_le _))]
  · ext r; rcases r with _ | r
    · exact hkEq0
    · rw [hk1z (r + 1) (Nat.succ_le_succ (Nat.zero_le _)),
        hk2z (r + 1) (Nat.succ_le_succ (Nat.zero_le _))]

/-- Concrete size-30 depth-first vs. breadth-first plan equivalence witness (`Figure 3`):
for $n = 30 = 3 \cdot 2 \cdot 5$ with DIT radices $3, 2, 5$, both the depth-first recursive
execution (extracting the outer loop of $3$ before subdividing each size-$10$ transform) and the
breadth-first execution (factorizing size $10 = 2 \cdot 5$ across all $3$ branches at each stage)
solve the size-30 DFT and produce the exact same output buffer entries for all $0 \le k < 30$. -/
theorem witness_size30_depth_vs_breadth (X B_df1 B_df2 B_bf1 B_bf2 : ℤ → ℂ)
    (hDF : ∀ ℓ₃ < 3, SolvesDFTProblem (prob30DF1a ℓ₃) X B_df1 ∧
      SolvesDFTProblem (prob30DF1b ℓ₃)
        (twiddleScaleDIT 2 5 1 [] ((ℓ₃ : ℤ) * 10) B_df1) B_df1)
    (hDF2 : SolvesDFTProblem prob30Stage2 (twiddleScaleDIT 3 10 1 [] 0 B_df1) B_df2)
    (hBF1a : SolvesDFTProblem prob30BF1a X B_bf1)
    (hBF1b : SolvesDFTProblem prob30BF1b (twiddleScaleDIT 2 5 1 [⟨3, 1, 10⟩] 0 B_bf1) B_bf1)
    (hBF2 : SolvesDFTProblem prob30Stage2 (twiddleScaleDIT 3 10 1 [] 0 B_bf1) B_bf2) :
    SolvesDFTProblem ⟨[⟨30, 1, 1⟩], [], 0, 0⟩ X B_df2 ∧
    SolvesDFTProblem ⟨[⟨30, 1, 1⟩], [], 0, 0⟩ X B_bf2 ∧
    ∀ k : ℕ, k < 30 → B_df2 (k : ℤ) = B_bf2 (k : ℤ) := by
  have hDF_stage1 : SolvesDFTProblem prob30Stage1 X B_df1 := by
    rw [prob30Stage1, solvesDFTProblem_vrank_cons]
    intro ℓ₃ hℓ₃
    exact cooleyTukey_dit_plan_correct 2 5 3 1 [] (0 + (ℓ₃ : ℤ) * 1) (0 + (ℓ₃ : ℤ) * 10)
      X B_df1 B_df1 (outputInjective_vec1 rfl rfl)
      (by simpa [prob30DF1a] using (hDF ℓ₃ hℓ₃).1)
      (by simpa [prob30DF1b] using (hDF ℓ₃ hℓ₃).2)
  have hinjBF : OutputInjective
      ⟨[⟨5, (2 : ℤ) * 3, 1⟩], [⟨3, 1, 10⟩] ++ [⟨2, 3, (5 : ℤ) * 1⟩], 0, 0⟩ := by
    intro v₁ k₁ v₂ k₂ ⟨hv1, hv1z⟩ ⟨hk1, hk1z⟩ ⟨hv2, hv2z⟩ ⟨hk2, hk2z⟩ heq
    have hv1_0 : v₁ 0 < 3 := hv1 0 (by decide)
    have hv1_1 : v₁ 1 < 2 := hv1 1 (by decide)
    have hv2_0 : v₂ 0 < 3 := hv2 0 (by decide)
    have hv2_1 : v₂ 1 < 2 := hv2 1 (by decide)
    have hk1_0 : k₁ 0 < 5 := hk1 0 (by decide)
    have hk2_0 : k₂ 0 < 5 := hk2 0 (by decide)
    simp only [List.singleton_append, outOffset_cons, outOffset_nil] at heq
    have h1 : (v₁ 0 : ℤ) * 10 + (v₁ 1 : ℤ) * 5 + (k₁ 0 : ℤ) =
        (v₂ 0 : ℤ) * 10 + (v₂ 1 : ℤ) * 5 + (k₂ 0 : ℤ) := by linarith
    refine ⟨?_, ?_⟩
    · ext r; rcases r with _ | _ | r
      · omega
      · omega
      · rw [hv1z (r + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))),
          hv2z (r + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))]
    · ext r; rcases r with _ | r
      · omega
      · rw [hk1z (r + 1) (Nat.succ_le_succ (Nat.zero_le _)),
          hk2z (r + 1) (Nat.succ_le_succ (Nat.zero_le _))]
  have hBF_stage1 : SolvesDFTProblem prob30Stage1 X B_bf1 :=
    cooleyTukey_dit_plan_correct 2 5 3 1 [⟨3, 1, 10⟩] 0 0 X B_bf1 B_bf1
      hinjBF hBF1a hBF1b
  have hDF_all : SolvesDFTProblem ⟨[⟨30, 1, 1⟩], [], 0, 0⟩ X B_df2 :=
    cooleyTukey_dit_plan_correct 3 10 1 1 [] 0 0 X B_df1 B_df2
      (outputInjective_vec1 rfl rfl) hDF_stage1 hDF2
  have hBF_all : SolvesDFTProblem ⟨[⟨30, 1, 1⟩], [], 0, 0⟩ X B_bf2 :=
    cooleyTukey_dit_plan_correct 3 10 1 1 [] 0 0 X B_bf1 B_bf2
      (outputInjective_vec1 rfl rfl) hBF_stage1 hBF2
  refine ⟨hDF_all, hBF_all, fun k hk ↦ ?_⟩
  have hdfk := ((problem1D_spec 30 0 0 X B_df2).mp hDF_all) k hk
  have hbfk := ((problem1D_spec 30 0 0 X B_bf2).mp hBF_all) k hk
  simpa using hdfk.trans hbfk.symm

end Papers.arxiv_2602_23525.Plans
