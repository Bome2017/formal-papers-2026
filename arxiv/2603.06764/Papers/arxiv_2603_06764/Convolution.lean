module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2603_06764.ZXCalculus
public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fast Walsh–Hadamard Transform, Projector Splits, and Tripartite Convolutions

Formalization of the linear-algebraic and Fourier primitives used in Section 4.1
(`\label{main-algo-subsection}`, Step 4 projector split `A = U V A` with `V U = I_r`, and the
three equivalent tripartite convolution methods `\label{conv-equation}`, `main.tex:266-290`) of
Fedor Kuyanov and Aleks Kissinger,
*Efficient Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus*
(`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.fwht`, `Papers.arxiv_2603_06764.fwhtInv`: recursive butterfly Fast
  Walsh–Hadamard Transform and its inverse on `(Fin k → ZMod 2) → ℂ`.
* `Papers.arxiv_2603_06764.ProjectorSplit`, `Papers.arxiv_2603_06764.rankProjectorSplit`:
  computable Step-4 projector factorization `A = U V A` with `V U = I_r` built from
  `TauCeti.rowReduce` and `TauCeti.pivotColumn`.
* `Papers.arxiv_2603_06764.convSpec`, `Papers.arxiv_2603_06764.convVW`,
  `Papers.arxiv_2603_06764.convUV`, `Papers.arxiv_2603_06764.convUW`,
  `Papers.arxiv_2603_06764.convOptimal`: tripartite convolution specification, all three
  equivalent contraction methods, and minimum-cost dispatcher.

## Main results

* `Papers.arxiv_2603_06764.fwht_eq_sum`, `Papers.arxiv_2603_06764.fwhtInv_fwht`,
  `Papers.arxiv_2603_06764.fwhtOps_eq`: exact correctness, invertibility, and `k · 2^k`
  operation count of `fwht`.
* `Papers.arxiv_2603_06764.rankProjectorSplit_r`,
  `Papers.arxiv_2603_06764.rankProjectorSplit_VU`,
  `Papers.arxiv_2603_06764.rankProjectorSplit_UVA`,
  `Papers.arxiv_2603_06764.rankProjectorSplit_V_zero_of_notMem`: exact Step-4 identities.
* `Papers.arxiv_2603_06764.convVW_eq_convSpec`, `Papers.arxiv_2603_06764.convUV_eq_convSpec`,
  `Papers.arxiv_2603_06764.convUW_eq_convSpec`,
  `Papers.arxiv_2603_06764.convOptimal_fst_eq`,
  `Papers.arxiv_2603_06764.convOptimal_ops_le`: equivalence and minimum-cost bound across all
  three convolution methods.
-/

public section

namespace Papers.arxiv_2603_06764

open Matrix Submodule

/-- Adjointness of matrix transpose for dot products over `ZMod 2`:
`(Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y)`. -/
theorem dotProduct_transpose_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2))
    (x : Fin p → ZMod 2) (y : Fin q → ZMod 2) :
    (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Fast Walsh–Hadamard Transform (FWHT) -/

/-- Recursive butterfly **Fast Walsh–Hadamard Transform** on `(Fin k → ZMod 2) → ℂ`, computing
`a ↦ ∑ x, f x · (-1)^{x · a}` in `k · 2^k` arithmetic operations. -/
def fwht : ∀ {k : ℕ}, ((Fin k → ZMod 2) → ℂ) → ((Fin k → ZMod 2) → ℂ)
  | 0, f, _ => f Fin.elim0
  | _ + 1, f, a =>
    let f0 := fwht (fun y => f (Fin.cons 0 y))
    let f1 := fwht (fun y => f (Fin.cons 1 y))
    f0 (Fin.tail a) + bitSign (a 0) * f1 (Fin.tail a)

/-- Arithmetic operation count of the recursive butterfly `fwht` on `k` bits: `k · 2^k`. -/
def fwhtOps : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * fwhtOps k + 2 ^ (k + 1)

theorem fwhtOps_eq (k : ℕ) : fwhtOps k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fwhtOps, ih, pow_succ]
    ring

/-- Exact specification of `fwht`: `fwht f a = ∑ x, f x · (-1)^{x ⬝ᵥ a}`. -/
theorem fwht_eq_sum : ∀ {k : ℕ} (f : (Fin k → ZMod 2) → ℂ) (a : Fin k → ZMod 2),
    fwht f a = ∑ x : Fin k → ZMod 2, f x * bitSign (x ⬝ᵥ a)
  | 0, f, a => by
    have h0 : ∀ x : Fin 0 → ZMod 2, x = Fin.elim0 := fun x => funext fun i => i.elim0
    rw [Fintype.sum_eq_single Fin.elim0 (fun x hx => absurd (h0 x) hx)]
    simp [fwht, dotProduct]
  | k + 1, f, a => by
    let e : (Fin (k + 1) → ZMod 2) ≃ ZMod 2 × (Fin k → ZMod 2) :=
      { toFun := fun x => (x 0, Fin.tail x)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => Fin.cons_self_tail x
        right_inv := fun ⟨b, y⟩ => by ext <;> simp }
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, sum_zmod2]
    have hdot : ∀ (b : ZMod 2) (y : Fin k → ZMod 2),
        Fin.cons b y ⬝ᵥ a = b * a 0 + y ⬝ᵥ Fin.tail a := fun b y => by
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    simp only [e, Equiv.coe_fn_symm_mk, hdot, zero_mul, zero_add, one_mul, bitSign_add]
    simp only [fwht, fwht_eq_sum]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

/-- Involutive property: `fwht (fwht f) x = 2^k · f x`. -/
theorem fwht_fwht {k : ℕ} (f : (Fin k → ZMod 2) → ℂ) (x : Fin k → ZMod 2) :
    fwht (fwht f) x = (2 : ℂ) ^ k * f x := by
  rw [fwht_eq_sum]
  simp_rw [fwht_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : Fin k → ZMod 2,
      (∑ a : Fin k → ZMod 2, f y * bitSign (y ⬝ᵥ a) * bitSign (a ⬝ᵥ x)) =
      if y = x then (2 : ℂ) ^ k * f y else 0 := fun y => by
    have hmul : ∀ a : Fin k → ZMod 2,
        f y * bitSign (y ⬝ᵥ a) * bitSign (a ⬝ᵥ x) = f y * bitSign (a ⬝ᵥ (y + x)) := fun a => by
      rw [mul_assoc, ← bitSign_add, dotProduct_comm y a, ← dotProduct_add]
    simp_rw [hmul, ← Finset.mul_sum, sum_bitSign_dotProduct]
    have hyx : y + x = 0 ↔ y = x := by
      constructor
      · intro h; ext i
        have hi := congrFun h i
        rcases zmod2_eq_zero_or_one (y i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (x i) with h2 | h2 <;>
          simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
      · rintro rfl; ext i
        rcases zmod2_eq_zero_or_one (y i) with h1 | h1 <;>
          simp [h1, show (1 : ZMod 2) + 1 = 0 by decide]
    by_cases h : y = x
    · have h0 : y + x = 0 := hyx.mpr h
      rw [h0]
      simp [h]
      ring
    · have hne : y + x ≠ 0 := fun h0 => h (hyx.mp h0)
      simp [h, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp

/-- Inverse Fast Walsh–Hadamard Transform `fwhtInv f x = 2^{-k} · fwht f x`. -/
noncomputable def fwhtInv {k : ℕ} (f : (Fin k → ZMod 2) → ℂ) (x : Fin k → ZMod 2) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ * fwht f x

theorem fwhtInv_fwht {k : ℕ} (f : (Fin k → ZMod 2) → ℂ) (x : Fin k → ZMod 2) :
    fwhtInv (fwht f) x = f x := by
  unfold fwhtInv
  rw [fwht_fwht]
  have hne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem fwht_fwhtInv {k : ℕ} (f : (Fin k → ZMod 2) → ℂ) (x : Fin k → ZMod 2) :
    fwht (fwhtInv f) x = f x := by
  have hlin : fwht (fwhtInv f) x = ((2 : ℂ) ^ k)⁻¹ * fwht (fwht f) x := by
    rw [fwht_eq_sum, fwht_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold fwhtInv; ring
  rw [hlin, fwht_fwht]
  have hne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ### Computable Step-4 Projector Split (`A = U V A`, `V U = I_r`) via `TauCeti.rowReduce` -/

/-- Step-4 projector factorization (`main.tex:266`): given `A : Matrix (Fin m) (Fin k) (ZMod 2)`,
bundles `r = A.rank`, `U : Matrix (Fin m) (Fin r) (ZMod 2)`, and
`V : Matrix (Fin r) (Fin m) (ZMod 2)` satisfying `V * U = 1` and `U * V * A = A`. -/
structure ProjectorSplit (m : ℕ) where
  /-- Exact rank `r = A.rank`. -/
  r : ℕ
  /-- Right-factor matrix `U` (`m × r`) whose columns span the column space of `A`. -/
  U : Matrix (Fin m) (Fin r) (ZMod 2)
  /-- Left-factor matrix `V` (`r × m`) selecting the pivot coordinates of `U`. -/
  V : Matrix (Fin r) (Fin m) (ZMod 2)

/-- List of columns of a `ZMod 2` matrix `A : Matrix (Fin m) (Fin k) (ZMod 2)`. -/
private def colList {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) : List (Fin m → ZMod 2) :=
  List.ofFn fun c row => A row c

/-- Computable Step-4 projector split constructed via `TauCeti.rowReduce` and
`TauCeti.pivotColumn` on the columns of `A`. -/
def rankProjectorSplit {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) : ProjectorSplit m :=
  let L := colList A
  let r := (TauCeti.rowReduce L).length
  let R := TauCeti.rowReduceMatrix L
  { r := r
    U := Rᵀ
    V := Matrix.of fun i j => if j = TauCeti.pivotColumn L i then 1 else 0 }

/-- The inner dimension `(rankProjectorSplit A).r` equals `A.rank`. -/
theorem rankProjectorSplit_r {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
    (rankProjectorSplit A).r = A.rank := by
  unfold rankProjectorSplit
  dsimp only
  rw [← TauCeti.rank_rowReduceMatrix (L := colList A), Matrix.rank_eq_finrank_span_row,
    TauCeti.range_row_rowReduceMatrix, TauCeti.span_rowReduce, ← Matrix.rank_transpose,
    Matrix.rank_eq_finrank_span_row]
  have hset : ({v | v ∈ colList A} : Set (Fin m → ZMod 2)) = Set.range Aᵀ.row := by
    ext v
    simp only [Set.mem_ofPred_eq, colList, List.mem_ofFn, Set.mem_range]
    exact ⟨fun ⟨c, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, h⟩⟩
  rw [hset]

/-- Step-4 identity `V * U = I_r` (`main.tex:266`). -/
theorem rankProjectorSplit_VU {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
    (rankProjectorSplit A).V * (rankProjectorSplit A).U = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ l : Fin m,
      (if l = TauCeti.pivotColumn (colList A) i then (1 : ZMod 2) else 0) *
        TauCeti.rowReduceMatrix (colList A) j l) = if i = j then 1 else 0
  rw [Finset.sum_eq_single (TauCeti.pivotColumn (colList A) i)]
  · simp only [↓reduceIte, one_mul]
    exact TauCeti.rowReduceMatrix_pivotColumn (L := colList A) j i
  · intro l _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Step-4 identity `U * V * A = A` (`main.tex:266`). -/
theorem rankProjectorSplit_UVA {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
    (rankProjectorSplit A).U * (rankProjectorSplit A).V * A = A := by
  let L := colList A
  have hcol : ∀ c : Fin k,
      ((rankProjectorSplit A).U * (rankProjectorSplit A).V) *ᵥ (fun row => A row c) =
        (fun row => A row c) := fun c => by
    have hmem : (fun row => A row c) ∈ Submodule.span (ZMod 2) {v | v ∈ L} :=
      Submodule.subset_span (List.mem_ofFn.mpr ⟨c, rfl⟩)
    rw [← TauCeti.span_rowReduce, ← TauCeti.range_row_rowReduceMatrix,
      Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨α, hα⟩ := hmem
    let α' : Fin (rankProjectorSplit A).r → ZMod 2 := α
    have hUα : (rankProjectorSplit A).U *ᵥ α' = (fun row => A row c) := by
      rw [← hα]
      ext row
      simp only [rankProjectorSplit, L, α', Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hUα, Matrix.mulVec_mulVec, Matrix.mul_assoc, rankProjectorSplit_VU A, Matrix.mul_one]
  ext row col
  have h := congrFun (hcol col) row
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- If every entry of `A` outside rows `S` vanishes, then every column of `(rankProjectorSplit A).V`
outside `S` vanishes. -/
theorem rankProjectorSplit_V_zero_of_notMem {m k : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2))
    (S : Finset (Fin m)) (hzero : ∀ row ∉ S, ∀ col, A row col = 0)
    (i : Fin (rankProjectorSplit A).r) {j : Fin m} (hj : j ∉ S) :
    (rankProjectorSplit A).V i j = 0 := by
  change (if j = TauCeti.pivotColumn (colList A) i then (1 : ZMod 2) else 0) = 0
  suffices hne : j ≠ TauCeti.pivotColumn (colList A) i by simp [hne]
  rintro rfl
  let L := colList A
  let Z : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    { carrier := {v | ∀ row ∉ S, v row = 0}
      add_mem' := fun ha hb r hr => by simp [ha r hr, hb r hr]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ hv r hr => by simp [hv r hr] }
  have hsub : Submodule.span (ZMod 2) {v | v ∈ L} ≤ Z := by
    rw [Submodule.span_le]
    intro v hv
    rcases List.mem_ofFn.mp hv with ⟨c, rfl⟩
    intro r hr
    exact hzero r hr c
  have hmem_row : TauCeti.rowReduceMatrix L i ∈
      Submodule.span (ZMod 2) (Set.range (TauCeti.rowReduceMatrix L).row) :=
    Submodule.subset_span ⟨i, rfl⟩
  rw [TauCeti.range_row_rowReduceMatrix, TauCeti.span_rowReduce] at hmem_row
  have h0 : TauCeti.rowReduceMatrix L i (TauCeti.pivotColumn L i) = 0 := hsub hmem_row _ hj
  have h1 : TauCeti.rowReduceMatrix L i (TauCeti.pivotColumn L i) = 1 := by
    have hpiv := TauCeti.rowReduceMatrix_pivotColumn (L := L) i i
    split_ifs at hpiv with h
    · exact hpiv
    · exact absurd rfl h
  exact one_ne_zero (h1.symm.trans h0)

/-! ### Tripartite Convolution and the Three Equivalent Methods -/

/-- Exact tripartite convolution specification (`\label{conv-equation}`, `main.tex:278-283`),
producing `Ψ_u : (Fin ru → ZMod 2) → ℂ` (whose Hadamard transform `fwht Ψ_u` is `Ψ̂_u`). -/
def convSpec {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) (zu : Fin ru → ZMod 2) : ℂ :=
  ∑ zv : Fin rv → ZMod 2, ∑ zw : Fin rw → ZMod 2,
    if Evuᵀ *ᵥ zv + Ewuᵀ *ᵥ zw = zu
    then Ψv zv * Ψw zw * bitSign (zv ⬝ᵥ (Evw *ᵥ zw))
    else 0

/-- Exact Hadamard-domain formula for `convSpec`:
`fwht (convSpec Ψv Ψw Evw Evu Ewu) a` equals
`∑_{zv, zw} Ψv(zv) Ψw(zw) (-1)^{zv Evw zwᵀ + zv Evu aᵀ + zw Ewu aᵀ}`
(`\label{conv-equation}`, `main.tex:280-283`). -/
theorem fwht_convSpec {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) (a : Fin ru → ZMod 2) :
    fwht (convSpec Ψv Ψw Evw Evu Ewu) a =
      ∑ zv : Fin rv → ZMod 2, ∑ zw : Fin rw → ZMod 2,
        Ψv zv * Ψw zw *
          bitSign (zv ⬝ᵥ (Evw *ᵥ zw) + zv ⬝ᵥ (Evu *ᵥ a) + zw ⬝ᵥ (Ewu *ᵥ a)) := by
  rw [fwht_eq_sum]
  simp only [convSpec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zv _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zw _ => ?_
  have hite : ∀ zu : Fin ru → ZMod 2,
      (if Evuᵀ *ᵥ zv + Ewuᵀ *ᵥ zw = zu
        then Ψv zv * Ψw zw * bitSign (zv ⬝ᵥ (Evw *ᵥ zw)) else 0) * bitSign (zu ⬝ᵥ a) =
      if Evuᵀ *ᵥ zv + Ewuᵀ *ᵥ zw = zu
        then Ψv zv * Ψw zw * bitSign (zv ⬝ᵥ (Evw *ᵥ zw)) * bitSign (zu ⬝ᵥ a) else 0 := fun zu => by
    split_ifs <;> simp
  simp_rw [hite]
  rw [Finset.sum_ite_eq Finset.univ (Evuᵀ *ᵥ zv + Ewuᵀ *ᵥ zw)]
  simp only [Finset.mem_univ, ↓reduceIte, mul_assoc, ← bitSign_add]
  rw [add_dotProduct, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, ← add_assoc,
    ← mul_assoc]

/-- Symmetry of `convSpec` under swapping children `v` and `w` (Method 3, `main.tex:290`). -/
theorem convSpec_swap {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) (zu : Fin ru → ZMod 2) :
    convSpec Ψw Ψv Evwᵀ Ewu Evu zu = convSpec Ψv Ψw Evw Evu Ewu zu := by
  unfold convSpec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zv _ => Finset.sum_congr rfl fun zw _ => ?_
  rw [add_comm (Ewuᵀ *ᵥ zw), dotProduct_comm zw (Evwᵀ *ᵥ zv), dotProduct_transpose_mulVec,
    mul_comm (Ψw zw)]

/-- **Method 1 (`convVW`, Figure `conv-vw-figure`, `main.tex:286`)**: unfuses `Evw`-edges and
applies the parity map `(Evu, Ewu)` in `O((n + 1)^2 · 2^{rv + rw})` operations. -/
def convVW {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) : (Fin ru → ZMod 2) → ℂ :=
  convSpec Ψv Ψw Evw Evu Ewu

/-- Explicit operation count of Method 1 (`convVW`, `main.tex:286`): computing `Ψv ⊗ Ψw` with
`Evw`-phase and pushing forward via `(Evu, Ewu)` into a size-`2^{ru}` array. -/
def convVWOps (rv rw ru : ℕ) : ℕ :=
  2 ^ ru + (rv * rw + ru * (rv + rw) + 3) * 2 ^ (rv + rw)

theorem convVW_eq_convSpec {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) :
    convVW Ψv Ψw Evw Evu Ewu = convSpec Ψv Ψw Evw Evu Ewu := by
  unfold convVW; rfl

/-- **Method 2 (`convUV`, Figure `conv-uv-figure`, `main.tex:288`)**: pushes `Ψw` forward along
`(Evwᵀ, Ewu)`, performs a 2D FWHT on `(rv, ru)` bits, multiplies by `Ψv` and the `Evu`-phase,
contracts over `zv`, and applies `fwhtInv` on `ru` bits in `O((n + 1)^2 · 2^{ru + rv})` ops. -/
noncomputable def convUV {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) : (Fin ru → ZMod 2) → ℂ :=
  -- Step 2.1: parity-map pushforward of `Ψw` along `(Evw, Ewuᵀ)`.
  let T : (Fin rv → ZMod 2) → (Fin ru → ZMod 2) → ℂ := fun s t =>
    ∑ zw : Fin rw → ZMod 2, if Evw *ᵥ zw = s ∧ Ewuᵀ *ᵥ zw = t then Ψw zw else 0
  -- Step 2.2: 2D FWHT across both `t` (`ru` bits) and `s` (`rv` bits).
  let That : (Fin rv → ZMod 2) → (Fin ru → ZMod 2) → ℂ := fun zv a =>
    fwht (fun s => fwht (fun t => T s t) a) zv
  -- Step 2.3: multiply by `Evu` phase factor and post-select with `Ψv`.
  let Ψhat : (Fin ru → ZMod 2) → ℂ := fun a =>
    ∑ zv : Fin rv → ZMod 2, Ψv zv * bitSign (zv ⬝ᵥ (Evu *ᵥ a)) * That zv a
  -- Step 2.4: inverse FWHT on `ru` bits to obtain `Ψ_u`.
  fwhtInv Ψhat

/-- Explicit operation count of Method 2 (`convUV`, `main.tex:288`). -/
def convUVOps (rv rw ru : ℕ) : ℕ :=
  ((rv + ru) * rw + 1) * 2 ^ rw +
    2 ^ rv * fwhtOps ru + 2 ^ ru * fwhtOps rv +
    (ru * rv + 3) * 2 ^ (ru + rv) + (fwhtOps ru + 2 ^ ru)

/-- Method 2 (`convUV`) computes the exact same tensor as `convSpec` (`main.tex:288`). -/
theorem convUV_eq_convSpec {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) :
    convUV Ψv Ψw Evw Evu Ewu = convSpec Ψv Ψw Evw Evu Ewu := by
  ext zu
  have hhat : ∀ a : Fin ru → ZMod 2,
      fwht (convUV Ψv Ψw Evw Evu Ewu) a = fwht (convSpec Ψv Ψw Evw Evu Ewu) a := fun a => by
    unfold convUV
    dsimp only
    rw [fwht_fwhtInv, fwht_convSpec]
    refine Finset.sum_congr rfl fun zv _ => ?_
    rw [fwht_eq_sum]
    simp_rw [fwht_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner :
        (∑ t : Fin ru → ZMod 2, ∑ s : Fin rv → ZMod 2, ∑ zw : Fin rw → ZMod 2,
          (if Evw *ᵥ zw = s ∧ Ewuᵀ *ᵥ zw = t then Ψw zw else 0) *
          bitSign (t ⬝ᵥ a) * bitSign (s ⬝ᵥ zv)) =
        ∑ zw : Fin rw → ZMod 2,
          Ψw zw * bitSign (zv ⬝ᵥ (Evw *ᵥ zw) + zw ⬝ᵥ (Ewu *ᵥ a)) := by
      rw [Finset.sum_comm]
      have hswap : ∀ s : Fin rv → ZMod 2,
          (∑ t : Fin ru → ZMod 2, ∑ zw : Fin rw → ZMod 2,
            (if Evw *ᵥ zw = s ∧ Ewuᵀ *ᵥ zw = t then Ψw zw else 0) *
              bitSign (t ⬝ᵥ a) * bitSign (s ⬝ᵥ zv)) =
          ∑ zw : Fin rw → ZMod 2, ∑ t : Fin ru → ZMod 2,
            (if Evw *ᵥ zw = s ∧ Ewuᵀ *ᵥ zw = t then Ψw zw else 0) *
              bitSign (t ⬝ᵥ a) * bitSign (s ⬝ᵥ zv) := fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zw _ => ?_
      have hcollapse : ∀ s : Fin rv → ZMod 2,
          (∑ t : Fin ru → ZMod 2,
            (if Evw *ᵥ zw = s ∧ Ewuᵀ *ᵥ zw = t then Ψw zw else 0) *
              bitSign (t ⬝ᵥ a) * bitSign (s ⬝ᵥ zv)) =
          if Evw *ᵥ zw = s
            then Ψw zw * bitSign ((Ewuᵀ *ᵥ zw) ⬝ᵥ a) * bitSign (s ⬝ᵥ zv) else 0 := fun s => by
        by_cases hs : Evw *ᵥ zw = s
        · simp only [hs, true_and, ↓reduceIte]
          have hmul : ∀ t : Fin ru → ZMod 2,
              (if Ewuᵀ *ᵥ zw = t then Ψw zw else 0) * bitSign (t ⬝ᵥ a) * bitSign (s ⬝ᵥ zv) =
              if Ewuᵀ *ᵥ zw = t then Ψw zw * bitSign (t ⬝ᵥ a) * bitSign (s ⬝ᵥ zv) else 0 :=
            fun t => by split_ifs <;> simp
          simp_rw [hmul]
          simp only [Finset.sum_ite_eq Finset.univ (Ewuᵀ *ᵥ zw), Finset.mem_univ, ↓reduceIte]
        · simp [hs]
      simp_rw [hcollapse]
      simp only [Finset.sum_ite_eq Finset.univ (Evw *ᵥ zw), Finset.mem_univ, ↓reduceIte]
      rw [mul_assoc, ← bitSign_add, dotProduct_comm _ zv, dotProduct_transpose_mulVec, add_comm]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun zw _ => ?_
    have hcomb : bitSign (zv ⬝ᵥ (Evu *ᵥ a)) *
        bitSign (zv ⬝ᵥ (Evw *ᵥ zw) + zw ⬝ᵥ (Ewu *ᵥ a)) =
        bitSign (zv ⬝ᵥ (Evw *ᵥ zw) + zv ⬝ᵥ (Evu *ᵥ a) + zw ⬝ᵥ (Ewu *ᵥ a)) := by
      rw [← bitSign_add]; congr 1; ring
    calc Ψv zv * bitSign (zv ⬝ᵥ (Evu *ᵥ a)) *
            (Ψw zw * bitSign (zv ⬝ᵥ (Evw *ᵥ zw) + zw ⬝ᵥ (Ewu *ᵥ a)))
        = Ψv zv * Ψw zw * (bitSign (zv ⬝ᵥ (Evu *ᵥ a)) *
            bitSign (zv ⬝ᵥ (Evw *ᵥ zw) + zw ⬝ᵥ (Ewu *ᵥ a))) := by ring
      _ = Ψv zv * Ψw zw *
            bitSign (zv ⬝ᵥ (Evw *ᵥ zw) + zv ⬝ᵥ (Evu *ᵥ a) + zw ⬝ᵥ (Ewu *ᵥ a)) := by rw [hcomb]
  have hfun : fwht (convUV Ψv Ψw Evw Evu Ewu) = fwht (convSpec Ψv Ψw Evw Evu Ewu) :=
    funext hhat
  rw [← fwhtInv_fwht (convUV Ψv Ψw Evw Evu Ewu), hfun, fwhtInv_fwht]

/-- **Method 3 (`convUW`, `main.tex:290`)**: symmetric counterpart of Method 2 with `Ψv` and `Ψw`
interchanged, running in `O((n + 1)^2 · 2^{ru + rw})` operations. -/
noncomputable def convUW {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) : (Fin ru → ZMod 2) → ℂ :=
  convUV Ψw Ψv Evwᵀ Ewu Evu

/-- Explicit operation count of Method 3 (`convUW`, `main.tex:290`). -/
def convUWOps (rv rw ru : ℕ) : ℕ :=
  convUVOps rw rv ru

/-- Method 3 (`convUW`) computes the exact same tensor as `convSpec` (`main.tex:290`). -/
theorem convUW_eq_convSpec {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) :
    convUW Ψv Ψw Evw Evu Ewu = convSpec Ψv Ψw Evw Evu Ewu := by
  unfold convUW
  rw [convUV_eq_convSpec]
  exact funext (convSpec_swap Ψv Ψw Evw Evu Ewu)

/-- Minimum-cost dispatcher selecting the cheapest of the three equivalent convolution methods
(`main.tex:278, 286-290`), returning both the exact tensor `Ψ_u` and its operation count. -/
noncomputable def convOptimal {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) :
    ((Fin ru → ZMod 2) → ℂ) × ℕ :=
  if rv + rw ≤ ru + rv ∧ rv + rw ≤ ru + rw then
    (convVW Ψv Ψw Evw Evu Ewu, convVWOps rv rw ru)
  else if ru + rv ≤ ru + rw then
    (convUV Ψv Ψw Evw Evu Ewu, convUVOps rv rw ru)
  else
    (convUW Ψv Ψw Evw Evu Ewu, convUWOps rv rw ru)

theorem convOptimal_fst_eq {rv rw ru : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2)) :
    (convOptimal Ψv Ψw Evw Evu Ewu).1 = convSpec Ψv Ψw Evw Evu Ewu := by
  unfold convOptimal
  split_ifs
  · exact convVW_eq_convSpec Ψv Ψw Evw Evu Ewu
  · exact convUV_eq_convSpec Ψv Ψw Evw Evu Ewu
  · exact convUW_eq_convSpec Ψv Ψw Evw Evu Ewu

/-- Under the three Oum–Seymour submodularity inequalities `ru ≤ rv + rw`, `rw ≤ ru + rv`,
`rv ≤ ru + rw` (and `rv, rw, ru ≤ n`), `convOptimal` runs in
`≤ 8 * (n + 1)^2 * 2 ^ min(rv + rw, ru + rv, ru + rw)` operations (`main.tex:278, 286-290`). -/
theorem convOptimal_ops_le {rv rw ru n : ℕ}
    (Ψv : (Fin rv → ZMod 2) → ℂ) (Ψw : (Fin rw → ZMod 2) → ℂ)
    (Evw : Matrix (Fin rv) (Fin rw) (ZMod 2))
    (Evu : Matrix (Fin rv) (Fin ru) (ZMod 2))
    (Ewu : Matrix (Fin rw) (Fin ru) (ZMod 2))
    (hru : ru ≤ n) (hrv : rv ≤ n) (hrw : rw ≤ n)
    (hsub_u : ru ≤ rv + rw) (hsub_w : rw ≤ ru + rv) (hsub_v : rv ≤ ru + rw) :
    (convOptimal Ψv Ψw Evw Evu Ewu).2 ≤
      8 * (n + 1) ^ 2 * 2 ^ min (rv + rw) (min (ru + rv) (ru + rw)) := by
  have hpow_le : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h =>
    Nat.pow_le_pow_right (by norm_num) h
  unfold convOptimal
  split_ifs with h1 h2
  · have hmin : min (rv + rw) (min (ru + rv) (ru + rw)) = rv + rw := by omega
    rw [hmin]
    unfold convVWOps
    have h2u : 2 ^ ru ≤ 2 ^ (rv + rw) := hpow_le ru (rv + rw) hsub_u
    have hcoeff : 1 + (rv * rw + ru * (rv + rw) + 3) ≤ 8 * (n + 1) ^ 2 := by nlinarith
    calc 2 ^ ru + (rv * rw + ru * (rv + rw) + 3) * 2 ^ (rv + rw)
        ≤ 1 * 2 ^ (rv + rw) + (rv * rw + ru * (rv + rw) + 3) * 2 ^ (rv + rw) := by omega
      _ = (1 + (rv * rw + ru * (rv + rw) + 3)) * 2 ^ (rv + rw) := by ring
      _ ≤ 8 * (n + 1) ^ 2 * 2 ^ (rv + rw) := Nat.mul_le_mul_right _ hcoeff
  · have hmin : min (rv + rw) (min (ru + rv) (ru + rw)) = ru + rv := by omega
    rw [hmin]
    unfold convUVOps
    rw [fwhtOps_eq, fwhtOps_eq]
    have h2w : 2 ^ rw ≤ 2 ^ (ru + rv) := hpow_le rw (ru + rv) hsub_w
    have h2u : 2 ^ ru ≤ 2 ^ (ru + rv) := hpow_le ru (ru + rv) (by omega)
    have hpow_mul1 : 2 ^ rv * (ru * 2 ^ ru) = ru * 2 ^ (ru + rv) := by
      rw [pow_add]; ring
    have hpow_mul2 : 2 ^ ru * (rv * 2 ^ rv) = rv * 2 ^ (ru + rv) := by
      rw [pow_add]; ring
    rw [hpow_mul1, hpow_mul2]
    have h1' : ((rv + ru) * rw + 1) * 2 ^ rw ≤ ((rv + ru) * rw + 1) * 2 ^ (ru + rv) :=
      Nat.mul_le_mul_left _ h2w
    have h2' : ru * 2 ^ ru + 2 ^ ru ≤ (ru + 1) * 2 ^ (ru + rv) := by
      calc ru * 2 ^ ru + 2 ^ ru = (ru + 1) * 2 ^ ru := by ring
        _ ≤ (ru + 1) * 2 ^ (ru + rv) := Nat.mul_le_mul_left _ h2u
    have hcoeff : ((rv + ru) * rw + 1) + ru + rv + (ru * rv + 3) + (ru + 1) ≤
        8 * (n + 1) ^ 2 := by nlinarith
    calc ((rv + ru) * rw + 1) * 2 ^ rw + ru * 2 ^ (ru + rv) + rv * 2 ^ (ru + rv) +
            (ru * rv + 3) * 2 ^ (ru + rv) + (ru * 2 ^ ru + 2 ^ ru)
        ≤ ((rv + ru) * rw + 1) * 2 ^ (ru + rv) + ru * 2 ^ (ru + rv) + rv * 2 ^ (ru + rv) +
            (ru * rv + 3) * 2 ^ (ru + rv) + (ru + 1) * 2 ^ (ru + rv) := by omega
      _ = (((rv + ru) * rw + 1) + ru + rv + (ru * rv + 3) + (ru + 1)) * 2 ^ (ru + rv) := by ring
      _ ≤ 8 * (n + 1) ^ 2 * 2 ^ (ru + rv) := Nat.mul_le_mul_right _ hcoeff
  · have hmin : min (rv + rw) (min (ru + rv) (ru + rw)) = ru + rw := by omega
    rw [hmin]
    unfold convUWOps convUVOps
    rw [fwhtOps_eq, fwhtOps_eq]
    have h2v : 2 ^ rv ≤ 2 ^ (ru + rw) := hpow_le rv (ru + rw) hsub_v
    have h2u : 2 ^ ru ≤ 2 ^ (ru + rw) := hpow_le ru (ru + rw) (by omega)
    have hpow_mul1 : 2 ^ rw * (ru * 2 ^ ru) = ru * 2 ^ (ru + rw) := by
      rw [pow_add]; ring
    have hpow_mul2 : 2 ^ ru * (rw * 2 ^ rw) = rw * 2 ^ (ru + rw) := by
      rw [pow_add]; ring
    rw [hpow_mul1, hpow_mul2]
    have h1' : ((rw + ru) * rv + 1) * 2 ^ rv ≤ ((rw + ru) * rv + 1) * 2 ^ (ru + rw) :=
      Nat.mul_le_mul_left _ h2v
    have h2' : ru * 2 ^ ru + 2 ^ ru ≤ (ru + 1) * 2 ^ (ru + rw) := by
      calc ru * 2 ^ ru + 2 ^ ru = (ru + 1) * 2 ^ ru := by ring
        _ ≤ (ru + 1) * 2 ^ (ru + rw) := Nat.mul_le_mul_left _ h2u
    have hcoeff : ((rw + ru) * rv + 1) + ru + rw + (ru * rw + 3) + (ru + 1) ≤
        8 * (n + 1) ^ 2 := by nlinarith
    calc ((rw + ru) * rv + 1) * 2 ^ rv + ru * 2 ^ (ru + rw) + rw * 2 ^ (ru + rw) +
            (ru * rw + 3) * 2 ^ (ru + rw) + (ru * 2 ^ ru + 2 ^ ru)
        ≤ ((rw + ru) * rv + 1) * 2 ^ (ru + rw) + ru * 2 ^ (ru + rw) + rw * 2 ^ (ru + rw) +
            (ru * rw + 3) * 2 ^ (ru + rw) + (ru + 1) * 2 ^ (ru + rw) := by omega
      _ = (((rw + ru) * rv + 1) + ru + rw + (ru * rw + 3) + (ru + 1)) * 2 ^ (ru + rw) := by ring
      _ ≤ 8 * (n + 1) ^ 2 * 2 ^ (ru + rw) := Nat.mul_le_mul_right _ hcoeff

end Papers.arxiv_2603_06764
