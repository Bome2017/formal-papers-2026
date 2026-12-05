module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyesung Ji, Hyunah Yu, Jongmin Kim, Wonseok
   Choi, G. Edward Suh, Jung Ho Ahn, "GPIR: Enabling Practical Private Information Retrieval
   with GPUs", arXiv:2604.04696, https://arxiv.org/abs/2604.04696, DOI:
   https://doi.org/10.1145/3797905.3807844. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2604_04696.DigitDecomp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Init
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RowSel Batched GEMMs, Data-Layout Transposition, Tiling, and Partitioning

Formalizes the algebraic and scheduling invariants of the RowSel phase in `arXiv:2604.04696`
(Section 2.2 `main.tex:266-274`, Section 2.3 `main.tex:298-307`, and Section 5
`main.tex:613-712`), built on `Mathlib`'s `Matrix`, `Cslib.Negacyclic`, and `rnsNTTEquiv`
under standard Lean axioms.

## Main definitions

- `rowSelPoly` / `queryMatrix`: polynomial-domain batched encrypted row selection and its
  `(2 * batch) × D₀` matrix packing.
- `rowSelGEMM`: batched point-wise GEMMs across `|ι| * N` (specifically `4N`) RNS-NTT points
  (`main.tex:303,628`).
- `rowSelPMajor` / `rowSelTransposed` / `transposeA_to_mMajor` / `transposeB_to_nMajor` /
  `transposeOut_to_pMajor`: baseline `p`-major vs. GPIR transposed-layout GEMM pipelines
  (`main.tex:659-676`).
- `tiledGEMM`: reduction-dimension (`k`) tiled matrix multiplication for arbitrary tile width
  `Bk > 0` (`main.tex:631-635`).
- `chunkedPrimeRowSel`: `p`-dimension prime-level and `N`-chunked pipeline execution
  (`main.tex:706-710`).
- `tileSharedMem` / `tileAccumRegs` / `tiledGlobalMemTraffic`: thread-block shared memory,
  register accumulation, and global-memory load formulas (`main.tex:633,679-681`).

## Main results

- `rowSelPoly_eq_matrixMul`: polynomial-domain RowSel equals `queryMatrix C * DB`.
- `rowSelPoly_oneHot_phase` / `rowSelPoly_oneHot_exact`: one-hot query selection extracts row
  `i*` of `DB` (`main.tex:268-270`).
- `rnsNTT_rowSelPoly_eq_rowSelGEMM`: RNS-NTT maps polynomial RowSel identically to `4N`
  independent `(2 * batch) × D₀ × D₁` point-wise GEMMs (`main.tex:272-273,303,628`).
- `transposedRowSel_eq_pMajorRowSel`: transposed-layout RowSel with input/output transposes
  is bit-for-bit identical to baseline `p`-major RowSel (`main.tex:674-676`).
- `tiledGEMM_eq_mul`: tiled GEMM along reduction dimension `k` equals exact `Matrix.mul` for
  all `Bk > 0` (`main.tex:631-635`).
- `chunkedPrimeRowSel_eq_rowSelGEMM`: prime-level + `N`-chunked partitioning preserves exact
  RowSel outputs (`main.tex:706-710`).
- `tiledGlobalMemTraffic_eq` / `tiledGlobalMemTraffic_square_tile` /
  `gpir_vs_baseline_tile_ratios`: exact `∝ 1 / B_m` scaling and `2×` shared-memory, `2×`
  register, and `4×` global-memory-access ratios for `(64, 64, 32, 1)` vs. `(16, 16, 8, 32)`
  (`main.tex:679-681`).
-/

public section

namespace Papers.arxiv_2604_04696

open Finset

/-! ### Polynomial-Domain RowSel and Exact Reduction to `4N` Batched GEMMs -/

section PolyRowSel

/-- Batched polynomial-domain RowSel (`main.tex:266-273`): for `B` batched clients, `D₀`
expanded query ciphertexts `C b k : A × A`, and a `D₀ × D₁` plaintext database `DB`, computes
the `D₁` row-selected ciphertexts per client. -/
def rowSelPoly {A : Type*} [CommRing A] {B D₀ D₁ : ℕ}
    (C : Fin B → Fin D₀ → A × A) (DB : Matrix (Fin D₀) (Fin D₁) A)
    (b : Fin B) (j : Fin D₁) : A × A :=
  (∑ k : Fin D₀, (C b k).1 * DB k j, ∑ k : Fin D₀, (C b k).2 * DB k j)

/-- Column congruence for `rowSelPoly`: if two databases agree along columns `j₁` and `j₂`,
their RowSel outputs at those columns are equal. -/
theorem rowSelPoly_congr_col {A : Type*} [CommRing A] {B D₀ D₁ D₂ : ℕ}
    (C : Fin B → Fin D₀ → A × A)
    (DB₁ : Matrix (Fin D₀) (Fin D₁) A) (DB₂ : Matrix (Fin D₀) (Fin D₂) A)
    (b : Fin B) (j₁ : Fin D₁) (j₂ : Fin D₂)
    (hcol : ∀ k : Fin D₀, DB₁ k j₁ = DB₂ k j₂) :
    rowSelPoly C DB₁ b j₁ = rowSelPoly C DB₂ b j₂ := by
  simp only [rowSelPoly, hcol]

/-- Packs `B` batched query ciphertext vectors (each ciphertext having 2 polynomials) into a
`(Fin B × Fin 2) × (Fin D₀)` matrix of `2 * B` rows (`main.tex:272,628`). -/
def queryMatrix {A : Type*} {B D₀ : ℕ} (C : Fin B → Fin D₀ → A × A) :
    Matrix (Fin B × Fin 2) (Fin D₀) A :=
  Matrix.of fun bc k ↦ if bc.2 = 0 then (C bc.1 k).1 else (C bc.1 k).2

/-- Polynomial-domain batched RowSel is exact matrix multiplication `queryMatrix C * DB`. -/
theorem rowSelPoly_eq_matrixMul {A : Type*} [CommRing A] {B D₀ D₁ : ℕ}
    (C : Fin B → Fin D₀ → A × A) (DB : Matrix (Fin D₀) (Fin D₁) A)
    (b : Fin B) (j : Fin D₁) :
    (rowSelPoly C DB b j).1 = (queryMatrix C * DB) (b, 0) j ∧
    (rowSelPoly C DB b j).2 = (queryMatrix C * DB) (b, 1) j := by
  constructor <;>
    simp [rowSelPoly, queryMatrix, Matrix.mul_apply]

/-- **One-Hot Row Selection Phase Correctness (`main.tex:268-270`)**: if client `b`'s expanded
query ciphertexts have BFV phase `Δ` at index `i*` and `0` elsewhere (up to additive error
`err k`), then RowSel outputs ciphertexts whose BFV phase at column `j` is
`Δ * DB i* j + ∑ k, err k * DB k j`. -/
theorem rowSelPoly_oneHot_phase {A : Type*} [CommRing A] {B D₀ D₁ : ℕ}
    (s Δ : A) (C : Fin B → Fin D₀ → A × A) (DB : Matrix (Fin D₀) (Fin D₁) A)
    (b : Fin B) (iStar : Fin D₀) (err : Fin D₀ → A)
    (hphase : ∀ k : Fin D₀, bfvPhase s (C b k) = (if k = iStar then Δ else 0) + err k)
    (j : Fin D₁) :
    bfvPhase s (rowSelPoly C DB b j) = Δ * DB iStar j + ∑ k : Fin D₀, err k * DB k j := by
  have hlin : bfvPhase s (rowSelPoly C DB b j) =
      ∑ k : Fin D₀, bfvPhase s (C b k) * DB k j := by
    simpa only [rowSelPoly] using
      bfvPhase_sum_mul_right Finset.univ s (fun k ↦ C b k) (fun k ↦ DB k j)
  rw [hlin]
  simp_rw [hphase, add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Noiseless one-hot specialization (`main.tex:268-270`): when `err = 0` and `Δ = 1`, RowSel
recovers `DB i* j` identically for every column `j : Fin D₁`. -/
theorem rowSelPoly_oneHot_exact {A : Type*} [CommRing A] {B D₀ D₁ : ℕ}
    (s : A) (C : Fin B → Fin D₀ → A × A) (DB : Matrix (Fin D₀) (Fin D₁) A)
    (b : Fin B) (iStar : Fin D₀)
    (hphase : ∀ k : Fin D₀, bfvPhase s (C b k) = if k = iStar then 1 else 0)
    (j : Fin D₁) :
    bfvPhase s (rowSelPoly C DB b j) = DB iStar j := by
  have h := rowSelPoly_oneHot_phase s 1 C DB b iStar (fun _ ↦ 0)
    (fun k ↦ by rw [add_zero]; exact hphase k) j
  simpa only [one_mul, zero_mul, Finset.sum_const_zero, add_zero] using h

/-- Batched point-wise RowSel GEMM (`main.tex:303,628`): for each RNS-NTT point `(r, t)`,
multiplies a `(2 * B) × D₀` matrix by a `D₀ × D₁` matrix over `ZMod (q r)`. -/
def rowSelGEMM {ι : Type*} {N B D₀ D₁ : ℕ} {q : ι → ℕ}
    (M_in0 : ∀ r : ι, Fin N → Matrix (Fin B × Fin 2) (Fin D₀) (ZMod (q r)))
    (M_in1 : ∀ r : ι, Fin N → Matrix (Fin D₀) (Fin D₁) (ZMod (q r)))
    (r : ι) (t : Fin N) : Matrix (Fin B × Fin 2) (Fin D₁) (ZMod (q r)) :=
  M_in0 r t * M_in1 r t

/-- **RNS-NTT RowSel Reduction to `4N` Parallel GEMMs (`main.tex:272-273,303,628`)**:
transforming polynomial-domain RowSel via `rnsNTTEquiv` is identically equal to performing
`|ι| * N` (specifically `4N`) independent `(2 * B) × D₀ × D₁` point-wise GEMMs. -/
theorem rnsNTT_rowSelPoly_eq_rowSelGEMM {ι : Type*} [Fintype ι] {N B D₀ D₁ : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (C : Fin B → Fin D₀ →
      Cslib.Negacyclic (ZMod (∏ r, q r)) N × Cslib.Negacyclic (ZMod (∏ r, q r)) N)
    (DB : Matrix (Fin D₀) (Fin D₁) (Cslib.Negacyclic (ZMod (∏ r, q r)) N))
    (r : ι) (t : Fin N) (b : Fin B) (c : Fin 2) (j : Fin D₁) :
    let e := rnsNTTEquiv q hcop ψ invN hψ hpr hinvN
    let M_in0 : ∀ r : ι, Fin N → Matrix (Fin B × Fin 2) (Fin D₀) (ZMod (q r)) :=
      fun r t ↦ Matrix.of fun bc k ↦ e (queryMatrix C bc k) r t
    let M_in1 : ∀ r : ι, Fin N → Matrix (Fin D₀) (Fin D₁) (ZMod (q r)) :=
      fun r t ↦ Matrix.of fun k n ↦ e (DB k n) r t
    e ((queryMatrix C * DB) (b, c) j) r t = rowSelGEMM M_in0 M_in1 r t (b, c) j := by
  intro e M_in0 M_in1
  simp only [Matrix.mul_apply, map_sum, Finset.sum_apply, map_mul, Pi.mul_apply,
    rowSelGEMM, M_in0, M_in1, Matrix.of_apply]

end PolyRowSel

/-! ### Data-Layout Transposition Invariance (`p`-Major vs. Transposed Layout) -/

section LayoutTransposition

/-- Baseline `p`-major batched RowSel (`main.tex:303-304,659`): inputs have shape
`(M, K, P)` and `(N_col, K, P)` with `p` contiguous, computing
`M_out[m, n, p] = ∑ k, A[m, k, p] * B[n, k, p]`. -/
def rowSelPMajor {R : Type*} [CommRing R] {M N_col K P : ℕ}
    (A : Fin M → Fin K → Fin P → R) (B : Fin N_col → Fin K → Fin P → R)
    (m : Fin M) (n : Fin N_col) (p : Fin P) : R :=
  ∑ k : Fin K, A m k p * B n k p

/-- Runtime input ciphertext transpose from `p`-major `Shape(M, K, P)` to GPIR's `m`-major
transposed layout `Shape(P, K, M)` (`main.tex:659,676`). -/
def transposeA_to_mMajor {R : Type*} {M K P : ℕ} (A : Fin M → Fin K → Fin P → R) :
    Fin P → Fin K → Fin M → R :=
  fun p k m ↦ A m k p

/-- Offline database transpose from `p`-major `Shape(N_col, K, P)` to `n`-major transposed
layout `Shape(P, K, N_col)` (`main.tex:659,675`). -/
def transposeB_to_nMajor {R : Type*} {N_col K P : ℕ} (B : Fin N_col → Fin K → Fin P → R) :
    Fin P → Fin K → Fin N_col → R :=
  fun p k n ↦ B n k p

/-- Post-RowSel output transpose from transposed `Shape(P, M, N_col)` back to `p`-major
`Shape(M, N_col, P)` (`main.tex:690`). -/
def transposeOut_to_pMajor {R : Type*} {P M N_col : ℕ}
    (Y : Fin P → Matrix (Fin M) (Fin N_col) R) :
    Fin M → Fin N_col → Fin P → R :=
  fun m n p ↦ Y p m n

/-- Transposed-layout batched GEMM kernel (`main.tex:674-676`): executes `P` independent
`Matrix.mul` products on the transposed `m`-major and `n`-major tensors. -/
def rowSelTransposed {R : Type*} [CommRing R] {P M N_col K : ℕ}
    (A' : Fin P → Fin K → Fin M → R) (B' : Fin P → Fin K → Fin N_col → R)
    (p : Fin P) : Matrix (Fin M) (Fin N_col) R :=
  (Matrix.of fun m k ↦ A' p k m) * (Matrix.of fun k n ↦ B' p k n)

/-- **Layout-Transposition Semantic Equivalence (`main.tex:674-676`)**: transposing inputs into
GPIR's GEMM-friendly layout, executing `rowSelTransposed`, and transposing outputs back to
`p`-major produces the exact same tensor as baseline `p`-major RowSel. -/
theorem transposedRowSel_eq_pMajorRowSel {R : Type*} [CommRing R] {M N_col K P : ℕ}
    (A : Fin M → Fin K → Fin P → R) (B : Fin N_col → Fin K → Fin P → R) :
    transposeOut_to_pMajor
      (rowSelTransposed (transposeA_to_mMajor A) (transposeB_to_nMajor B)) =
    rowSelPMajor A B := by
  funext m n p
  simp only [transposeOut_to_pMajor, rowSelTransposed, transposeA_to_mMajor,
    transposeB_to_nMajor, rowSelPMajor, Matrix.mul_apply, Matrix.of_apply]

/-- Explicit index bijection between `p`-major `Fin M × Fin K × Fin P` and transposed
`Fin P × Fin K × Fin M`. -/
def layoutTransposeEquiv (M K P : ℕ) : (Fin M × Fin K × Fin P) ≃ (Fin P × Fin K × Fin M) where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun y := (y.2.2, y.2.1, y.1)
  left_inv _ := rfl
  right_inv _ := rfl

end LayoutTransposition

/-! ### Reduction-Dimension Tiled GEMM Equivalence -/

section TiledGEMM

/-- Reduction-dimension tiled GEMM (`main.tex:631-635`): iterates over `⌈K / Bk⌉` tiles along
the reduction axis `k`, accumulating partial sums over each `Bk`-wide tile (guarding tail
indices `t * Bk + u ≥ K` with `0`). -/
def tiledGEMM {R : Type*} [CommRing R] {m n : Type*} {K : ℕ}
    (A : Matrix m (Fin K) R) (B : Matrix (Fin K) n R) (Bk : ℕ) : Matrix m n R :=
  Matrix.of fun i j ↦
    ∑ t : Fin ((K + Bk - 1) / Bk),
      ∑ u : Fin Bk,
        if h : t.val * Bk + u.val < K then
          A i ⟨t.val * Bk + u.val, h⟩ * B ⟨t.val * Bk + u.val, h⟩ j
        else 0

/-- **Tiled GEMM Semantic Equivalence (`main.tex:631-635`)**: for any positive reduction tile
size `Bk > 0` (whether or not `Bk` divides `K`), `tiledGEMM A B Bk` equals exact
`Matrix.mul` `A * B`. -/
theorem tiledGEMM_eq_mul {R : Type*} [CommRing R] {m n : Type*} {K Bk : ℕ} (hBk : 0 < Bk)
    (A : Matrix m (Fin K) R) (B : Matrix (Fin K) n R) :
    tiledGEMM A B Bk = A * B := by
  ext i j
  simp only [tiledGEMM, Matrix.of_apply, Matrix.mul_apply]
  set T : ℕ := (K + Bk - 1) / Bk
  have hK_le : K ≤ T * Bk := by
    have hmod : (K + Bk - 1) % Bk < Bk := Nat.mod_lt _ hBk
    have hdiv : Bk * T + (K + Bk - 1) % Bk = K + Bk - 1 := Nat.div_add_mod (K + Bk - 1) Bk
    have hcomm : Bk * T = T * Bk := Nat.mul_comm Bk T
    omega
  rw [← Fintype.sum_prod_type']
  let g : ℕ → R := fun k ↦ if h : k < K then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0
  have hprod :
      ∑ x : Fin T × Fin Bk,
        (if h : x.1.val * Bk + x.2.val < K then
          A i ⟨x.1.val * Bk + x.2.val, h⟩ * B ⟨x.1.val * Bk + x.2.val, h⟩ j
        else 0) =
      ∑ idx : Fin (T * Bk), g idx.val := by
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ ?_
    have heq : x.1.val * Bk + x.2.val = x.2.val + Bk * x.1.val := by ring
    simp only [g, finProdFinEquiv_apply_val, ← heq]
  rw [hprod, Fin.sum_univ_eq_sum_range g (T * Bk), ← Finset.sum_range_add_sum_Ico g hK_le]
  have htail : ∑ k ∈ Finset.Ico K (T * Bk), g k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hge : K ≤ k := (Finset.mem_Ico.mp hk).1
    have hnot : ¬ k < K := by omega
    simp only [g, hnot, ↓reduceDIte]
  rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range g K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [g, k.isLt, ↓reduceDIte]

end TiledGEMM

/-! ### Prime-Level and `N`-Chunked `p`-Dimension Partitioning Equivalence -/

section PDimensionPartitioning

/-- Prime-level and `N`-chunked RowSel pipeline (`main.tex:706-710`): partitions the `p`-axis
first across RNS primes `r : ι` and then splits each limb's `C * S` points into `C` chunks of
size `S` (using `finProdFinEquiv : Fin C × Fin S ≃ Fin (C * S)`), executing tiled GEMMs on
each `(r, chunk)` stream independently. -/
def chunkedPrimeRowSel {ι : Type*} {C S B D₀ D₁ : ℕ} {q : ι → ℕ}
    (M_in0 : ∀ r : ι, Fin (C * S) → Matrix (Fin B × Fin 2) (Fin D₀) (ZMod (q r)))
    (M_in1 : ∀ r : ι, Fin (C * S) → Matrix (Fin D₀) (Fin D₁) (ZMod (q r)))
    (Bk : ℕ) (r : ι) (chunk : Fin C) (offset : Fin S) :
    Matrix (Fin B × Fin 2) (Fin D₁) (ZMod (q r)) :=
  let t := finProdFinEquiv (chunk, offset)
  tiledGEMM (M_in0 r t) (M_in1 r t) Bk

/-- Reassembles prime-level and `N`-chunked outputs back into a full `∀ r, Fin (C * S) → _`
tensor. -/
def reassembleChunkedRowSel {ι : Type*} {C S B D₀ D₁ : ℕ} {q : ι → ℕ}
    (M_in0 : ∀ r : ι, Fin (C * S) → Matrix (Fin B × Fin 2) (Fin D₀) (ZMod (q r)))
    (M_in1 : ∀ r : ι, Fin (C * S) → Matrix (Fin D₀) (Fin D₁) (ZMod (q r)))
    (Bk : ℕ) (r : ι) (t : Fin (C * S)) :
    Matrix (Fin B × Fin 2) (Fin D₁) (ZMod (q r)) :=
  let cs := finProdFinEquiv.symm t
  chunkedPrimeRowSel M_in0 M_in1 Bk r cs.1 cs.2

/-- **Prime-Level and `N`-Chunked Partitioning Equivalence (`main.tex:706-710`)**: decomposing
the `p`-axis into RNS-prime streams and `N`-chunks with tile width `Bk > 0` computes the exact
same RowSel output as monolithic `rowSelGEMM`. -/
theorem chunkedPrimeRowSel_eq_rowSelGEMM {ι : Type*} {C S B D₀ D₁ Bk : ℕ} {q : ι → ℕ}
    (hBk : 0 < Bk)
    (M_in0 : ∀ r : ι, Fin (C * S) → Matrix (Fin B × Fin 2) (Fin D₀) (ZMod (q r)))
    (M_in1 : ∀ r : ι, Fin (C * S) → Matrix (Fin D₀) (Fin D₁) (ZMod (q r)))
    (r : ι) (t : Fin (C * S)) :
    reassembleChunkedRowSel M_in0 M_in1 Bk r t = rowSelGEMM M_in0 M_in1 r t := by
  simp only [reassembleChunkedRowSel, chunkedPrimeRowSel, Prod.mk.eta, Equiv.apply_symm_apply,
    rowSelGEMM]
  exact tiledGEMM_eq_mul hBk (M_in0 r t) (M_in1 r t)

end PDimensionPartitioning

/-! ### Thread-Block Resource Scaling and GPIR vs. Baseline Tile Ratios -/

section TileResourceScaling

/-- Shared memory elements per thread block for a `(Bm, Bn, Bk, Bp)` RowSel tile
(`main.tex:633,681`): `(Bm * Bk + Bn * Bk) * Bp`. -/
def tileSharedMem (Bm Bn Bk Bp : ℕ) : ℕ :=
  (Bm * Bk + Bn * Bk) * Bp

/-- Accumulator register count per thread block (`main.tex:681`): `Bm * Bn * Bp`. -/
def tileAccumRegs (Bm Bn Bp : ℕ) : ℕ :=
  Bm * Bn * Bp

/-- Total global-memory input element loads for a tiled `M × N × K` GEMM with block tile
`(Bm, Bn, Bk)` (`main.tex:633,681`): `(M / Bm) * (N / Bn) * (K / Bk) * (Bm * Bk + Bn * Bk)`. -/
def tiledGlobalMemTraffic (M N K Bm Bn Bk : ℚ) : ℚ :=
  (M / Bm) * (N / Bn) * (K / Bk) * (Bm * Bk + Bn * Bk)

/-- Closed form of `tiledGlobalMemTraffic`: for nonzero tile dimensions `Bm, Bn, Bk`, global
memory traffic equals `M * N * K * (1 / Bm + 1 / Bn)` (independent of `Bk`). -/
theorem tiledGlobalMemTraffic_eq {M N K Bm Bn Bk : ℚ}
    (hBm : Bm ≠ 0) (hBn : Bn ≠ 0) (hBk : Bk ≠ 0) :
    tiledGlobalMemTraffic M N K Bm Bn Bk = M * N * K * (1 / Bm + 1 / Bn) := by
  simp only [tiledGlobalMemTraffic]
  field_simp [hBm, hBn, hBk]
  ring

/-- Square-tile scaling (`main.tex:681`): when `Bm = Bn ≠ 0`, global memory traffic scales
inversely with `Bm`, namely `2 * M * N * K / Bm`. -/
theorem tiledGlobalMemTraffic_square_tile {M N K Bm Bk : ℚ}
    (hBm : Bm ≠ 0) (hBk : Bk ≠ 0) :
    tiledGlobalMemTraffic M N K Bm Bm Bk = 2 * M * N * K / Bm := by
  rw [tiledGlobalMemTraffic_eq hBm hBm hBk]
  field_simp [hBm]
  ring

/-- **GPIR vs. Baseline Tiling Ratios (`main.tex:679-681`)**: comparing GPIR's transposed
tiling `(Bm, Bn, Bk, Bp) = (64, 64, 32, 1)` against the `p`-major baseline
`(16, 16, 8, 32)` yields exact `2×` shared memory, `2×` accumulator registers, and `4×`
global memory accesses for every problem size `(M, N, K)`. -/
theorem gpir_vs_baseline_tile_ratios (M N K : ℚ) :
    tileSharedMem 16 16 8 32 = 2 * tileSharedMem 64 64 32 1 ∧
    tileAccumRegs 16 16 32 = 2 * tileAccumRegs 64 64 1 ∧
    tiledGlobalMemTraffic M N K 16 16 8 = 4 * tiledGlobalMemTraffic M N K 64 64 32 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [tiledGlobalMemTraffic_square_tile (by norm_num) (by norm_num),
    tiledGlobalMemTraffic_square_tile (by norm_num) (by norm_num)]
  ring

end TileResourceScaling

end Papers.arxiv_2604_04696
