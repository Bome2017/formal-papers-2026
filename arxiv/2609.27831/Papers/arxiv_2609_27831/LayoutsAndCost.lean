module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomonori Kouya,
"Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8
and Arm SVE2-i8mm", arXiv:2609.27831 (2026-08-19), https://arxiv.org/abs/2609.27831.
Original paper copyright (c) 2026 Tomonori Kouya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2609_27831.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardware Pack Layouts, Batched CRT Arithmetic, and Per-Bit Cost Scaling for Ozaki Scheme II

This module formalizes under standard Lean axioms the hardware data-layout bijections,
tiled matrix-multiplication kernels, base-$2^{16}$ residue reduction, AVX-512 radix-$2^{32}$
batched CRT carry propagation and headroom bounds, and per-bit/asymptotic GEMM cost scaling from
Kouya, *"Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel
AMX-INT8 and Arm SVE2-i8mm"* (`arXiv:2609.27831v1`):

1. **Intel AMX-INT8 VNNI layout and `TDPBSSD` tile product**: 4-way $K$-interleaving equivalence
   `vnniEquiv`, matrix packing `packVnniB` (`packVnniB_eq`), the $16 \times 16 \times 64 = 16384$
   multiply-accumulate count (`amxTdpbssdMacs`), and `tdpbssdTile_packVnniB`.
2. **Arm SVE2-i8mm `SMMLA` instruction and $8 \times 8$ micro-kernel pack layout**: `smmlaTile`
   (`smmla_macs_and_granularity`), coordinate equivalences `smmlaRowColEquiv`, `smmlaKGroupEquiv`,
   and `smmlaPackAIndexEquiv`, packed buffers `packSmmlaA` and `packSmmlaB` (`packSmmlaA_eq`,
   `packSmmlaB_eq`), and exact block accumulation (`smmlaMicroKernelSub_pack_eq_mul`,
   `smmlaGemm_pack_eq_mul`).
3. **Base-$2^{16}$ digit reduction and AVX-512 radix-$2^{32}$ batched CRT**: modular equivalence of
   pre-reduced base-$2^{16}$ sums (`evalBase2Pow16Mod_emod_eq`, `sum_mul_two_pow_16_emod_eq`,
   `centeredRem_evalBase2Pow16Mod`), 32-bit unsigned non-overflow
   (`evalBase2Pow16Mod_lt_two_pow_32`),
   radix-$2^{32}$ carry propagation (`crtStepCarry`, `crtStepLane`, `crtStepLimb`,
   `evalRadix2Pow32_crtStepLimb`, `evalRadix2Pow32_crtStepLimb_rnsCofactor`), 64-bit lane
   non-overflow (`crtStepCarry_lt_two_pow_32`, `crtStepLane_lt_two_pow_64`), two-limb headroom
   bounds (`directCrtSum_lt_mul_rnsProd`, `mul_rnsProd_le_rnsProd_mul_sum`,
   `directCrtSum_lt_headroom_of_le`, `directCrtSum_lt_headroom_of_sum_le`), and a 4-modulus INT8
   overflow witness without headroom (`exists_int8_directCrtSum_ge_two_pow_32`).
4. **Per-bit throughput economics and asymptotic GEMM counts**: `gemmTime_ratio`, GB10 ratio bounds
   (`gb10_per_bit_ratio_bounds`), linear $\Theta(p)$ / $O(p)$ Ozaki II modulus scaling
   (`isTheta_ozakiIIModulusCount`, `isBigO_ozakiIIModulusCount`, `isTheta_ozakiIIModulusCount_nat`)
   versus quadratic $\Theta(p^2)$ Ozaki I scaling (`isTheta_ozakiIGemmCount`,
   `isTheta_ozakiIGemmCount_nat`), and benchmark counts (`ozaki_gemm_counts_p1024_k4096`).

## Main declarations

- `Papers.arxiv_2609_27831.vnniEquiv`, `Papers.arxiv_2609_27831.packVnniB`,
  `Papers.arxiv_2609_27831.packVnniB_eq`, `Papers.arxiv_2609_27831.amxTdpbssdMacs`,
  `Papers.arxiv_2609_27831.tdpbssdTile`, `Papers.arxiv_2609_27831.tdpbssdTile_packVnniB`
- `Papers.arxiv_2609_27831.smmla_macs_and_granularity`, `Papers.arxiv_2609_27831.smmlaTile`,
  `Papers.arxiv_2609_27831.smmlaRowColEquiv`, `Papers.arxiv_2609_27831.smmlaKGroupEquiv`,
  `Papers.arxiv_2609_27831.smmlaPackAIndexEquiv`, `Papers.arxiv_2609_27831.packSmmlaA`,
  `Papers.arxiv_2609_27831.packSmmlaB`, `Papers.arxiv_2609_27831.packSmmlaA_eq`,
  `Papers.arxiv_2609_27831.packSmmlaB_eq`, `Papers.arxiv_2609_27831.smmlaMicroKernelSub`,
  `Papers.arxiv_2609_27831.smmlaMicroKernelSub_pack_eq_mul`,
  `Papers.arxiv_2609_27831.smmlaGemm_pack_eq_mul`
- `Papers.arxiv_2609_27831.evalBase2Pow16`, `Papers.arxiv_2609_27831.evalBase2Pow16Mod`,
  `Papers.arxiv_2609_27831.evalBase2Pow16Mod_emod_eq`,
  `Papers.arxiv_2609_27831.sum_mul_two_pow_16_emod_eq`,
  `Papers.arxiv_2609_27831.centeredRem_evalBase2Pow16Mod`,
  `Papers.arxiv_2609_27831.evalBase2Pow16Mod_lt_two_pow_32`
- `Papers.arxiv_2609_27831.crtStepCarry`, `Papers.arxiv_2609_27831.crtStepLane`,
  `Papers.arxiv_2609_27831.crtStepLimb`, `Papers.arxiv_2609_27831.evalRadix2Pow32`,
  `Papers.arxiv_2609_27831.evalRadix2Pow32_crtStepLimb`,
  `Papers.arxiv_2609_27831.evalRadix2Pow32_crtStepLimb_rnsCofactor`,
  `Papers.arxiv_2609_27831.crtStepCarry_lt_two_pow_32`,
  `Papers.arxiv_2609_27831.crtStepLane_lt_two_pow_64`,
  `Papers.arxiv_2609_27831.directCrtSum_lt_mul_rnsProd`,
  `Papers.arxiv_2609_27831.mul_rnsProd_le_rnsProd_mul_sum`,
  `Papers.arxiv_2609_27831.directCrtSum_lt_headroom_of_le`,
  `Papers.arxiv_2609_27831.directCrtSum_lt_headroom_of_sum_le`,
  `Papers.arxiv_2609_27831.exists_int8_directCrtSum_ge_two_pow_32`
- `Papers.arxiv_2609_27831.gemmTime`, `Papers.arxiv_2609_27831.gemmTime_ratio`,
  `Papers.arxiv_2609_27831.gb10_per_bit_ratio_bounds`,
  `Papers.arxiv_2609_27831.ozakiIIModulusCount`,
  `Papers.arxiv_2609_27831.ozakiISliceCount`,
  `Papers.arxiv_2609_27831.ozaki_gemm_counts_p1024_k4096`,
  `Papers.arxiv_2609_27831.isTheta_ozakiIIModulusCount`,
  `Papers.arxiv_2609_27831.isBigO_ozakiIIModulusCount`,
  `Papers.arxiv_2609_27831.isTheta_ozakiIIAmxGemmCount`,
  `Papers.arxiv_2609_27831.isTheta_ozakiIGemmCount`

## Source correspondence

From `paper_en.tex` (`arXiv:2609.27831v1`):
- : `amxTdpbssdMacs`, `smmla_macs_and_granularity`,
  `gemmTime`, `gemmTime_ratio`, `gb10_per_bit_ratio_bounds`
- : `vnniEquiv`, `packVnniB`, `packVnniB_eq`, `tdpbssdTile`,
  `tdpbssdTile_packVnniB`, `evalBase2Pow16Mod_emod_eq`, `evalBase2Pow16Mod_lt_two_pow_32`,
  `crtStepCarry`, `crtStepLimb`, `evalRadix2Pow32_crtStepLimb`, `crtStepLane_lt_two_pow_64`,
  `directCrtSum_lt_mul_rnsProd`, `directCrtSum_lt_headroom_of_le`,
  `exists_int8_directCrtSum_ge_two_pow_32`
- : `smmlaTile`, `smmlaRowColEquiv`, `smmlaKGroupEquiv`, `smmlaPackAIndexEquiv`,
  `packSmmlaA`, `packSmmlaB`, `packSmmlaA_eq`, `packSmmlaB_eq`,
  `smmlaMicroKernelSub_pack_eq_mul`, `smmlaGemm_pack_eq_mul`
- : `ozakiIIModulusCount`, `ozakiISliceCount`,
  `ozaki_gemm_counts_p1024_k4096`, `isTheta_ozakiIIModulusCount`, `isBigO_ozakiIIModulusCount`,
  `isTheta_ozakiIIAmxGemmCount`, `isTheta_ozakiIGemmCount`

## Formalization Notes

- Formalization note on batched CRT headroom (, paragraph *Digit headroom*):
  the prose remarks that $S = \sum_\ell v_\ell M_\ell$ can reach $P \cdot \sum_\ell m_\ell$.
  Because $v_\ell \le m_\ell - 1$ and $m_\ell M_\ell = P$, each summand obeys $v_\ell M_\ell < P$,
  giving the tighter sharp maximum $\sum_\ell (m_\ell - 1) M_\ell = L P - \sum_\ell M_\ell < L P \le
  P \sum_\ell m_\ell$ (`directCrtSum_neg_rnsCofactor`, `directCrtSum_lt_mul_rnsProd`,
  `mul_rnsProd_le_rnsProd_mul_sum`), so two 32-bit headroom digits prevent overflow whenever
  $L \le 2^{64}$ (and a fortiori whenever $\sum_\ell m_\ell \le 2^{64}$).
-/

public section

namespace Papers.arxiv_2609_27831

open PaperLib Filter Asymptotics
open scoped Matrix

/-! ### 1. Intel AMX-INT8 VNNI layout and tiled `TDPBSSD` matrix multiplication -/

section AmxVnni

/-- Four-way `K`-interleaving VNNI index bijection `(k, j) ↦ (⌊k / 4⌋, 4 j + (k mod 4))` between a
`(4 * K4) × J` matrix and its VNNI-packed `K4 × (4 * J)` representation. -/
def vnniEquiv (K4 J : ℕ) : Fin (4 * K4) × Fin J ≃ Fin K4 × Fin (4 * J) where
  toFun p := (⟨p.1.1 / 4, by omega⟩, ⟨4 * p.2.1 + p.1.1 % 4, by omega⟩)
  invFun q := (⟨4 * q.1.1 + q.2.1 % 4, by omega⟩, ⟨q.2.1 / 4, by omega⟩)
  left_inv := fun ⟨k, j⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun ⟨kb, jv⟩ ↦ by ext <;> dsimp <;> omega

@[simp, grind =]
theorem vnniEquiv_apply {K4 J : ℕ} (k : Fin (4 * K4)) (j : Fin J) :
    vnniEquiv K4 J (k, j) = (⟨k.1 / 4, by omega⟩, ⟨4 * j.1 + k.1 % 4, by omega⟩) := by rfl

@[simp, grind =]
theorem vnniEquiv_symm_apply {K4 J : ℕ} (kb : Fin K4) (jv : Fin (4 * J)) :
    (vnniEquiv K4 J).symm (kb, jv) =
      (⟨4 * kb.1 + jv.1 % 4, by omega⟩, ⟨jv.1 / 4, by omega⟩) := by rfl

/-- VNNI 4-way `K`-interleaved layout of a `(4 * K4) × J` integer matrix `B` as a
`K4 × (4 * J)` integer matrix. -/
def packVnniB {K4 J : ℕ} (B : Matrix (Fin (4 * K4)) (Fin J) ℤ) :
    Matrix (Fin K4) (Fin (4 * J)) ℤ :=
  Matrix.of fun kb jv ↦ B ((vnniEquiv K4 J).symm (kb, jv)).1 ((vnniEquiv K4 J).symm (kb, jv)).2

theorem packVnniB_def {K4 J : ℕ} (B : Matrix (Fin (4 * K4)) (Fin J) ℤ) :
    packVnniB B = Matrix.of fun kb jv ↦
      B ((vnniEquiv K4 J).symm (kb, jv)).1 ((vnniEquiv K4 J).symm (kb, jv)).2 := by rfl

@[simp, grind =]
theorem packVnniB_apply {K4 J : ℕ} (B : Matrix (Fin (4 * K4)) (Fin J) ℤ)
    (kb : Fin K4) (jv : Fin (4 * J)) :
    packVnniB B kb jv = B ⟨4 * kb.1 + jv.1 % 4, by omega⟩ ⟨jv.1 / 4, by omega⟩ := by rfl

/-- Exact VNNI index formula `B_VNNI[⌊k / 4⌋][4 j + (k mod 4)] = B[k][j]`. -/
theorem packVnniB_eq {K4 J : ℕ} (B : Matrix (Fin (4 * K4)) (Fin J) ℤ)
    (k : Fin (4 * K4)) (j : Fin J) :
    packVnniB B ⟨k.1 / 4, by omega⟩ ⟨4 * j.1 + k.1 % 4, by omega⟩ = B k j := by
  simp only [packVnniB_apply]; congr 1 <;> ext <;> dsimp <;> omega

/-- Number of integer multiply-accumulates performed by a single AMX `TDPBSSD` instruction on a
`16 × 16` output tile with inner dimension `64`: `16 * 16 * 64 = 16384`. -/
theorem amxTdpbssdMacs : 16 * 16 * 64 = 16384 := by norm_num

/-- Intel AMX `TDPBSSD` `16 × 16` tile dot-product operation consuming an `A` tile of shape
`16 × 64` and a VNNI-packed `B_vnni` tile of shape `16 × 64` (`4 * 16 = 64`), accumulating `16`
four-byte dot products per `(i, j)` output entry. -/
def tdpbssdTile (A : Matrix (Fin 16) (Fin 64) ℤ)
    (B_vnni : Matrix (Fin 16) (Fin (4 * 16)) ℤ) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j ↦
    ∑ kb : Fin 16, ∑ r : Fin 4,
      A i ⟨4 * kb.1 + r.1, by omega⟩ * B_vnni kb ⟨4 * j.1 + r.1, by omega⟩

theorem tdpbssdTile_def (A : Matrix (Fin 16) (Fin 64) ℤ)
    (B_vnni : Matrix (Fin 16) (Fin (4 * 16)) ℤ) :
    tdpbssdTile A B_vnni = Matrix.of fun i j ↦
      ∑ kb : Fin 16, ∑ r : Fin 4,
        A i ⟨4 * kb.1 + r.1, by omega⟩ * B_vnni kb ⟨4 * j.1 + r.1, by omega⟩ := by rfl

@[simp, grind =]
theorem tdpbssdTile_apply (A : Matrix (Fin 16) (Fin 64) ℤ)
    (B_vnni : Matrix (Fin 16) (Fin (4 * 16)) ℤ) (i j : Fin 16) :
    tdpbssdTile A B_vnni i j =
      ∑ kb : Fin 16, ∑ r : Fin 4,
        A i ⟨4 * kb.1 + r.1, by omega⟩ * B_vnni kb ⟨4 * j.1 + r.1, by omega⟩ := by rfl

private def finFourMulEquiv (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) where
  toFun p := ⟨4 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
  left_inv := fun ⟨q, r⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun k ↦ by ext; dsimp; omega

/-- Evaluating `tdpbssdTile` on `A` and VNNI-packed `packVnniB B` computes the exact matrix
product `A * B`. -/
@[simp, grind =]
theorem tdpbssdTile_packVnniB (A : Matrix (Fin 16) (Fin 64) ℤ)
    (B : Matrix (Fin 64) (Fin 16) ℤ) :
    tdpbssdTile A (packVnniB B) = A * B := by
  ext i j
  rw [tdpbssdTile_apply, Matrix.mul_apply]
  have hpack : ∀ (kb : Fin 16) (r : Fin 4),
      packVnniB (K4 := 16) (J := 16) B kb ⟨4 * j.1 + r.1, by omega⟩ =
        B ⟨4 * kb.1 + r.1, by omega⟩ j := fun kb r ↦ by
    rw [packVnniB_apply]; congr 1 <;> ext <;> dsimp <;> omega
  simp_rw [hpack]
  refine (Fintype.sum_prod_type fun p : Fin 16 × Fin 4 ↦
    A i ⟨4 * p.1.1 + p.2.1, by omega⟩ * B ⟨4 * p.1.1 + p.2.1, by omega⟩ j).symm.trans ?_
  exact (finFourMulEquiv 16).sum_comp (fun k : Fin 64 ↦ A i k * B k j)

end AmxVnni

/-! ### 2. Arm SVE2-i8mm `SMMLA` instruction and `8 × 8` micro-kernel pack layout -/

section ArmSmmla

/-- Per-instruction `SMMLA` arithmetic counts on 128-bit vectors (`2 * 2 * 8 = 32`
multiply-accumulates, `64` integer operations) and granularity ratio `16384 / 32 = 512` relative
to AMX `TDPBSSD`. -/
theorem smmla_macs_and_granularity :
    2 * 2 * 8 = 32 ∧ 2 * (2 * 2 * 8) = 64 ∧ 16384 / 32 = 512 := by norm_num

/-- Arm SVE2-i8mm `SMMLA` `2 × 2` signed 32-bit integer matrix multiply-accumulate step
`C_sub + A_sub * B_subᵀ` on `2 × 8` signed-byte operand sub-blocks. -/
def smmlaTile (C_sub : Matrix (Fin 2) (Fin 2) ℤ)
    (A_sub B_sub : Matrix (Fin 2) (Fin 8) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  C_sub + A_sub * B_subᵀ

theorem smmlaTile_def (C_sub : Matrix (Fin 2) (Fin 2) ℤ)
    (A_sub B_sub : Matrix (Fin 2) (Fin 8) ℤ) :
    smmlaTile C_sub A_sub B_sub = C_sub + A_sub * B_subᵀ := by rfl

/-- Entrywise exactness of `smmlaTile`: entry `(p, q)` adds the 8-element inner product of row
`p` of `A_sub` with row `q` of `B_sub` to `C_sub p q`. -/
@[simp, grind =]
theorem smmlaTile_apply (C_sub : Matrix (Fin 2) (Fin 2) ℤ)
    (A_sub B_sub : Matrix (Fin 2) (Fin 8) ℤ) (p q : Fin 2) :
    smmlaTile C_sub A_sub B_sub p q =
      C_sub p q + ∑ k_k : Fin 8, A_sub p k_k * B_sub q k_k := by
  simp [smmlaTile, Matrix.mul_apply]

/-- Row/column coordinate bijection `(b_i, pair_idx, pos) ↦ 8 * b_i + 2 * pair_idx + pos`
decomposing an `8 * B` matrix dimension into `B` blocks of four 2-element pairs. -/
def smmlaRowColEquiv (B : ℕ) : Fin B × Fin 4 × Fin 2 ≃ Fin (8 * B) where
  toFun x := ⟨8 * x.1.1 + 2 * x.2.1.1 + x.2.2.1, by omega⟩
  invFun i := (⟨i.1 / 8, by omega⟩, ⟨(i.1 % 8) / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
  left_inv := fun ⟨b_i, r, p⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun i ↦ by ext; dsimp; omega

@[simp, grind =]
theorem smmlaRowColEquiv_apply {B : ℕ} (b_i : Fin B) (r : Fin 4) (p : Fin 2) :
    smmlaRowColEquiv B (b_i, r, p) = ⟨8 * b_i.1 + 2 * r.1 + p.1, by omega⟩ := by rfl

@[simp, grind =]
theorem smmlaRowColEquiv_symm_apply {B : ℕ} (i : Fin (8 * B)) :
    (smmlaRowColEquiv B).symm i =
      (⟨i.1 / 8, by omega⟩, ⟨(i.1 % 8) / 2, by omega⟩, ⟨i.1 % 2, by omega⟩) := by rfl

/-- Inner-dimension coordinate bijection `(k_b, k_k) ↦ 8 * k_b + k_k` decomposing `8 * KB8` into
`KB8` groups of `8`. -/
def smmlaKGroupEquiv (KB8 : ℕ) : Fin KB8 × Fin 8 ≃ Fin (8 * KB8) where
  toFun x := ⟨8 * x.1.1 + x.2.1, by omega⟩
  invFun k := (⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩)
  left_inv := fun ⟨k_b, k_k⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun k ↦ by ext; dsimp; omega

@[simp, grind =]
theorem smmlaKGroupEquiv_apply {KB8 : ℕ} (k_b : Fin KB8) (k_k : Fin 8) :
    smmlaKGroupEquiv KB8 (k_b, k_k) = ⟨8 * k_b.1 + k_k.1, by omega⟩ := by rfl

@[simp, grind =]
theorem smmlaKGroupEquiv_symm_apply {KB8 : ℕ} (k : Fin (8 * KB8)) :
    (smmlaKGroupEquiv KB8).symm k = (⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩) := by rfl

/-- Upper bound showing that the flat SVE2-i8mm pack index lies in `Fin (MB * KB8 * 64)`. -/
theorem smmlaPackIndex_lt {MB KB8 : ℕ} (m_i : Fin MB) (k_b : Fin KB8)
    (r : Fin 4) (p : Fin 2) (k_k : Fin 8) :
    ((m_i.1 * KB8 + k_b.1) * 4 + r.1) * 16 + p.1 * 8 + k_k.1 < MB * KB8 * 64 := by
  have hm : (m_i.1 + 1) * KB8 ≤ MB * KB8 := Nat.mul_le_mul_right KB8 m_i.2
  rw [add_one_mul] at hm; omega

/-- Bundled flat-buffer index bijection
`(m_i, k_b, r, p, k_k) ↦ ((m_i * KB8 + k_b) * 4 + r) * 16 + p * 8 + k_k`
for the SVE2-i8mm `8 × 8` micro-kernel pack layout. -/
def smmlaPackAIndexEquiv (MB KB8 : ℕ) :
    (Fin MB × Fin KB8 × Fin 4 × Fin 2 × Fin 8) ≃ Fin (MB * KB8 * 64) where
  toFun x :=
    ⟨((x.1.1 * KB8 + x.2.1.1) * 4 + x.2.2.1.1) * 16 + x.2.2.2.1.1 * 8 + x.2.2.2.2.1,
      smmlaPackIndex_lt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2⟩
  invFun idx :=
    (⟨idx.1 / 64 / KB8, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul
        (by linarith [idx.2, show MB * KB8 * 64 = 64 * (KB8 * MB) by ring]))⟩,
     ⟨(idx.1 / 64) % KB8, Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos KB8 with rfl | hpos
        · exact absurd idx.2 (by simp)
        · exact hpos)⟩,
     ⟨(idx.1 / 16) % 4, by omega⟩, ⟨(idx.1 / 8) % 2, by omega⟩, ⟨idx.1 % 8, by omega⟩)
  left_inv := fun ⟨m_i, k_b, r, p, k_k⟩ ↦ by
    have hpos : 0 < KB8 := Nat.zero_lt_of_lt k_b.2
    have hdiv64 : (((m_i.1 * KB8 + k_b.1) * 4 + r.1) * 16 + p.1 * 8 + k_k.1) / 64 =
        m_i.1 * KB8 + k_b.1 := by omega
    ext
    · dsimp; rw [hdiv64, add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt k_b.2, zero_add]
    · dsimp; rw [hdiv64, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k_b.2]
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
  right_inv := fun idx ↦ by
    have hdiv := Nat.div_add_mod' (idx.1 / 64) KB8
    ext; dsimp; rw [hdiv]; omega

@[simp, grind =]
theorem smmlaPackAIndexEquiv_apply {MB KB8 : ℕ} (m_i : Fin MB) (k_b : Fin KB8)
    (r : Fin 4) (p : Fin 2) (k_k : Fin 8) :
    smmlaPackAIndexEquiv MB KB8 (m_i, k_b, r, p, k_k) =
      ⟨((m_i.1 * KB8 + k_b.1) * 4 + r.1) * 16 + p.1 * 8 + k_k.1,
        smmlaPackIndex_lt m_i k_b r p k_k⟩ := by rfl

@[simp, grind =]
theorem smmlaPackAIndexEquiv_symm_apply {MB KB8 : ℕ} (idx : Fin (MB * KB8 * 64)) :
    (smmlaPackAIndexEquiv MB KB8).symm idx =
      (⟨idx.1 / 64 / KB8, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul
          (by linarith [idx.2, show MB * KB8 * 64 = 64 * (KB8 * MB) by ring]))⟩,
       ⟨(idx.1 / 64) % KB8, Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos KB8 with rfl | hpos
          · exact absurd idx.2 (by simp)
          · exact hpos)⟩,
       ⟨(idx.1 / 16) % 4, by omega⟩, ⟨(idx.1 / 8) % 2, by omega⟩, ⟨idx.1 % 8, by omega⟩) := by rfl

/-- Packed `PA` operand buffer of length `MB * KB8 * 64` for an `(8 * MB) × (8 * KB8)` matrix `A`
in the SVE2-i8mm `8 × 8` micro-kernel layout. -/
def packSmmlaA {MB KB8 : ℕ} (A : Matrix (Fin (8 * MB)) (Fin (8 * KB8)) ℤ) :
    Fin (MB * KB8 * 64) → ℤ := fun idx ↦
  let (m_i, k_b, r, p, k_k) := (smmlaPackAIndexEquiv MB KB8).symm idx
  A (smmlaRowColEquiv MB (m_i, r, p)) (smmlaKGroupEquiv KB8 (k_b, k_k))

theorem packSmmlaA_def {MB KB8 : ℕ} (A : Matrix (Fin (8 * MB)) (Fin (8 * KB8)) ℤ) :
    packSmmlaA A = fun idx ↦
      let (m_i, k_b, r, p, k_k) := (smmlaPackAIndexEquiv MB KB8).symm idx
      A (smmlaRowColEquiv MB (m_i, r, p)) (smmlaKGroupEquiv KB8 (k_b, k_k)) := by rfl

/-- Packed `PB` operand buffer of length `NB * KB8 * 64` for an `(8 * KB8) × (8 * NB)` matrix `B`
in the SVE2-i8mm `8 × 8` micro-kernel layout. -/
def packSmmlaB {KB8 NB : ℕ} (B : Matrix (Fin (8 * KB8)) (Fin (8 * NB)) ℤ) :
    Fin (NB * KB8 * 64) → ℤ := fun idx ↦
  let (n_j, k_b, c, p, k_k) := (smmlaPackAIndexEquiv NB KB8).symm idx
  B (smmlaKGroupEquiv KB8 (k_b, k_k)) (smmlaRowColEquiv NB (n_j, c, p))

theorem packSmmlaB_def {KB8 NB : ℕ} (B : Matrix (Fin (8 * KB8)) (Fin (8 * NB)) ℤ) :
    packSmmlaB B = fun idx ↦
      let (n_j, k_b, c, p, k_k) := (smmlaPackAIndexEquiv NB KB8).symm idx
      B (smmlaKGroupEquiv KB8 (k_b, k_k)) (smmlaRowColEquiv NB (n_j, c, p)) := by rfl

/-- Exact `PA` pack-buffer identity
`PA[((m_i * KB8 + k_b) * 4 + r) * 16 + p * 8 + k_k] = A[8 * m_i + 2 * r + p][8 * k_b + k_k]`. -/
@[simp, grind =]
theorem packSmmlaA_eq {MB KB8 : ℕ} (A : Matrix (Fin (8 * MB)) (Fin (8 * KB8)) ℤ)
    (m_i : Fin MB) (k_b : Fin KB8) (r : Fin 4) (p : Fin 2) (k_k : Fin 8)
    (hidx : ((m_i.1 * KB8 + k_b.1) * 4 + r.1) * 16 + p.1 * 8 + k_k.1 < MB * KB8 * 64 :=
      smmlaPackIndex_lt m_i k_b r p k_k) :
    packSmmlaA A ⟨((m_i.1 * KB8 + k_b.1) * 4 + r.1) * 16 + p.1 * 8 + k_k.1, hidx⟩ =
      A ⟨8 * m_i.1 + 2 * r.1 + p.1, by omega⟩ ⟨8 * k_b.1 + k_k.1, by omega⟩ := by
  have heq : (⟨((m_i.1 * KB8 + k_b.1) * 4 + r.1) * 16 + p.1 * 8 + k_k.1, hidx⟩ :
      Fin (MB * KB8 * 64)) = smmlaPackAIndexEquiv MB KB8 (m_i, k_b, r, p, k_k) := rfl
  rw [heq, packSmmlaA_def]; dsimp only; rw [(smmlaPackAIndexEquiv MB KB8).symm_apply_apply]; rfl

/-- Exact `PB` pack-buffer identity
`PB[((n_j * KB8 + k_b) * 4 + c) * 16 + p * 8 + k_k] = B[8 * k_b + k_k][8 * n_j + 2 * c + p]`. -/
@[simp, grind =]
theorem packSmmlaB_eq {KB8 NB : ℕ} (B : Matrix (Fin (8 * KB8)) (Fin (8 * NB)) ℤ)
    (n_j : Fin NB) (k_b : Fin KB8) (c : Fin 4) (p : Fin 2) (k_k : Fin 8)
    (hidx : ((n_j.1 * KB8 + k_b.1) * 4 + c.1) * 16 + p.1 * 8 + k_k.1 < NB * KB8 * 64 :=
      smmlaPackIndex_lt n_j k_b c p k_k) :
    packSmmlaB B ⟨((n_j.1 * KB8 + k_b.1) * 4 + c.1) * 16 + p.1 * 8 + k_k.1, hidx⟩ =
      B ⟨8 * k_b.1 + k_k.1, by omega⟩ ⟨8 * n_j.1 + 2 * c.1 + p.1, by omega⟩ := by
  have heq : (⟨((n_j.1 * KB8 + k_b.1) * 4 + c.1) * 16 + p.1 * 8 + k_k.1, hidx⟩ :
      Fin (NB * KB8 * 64)) = smmlaPackAIndexEquiv NB KB8 (n_j, k_b, c, p, k_k) := rfl
  rw [heq, packSmmlaB_def]; dsimp only; rw [(smmlaPackAIndexEquiv NB KB8).symm_apply_apply]; rfl

/-- Contiguous 16-byte (`2 × 8`) vector slice loaded from packed buffer `P` at outer block `b_i`,
`K`-group `k_b`, and pair index `pair_idx`. -/
def unpackSmmlaSub {B KB8 : ℕ} (P : Fin (B * KB8 * 64) → ℤ)
    (b_i : Fin B) (k_b : Fin KB8) (pair_idx : Fin 4) : Matrix (Fin 2) (Fin 8) ℤ :=
  Matrix.of fun p k_k ↦ P (smmlaPackAIndexEquiv B KB8 (b_i, k_b, pair_idx, p, k_k))

theorem unpackSmmlaSub_def {B KB8 : ℕ} (P : Fin (B * KB8 * 64) → ℤ)
    (b_i : Fin B) (k_b : Fin KB8) (pair_idx : Fin 4) :
    unpackSmmlaSub P b_i k_b pair_idx =
      Matrix.of fun p k_k ↦ P (smmlaPackAIndexEquiv B KB8 (b_i, k_b, pair_idx, p, k_k)) := by rfl

@[simp, grind =]
theorem unpackSmmlaSub_apply {B KB8 : ℕ} (P : Fin (B * KB8 * 64) → ℤ)
    (b_i : Fin B) (k_b : Fin KB8) (pair_idx : Fin 4) (p : Fin 2) (k_k : Fin 8) :
    unpackSmmlaSub P b_i k_b pair_idx p k_k =
      P (smmlaPackAIndexEquiv B KB8 (b_i, k_b, pair_idx, p, k_k)) := by rfl

/-- Register accumulation of `2 × 2` `SMMLA` sub-block `(r, c)` (`r, c : Fin 4`, giving `16`
accumulators per `8 × 8` output block `(m_i, n_j)`) across `k_b : Fin KB8`. -/
def smmlaMicroKernelSub {MB KB8 NB : ℕ} (PA : Fin (MB * KB8 * 64) → ℤ)
    (PB : Fin (NB * KB8 * 64) → ℤ) (m_i : Fin MB) (n_j : Fin NB)
    (r c : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  Fin.foldl KB8 (fun C_sub k_b ↦
    smmlaTile C_sub (unpackSmmlaSub PA m_i k_b r) (unpackSmmlaSub PB n_j k_b c)) 0

theorem smmlaMicroKernelSub_def {MB KB8 NB : ℕ} (PA : Fin (MB * KB8 * 64) → ℤ)
    (PB : Fin (NB * KB8 * 64) → ℤ) (m_i : Fin MB) (n_j : Fin NB) (r c : Fin 4) :
    smmlaMicroKernelSub PA PB m_i n_j r c =
      Fin.foldl KB8 (fun C_sub k_b ↦
        smmlaTile C_sub (unpackSmmlaSub PA m_i k_b r) (unpackSmmlaSub PB n_j k_b c)) 0 := by rfl

private lemma foldl_smmlaTile_eq_sum :
    ∀ (n : ℕ) (f g : Fin n → Matrix (Fin 2) (Fin 8) ℤ) (init : Matrix (Fin 2) (Fin 2) ℤ),
      Fin.foldl n (fun acc k_b ↦ smmlaTile acc (f k_b) (g k_b)) init =
        init + ∑ k_b : Fin n, f k_b * (g k_b)ᵀ
  | 0, _, _, init => by simp
  | n + 1, f, g, init => by
    rw [Fin.foldl_succ_last, foldl_smmlaTile_eq_sum n (fun i ↦ f i.castSucc)
      (fun i ↦ g i.castSucc) init, smmlaTile_def, Fin.sum_univ_castSucc, add_assoc]

theorem smmlaMicroKernelSub_eq_sum {MB KB8 NB : ℕ} (PA : Fin (MB * KB8 * 64) → ℤ)
    (PB : Fin (NB * KB8 * 64) → ℤ) (m_i : Fin MB) (n_j : Fin NB) (r c : Fin 4) :
    smmlaMicroKernelSub PA PB m_i n_j r c =
      ∑ k_b : Fin KB8, unpackSmmlaSub PA m_i k_b r * (unpackSmmlaSub PB n_j k_b c)ᵀ := by
  rw [smmlaMicroKernelSub_def, foldl_smmlaTile_eq_sum, zero_add]

/-- Accumulating the `16` `SMMLA` `2 × 2` sub-blocks (`r, c : Fin 4`) over `k_b : Fin KB8` from
`packSmmlaA A` and `packSmmlaB B` reproduces `(A * B)` on every `8 × 8` output block entry
`(8 * m_i + 2 * r + p, 8 * n_j + 2 * c + q)`. -/
@[simp, grind =]
theorem smmlaMicroKernelSub_pack_eq_mul {MB KB8 NB : ℕ}
    (A : Matrix (Fin (8 * MB)) (Fin (8 * KB8)) ℤ)
    (B : Matrix (Fin (8 * KB8)) (Fin (8 * NB)) ℤ)
    (m_i : Fin MB) (n_j : Fin NB) (r c : Fin 4) (p q : Fin 2) :
    smmlaMicroKernelSub (packSmmlaA A) (packSmmlaB B) m_i n_j r c p q =
      (A * B) ⟨8 * m_i.1 + 2 * r.1 + p.1, by omega⟩
        ⟨8 * n_j.1 + 2 * c.1 + q.1, by omega⟩ := by
  rw [smmlaMicroKernelSub_eq_sum, Matrix.sum_apply, Matrix.mul_apply]
  have hterm : ∀ k_b : Fin KB8,
      (unpackSmmlaSub (packSmmlaA A) m_i k_b r *
          (unpackSmmlaSub (packSmmlaB B) n_j k_b c)ᵀ) p q =
        ∑ k_k : Fin 8,
          A ⟨8 * m_i.1 + 2 * r.1 + p.1, by omega⟩ (smmlaKGroupEquiv KB8 (k_b, k_k)) *
            B (smmlaKGroupEquiv KB8 (k_b, k_k)) ⟨8 * n_j.1 + 2 * c.1 + q.1, by omega⟩ := by
    intro k_b; rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k_k _ ↦ ?_
    rw [Matrix.transpose_apply, unpackSmmlaSub_apply, unpackSmmlaSub_apply,
      smmlaPackAIndexEquiv_apply, smmlaPackAIndexEquiv_apply, packSmmlaA_eq, packSmmlaB_eq]; rfl
  simp_rw [hterm]
  refine (Fintype.sum_prod_type fun kk : Fin KB8 × Fin 8 ↦
    A ⟨8 * m_i.1 + 2 * r.1 + p.1, by omega⟩ (smmlaKGroupEquiv KB8 kk) *
      B (smmlaKGroupEquiv KB8 kk) ⟨8 * n_j.1 + 2 * c.1 + q.1, by omega⟩).symm.trans ?_
  exact (smmlaKGroupEquiv KB8).sum_comp fun k : Fin (8 * KB8) ↦
    A ⟨8 * m_i.1 + 2 * r.1 + p.1, by omega⟩ k * B k ⟨8 * n_j.1 + 2 * c.1 + q.1, by omega⟩

/-- Full `(8 * MB) × (8 * NB)` matrix assembled from the `8 × 8` SVE2-i8mm micro-kernel blocks. -/
def smmlaGemm {MB KB8 NB : ℕ} (PA : Fin (MB * KB8 * 64) → ℤ)
    (PB : Fin (NB * KB8 * 64) → ℤ) : Matrix (Fin (8 * MB)) (Fin (8 * NB)) ℤ :=
  Matrix.of fun i j ↦
    let (m_i, r, p) := (smmlaRowColEquiv MB).symm i
    let (n_j, c, q) := (smmlaRowColEquiv NB).symm j
    smmlaMicroKernelSub PA PB m_i n_j r c p q

theorem smmlaGemm_def {MB KB8 NB : ℕ} (PA : Fin (MB * KB8 * 64) → ℤ)
    (PB : Fin (NB * KB8 * 64) → ℤ) :
    smmlaGemm PA PB = Matrix.of fun i j ↦
      let (m_i, r, p) := (smmlaRowColEquiv MB).symm i
      let (n_j, c, q) := (smmlaRowColEquiv NB).symm j
      smmlaMicroKernelSub PA PB m_i n_j r c p q := by rfl

/-- Global matrix exactness: `smmlaGemm (packSmmlaA A) (packSmmlaB B) = A * B`. -/
@[simp, grind =]
theorem smmlaGemm_pack_eq_mul {MB KB8 NB : ℕ}
    (A : Matrix (Fin (8 * MB)) (Fin (8 * KB8)) ℤ)
    (B : Matrix (Fin (8 * KB8)) (Fin (8 * NB)) ℤ) :
    smmlaGemm (packSmmlaA A) (packSmmlaB B) = A * B := by
  ext i j; rw [smmlaGemm_def]; dsimp only [Matrix.of_apply]; rw [smmlaMicroKernelSub_pack_eq_mul]
  change (A * B) (smmlaRowColEquiv MB ((smmlaRowColEquiv MB).symm i))
      (smmlaRowColEquiv NB ((smmlaRowColEquiv NB).symm j)) = (A * B) i j
  rw [(smmlaRowColEquiv MB).apply_symm_apply, (smmlaRowColEquiv NB).apply_symm_apply]

end ArmSmmla

/-! ### 3. Base-`2^16` digit residue reduction and AVX-512 batched `2^32`-limb CRT -/

section DigitReductionAndBatchedCrt

/-- Integer value `∑ d : Fin D, dig d * (2 ^ 16) ^ d` of a base-`2 ^ 16` digit array. -/
def evalBase2Pow16 {D : ℕ} (dig : Fin D → ℤ) : ℤ :=
  ∑ d : Fin D, dig d * (2 ^ 16 : ℤ) ^ (d : ℕ)

theorem evalBase2Pow16_def {D : ℕ} (dig : Fin D → ℤ) :
    evalBase2Pow16 dig = ∑ d : Fin D, dig d * (2 ^ 16 : ℤ) ^ (d : ℕ) := by rfl

/-- Vectorized residue-generation linear combination `∑ d : Fin D, dig d * ((2 ^ 16) ^ d % m)`
using pre-reduced base-`2 ^ 16` power residues modulo `m`. -/
def evalBase2Pow16Mod {D : ℕ} (dig : Fin D → ℤ) (m : ℕ) : ℤ :=
  ∑ d : Fin D, dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ))

theorem evalBase2Pow16Mod_def {D : ℕ} (dig : Fin D → ℤ) (m : ℕ) :
    evalBase2Pow16Mod dig m = ∑ d : Fin D, dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ)) := by rfl

private lemma int_modEq_fin_sum {D : ℕ} {m : ℤ} {f g : Fin D → ℤ}
    (h : ∀ d : Fin D, f d ≡ g d [ZMOD m]) :
    ∑ d : Fin D, f d ≡ ∑ d : Fin D, g d [ZMOD m] := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact (ih fun d ↦ h d.castSucc).add (h (Fin.last D))

/-- Congruence modulo `m` between `evalBase2Pow16Mod dig m` and `evalBase2Pow16 dig`. -/
theorem evalBase2Pow16Mod_modEq {D : ℕ} (dig : Fin D → ℤ) (m : ℕ) :
    evalBase2Pow16Mod dig m ≡ evalBase2Pow16 dig [ZMOD m] := by
  rw [evalBase2Pow16Mod_def, evalBase2Pow16_def]
  exact int_modEq_fin_sum fun d ↦
    Int.ModEq.mul_left (dig d) (Int.mod_modEq ((2 ^ 16 : ℤ) ^ (d : ℕ)) (m : ℤ))

@[simp, grind =]
theorem evalBase2Pow16Mod_emod_eq {D : ℕ} (dig : Fin D → ℤ) (m : ℕ) :
    evalBase2Pow16Mod dig m % (m : ℤ) = evalBase2Pow16 dig % (m : ℤ) :=
  evalBase2Pow16Mod_modEq dig m

/-- Exact base-`2 ^ 16` residue reduction identity
`(∑ d, dig d * (2^(16 d) % m)) % m = (∑ d, dig d * 2^(16 d)) % m`. -/
theorem sum_mul_two_pow_16_emod_eq {D : ℕ} (dig : Fin D → ℤ) (m : ℕ) :
    (∑ d : Fin D, dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ))) % (m : ℤ) =
      (∑ d : Fin D, dig d * (2 ^ 16 : ℤ) ^ (d : ℕ)) % (m : ℤ) :=
  evalBase2Pow16Mod_emod_eq dig m

/-- Centered residue modulo `m` agrees on `evalBase2Pow16Mod dig m` and `evalBase2Pow16 dig`. -/
@[simp, grind =]
theorem centeredRem_evalBase2Pow16Mod {D : ℕ} (dig : Fin D → ℤ) (m : ℕ) :
    Int.centeredRem (evalBase2Pow16Mod dig m) m = Int.centeredRem (evalBase2Pow16 dig) m := by
  simp only [Int.centeredRem]
  congr 1
  exact (ZMod.intCast_eq_intCast_iff _ _ m).mpr (evalBase2Pow16Mod_modEq dig m)

/-- Per-digit bound for unsigned 16-bit digits `0 ≤ dig d < 2 ^ 16` and INT8 modulus `0 < m ≤ 255`:
each product `dig d * ((2 ^ 16) ^ d % m)` lies in `[0, (2 ^ 16 - 1) * 254]`. -/
theorem evalBase2Pow16Mod_term_bounds {D m : ℕ} (hm0 : 0 < m) (hm : m ≤ 255)
    {dig : Fin D → ℤ} (d : Fin D) (hd0 : 0 ≤ dig d) (hd : dig d < 2 ^ 16) :
    0 ≤ dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ)) ∧
      dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ)) ≤ (2 ^ 16 - 1) * 254 := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm0
  have hr0 : 0 ≤ (2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ) := Int.emod_nonneg _ hm_pos.ne'
  have hr1 : (2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ) ≤ 254 := by
    have hlt := Int.emod_lt_of_pos ((2 ^ 16 : ℤ) ^ (d : ℕ)) hm_pos; omega
  exact ⟨mul_nonneg hd0 hr0, mul_le_mul (by omega) hr1 hr0 (by norm_num)⟩

/-- Unsigned 32-bit accumulator non-overflow for the base-`2 ^ 16` residue kernel: when
`0 < m ≤ 255`, `D ≤ 250` (`≤ 4000` significand bits), and `0 ≤ dig d < 2 ^ 16` for all `d`, the
unreduced sum `evalBase2Pow16Mod dig m` lies in `[0, 4161472500]` and strictly below `2 ^ 32`. -/
theorem evalBase2Pow16Mod_lt_two_pow_32 {D m : ℕ} (hm0 : 0 < m) (hm : m ≤ 255)
    (hD : D ≤ 250) {dig : Fin D → ℤ} (hdig : ∀ d, 0 ≤ dig d ∧ dig d < 2 ^ 16) :
    0 ≤ evalBase2Pow16Mod dig m ∧
      evalBase2Pow16Mod dig m ≤ 4161472500 ∧
      evalBase2Pow16Mod dig m < 2 ^ 32 := by
  rw [evalBase2Pow16Mod_def]
  have h0 : 0 ≤ ∑ d : Fin D, dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ)) :=
    Finset.sum_nonneg fun d _ ↦
      (evalBase2Pow16Mod_term_bounds hm0 hm d (hdig d).1 (hdig d).2).1
  have hle : ∑ d : Fin D, dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ)) ≤ 4161472500 := by
    calc ∑ d : Fin D, dig d * ((2 ^ 16 : ℤ) ^ (d : ℕ) % (m : ℤ))
        ≤ ∑ _d : Fin D, ((2 ^ 16 - 1 : ℤ) * 254) := Finset.sum_le_sum fun d _ ↦
            (evalBase2Pow16Mod_term_bounds hm0 hm d (hdig d).1 (hdig d).2).2
      _ = (D : ℤ) * ((2 ^ 16 - 1 : ℤ) * 254) := by simp
      _ ≤ 250 * ((2 ^ 16 - 1 : ℤ) * 254) := by
          have hD' : (D : ℤ) ≤ 250 := by exact_mod_cast hD
          nlinarith
      _ = 4161472500 := by norm_num
  exact ⟨h0, hle, by linarith [show (4161472500 : ℤ) < 2 ^ 32 by norm_num]⟩

/-- Carry sequence `carry_k` of the AVX-512 radix-`2 ^ 32` single-modulus CRT accumulate step
(`carry_0 = 0`, `carry_{k + 1} = ⌊(S_k + v * M_k + carry_k) / 2 ^ 32⌋`). -/
def crtStepCarry (S M : ℕ → ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (S k + v * M k + crtStepCarry S M v k) / 2 ^ 32

/-- 64-bit lane intermediate `t_k = S_k + v * M_k + carry_k` in the AVX-512 radix-`2 ^ 32`
batched CRT accumulate step. -/
def crtStepLane (S M : ℕ → ℕ) (v k : ℕ) : ℕ :=
  S k + v * M k + crtStepCarry S M v k

/-- Updated 32-bit digit `S'_k = t_k mod 2 ^ 32` produced by the AVX-512 radix-`2 ^ 32`
batched CRT accumulate step. -/
def crtStepLimb (S M : ℕ → ℕ) (v k : ℕ) : ℕ :=
  crtStepLane S M v k % 2 ^ 32

/-- Radix-`2 ^ 32` integer value `∑ k ∈ range K, limbs k * (2 ^ 32) ^ k` of `K` 32-bit limbs. -/
def evalRadix2Pow32 (limbs : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, limbs k * (2 ^ 32) ^ k

@[simp, grind =]
theorem crtStepCarry_zero (S M : ℕ → ℕ) (v : ℕ) : crtStepCarry S M v 0 = 0 := by rfl

@[simp, grind =]
theorem crtStepCarry_succ (S M : ℕ → ℕ) (v k : ℕ) :
    crtStepCarry S M v (k + 1) = crtStepLane S M v k / 2 ^ 32 := by rfl

theorem crtStepLane_def (S M : ℕ → ℕ) (v k : ℕ) :
    crtStepLane S M v k = S k + v * M k + crtStepCarry S M v k := by rfl

theorem crtStepLimb_def (S M : ℕ → ℕ) (v k : ℕ) :
    crtStepLimb S M v k = crtStepLane S M v k % 2 ^ 32 := by rfl

theorem evalRadix2Pow32_def (limbs : ℕ → ℕ) (K : ℕ) :
    evalRadix2Pow32 limbs K = ∑ k ∈ Finset.range K, limbs k * (2 ^ 32) ^ k := by rfl

@[simp]
theorem crtStepLimb_lt_two_pow_32 (S M : ℕ → ℕ) (v k : ℕ) :
    crtStepLimb S M v k < 2 ^ 32 := by
  rw [crtStepLimb_def]; exact Nat.mod_lt _ (by positivity)

/-- Exact radix-`2 ^ 32` evaluation identity for the batched CRT accumulate step over `K` limbs. -/
theorem evalRadix2Pow32_crtStepLimb (S M : ℕ → ℕ) (v K : ℕ) :
    evalRadix2Pow32 (crtStepLimb S M v) K + crtStepCarry S M v K * (2 ^ 32) ^ K =
      evalRadix2Pow32 S K + v * evalRadix2Pow32 M K := by
  have hprop := Int.radix_carry_propagate (2 ^ 32 : ℤ)
    (fun j ↦ (S j + v * M j : ℤ)) (fun j ↦ (crtStepLimb S M v j : ℤ))
    (fun j ↦ (crtStepCarry S M v j : ℤ)) K fun j _ ↦ by
      have hdiv : crtStepLimb S M v j + 2 ^ 32 * crtStepCarry S M v (j + 1) =
          (S j + v * M j) + crtStepCarry S M v j := by
        rw [crtStepLimb_def, crtStepCarry_succ, ← crtStepLane_def]
        exact Nat.mod_add_div (crtStepLane S M v j) (2 ^ 32)
      exact_mod_cast hdiv.symm
  rw [crtStepCarry_zero, Nat.cast_zero, zero_add] at hprop
  have hlhs : ∑ j ∈ Finset.range K, ((S j : ℤ) + (v : ℤ) * (M j : ℤ)) * (2 ^ 32 : ℤ) ^ j =
      ((evalRadix2Pow32 S K + v * evalRadix2Pow32 M K : ℕ) : ℤ) := by
    rw [evalRadix2Pow32_def, evalRadix2Pow32_def, Finset.mul_sum]; push_cast
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : (∑ j ∈ Finset.range K, (crtStepLimb S M v j : ℤ) * (2 ^ 32 : ℤ) ^ j) +
      (crtStepCarry S M v K : ℤ) * (2 ^ 32 : ℤ) ^ K =
      ((evalRadix2Pow32 (crtStepLimb S M v) K +
        crtStepCarry S M v K * (2 ^ 32) ^ K : ℕ) : ℤ) := by
    rw [evalRadix2Pow32_def]; push_cast; rfl
  rw [hlhs, hrhs] at hprop
  exact_mod_cast hprop.symm

/-- Single-modulus CRT limb-step correctness: if `S` represents `valS` and `M` represents
`Int.rnsCofactor m ℓ` in `K` radix-`2 ^ 32` limbs, then `crtStepLimb S M v` together with the
final carry represents `valS + v * Int.rnsCofactor m ℓ` (and has zero final carry whenever
`valS + v * Int.rnsCofactor m ℓ < (2 ^ 32) ^ K`). -/
theorem evalRadix2Pow32_crtStepLimb_rnsCofactor {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L)
    (S M : ℕ → ℕ) (v K valS : ℕ)
    (hS : evalRadix2Pow32 S K = valS) (hM : evalRadix2Pow32 M K = Int.rnsCofactor m ℓ) :
    evalRadix2Pow32 (crtStepLimb S M v) K + crtStepCarry S M v K * (2 ^ 32) ^ K =
      valS + v * Int.rnsCofactor m ℓ ∧
      (valS + v * Int.rnsCofactor m ℓ < (2 ^ 32) ^ K →
        crtStepCarry S M v K = 0 ∧
          evalRadix2Pow32 (crtStepLimb S M v) K = valS + v * Int.rnsCofactor m ℓ) := by
  have heval : evalRadix2Pow32 (crtStepLimb S M v) K + crtStepCarry S M v K * (2 ^ 32) ^ K =
      valS + v * Int.rnsCofactor m ℓ := by rw [evalRadix2Pow32_crtStepLimb, hS, hM]
  refine ⟨heval, fun hlt ↦ ?_⟩
  have hcarry : crtStepCarry S M v K = 0 := by
    by_contra hne
    have hge := Nat.mul_le_mul_right ((2 ^ 32) ^ K) (Nat.pos_of_ne_zero hne); omega
  rw [hcarry, zero_mul, add_zero] at heval
  exact ⟨hcarry, heval⟩

/-- Inductive carry bound: when `v < 2 ^ 32` and all limbs `S j, M j < 2 ^ 32` for `j < k`, the
carry into limb `k` satisfies `crtStepCarry S M v k < 2 ^ 32`. -/
theorem crtStepCarry_lt_two_pow_32 (S M : ℕ → ℕ) {v : ℕ} (hv : v < 2 ^ 32) :
    ∀ (k : ℕ), (∀ j < k, S j < 2 ^ 32 ∧ M j < 2 ^ 32) → crtStepCarry S M v k < 2 ^ 32
  | 0, _ => by simp
  | k + 1, hSM => by
    have hk := hSM k (Nat.lt_succ_self k)
    have hprev := crtStepCarry_lt_two_pow_32 S M hv k fun j hj ↦ hSM j (Nat.lt_succ_of_lt hj)
    rw [crtStepCarry_succ, crtStepLane_def]
    have hprod : v * M k ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h1 := hk.1; omega

/-- Zero 64-bit unsigned lane overflow in `_mm512_mul_epu32` + `_mm512_srli_epi64`: when
`v < 2 ^ 32` and `S j, M j < 2 ^ 32` for all `j ≤ k`, the lane intermediate `crtStepLane S M v k`
satisfies `crtStepLane S M v k ≤ 2 ^ 64 - 1 < 2 ^ 64`. -/
theorem crtStepLane_lt_two_pow_64 (S M : ℕ → ℕ) {v k : ℕ} (hv : v < 2 ^ 32)
    (hSM : ∀ j ≤ k, S j < 2 ^ 32 ∧ M j < 2 ^ 32) :
    crtStepLane S M v k < 2 ^ 64 := by
  have hk := hSM k le_rfl
  have hcarry := crtStepCarry_lt_two_pow_32 S M hv k fun j hj ↦ hSM j hj.le
  rw [crtStepLane_def]
  have hprod : v * M k ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h1 := hk.1; omega

/-- Strict upper bound `Int.directCrtSum m u < L * Int.rnsProd m` when `0 < L` and all moduli are
positive. -/
theorem directCrtSum_lt_mul_rnsProd {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) :
    Int.directCrtSum m u < (L : ℤ) * (Int.rnsProd m : ℤ) := by
  unfold Int.directCrtSum
  calc ∑ ℓ : Fin L, ((u ℓ * (Int.rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ)) * (Int.rnsCofactor m ℓ : ℤ)
      < ∑ _ℓ : Fin L, (Int.rnsProd m : ℤ) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun ℓ _ ↦ ?_
        have hprod : (Int.rnsProd m : ℤ) = (m ℓ : ℤ) * (Int.rnsCofactor m ℓ : ℤ) := by
          rw [mul_comm]
          exact_mod_cast (Int.rnsCofactor_mul m ℓ).symm
        rw [hprod]
        exact mul_lt_mul_of_pos_right (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (hm ℓ)))
          (Int.natCast_pos.mpr (Int.rnsCofactor_pos hm ℓ))
    _ = (L : ℤ) * (Int.rnsProd m : ℤ) := by simp

/-- Comparison `L * Int.rnsProd m ≤ Int.rnsProd m * ∑ ℓ, m ℓ` relating the tight bound
`L * P` to the paper's `P * ∑ ℓ, m ℓ` upper bound when all moduli are positive. -/
theorem mul_rnsProd_le_rnsProd_mul_sum {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    L * Int.rnsProd m ≤ Int.rnsProd m * ∑ ℓ : Fin L, m ℓ := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left (Int.rnsProd m)
    (by calc L = ∑ _ℓ : Fin L, 1 := by simp
          _ ≤ ∑ ℓ : Fin L, m ℓ := Finset.sum_le_sum fun ℓ _ ↦ hm ℓ)

/-- Two 32-bit digits (64 bits) of headroom prevent overflow of `Int.directCrtSum m u` whenever
`Int.rnsProd m ≤ (2 ^ 32) ^ W` (in particular whenever `Int.rnsProd m < (2 ^ 32) ^ W`) and
`L ≤ 2 ^ 64`. -/
theorem directCrtSum_lt_headroom_of_le {L W : ℕ} (hL : L ≤ 2 ^ 64) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hP : Int.rnsProd m ≤ (2 ^ 32) ^ W) (u : Fin L → ℤ) :
    Int.directCrtSum m u < (2 ^ 32 : ℤ) ^ (W + 2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · unfold Int.directCrtSum; simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · calc Int.directCrtSum m u
        < (L : ℤ) * (Int.rnsProd m : ℤ) := directCrtSum_lt_mul_rnsProd hL_pos hm u
      _ ≤ (2 ^ 64 : ℤ) * ((2 ^ 32 : ℤ) ^ W) :=
          mul_le_mul (by exact_mod_cast hL) (by exact_mod_cast hP)
            (Int.natCast_nonneg _) (by positivity)
      _ = (2 ^ 32 : ℤ) ^ (W + 2) := by ring

/-- Two 32-bit digits (64 bits) of headroom prevent overflow of `Int.directCrtSum m u` whenever
`Int.rnsProd m ≤ (2 ^ 32) ^ W` and `∑ ℓ, m ℓ ≤ 2 ^ 64`. -/
theorem directCrtSum_lt_headroom_of_sum_le {L W : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hsum : ∑ ℓ : Fin L, m ℓ ≤ 2 ^ 64)
    (hP : Int.rnsProd m ≤ (2 ^ 32) ^ W) (u : Fin L → ℤ) :
    Int.directCrtSum m u < (2 ^ 32 : ℤ) ^ (W + 2) :=
  directCrtSum_lt_headroom_of_le
    (by calc L = ∑ _ℓ : Fin L, 1 := by simp
          _ ≤ ∑ ℓ : Fin L, m ℓ := Finset.sum_le_sum fun ℓ _ ↦ hm ℓ
          _ ≤ 2 ^ 64 := hsum) hm hP u

/-- Exact maximum value of `Int.directCrtSum m` for pairwise coprime positive moduli: evaluating
at `u ℓ = -Int.rnsCofactor m ℓ` makes every normalized CRT coefficient `v_ℓ` attain `m ℓ - 1`,
yielding `L * Int.rnsProd m - ∑ ℓ, Int.rnsCofactor m ℓ`. -/
theorem directCrtSum_neg_rnsCofactor {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))) :
    Int.directCrtSum m (fun ℓ ↦ -(Int.rnsCofactor m ℓ : ℤ)) =
      (L : ℤ) * (Int.rnsProd m : ℤ) - ∑ ℓ : Fin L, (Int.rnsCofactor m ℓ : ℤ) := by
  unfold Int.directCrtSum
  have hterm : ∀ ℓ : Fin L,
      ((-(Int.rnsCofactor m ℓ : ℤ) * (Int.rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ)) *
          (Int.rnsCofactor m ℓ : ℤ) =
        (Int.rnsProd m : ℤ) - (Int.rnsCofactor m ℓ : ℤ) := fun ℓ ↦ by
    have h1 : -(Int.rnsCofactor m ℓ : ℤ) * (Int.rnsInvCofactor m ℓ : ℤ) ≡ -1 [ZMOD m ℓ] := by
      simpa [neg_mul] using (Int.mul_rnsInvCofactor_modEq hm hcop ℓ).neg
    have hmod := h1.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩ : (-1 : ℤ) ≡ m ℓ - 1 [ZMOD m ℓ])
    have hm_pos : (0 : ℤ) < m ℓ := Int.natCast_pos.mpr (hm ℓ)
    have hrem : (-(Int.rnsCofactor m ℓ : ℤ) * (Int.rnsInvCofactor m ℓ : ℤ)) % (m ℓ : ℤ) =
        (m ℓ : ℤ) - 1 := by rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
    have hprod : (m ℓ : ℤ) * (Int.rnsCofactor m ℓ : ℤ) = (Int.rnsProd m : ℤ) := by
      rw [mul_comm]; exact_mod_cast Int.rnsCofactor_mul m ℓ
    rw [hrem, sub_one_mul, hprod]
  simp_rw [hterm]
  simp [Finset.sum_sub_distrib]

private def int8WitnessModuli (ℓ : Fin 4) : ℕ :=
  match ℓ.1 with
  | 0 => 255
  | 1 => 254
  | 2 => 253
  | _ => 251

/-- Concrete 4-modulus INT8 (`m_ℓ ≤ 255`) witness demonstrating why `W` 32-bit digits without
headroom overflow when `Int.rnsProd m` is close to `(2 ^ 32) ^ W`: for `(255, 254, 253, 251)` and
`W = 1`, `Int.rnsProd m = 4113089310 < 2 ^ 32`, yet `Int.directCrtSum m u ≥ 2 ^ 32`. -/
theorem exists_int8_directCrtSum_ge_two_pow_32 :
    ∃ (m : Fin 4 → ℕ) (u : Fin 4 → ℤ),
      (∀ ℓ, 0 < m ℓ ∧ m ℓ ≤ 255) ∧
      Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)) ∧
      Int.rnsProd m < (2 ^ 32) ^ 1 ∧
      ((2 ^ 32) ^ 1 : ℤ) ≤ Int.directCrtSum m u := by
  have hm : ∀ ℓ, 0 < int8WitnessModuli ℓ ∧ int8WitnessModuli ℓ ≤ 255 := by
    intro ⟨k, hk⟩; interval_cases k <;> dsimp [int8WitnessModuli] <;> decide
  have hcop : Pairwise (fun i j ↦ Nat.Coprime (int8WitnessModuli i) (int8WitnessModuli j)) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    interval_cases i <;> interval_cases j <;>
      first | exact absurd rfl hij | (dsimp [int8WitnessModuli]; decide)
  have hprod : Int.rnsProd int8WitnessModuli = 4113089310 := by
    unfold Int.rnsProd; rw [Fin.prod_univ_four]; norm_num [int8WitnessModuli]
  refine ⟨int8WitnessModuli, fun ℓ ↦ -(Int.rnsCofactor int8WitnessModuli ℓ : ℤ),
    hm, hcop, by rw [hprod]; norm_num, ?_⟩
  rw [directCrtSum_neg_rnsCofactor (fun ℓ ↦ (hm ℓ).1) hcop, hprod, Fin.sum_univ_four]
  have hc : ∀ ℓ : Fin 4, (Int.rnsCofactor int8WitnessModuli ℓ : ℤ) ≤ 16386810 := fun ℓ ↦ by
    have hmul : (Int.rnsCofactor int8WitnessModuli ℓ : ℤ) * (int8WitnessModuli ℓ : ℤ) =
        4113089310 := by exact_mod_cast (Int.rnsCofactor_mul int8WitnessModuli ℓ).trans hprod
    have hm251 : (251 : ℤ) ≤ int8WitnessModuli ℓ := by
      rcases ℓ with ⟨k, hk⟩; interval_cases k <;> norm_num [int8WitnessModuli]
    nlinarith [Int.natCast_nonneg (Int.rnsCofactor int8WitnessModuli ℓ)]
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  push_cast
  linarith [show (4 : ℤ) * 4113089310 = 16452357240 by norm_num,
    show ((2 ^ 32) ^ 1 : ℤ) = 4294967296 by norm_num]

end DigitReductionAndBatchedCrt

/-! ### 4. Per-bit throughput economics and asymptotic GEMM scaling -/

section CostAndAsymptotics

/-- Idealized GEMM execution time `L / R` for `L` independent GEMMs at engine throughput `R`. -/
noncomputable def gemmTime (L R : ℝ) : ℝ := L / R

theorem gemmTime_def (L R : ℝ) : gemmTime L R = L / R := by rfl

/-- Per-bit throughput ratio identity: for any required bit-width `W > 0`, bits per modulus
`b₁, b₂ > 0`, and GEMM throughputs `R₁, R₂ > 0`, the time ratio reduces to the inverse ratio of
per-bit throughputs `(b₂ * R₂) / (b₁ * R₁)`. -/
theorem gemmTime_ratio {W b₁ R₁ b₂ R₂ : ℝ} (hW : 0 < W)
    (hb₁ : 0 < b₁) (hR₁ : 0 < R₁) (hb₂ : 0 < b₂) (hR₂ : 0 < R₂) :
    gemmTime (W / b₁) R₁ / gemmTime (W / b₂) R₂ = (b₂ * R₂) / (b₁ * R₁) := by
  rw [gemmTime_def, gemmTime_def]
  have hW' := hW.ne'; have hb₁' := hb₁.ne'; have hR₁' := hR₁.ne'
  have hb₂' := hb₂.ne'; have hR₂' := hR₂.ne'
  field_simp

/-- Concrete GB10 per-bit throughput advantage of INT8 (`7.97` bits at `6.5` Top/s) over
binary64 DGEMM (`21.5` bits at `0.33` TFlop/s): `(7.97 * 6.5) / (21.5 * 0.33)` lies in
`(7.3, 7.31)` and equals `gemmTime (W / 21.5) 0.33 / gemmTime (W / 7.97) 6.5` for every `W > 0`. -/
theorem gb10_per_bit_ratio_bounds :
    7.3 < (7.97 * 6.5 : ℝ) / (21.5 * 0.33) ∧
      (7.97 * 6.5 : ℝ) / (21.5 * 0.33) < 7.31 ∧
      ∀ W : ℝ, 0 < W →
        gemmTime (W / 21.5) 0.33 / gemmTime (W / 7.97) 6.5 =
          (7.97 * 6.5 : ℝ) / (21.5 * 0.33) :=
  ⟨by norm_num, by norm_num, fun _ hW ↦
    gemmTime_ratio hW (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Ceiling modulus count `⌈(2 * (p + g + ⌈log₂ K⌉) + ⌈log₂ K⌉ + 2) / b⌉₊` required by Ozaki
Scheme II at precision `p`, guard bits `g`, inner dimension `K`, and `b` bits per modulus. -/
noncomputable def ozakiIIModulusCount (b : ℝ) (g K p : ℕ) : ℕ :=
  ⌈((2 * (p + g + Nat.clog 2 K) + Nat.clog 2 K + 2 : ℕ) : ℝ) / b⌉₊

theorem ozakiIIModulusCount_def (b : ℝ) (g K p : ℕ) :
    ozakiIIModulusCount b g K p =
      ⌈((2 * (p + g + Nat.clog 2 K) + Nat.clog 2 K + 2 : ℕ) : ℝ) / b⌉₊ := by rfl

/-- Ceiling slice count `⌈(p + c) / bSlice⌉₊` in Ozaki Scheme I at precision `p`, bit-overhead
`c`, and `bSlice` bits per slice. -/
noncomputable def ozakiISliceCount (bSlice : ℝ) (c p : ℕ) : ℕ :=
  ⌈((p + c : ℕ) : ℝ) / bSlice⌉₊

theorem ozakiISliceCount_def (bSlice : ℝ) (c p : ℕ) :
    ozakiISliceCount bSlice c p = ⌈((p + c : ℕ) : ℝ) / bSlice⌉₊ := by rfl

/-- Exact reproduction of the `p = 1024, K = 4096` GEMM count comparison: Ozaki II / binary64
(`g = 16`, `b = 21.5`) uses `99` DGEMMs, whereas Ozaki I (`53` slices) uses `1431` DGEMMs. -/
theorem ozaki_gemm_counts_p1024_k4096 :
    ozakiIIModulusCount 21.5 16 4096 1024 = 99 ∧
      ozakiISliceCount 19.5 0 1024 = 53 ∧
      ozakiIGemmCount 53 = 1431 := by
  have hclog : Nat.clog 2 4096 = 12 := by
    rw [show (4096 : ℕ) = 2 ^ 12 by norm_num]; exact Nat.clog_pow 2 12 (by decide)
  refine ⟨?_, ?_, ozakiIGemmCount_53⟩
  · rw [ozakiIIModulusCount_def, hclog, Nat.ceil_eq_iff (by decide)]; norm_num
  · rw [ozakiISliceCount_def, Nat.ceil_eq_iff (by decide)]; norm_num

/-- Ozaki Scheme II modulus count grows linearly as `Θ(p)` (`Filter.atTop`) for any fixed bits
per modulus `b > 0`, guard bits `g`, and inner dimension `K`. -/
theorem isTheta_ozakiIIModulusCount {b : ℝ} (hb : 0 < b) (g K : ℕ) :
    (fun p : ℕ ↦ (ozakiIIModulusCount b g K p : ℝ)) =Θ[atTop] (fun p : ℕ ↦ (p : ℝ)) := by
  let C₀ : ℕ := 2 * g + 3 * Nat.clog 2 K + 2
  have hnum : ∀ p : ℕ,
      ((2 * (p + g + Nat.clog 2 K) + Nat.clog 2 K + 2 : ℕ) : ℝ) = 2 * (p : ℝ) + (C₀ : ℝ) := by
    intro p; dsimp [C₀]; push_cast; ring
  refine ⟨isBigO_iff.mpr ⟨(2 + (C₀ : ℝ)) / b + 1, ?_⟩, isBigO_iff.mpr ⟨b / 2, ?_⟩⟩
  · refine eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hnonneg : 0 ≤ (2 * (p : ℝ) + (C₀ : ℝ)) / b := by positivity
    have hceil : (ozakiIIModulusCount b g K p : ℝ) < (2 * (p : ℝ) + (C₀ : ℝ)) / b + 1 := by
      rw [ozakiIIModulusCount_def, ← hnum p]
      exact Nat.ceil_lt_add_one (by rw [hnum p]; exact hnonneg)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsub : (C₀ : ℝ) / b ≤ ((C₀ : ℝ) / b) * (p : ℝ) :=
      le_mul_of_one_le_right (by positivity) hp1
    have hlin : (2 * (p : ℝ) + (C₀ : ℝ)) / b + 1 ≤ ((2 + (C₀ : ℝ)) / b + 1) * (p : ℝ) := by
      linarith [show (2 * (p : ℝ) + (C₀ : ℝ)) / b = (2 / b) * (p : ℝ) + (C₀ : ℝ) / b by ring,
        show ((2 + (C₀ : ℝ)) / b + 1) * (p : ℝ) =
          (2 / b) * (p : ℝ) + ((C₀ : ℝ) / b) * (p : ℝ) + (p : ℝ) by ring]
    exact hceil.le.trans hlin
  · refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hC0 : (0 : ℝ) ≤ (C₀ : ℝ) := Nat.cast_nonneg C₀
    have hle : (2 * (p : ℝ)) / b ≤ (ozakiIIModulusCount b g K p : ℝ) :=
      le_trans (b := (2 * (p : ℝ) + (C₀ : ℝ)) / b)
        (div_le_div_of_nonneg_right (by linarith) hb.le)
        (by rw [ozakiIIModulusCount_def, ← hnum p]; exact Nat.le_ceil _)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ b / 2 by positivity)
    have hb' := hb.ne'
    have hsimp : b / 2 * (2 * (p : ℝ) / b) = (p : ℝ) := by field_simp
    linarith

/-- Linear `O(p)` modulus count bound for Ozaki Scheme II as `p → ∞`. -/
theorem isBigO_ozakiIIModulusCount {b : ℝ} (hb : 0 < b) (g K : ℕ) :
    (fun p : ℕ ↦ (ozakiIIModulusCount b g K p : ℝ)) =O[atTop] (fun p : ℕ ↦ (p : ℝ)) :=
  (isTheta_ozakiIIModulusCount hb g K).isBigO

/-- Integer-bit specialization (`b ≥ 2`):
`⌈(2 * (p + g + ⌈log₂ K⌉) + ⌈log₂ K⌉ + 2) / b⌉₊ = Θ(p)`. -/
theorem isTheta_ozakiIIModulusCount_nat {b : ℕ} (hb : 2 ≤ b) (g K : ℕ) :
    (fun p : ℕ ↦ (ozakiIIModulusCount (b : ℝ) g K p : ℝ)) =Θ[atTop] (fun p : ℕ ↦ (p : ℝ)) :=
  isTheta_ozakiIIModulusCount (by exact_mod_cast (by omega : 0 < b)) g K

/-- Hybrid one-limb/two-limb Karatsuba AMX-INT8 GEMM count `ozakiIIAmxGemmCount` also scales
linearly as `Θ(p)` (`Filter.atTop`) for any one-limb capacity `oneLimbCap` and `b > 0`. -/
theorem isTheta_ozakiIIAmxGemmCount (oneLimbCap : ℕ) {b : ℝ} (hb : 0 < b) (g K : ℕ) :
    (fun p : ℕ ↦ (ozakiIIAmxGemmCount oneLimbCap (ozakiIIModulusCount b g K p) : ℝ)) =Θ[atTop]
      (fun p : ℕ ↦ (p : ℝ)) := by
  have hL : (fun p : ℕ ↦
      (ozakiIIAmxGemmCount oneLimbCap (ozakiIIModulusCount b g K p) : ℝ)) =Θ[atTop]
      (fun p : ℕ ↦ (ozakiIIModulusCount b g K p : ℝ)) := by
    refine ⟨isBigO_iff.mpr ⟨3, Eventually.of_forall fun p ↦ ?_⟩,
      isBigO_iff.mpr ⟨1, Eventually.of_forall fun p ↦ ?_⟩⟩
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ozakiIIAmxGemmCount_bounds oneLimbCap (ozakiIIModulusCount b g K p)).2
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
        one_mul]
      exact_mod_cast (ozakiIIAmxGemmCount_bounds oneLimbCap (ozakiIIModulusCount b g K p)).1
  exact hL.trans (isTheta_ozakiIIModulusCount hb g K)

/-- Ozaki Scheme I GEMM count with triangular truncation grows quadratically as `Θ(p ^ 2)`
(`Filter.atTop`) for any fixed slice bit-width `bSlice > 0` and bit-overhead `c : ℕ`. -/
theorem isTheta_ozakiIGemmCount {bSlice : ℝ} (hb : 0 < bSlice) (c : ℕ) :
    (fun p : ℕ ↦ (ozakiIGemmCount (ozakiISliceCount bSlice c p) : ℝ)) =Θ[atTop]
      (fun p : ℕ ↦ (p : ℝ) ^ 2) := by
  let s : ℕ → ℕ := ozakiISliceCount bSlice c
  have hgemm : ∀ p : ℕ, (ozakiIGemmCount (s p) : ℝ) = ((s p : ℝ) * ((s p : ℝ) + 1)) / 2 := by
    intro p
    have h2 : (2 : ℝ) * (ozakiIGemmCount (s p) : ℝ) = (s p : ℝ) * ((s p : ℝ) + 1) := by
      exact_mod_cast two_mul_ozakiIGemmCount (s p)
    linarith
  let M : ℝ := (1 + (c : ℝ)) / bSlice + 1
  refine ⟨isBigO_iff.mpr ⟨M * (M + 1) / 2, ?_⟩, isBigO_iff.mpr ⟨2 * bSlice ^ 2, ?_⟩⟩
  · refine eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hs_lt : (s p : ℝ) < ((p : ℝ) + (c : ℝ)) / bSlice + 1 := by
      dsimp [s]; rw [ozakiISliceCount_def, Nat.cast_add]; exact Nat.ceil_lt_add_one (by positivity)
    have hs_le : (s p : ℝ) ≤ M * (p : ℝ) := by
      have hc_le : (c : ℝ) / bSlice ≤ ((c : ℝ) / bSlice) * (p : ℝ) :=
        le_mul_of_one_le_right (by positivity) hp1
      linarith [show ((p : ℝ) + (c : ℝ)) / bSlice + 1 =
          (1 / bSlice) * (p : ℝ) + (c : ℝ) / bSlice + 1 by ring,
        show M * (p : ℝ) = (1 / bSlice) * (p : ℝ) + ((c : ℝ) / bSlice) * (p : ℝ) + (p : ℝ) by
          dsimp [M]; ring]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), hgemm p]
    have hmul : (s p : ℝ) * ((s p : ℝ) + 1) ≤ (M * (p : ℝ)) * ((M + 1) * (p : ℝ)) :=
      mul_le_mul hs_le (by linarith) (by positivity) (by positivity)
    linarith [show (M * (p : ℝ)) * ((M + 1) * (p : ℝ)) = M * (M + 1) * (p : ℝ) ^ 2 by ring]
  · refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), hgemm p]
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hs_ge : (p : ℝ) / bSlice ≤ (s p : ℝ) :=
      le_trans (b := ((p : ℝ) + (c : ℝ)) / bSlice)
        (div_le_div_of_nonneg_right (by linarith) hb.le)
        (by dsimp [s]; rw [ozakiISliceCount_def, Nat.cast_add]; exact Nat.le_ceil _)
    have hs0 : (0 : ℝ) ≤ (s p : ℝ) := Nat.cast_nonneg (s p)
    have hsq : ((p : ℝ) / bSlice) ^ 2 ≤ (s p : ℝ) * ((s p : ℝ) + 1) :=
      (pow_le_pow_left₀ (by positivity) hs_ge 2).trans (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ bSlice ^ 2 by positivity)
    have hb' := hb.ne'
    have hsimp : bSlice ^ 2 * ((p : ℝ) / bSlice) ^ 2 = (p : ℝ) ^ 2 := by field_simp
    linarith

/-- Integer slice-width specialization (`bSlice ≥ 2`):
`ozakiIGemmCount ⌈(p + c) / bSlice⌉₊ = Θ(p ^ 2)`. -/
theorem isTheta_ozakiIGemmCount_nat {bSlice : ℕ} (hb : 2 ≤ bSlice) (c : ℕ) :
    (fun p : ℕ ↦ (ozakiIGemmCount (ozakiISliceCount (bSlice : ℝ) c p) : ℝ)) =Θ[atTop]
      (fun p : ℕ ↦ ((p ^ 2 : ℕ) : ℝ)) := by
  simpa only [Nat.cast_pow] using
    isTheta_ozakiIGemmCount (by exact_mod_cast (by omega : 0 < bSlice)) c

end CostAndAsymptotics

end Papers.arxiv_2609_27831
