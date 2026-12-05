module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, "Variational and Majorization Principles in Lattice Reduction", arXiv:2604.27801,
   https://arxiv.org/abs/2604.27801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.Potential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gram–Schmidt Log-Norm Profile, Lovász Swaps, and Deep Insertions

This module formalizes Section 3.1–3.3 and Remark 4 (Eq. (13)) of
Javier Blanco-Romero and Florina Almenares Mendoza, *Variational and Majorization Principles in
Lattice Reduction* (`arXiv:2604.27801`), directly on top of Mathlib's
`InnerProductSpace.gramSchmidt` and CslibFrontier's `Cslib.Algorithms.LatticeReduction`
(`gramSchmidtCoeff`, `ExchangeCondAt`, `IsReduced`, `IsSwapStep`, `gramPrefixDet`, `potential`).

## Main definitions

* `Papers.arxiv_2604_27801.gsoNormSq`, `gsoLogNorm`: squared GSO norms `r_i = ‖b*_i‖²` and GSO
  log-norm profile `p_i = log ‖b*_i‖` (Section 3.1, Definition 1).
* `Papers.arxiv_2604_27801.lllPotential`, `basisPot`: the LLL potential `Φ = ∑ (d - i + 1) p_i`
  and multiplicative basis potential `Pot(B) = ∏ r_i^{d - i + 1}` (Section 3.1).
* `Papers.arxiv_2604_27801.worstCaseLogGap`: worst-case adjacent log-gap
  `c_δ = (1 / 2) log ((δ - 1 / 4)⁻¹)` (Section 3.2, Eq. (5)).
* `Papers.arxiv_2604_27801.projTail`, `projTailNormSq`: orthogonal projection `π_ℓ(b_k)` onto the
  complement of `span(b_1, ..., b_{ℓ-1})` and its squared norm `P_ℓ` (Section 3.3).
* `Papers.arxiv_2604_27801.IsGenLovaszAdmissible`: generalized Lovász condition `P_j < δ r_j`
  (Section 3.3, Definition 2).
* `Papers.arxiv_2604_27801.deepInsertPerm`, `deepInsertBasis`: deep insertion moving `b_k` to
  position `j ≤ k` and shifting positions `j, ..., k - 1` right by one (Section 3.3).

## Main results

* `sum_gsoLogNorm_eq_half_log_det_gram`, `sum_gsoLogNorm_eq_log_abs_det`: log-determinant identity
  `∑ p_i = log |det B|` (Eq. (1)) and invariance under basis permutations.
* `gsoNormSq_swap_left`, `gsoNormSq_swap_right`, `gsoNormSq_swap_of_ne`: exact GSO swap update
  formulas (Eq. (3)).
* `IsReduced.gsoLogNorm_sub_le_worstCaseLogGap`, `not_exchangeCondAt_of_worstCaseLogGap_lt`:
  worst-case adjacent gap characterization (Eqs. (4)–(5)).
* `projTailNormSq_self`, `projTailNormSq_succ`, `isGenLovaszAdmissible_adj_iff`: backward
  projection recursion and equivalence with the ordinary Lovász condition at `j = k - 1`
  (Definition 2).
* `gsoNormSq_deepInsert_at`, `gsoNormSq_deepInsert_mid`, `ssgg_deepInsert_drop_eq_sum`:
  exact Yamaguchi–Yasuda post-insertion GSO norms and the SS-GG incremental score identity
  (Remark 4, Eq. (13)).
-/

public section

open Finset InnerProductSpace Cslib.Algorithms.LatticeReduction

namespace Papers.arxiv_2604_27801

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-! ### GSO squared norms, log-norm profile, and log-determinant (Section 3.1, Definition 1) -/

section Profile

/-- Squared Gram–Schmidt norm `r_i = ‖b*_i‖²` of the `i`-th basis vector (Definition 1). -/
noncomputable def gsoNormSq (b : Fin d → E) (i : Fin d) : ℝ :=
  ‖gramSchmidt ℝ b i‖ ^ 2

/-- Formula for `gsoNormSq b i` in terms of `‖gramSchmidt ℝ b i‖ ^ 2`. -/
theorem gsoNormSq_eq_norm_sq (b : Fin d → E) (i : Fin d) :
    gsoNormSq b i = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  rw [gsoNormSq]

/-- Gram–Schmidt log-norm profile `p_i = log ‖b*_i‖` (Definition 1). -/
noncomputable def gsoLogNorm (b : Fin d → E) (i : Fin d) : ℝ :=
  Real.log ‖gramSchmidt ℝ b i‖

/-- Every Gram–Schmidt vector of a linearly independent family has positive norm. -/
theorem norm_gramSchmidt_pos {b : Fin d → E} (hb : LinearIndependent ℝ b) (i : Fin d) :
    0 < ‖gramSchmidt ℝ b i‖ :=
  norm_pos_iff.2 (gramSchmidt_ne_zero i hb)

/-- Every squared Gram–Schmidt norm of a linearly independent family is positive. -/
theorem gsoNormSq_pos {b : Fin d → E} (hb : LinearIndependent ℝ b) (i : Fin d) :
    0 < gsoNormSq b i :=
  pow_pos (norm_gramSchmidt_pos hb i) 2

/-- Relation `p_i = (1 / 2) log r_i` between log-norm and squared norm. -/
theorem gsoLogNorm_eq_half_log_gsoNormSq (b : Fin d → E) (i : Fin d) :
    gsoLogNorm b i = (1 / 2) * Real.log (gsoNormSq b i) := by
  simp only [gsoLogNorm, gsoNormSq, Real.log_pow, Nat.cast_ofNat]
  ring

/-- Relation `r_i = exp (2 p_i)` for linearly independent families (Definition 1). -/
theorem exp_two_mul_gsoLogNorm {b : Fin d → E} (hb : LinearIndependent ℝ b) (i : Fin d) :
    Real.exp (2 * gsoLogNorm b i) = gsoNormSq b i := by
  rw [gsoLogNorm_eq_half_log_gsoNormSq]
  have h2 : 2 * ((1 / 2 : ℝ) * Real.log (gsoNormSq b i)) = Real.log (gsoNormSq b i) := by ring
  rw [h2, Real.exp_log (gsoNormSq_pos hb i)]

/-- Order equivalence between `gsoLogNorm` and `gsoNormSq` for linearly independent families. -/
theorem gsoLogNorm_lt_iff {b₁ b₂ : Fin d → E} (hb₁ : LinearIndependent ℝ b₁)
    (hb₂ : LinearIndependent ℝ b₂) (i j : Fin d) :
    gsoLogNorm b₁ i < gsoLogNorm b₂ j ↔ gsoNormSq b₁ i < gsoNormSq b₂ j := by
  rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq]
  constructor
  · intro h
    have hlog : Real.log (gsoNormSq b₁ i) < Real.log (gsoNormSq b₂ j) := by linarith
    exact (Real.log_lt_log_iff (gsoNormSq_pos hb₁ i) (gsoNormSq_pos hb₂ j)).1 hlog
  · intro h
    have hlog := Real.log_lt_log (gsoNormSq_pos hb₁ i) h
    linarith

/-- **Eq. (1) (Gram-determinant form)**: `∑ i, p_i = (1 / 2) log (det (gram b))`. -/
theorem sum_gsoLogNorm_eq_half_log_det_gram {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    ∑ i, gsoLogNorm b i = (1 / 2) * Real.log (Matrix.gram ℝ b).det := by
  rw [det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hne : ∀ i ∈ (univ : Finset (Fin d)), ‖gramSchmidt ℝ b i‖ ^ 2 ≠ 0 :=
    fun i _ ↦ (gsoNormSq_pos hb i).ne'
  rw [Real.log_prod hne]
  have hterm : ∀ i : Fin d, Real.log (‖gramSchmidt ℝ b i‖ ^ 2) = 2 * gsoLogNorm b i := by
    intro i
    simp [gsoLogNorm, Real.log_pow]
  simp_rw [hterm, ← mul_sum]
  ring

/-- Permuting the vectors of a linearly independent basis preserves the log-norm sum `∑ p_i`. -/
theorem sum_gsoLogNorm_comp_perm {b : Fin d → E} (hb : LinearIndependent ℝ b)
    (σ : Equiv.Perm (Fin d)) :
    ∑ i, gsoLogNorm (b ∘ σ) i = ∑ i, gsoLogNorm b i := by
  rw [sum_gsoLogNorm_eq_half_log_det_gram (hb.comp _ σ.injective),
    sum_gsoLogNorm_eq_half_log_det_gram hb]
  congr 2
  have hgram : Matrix.gram ℝ (b ∘ σ) = (Matrix.gram ℝ b).submatrix σ σ := by
    ext i j
    simp [Matrix.gram_apply]
  rw [hgram, Matrix.det_submatrix_equiv_self]

/-- **Eq. (1) (Square basis matrix form)**: for a nonsingular real matrix `B` with rows
`b i = WithLp.toLp 2 (B i)` in `EuclideanSpace ℝ (Fin d)`, `∑ i, p_i = log |det B|`. -/
theorem sum_gsoLogNorm_eq_log_abs_det {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ∑ i, gsoLogNorm (fun j ↦ WithLp.toLp 2 (B j)) i = Real.log |B.det| := by
  let b : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (B j)
  have hgram : Matrix.gram ℝ b = B * B.transpose := by
    ext i j
    simp only [b, Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine sum_congr rfl fun k _ ↦ mul_comm _ _
  have hdet : (Matrix.gram ℝ b).det = |B.det| ^ 2 := by
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, sq_abs]
  have hli : LinearIndependent ℝ b := by
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ), hdet]
    exact pow_ne_zero 2 (abs_ne_zero.2 hB)
  rw [sum_gsoLogNorm_eq_half_log_det_gram hli, hdet, Real.log_pow, Nat.cast_ofNat]
  ring

/-- The LLL potential `Φ(p) = ∑_{i=1}^d (d - i + 1) p_i` in 0-based indexing (Section 3.1). -/
def lllPotential (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ((d - i.val : ℕ) : ℝ) * p i

/-- Formula for `lllPotential` as a weighted sum. -/
theorem lllPotential_eq_sum (p : Fin d → ℝ) :
    lllPotential p = ∑ i : Fin d, ((d - i.val : ℕ) : ℝ) * p i := by
  rw [lllPotential]

/-- The multiplicative basis potential `Pot(B) = ∏_{i=1}^d r_i^{d - i + 1}` (Section 2 & 5.2). -/
noncomputable def basisPot (b : Fin d → E) : ℝ :=
  ∏ i : Fin d, gsoNormSq b i ^ (d - i.val)

/-- `log (Pot B) = 2 Φ(p)` for any linearly independent basis `b` (Section 5.2, Corollary 3). -/
theorem log_basisPot_eq_two_mul_lllPotential {b : Fin d → E} (hb : LinearIndependent ℝ b) :
    Real.log (basisPot b) = 2 * lllPotential (gsoLogNorm b) := by
  unfold basisPot lllPotential
  have hne : ∀ i ∈ (univ : Finset (Fin d)), gsoNormSq b i ^ (d - i.val) ≠ 0 :=
    fun i _ ↦ pow_ne_zero _ (gsoNormSq_pos hb i).ne'
  rw [Real.log_prod hne]
  have hterm : ∀ i : Fin d,
      Real.log (gsoNormSq b i ^ (d - i.val)) = 2 * (((d - i.val : ℕ) : ℝ) * gsoLogNorm b i) := by
    intro i
    rw [Real.log_pow, gsoLogNorm_eq_half_log_gsoNormSq]
    ring
  simp_rw [hterm, ← mul_sum]

/-- Bridge to CslibFrontier's `potential`: `basisPot b = potential b * (Matrix.gram ℝ b).det`. -/
theorem basisPot_eq_potential_mul_det_gram (b : Fin d → E) :
    basisPot b = potential b * (Matrix.gram ℝ b).det := by
  have hpot : potential b * (Matrix.gram ℝ b).det =
      ∏ k ∈ range (d + 1), gramPrefixDet b k := by
    rw [prod_range_succ, ← potential, gramPrefixDet_eq_det b le_rfl]
    congr 2
  rw [hpot]
  unfold basisPot gramPrefixDet gsoNormSq
  have hswap : ∏ k ∈ range (d + 1),
        ∏ j ∈ univ.filter (fun j : Fin d ↦ (j : ℕ) < k), ‖gramSchmidt ℝ b j‖ ^ 2 =
      ∏ j : Fin d, ∏ k ∈ (range (d + 1)).filter (fun k ↦ (j : ℕ) < k), ‖gramSchmidt ℝ b j‖ ^ 2 := by
    simp_rw [prod_filter]
    exact prod_comm
  rw [hswap]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [prod_const]
  congr 1
  have hcard : ((range (d + 1)).filter (fun k ↦ (j : ℕ) < k)).card = d - j.val := by
    have hset : (range (d + 1)).filter (fun k ↦ (j : ℕ) < k) = Ico (j.val + 1) (d + 1) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
    omega
  exact hcard.symm

end Profile

/-! ### Lovász swaps and exact GSO norm updates (Section 3.2, Eqs. (2)–(5)) -/

section LovaszSwap

/-- Equivalence between failure of CslibFrontier's `ExchangeCondAt` and the paper's Lovász
violation `r_j < (δ - μ_{j,i}²) r_i` (Eq. (2)). -/
theorem not_exchangeCondAt_iff_gsoNormSq_lt {δ : ℝ} {b : Fin d → E} {i j : Fin d} (hij : i < j) :
    ¬ ExchangeCondAt δ b i j ↔
      gsoNormSq b j < (δ - gramSchmidtCoeff ℝ b j i ^ 2) * gsoNormSq b i := by
  unfold ExchangeCondAt gsoNormSq
  rw [norm_sq_gramSchmidt_add_smul b hij, not_le]
  constructor <;> intro h <;> linarith

/-- Swapping adjacent vectors `b_i` and `b_{i+1}` leaves every Gram–Schmidt vector at index
`m > i + 1` unchanged. -/
theorem gramSchmidt_swap_of_gt {b : Fin d → E} {i j m : Fin d} (hij : (j : ℕ) = i + 1)
    (hjm : j < m) : gramSchmidt ℝ (b ∘ Equiv.swap i j) m = gramSchmidt ℝ b m := by
  have him : i < m := (Fin.lt_def.2 (by omega)).trans hjm
  have himg : (b ∘ Equiv.swap i j) '' Set.Iio m = b '' Set.Iio m := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    constructor
    · rintro ⟨l, hlm, rfl⟩
      refine ⟨Equiv.swap i j l, ?_, rfl⟩
      rcases eq_or_ne l i with rfl | hli
      · simpa using hjm
      rcases eq_or_ne l j with rfl | hlj
      · simpa using him
      · rwa [Equiv.swap_apply_of_ne_of_ne hli hlj]
    · rintro ⟨l, hlm, rfl⟩
      refine ⟨Equiv.swap i j l, ?_, by simp⟩
      rcases eq_or_ne l i with rfl | hli
      · simpa using hjm
      rcases eq_or_ne l j with rfl | hlj
      · simpa using him
      · rwa [Equiv.swap_apply_of_ne_of_ne hli hlj]
  have hbm : (b ∘ Equiv.swap i j) m = b m := by
    simp [Equiv.swap_apply_of_ne_of_ne him.ne' hjm.ne']
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [← himg, ← hbm]
    exact gramSchmidt_sub_mem_span_Iio ℝ (b ∘ Equiv.swap i j) m
  · rw [← himg]
    exact gramSchmidt_mem_orthogonal_span_Iio ℝ (b ∘ Equiv.swap i j) m

/-- **Eq. (3a)**: after swapping adjacent vectors `b_i` and `b_j` (`j = i + 1`),
`r'_i = r_j + μ_{j,i}² r_i`. -/
theorem gsoNormSq_swap_left (b : Fin d → E) {i j : Fin d} (hij : (j : ℕ) = i + 1) :
    gsoNormSq (b ∘ Equiv.swap i j) i =
      gsoNormSq b j + gramSchmidtCoeff ℝ b j i ^ 2 * gsoNormSq b i := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  unfold gsoNormSq
  rw [gramSchmidt_swap_self b hij, norm_sq_gramSchmidt_add_smul b hlt]

/-- Product conservation `r'_i * r'_j = r_i * r_j` under an adjacent swap (Section 3.2). -/
theorem gsoNormSq_swap_prod {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d}
    (hij : (j : ℕ) = i + 1) :
    gsoNormSq (b ∘ Equiv.swap i j) i * gsoNormSq (b ∘ Equiv.swap i j) j =
      gsoNormSq b i * gsoNormSq b j := by
  have hdet : gramPrefixDet (b ∘ Equiv.swap i j) (j + 1) = gramPrefixDet b (j + 1) :=
    gramPrefixDet_swap_of_lt hij (Nat.lt_succ_self j) j.isLt
  have hle : gramPrefixDet (b ∘ Equiv.swap i j) i = gramPrefixDet b i :=
    gramPrefixDet_swap_of_le hij le_rfl
  rw [gramPrefixDet_succ, gramPrefixDet_succ, hij, gramPrefixDet_succ, gramPrefixDet_succ,
    hle, mul_assoc, mul_assoc] at hdet
  exact mul_left_cancel₀ (gramPrefixDet_pos hb i).ne' hdet

/-- **Eq. (3b)**: after swapping adjacent vectors `b_i` and `b_j` (`j = i + 1`),
`r'_j = r_i * r_j / r'_i`. -/
theorem gsoNormSq_swap_right {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d}
    (hij : (j : ℕ) = i + 1) :
    gsoNormSq (b ∘ Equiv.swap i j) j =
      gsoNormSq b i * gsoNormSq b j / gsoNormSq (b ∘ Equiv.swap i j) i := by
  have hpos : 0 < gsoNormSq (b ∘ Equiv.swap i j) i :=
    gsoNormSq_pos (hb.comp _ (Equiv.swap i j).injective) i
  rw [eq_div_iff hpos.ne', mul_comm]
  exact gsoNormSq_swap_prod hb hij

/-- All GSO squared norms outside `{i, j}` are unchanged by an adjacent swap. -/
theorem gsoNormSq_swap_of_ne (b : Fin d → E) {i j m : Fin d} (hij : (j : ℕ) = i + 1)
    (hmi : m ≠ i) (hmj : m ≠ j) :
    gsoNormSq (b ∘ Equiv.swap i j) m = gsoNormSq b m := by
  rcases lt_or_gt_of_ne hmi with hlt | hgt
  · simp [gsoNormSq, gramSchmidt_swap_of_lt hij hlt]
  · have hjm : j < m := by
      have : i.val < m.val := hgt
      have : m.val ≠ j.val := fun h ↦ hmj (Fin.ext h)
      exact Fin.lt_def.2 (by omega)
    simp [gsoNormSq, gramSchmidt_swap_of_gt hij hjm]

/-- All GSO log-norms outside `{i, j}` are unchanged by an adjacent swap. -/
theorem gsoLogNorm_swap_of_ne (b : Fin d → E) {i j m : Fin d} (hij : (j : ℕ) = i + 1)
    (hmi : m ≠ i) (hmj : m ≠ j) :
    gsoLogNorm (b ∘ Equiv.swap i j) m = gsoLogNorm b m := by
  rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq,
    gsoNormSq_swap_of_ne b hij hmi hmj]

/-- Local log-sum conservation `p'_i + p'_j = p_i + p_j` under an adjacent swap (Section 3.2). -/
theorem gsoLogNorm_swap_sum_pair {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d}
    (hij : (j : ℕ) = i + 1) :
    gsoLogNorm (b ∘ Equiv.swap i j) i + gsoLogNorm (b ∘ Equiv.swap i j) j =
      gsoLogNorm b i + gsoLogNorm b j := by
  have hb' : LinearIndependent ℝ (b ∘ Equiv.swap i j) := hb.comp _ (Equiv.swap i j).injective
  rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq,
    gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq, ← mul_add, ← mul_add,
    ← Real.log_mul (gsoNormSq_pos hb' i).ne' (gsoNormSq_pos hb' j).ne',
    ← Real.log_mul (gsoNormSq_pos hb i).ne' (gsoNormSq_pos hb j).ne',
    gsoNormSq_swap_prod hb hij]

/-- A degenerate adjacent swap (`μ_{j,i} = 0`) acts as a pure transposition of the GSO log-norm
profile (Section 4, Proposition 2). -/
theorem gsoLogNorm_swap_of_coeff_eq_zero {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d}
    (hij : (j : ℕ) = i + 1) (hμ : gramSchmidtCoeff ℝ b j i = 0) :
    gsoLogNorm (b ∘ Equiv.swap i j) = gsoLogNorm b ∘ Equiv.swap i j := by
  ext m
  rcases eq_or_ne m i with rfl | hmi
  · simp only [Function.comp_apply, Equiv.swap_apply_left]
    rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq,
      gsoNormSq_swap_left b hij, hμ]
    simp
  rcases eq_or_ne m j with rfl | hmj
  · simp only [Function.comp_apply, Equiv.swap_apply_right]
    have hleft : gsoNormSq (b ∘ Equiv.swap i m) i = gsoNormSq b m := by
      rw [gsoNormSq_swap_left b hij, hμ]; simp
    rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq,
      gsoNormSq_swap_right hb hij, hleft, mul_div_cancel_right₀ _ (gsoNormSq_pos hb m).ne']
  · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj]
    exact gsoLogNorm_swap_of_ne b hij hmi hmj

/-- The LLL potential `Φ` strictly decreases at every Lovász swap with `δ ≤ 1` (Section 3.1). -/
theorem lllPotential_swap_lt {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {i j : Fin d} (hij : (j : ℕ) = i + 1) (hviol : ¬ ExchangeCondAt δ b i j) :
    lllPotential (gsoLogNorm (b ∘ Equiv.swap i j)) < lllPotential (gsoLogNorm b) := by
  have hb' : LinearIndependent ℝ (b ∘ Equiv.swap i j) := hb.comp _ (Equiv.swap i j).injective
  have hlt_ij : i < j := Fin.lt_def.2 (by omega)
  have hne : i ≠ j := hlt_ij.ne
  have hr'_lt : gsoNormSq (b ∘ Equiv.swap i j) i < gsoNormSq b i := by
    have hv := (not_exchangeCondAt_iff_gsoNormSq_lt hlt_ij).1 hviol
    rw [gsoNormSq_swap_left b hij]
    nlinarith [gsoNormSq_pos hb i]
  have hp'_lt : gsoLogNorm (b ∘ Equiv.swap i j) i < gsoLogNorm b i :=
    (gsoLogNorm_lt_iff hb' hb i i).2 hr'_lt
  have hdiff : lllPotential (gsoLogNorm (b ∘ Equiv.swap i j)) - lllPotential (gsoLogNorm b) =
      gsoLogNorm (b ∘ Equiv.swap i j) i - gsoLogNorm b i := by
    unfold lllPotential
    rw [← sum_sub_distrib]
    have hzero : ∀ m ∈ univ, m ∉ ({i, j} : Finset (Fin d)) →
        ((d - m.val : ℕ) : ℝ) * gsoLogNorm (b ∘ Equiv.swap i j) m -
          ((d - m.val : ℕ) : ℝ) * gsoLogNorm b m = 0 := by
      intro m _ hm
      simp only [mem_insert, mem_singleton, not_or] at hm
      rw [gsoLogNorm_swap_of_ne b hij hm.1 hm.2, sub_self]
    rw [← sum_subset (subset_univ ({i, j} : Finset (Fin d))) hzero, sum_pair hne]
    have hcoeff : ((d - i.val : ℕ) : ℝ) = ((d - j.val : ℕ) : ℝ) + 1 := by
      have : d - i.val = (d - j.val) + 1 := by omega
      exact_mod_cast this
    have hsum := gsoLogNorm_swap_sum_pair hb hij
    rw [hcoeff]
    linear_combination ((d - j.val : ℕ) : ℝ) * hsum
  linarith

/-- Worst-case adjacent log-gap `c_δ = (1 / 2) log ((δ - 1 / 4)⁻¹)` (Eq. (5)). -/
noncomputable def worstCaseLogGap (δ : ℝ) : ℝ :=
  (1 / 2) * Real.log ((δ - 1 / 4)⁻¹)

/-- Formula for `worstCaseLogGap δ`. -/
theorem worstCaseLogGap_eq_half_log (δ : ℝ) :
    worstCaseLogGap δ = (1 / 2) * Real.log ((δ - 1 / 4)⁻¹) := by
  rw [worstCaseLogGap]

/-- For `δ ∈ (1 / 4, 1]`, the worst-case log-gap `c_δ` is strictly positive (Eq. (5)). -/
theorem worstCaseLogGap_pos {δ : ℝ} (hδ1 : 1 / 4 < δ) (hδ2 : δ ≤ 1) :
    0 < worstCaseLogGap δ := by
  unfold worstCaseLogGap
  have hpos : 0 < δ - 1 / 4 := by linarith
  have hlt1 : δ - 1 / 4 < 1 := by linarith
  have hgt1 : 1 < (δ - 1 / 4)⁻¹ := (one_lt_inv₀ hpos).2 hlt1
  have hlog : 0 < Real.log ((δ - 1 / 4)⁻¹) := Real.log_pos hgt1
  linarith

/-- **Eq. (4)–(5)**: every size-reduced `δ`-LLL-reduced linearly independent basis satisfies
`p_{i-1} - p_i ≤ c_δ` at every adjacent pair. -/
theorem IsReduced.gsoLogNorm_sub_le_worstCaseLogGap {δ : ℝ} (hδ : 1 / 4 < δ)
    {b : Fin d → E} (hb : LinearIndependent ℝ b) (hred : IsReduced δ b)
    {i j : Fin d} (hij : (j : ℕ) = i + 1) :
    gsoLogNorm b i - gsoLogNorm b j ≤ worstCaseLogGap δ := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hstep : gsoNormSq b i ≤ 4 / (4 * δ - 1) * gsoNormSq b j :=
    norm_sq_gramSchmidt_le_of_exchangeCondAt hδ hlt (hred.sizeReduced j i hlt)
      (hred.exchange i j hij)
  have hpos : 0 < δ - 1 / 4 := by linarith
  have h4 : (4 : ℝ) / (4 * δ - 1) = (δ - 1 / 4)⁻¹ := by field_simp
  rw [h4] at hstep
  have hri : 0 < gsoNormSq b i := gsoNormSq_pos hb i
  have hrj : 0 < gsoNormSq b j := gsoNormSq_pos hb j
  have hlog := Real.log_le_log hri hstep
  rw [Real.log_mul (inv_ne_zero hpos.ne') hrj.ne'] at hlog
  rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq, worstCaseLogGap]
  linarith

/-- Converse worst-case boundary (Section 3.2): any adjacent gap `p_i - p_j > c_δ` violates the
Lovász condition for every size-reduced coefficient `|μ_{j,i}| ≤ 1 / 2`. -/
theorem not_exchangeCondAt_of_worstCaseLogGap_lt {δ : ℝ} (hδ : 1 / 4 < δ)
    {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d} (hij : i < j)
    (hsize : |gramSchmidtCoeff ℝ b j i| ≤ 1 / 2)
    (hgap : worstCaseLogGap δ < gsoLogNorm b i - gsoLogNorm b j) :
    ¬ ExchangeCondAt δ b i j := by
  intro hex
  have hstep : gsoNormSq b i ≤ 4 / (4 * δ - 1) * gsoNormSq b j :=
    norm_sq_gramSchmidt_le_of_exchangeCondAt hδ hij hsize hex
  have hpos : 0 < δ - 1 / 4 := by linarith
  have h4 : (4 : ℝ) / (4 * δ - 1) = (δ - 1 / 4)⁻¹ := by field_simp
  rw [h4] at hstep
  have hri : 0 < gsoNormSq b i := gsoNormSq_pos hb i
  have hrj : 0 < gsoNormSq b j := gsoNormSq_pos hb j
  have hlog := Real.log_le_log hri hstep
  rw [Real.log_mul (inv_ne_zero hpos.ne') hrj.ne'] at hlog
  rw [gsoLogNorm_eq_half_log_gsoNormSq, gsoLogNorm_eq_half_log_gsoNormSq, worstCaseLogGap] at hgap
  linarith

end LovaszSwap

/-! ### Deep insertions, projections, generalized Lovász condition, and Remark 4 (Section 3.3) -/

section DeepInsertion

/-- Orthogonal projection `π_ℓ(b_k)` of `b_k` onto `(span (b_0, ..., b_{ℓ-1}))ᗮ` (for `ℓ ≤ k`),
given explicitly in the Gram–Schmidt orthogonal basis (Section 3.3). -/
noncomputable def projTail (b : Fin d → E) (k ℓ : Fin d) : E :=
  gramSchmidt ℝ b k + ∑ m ∈ Ico ℓ k, gramSchmidtCoeff ℝ b k m • gramSchmidt ℝ b m

/-- Expansion of `projTail` in the Gram–Schmidt orthogonal basis. -/
theorem projTail_eq (b : Fin d → E) (k ℓ : Fin d) :
    projTail b k ℓ =
      gramSchmidt ℝ b k + ∑ m ∈ Ico ℓ k, gramSchmidtCoeff ℝ b k m • gramSchmidt ℝ b m := by
  rw [projTail]

/-- Squared projection norm `P_ℓ = ‖π_ℓ(b_k)‖²` (Section 3.3). -/
noncomputable def projTailNormSq (b : Fin d → E) (k ℓ : Fin d) : ℝ :=
  ‖projTail b k ℓ‖ ^ 2

/-- Relation between `projTailNormSq` and the squared norm of `projTail`. -/
theorem projTailNormSq_eq_norm_sq (b : Fin d → E) (k ℓ : Fin d) :
    projTailNormSq b k ℓ = ‖projTail b k ℓ‖ ^ 2 := by
  rw [projTailNormSq]

/-- For `ℓ ≤ k`, `projTail b k ℓ` differs from `b k` by a vector in `span ℝ (b '' Set.Iio ℓ)`. -/
theorem projTail_sub_mem_span_Iio (b : Fin d → E) {k ℓ : Fin d} (hℓk : ℓ ≤ k) :
    projTail b k ℓ - b k ∈ Submodule.span ℝ (b '' Set.Iio ℓ) := by
  have hsplit : Iio k = Iio ℓ ∪ Ico ℓ k := by
    ext m
    simp only [mem_Iio, mem_union, mem_Ico]
    constructor
    · intro hmk
      rcases lt_or_ge m ℓ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hmk⟩
    · rintro (hmℓ | ⟨_, hmk⟩)
      · exact hmℓ.trans_le hℓk
      · exact hmk
  have hdisj : Disjoint (Iio ℓ) (Ico ℓ k) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact not_lt.2 (mem_Ico.1 hm2).1 (mem_Iio.1 hm1)
  have hsub : projTail b k ℓ - b k =
      -∑ m ∈ Iio ℓ, gramSchmidtCoeff ℝ b k m • gramSchmidt ℝ b m := by
    unfold projTail
    rw [gramSchmidt_add_sum_coeff (𝕜 := ℝ) b k, hsplit, sum_union hdisj]
    abel
  rw [hsub, ← span_gramSchmidt_Iio ℝ b ℓ]
  exact neg_mem (Submodule.sum_mem _ fun m hm ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, mem_Iio.1 hm, rfl⟩))

/-- For `ℓ ≤ k`, `projTail b k ℓ` is orthogonal to `span ℝ (b '' Set.Iio ℓ)`. -/
theorem projTail_mem_orthogonal_span_Iio (b : Fin d → E) {k ℓ : Fin d} (hℓk : ℓ ≤ k) :
    projTail b k ℓ ∈ (Submodule.span ℝ (b '' Set.Iio ℓ))ᗮ := by
  unfold projTail
  refine add_mem ?_ (Submodule.sum_mem _ fun m hm ↦ ?_)
  · exact Submodule.orthogonal_le
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hℓk)))
      (gramSchmidt_mem_orthogonal_span_Iio ℝ b k)
  · exact Submodule.smul_mem _ _ (Submodule.orthogonal_le
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (mem_Ico.1 hm).1)))
      (gramSchmidt_mem_orthogonal_span_Iio ℝ b m))

/-- Exact expansion `P_ℓ = r_k + ∑_{m ∈ [ℓ, k)} μ_{k,m}² r_m` by Pythagoras. -/
theorem projTailNormSq_eq_sum (b : Fin d → E) (k ℓ : Fin d) :
    projTailNormSq b k ℓ =
      gsoNormSq b k + ∑ m ∈ Ico ℓ k, gramSchmidtCoeff ℝ b k m ^ 2 * gsoNormSq b m := by
  have hsum_sq : ∀ s : Finset (Fin d),
      ‖∑ m ∈ s, gramSchmidtCoeff ℝ b k m • gramSchmidt ℝ b m‖ ^ 2 =
        ∑ m ∈ s, gramSchmidtCoeff ℝ b k m ^ 2 * gsoNormSq b m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      have horth : inner ℝ (gramSchmidtCoeff ℝ b k a • gramSchmidt ℝ b a)
          (∑ m ∈ s, gramSchmidtCoeff ℝ b k m • gramSchmidt ℝ b m) = 0 := by
        rw [inner_sum]
        refine sum_eq_zero fun m hm ↦ ?_
        have ham : a ≠ m := fun h ↦ ha (h ▸ hm)
        rw [inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ b ham, mul_zero, mul_zero]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [sq, hpyth, ← sq, ← sq, ih, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rfl
  have horth_k : inner ℝ (gramSchmidt ℝ b k)
      (∑ m ∈ Ico ℓ k, gramSchmidtCoeff ℝ b k m • gramSchmidt ℝ b m) = 0 := by
    rw [inner_sum]
    refine sum_eq_zero fun m hm ↦ ?_
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (mem_Ico.1 hm).2.ne', mul_zero]
  unfold projTailNormSq projTail
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_k
  rw [sq, hpyth, ← sq, ← sq, hsum_sq]
  rfl

/-- At `ℓ = k`, `P_k = r_k` (Section 3.3). -/
@[simp]
theorem projTailNormSq_self (b : Fin d → E) (k : Fin d) :
    projTailNormSq b k k = gsoNormSq b k := by
  simp [projTailNormSq_eq_sum]

/-- **Backward projection recursion** (Section 3.3): for `ℓ < k` and `ℓ' = ℓ + 1`,
`P_ℓ = P_{ℓ+1} + μ_{k,ℓ}² r_ℓ`. -/
theorem projTailNormSq_succ (b : Fin d → E) {k ℓ ℓ' : Fin d}
    (hℓ' : (ℓ' : ℕ) = ℓ + 1) (hℓk : ℓ < k) :
    projTailNormSq b k ℓ =
      projTailNormSq b k ℓ' + gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ := by
  have hIco : Ico ℓ k = insert ℓ (Ico ℓ' k) := by
    ext m
    simp only [mem_Ico, mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]
    omega
  have hnotmem : ℓ ∉ Ico ℓ' k := by
    simp only [mem_Ico, Fin.le_def, not_and]
    intro h; omega
  rw [projTailNormSq_eq_sum, projTailNormSq_eq_sum, hIco, sum_insert hnotmem]
  ring

/-- For a linearly independent basis, every projection norm `P_ℓ` is strictly positive. -/
theorem projTailNormSq_pos {b : Fin d → E} (hb : LinearIndependent ℝ b) (k ℓ : Fin d) :
    0 < projTailNormSq b k ℓ := by
  rw [projTailNormSq_eq_sum]
  have hnonneg : 0 ≤ ∑ m ∈ Ico ℓ k, gramSchmidtCoeff ℝ b k m ^ 2 * gsoNormSq b m :=
    sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (gsoNormSq_pos hb m).le
  linarith [gsoNormSq_pos hb k]

/-- **Definition 2 (Generalized Lovász condition)**: deep insertion of `b_k` at position `j < k`
is admissible when `P_j < δ r_j`. -/
def IsGenLovaszAdmissible (δ : ℝ) (b : Fin d → E) (k j : Fin d) : Prop :=
  j < k ∧ projTailNormSq b k j < δ * gsoNormSq b j

/-- Characterization of `IsGenLovaszAdmissible`. -/
theorem isGenLovaszAdmissible_iff {δ : ℝ} {b : Fin d → E} {k j : Fin d} :
    IsGenLovaszAdmissible δ b k j ↔ j < k ∧ projTailNormSq b k j < δ * gsoNormSq b j :=
  Iff.rfl

/-- **Definition 2 (Adjacent specialization)**: for `k = j + 1`, generalized Lovász admissibility
is equivalent to violation of the ordinary Lovász condition `ExchangeCondAt δ b j k`. -/
theorem isGenLovaszAdmissible_adj_iff {δ : ℝ} {b : Fin d → E} {j k : Fin d}
    (hjk : (k : ℕ) = j + 1) :
    IsGenLovaszAdmissible δ b k j ↔ ¬ ExchangeCondAt δ b j k := by
  have hlt : j < k := Fin.lt_def.2 (by omega)
  unfold IsGenLovaszAdmissible
  rw [projTailNormSq_succ b hjk hlt, projTailNormSq_self, not_exchangeCondAt_iff_gsoNormSq_lt hlt]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨hlt, by linarith⟩

/-- Cyclic permutation moving position `k` to position `j ≤ k` and shifting `j, ..., k - 1` right
by one (Section 3.3). -/
def deepInsertPerm {k j : Fin d} (hjk : j ≤ k) : Equiv.Perm (Fin d) where
  toFun i :=
    if i = j then k
    else if h : j < i ∧ i ≤ k then ⟨i.val - 1, by omega⟩
    else i
  invFun i :=
    if i = k then j
    else if h : j ≤ i ∧ i < k then ⟨i.val + 1, by omega⟩
    else i
  left_inv i := by
    have hjk' : j.val ≤ k.val := hjk
    dsimp only
    by_cases h1 : i = j
    · subst h1; simp
    by_cases h2 : j < i ∧ i ≤ k
    · have h2a : j.val < i.val := h2.1
      have h2b : i.val ≤ k.val := h2.2
      rw [ite_eq_right h1, dite_eq_left h2]
      have hne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hmid : j ≤ (⟨i.val - 1, by omega⟩ : Fin d) ∧ (⟨i.val - 1, by omega⟩ : Fin d) < k := by
        simp only [Fin.le_def, Fin.lt_def]; omega
      rw [ite_eq_right hne, dite_eq_left hmid]
      ext; simp; omega
    · rw [ite_eq_right h1, dite_eq_right h2]
      have hne : i ≠ k := by
        intro h; subst h
        exact h2 ⟨lt_of_le_of_ne hjk (Ne.symm h1), le_rfl⟩
      have hnot : ¬ (j ≤ i ∧ i < k) := by
        rintro ⟨ha, hb⟩; exact h2 ⟨lt_of_le_of_ne ha (Ne.symm h1), hb.le⟩
      rw [ite_eq_right hne, dite_eq_right hnot]
  right_inv i := by
    have hjk' : j.val ≤ k.val := hjk
    dsimp only
    by_cases h1 : i = k
    · subst h1; simp
    by_cases h2 : j ≤ i ∧ i < k
    · have h2a : j.val ≤ i.val := h2.1
      have h2b : i.val < k.val := h2.2
      rw [ite_eq_right h1, dite_eq_left h2]
      have hne : (⟨i.val + 1, by omega⟩ : Fin d) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hmid : j < (⟨i.val + 1, by omega⟩ : Fin d) ∧ (⟨i.val + 1, by omega⟩ : Fin d) ≤ k := by
        simp only [Fin.lt_def, Fin.le_def]; omega
      rw [ite_eq_right hne, dite_eq_left hmid]
      ext; simp
    · rw [ite_eq_right h1, dite_eq_right h2]
      have hne : i ≠ j := by
        intro h; subst h
        exact h2 ⟨le_rfl, lt_of_le_of_ne hjk h1⟩
      have hnot : ¬ (j < i ∧ i ≤ k) := by
        rintro ⟨ha, hb⟩; exact h2 ⟨ha.le, lt_of_le_of_ne hb h1⟩
      rw [ite_eq_right hne, dite_eq_right hnot]

/-- Basis obtained by deep-inserting `b_k` at position `j ≤ k` (Section 3.3). -/
def deepInsertBasis (b : Fin d → E) {k j : Fin d} (hjk : j ≤ k) : Fin d → E :=
  b ∘ deepInsertPerm hjk

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Coordinate evaluation of `deepInsertBasis`. -/
theorem deepInsertBasis_apply (b : Fin d → E) {k j : Fin d} (hjk : j ≤ k) (i : Fin d) :
    deepInsertBasis b hjk i = b (deepInsertPerm hjk i) := by
  rw [deepInsertBasis, Function.comp_apply]

/-- Deep insertion preserves linear independence. -/
theorem LinearIndependent.deepInsertBasis {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {k j : Fin d} (hjk : j ≤ k) : LinearIndependent ℝ (deepInsertBasis b hjk) :=
  hb.comp _ (deepInsertPerm hjk).injective

/-- Deep insertion preserves the total log-norm sum `∑ p_i` (Section 5.1). -/
theorem sum_gsoLogNorm_deepInsertBasis {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {k j : Fin d} (hjk : j ≤ k) :
    ∑ i, gsoLogNorm (deepInsertBasis b hjk) i = ∑ i, gsoLogNorm b i :=
  sum_gsoLogNorm_comp_perm hb (deepInsertPerm hjk)

/-- Deep insertion leaves GSO vectors before `j` unchanged. -/
theorem gramSchmidt_deepInsertBasis_of_lt (b : Fin d → E) {k j i : Fin d} (hjk : j ≤ k)
    (hij : i < j) : gramSchmidt ℝ (deepInsertBasis b hjk) i = gramSchmidt ℝ b i := by
  refine gramSchmidt_congr_Iic fun m hm ↦ ?_
  have hmj : m < j := hm.trans_lt hij
  simp [deepInsertBasis, deepInsertPerm, hmj.ne, not_lt.2 hmj.le]

/-- Deep insertion leaves GSO vectors after `k` unchanged. -/
theorem gramSchmidt_deepInsertBasis_of_gt (b : Fin d → E) {k j i : Fin d} (hjk : j ≤ k)
    (hki : k < i) : gramSchmidt ℝ (deepInsertBasis b hjk) i = gramSchmidt ℝ b i := by
  have hji : j < i := hjk.trans_lt hki
  have himg : deepInsertBasis b hjk '' Set.Iio i = b '' Set.Iio i := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, deepInsertBasis, Function.comp_apply]
    constructor
    · rintro ⟨m, hmi, rfl⟩
      refine ⟨deepInsertPerm hjk m, ?_, rfl⟩
      simp only [deepInsertPerm, Equiv.coe_fn_mk]
      split_ifs with h1 h2
      · exact hki
      · exact Fin.lt_def.2 (by simp only []; have := Fin.lt_def.1 hmi; omega)
      · exact hmi
    · rintro ⟨m, hmi, rfl⟩
      refine ⟨(deepInsertPerm hjk).symm m, ?_, by simp⟩
      simp only [deepInsertPerm, Equiv.coe_fn_symm_mk]
      split_ifs with h1 h2
      · exact hji
      · exact Fin.lt_def.2 (by
          simp only []; have := Fin.lt_def.1 h2.2; have := Fin.lt_def.1 hki; omega)
      · exact hmi
  have hbi : deepInsertBasis b hjk i = b i := by
    simp [deepInsertBasis, deepInsertPerm, hji.ne', not_le.2 hki]
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [← himg, ← hbi]
    exact gramSchmidt_sub_mem_span_Iio ℝ (deepInsertBasis b hjk) i
  · rw [← himg]
    exact gramSchmidt_mem_orthogonal_span_Iio ℝ (deepInsertBasis b hjk) i

/-- At the insertion position `j`, the new GSO vector is `π_j(b_k)`, so `r'_j = P_j`. -/
theorem gramSchmidt_deepInsertBasis_at (b : Fin d → E) {k j : Fin d} (hjk : j ≤ k) :
    gramSchmidt ℝ (deepInsertBasis b hjk) j = projTail b k j := by
  have himg : deepInsertBasis b hjk '' Set.Iio j = b '' Set.Iio j :=
    Set.image_congr fun m hm ↦ by
      have hmj : m < j := hm
      simp [deepInsertBasis, deepInsertPerm, hmj.ne, not_lt.2 hmj.le]
  have hbj : deepInsertBasis b hjk j = b k := by
    simp [deepInsertBasis, deepInsertPerm]
  symm
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [himg, hbj]
    exact projTail_sub_mem_span_Iio b hjk
  · rw [himg]
    exact projTail_mem_orthogonal_span_Iio b hjk

/-- At the insertion position `j`, `r'_j = P_j`. -/
theorem gsoNormSq_deepInsertBasis_at (b : Fin d → E) {k j : Fin d} (hjk : j ≤ k) :
    gsoNormSq (deepInsertBasis b hjk) j = projTailNormSq b k j := by
  simp [gsoNormSq, projTailNormSq, gramSchmidt_deepInsertBasis_at]

/-- Prefix Gram determinant of the deep-inserted basis at every cut `m + 1` in `[j + 1, k + 1]`:
`d'_{m+1} = d_m * P_m`. -/
private theorem gramPrefixDet_deepInsertBasis_succ (b : Fin d → E) {k j m : Fin d}
    (hjm : j ≤ m) (hmk : m ≤ k) :
    gramPrefixDet (deepInsertBasis b (hjm.trans hmk)) (m.val + 1) =
      gramPrefixDet b m.val * projTailNormSq b k m := by
  have hjk : j ≤ k := hjm.trans hmk
  have hm1 : m.val + 1 ≤ d := m.isLt
  -- Auxiliary family `c = (b_0, ..., b_{m-1}, b_k)` of length `m + 1`.
  let c : Fin (m.val + 1) → E := fun t ↦
    if ht : t.val < m.val then b ⟨t.val, lt_trans ht m.isLt⟩ else b k
  -- Permutation of `Fin (m + 1)` relating `deepInsertBasis b hjk ∘ castLE` to `c`.
  let σ : Equiv.Perm (Fin (m.val + 1)) :=
    { toFun := fun t ↦
        if t.val = j.val then ⟨m.val, Nat.lt_succ_self _⟩
        else if h : j.val < t.val then ⟨t.val - 1, by omega⟩
        else t
      invFun := fun t ↦
        if h1 : t.val = m.val then ⟨j.val, by have := Fin.le_def.1 hjm; omega⟩
        else if h : j.val ≤ t.val then ⟨t.val + 1, by have := t.isLt; omega⟩
        else t
      left_inv := fun t ↦ by
        have hjmv : j.val ≤ m.val := hjm
        have ht : t.val < m.val + 1 := t.isLt
        dsimp only
        by_cases h1 : t.val = j.val
        · simp only [h1, ↓reduceIte, ↓reduceDIte]; ext; exact h1.symm
        by_cases h2 : j.val < t.val
        · simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          have hne : t.val - 1 ≠ m.val := by omega
          have hge : j.val ≤ t.val - 1 := by omega
          simp only [hne, hge, ↓reduceDIte]
          ext; simp; omega
        · simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          have hne : t.val ≠ m.val := by omega
          have hnge : ¬ j.val ≤ t.val := by omega
          simp only [hne, hnge, ↓reduceDIte]
      right_inv := fun t ↦ by
        have hjmv : j.val ≤ m.val := hjm
        have ht : t.val < m.val + 1 := t.isLt
        dsimp only
        by_cases h1 : t.val = m.val
        · simp only [h1, ↓reduceDIte, ↓reduceIte]; ext; exact h1.symm
        by_cases h2 : j.val ≤ t.val
        · simp only [h1, h2, ↓reduceDIte]
          have hne : t.val + 1 ≠ j.val := by omega
          have hgt : j.val < t.val + 1 := by omega
          simp only [hne, ↓reduceIte, hgt, ↓reduceDIte]
          ext; simp
        · simp only [h1, h2, ↓reduceDIte]
          have hne : t.val ≠ j.val := by omega
          have hngt : ¬ j.val < t.val := by omega
          simp only [hne, ↓reduceIte, hngt, ↓reduceDIte] }
  have hcomp : deepInsertBasis b hjk ∘ Fin.castLE hm1 = c ∘ σ := by
    ext t
    have hjmv : j.val ≤ m.val := hjm
    have hmkv : m.val ≤ k.val := hmk
    have ht : t.val < m.val + 1 := t.isLt
    simp only [Function.comp_apply, deepInsertBasis, deepInsertPerm, Equiv.coe_fn_mk,
      Fin.val_castLE, c, σ]
    by_cases h1 : t.val = j.val
    · have h1' : Fin.castLE hm1 t = j := Fin.ext h1
      simp [h1, h1']
    by_cases h2 : j.val < t.val
    · have h1' : Fin.castLE hm1 t ≠ j := fun h ↦ h1 (congrArg Fin.val h)
      have hmid : j < Fin.castLE hm1 t ∧ Fin.castLE hm1 t ≤ k := by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castLE]
        omega
      have hltm : t.val - 1 < m.val := by omega
      simp [h1, h1', h2, hmid, hltm]
    · have h1' : Fin.castLE hm1 t ≠ j := fun h ↦ h1 (congrArg Fin.val h)
      have hnot : ¬ (j < Fin.castLE hm1 t ∧ Fin.castLE hm1 t ≤ k) := by
        rintro ⟨h, _⟩; exact h2 h
      have hltm : t.val < m.val := by omega
      simp only [h1, h1', h2, hnot, hltm, ↓reduceIte, ↓reduceDIte]
      exact congrArg b (Fin.ext rfl)
  -- Compute Gram–Schmidt of `c`: entries `< m` match `b`, last entry is `projTail b k m`.
  have hgs_lt : ∀ t : Fin (m.val + 1), (ht : t.val < m.val) →
      gramSchmidt ℝ c t = gramSchmidt ℝ b ⟨t.val, lt_trans ht m.isLt⟩ := by
    intro t ht
    have hlow1 : IsLowerSet (Set.range (Fin.castSucc : Fin m.val → Fin (m.val + 1))) := by
      rintro a u hua ⟨v, rfl⟩
      have hu : u.val ≤ v.val := hua
      exact ⟨⟨u.val, lt_of_le_of_lt hu v.isLt⟩, Fin.ext rfl⟩
    have hlow2 : IsLowerSet (Set.range (Fin.castLE m.isLt.le : Fin m.val → Fin d)) := by
      rintro a u hua ⟨v, rfl⟩
      have hu : u.val ≤ v.val := hua
      exact ⟨⟨u.val, lt_of_le_of_lt hu v.isLt⟩, Fin.ext rfl⟩
    have hce : c ∘ (Fin.castSucc : Fin m.val → Fin (m.val + 1)) = b ∘ Fin.castLE m.isLt.le := by
      ext u
      simp only [Function.comp_apply, c, Fin.val_castSucc, u.isLt, ↓reduceDIte]
      exact congrArg b (Fin.ext rfl)
    have h1 := gramSchmidt_comp (𝕜 := ℝ) c Fin.strictMono_castSucc hlow1 ⟨t.val, ht⟩
    have h2 := gramSchmidt_comp (𝕜 := ℝ) b (Fin.strictMono_castLE m.isLt.le) hlow2 ⟨t.val, ht⟩
    rw [hce] at h1
    have ht1 : (⟨t.val, ht⟩ : Fin m.val).castSucc = t := Fin.ext rfl
    have ht2 : Fin.castLE m.isLt.le ⟨t.val, ht⟩ = ⟨t.val, lt_trans ht m.isLt⟩ := Fin.ext rfl
    rw [ht1] at h1
    rw [ht2] at h2
    exact h1.symm.trans h2
  have hgs_last : gramSchmidt ℝ c (Fin.last m.val) = projTail b k m := by
    have himg : c '' Set.Iio (Fin.last m.val) = b '' Set.Iio m := by
      ext x
      simp only [Set.mem_image, Set.mem_Iio, Fin.lt_def, Fin.val_last]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t.val, lt_trans ht m.isLt⟩, ht, by simp [c, ht]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t.val, by omega⟩, ht, by simp [c, ht]⟩
    have hclast : c (Fin.last m.val) = b k := by simp [c]
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · rw [himg, hclast]
      exact projTail_sub_mem_span_Iio b hmk
    · rw [himg]
      exact projTail_mem_orthogonal_span_Iio b hmk
  rw [gramPrefixDet_eq_det _ hm1, hcomp]
  have hgram_eq : Matrix.gram ℝ (c ∘ σ) = (Matrix.gram ℝ c).submatrix σ σ := by
    ext a u; simp [Matrix.gram_apply]
  rw [hgram_eq, Matrix.det_submatrix_equiv_self, det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Fin.prod_univ_castSucc, hgs_last]
  congr 1
  unfold gramPrefixDet
  refine prod_bij (fun t _ ↦ (⟨t.val, lt_trans t.isLt m.isLt⟩ : Fin d))
    (fun t _ ↦ mem_filter.2 ⟨mem_univ _, t.isLt⟩)
    (fun a _ u _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun u hu ↦ ⟨⟨u.val, (mem_filter.1 hu).2⟩, mem_univ _, Fin.ext rfl⟩) fun t _ ↦ ?_
  rw [hgs_lt t.castSucc t.isLt]
  rfl

/-- **Yamaguchi–Yasuda deep-insertion GSO update** (Section 3.3 & Remark 4): for `j ≤ ℓ < k` and
`ℓ' = ℓ + 1`, `r'_{ℓ+1} = r_ℓ * P_{ℓ+1} / P_ℓ`. -/
theorem gsoNormSq_deepInsertBasis_mid {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {k j ℓ ℓ' : Fin d} (hjℓ : j ≤ ℓ) (hℓ' : (ℓ' : ℕ) = ℓ + 1) (hℓk : ℓ < k) :
    gsoNormSq (deepInsertBasis b (hjℓ.trans hℓk.le)) ℓ' =
      gsoNormSq b ℓ * projTailNormSq b k ℓ' / projTailNormSq b k ℓ := by
  have hℓ'k : ℓ' ≤ k := Fin.le_def.2 (by have := Fin.lt_def.1 hℓk; omega)
  have hjℓ' : j ≤ ℓ' := hjℓ.trans (Fin.le_def.2 (by omega))
  have h1 := gramPrefixDet_deepInsertBasis_succ b hjℓ hℓk.le
  have h2 := gramPrefixDet_deepInsertBasis_succ b hjℓ' hℓ'k
  have hstep : gramPrefixDet (deepInsertBasis b (hjℓ.trans hℓk.le)) (ℓ'.val + 1) =
      gramPrefixDet (deepInsertBasis b (hjℓ.trans hℓk.le)) (ℓ.val + 1) *
        gsoNormSq (deepInsertBasis b (hjℓ.trans hℓk.le)) ℓ' := by
    rw [gramPrefixDet_succ, hℓ']
    rfl
  rw [h2, h1, hℓ', gramPrefixDet_succ] at hstep
  have hd_pos : (gramPrefixDet b ℓ.val) ≠ 0 := (gramPrefixDet_pos hb ℓ.val).ne'
  have hP_pos : projTailNormSq b k ℓ ≠ 0 := (projTailNormSq_pos hb k ℓ).ne'
  have hmul : projTailNormSq b k ℓ * gsoNormSq (deepInsertBasis b (hjℓ.trans hℓk.le)) ℓ' =
      gsoNormSq b ℓ * projTailNormSq b k ℓ' := by
    apply mul_left_cancel₀ hd_pos
    calc gramPrefixDet b ℓ.val * (projTailNormSq b k ℓ *
            gsoNormSq (deepInsertBasis b (hjℓ.trans hℓk.le)) ℓ')
        = gramPrefixDet b ℓ.val * projTailNormSq b k ℓ *
            gsoNormSq (deepInsertBasis b (hjℓ.trans hℓk.le)) ℓ' := by ring
      _ = gramPrefixDet b ℓ.val * ‖gramSchmidt ℝ b ℓ‖ ^ 2 * projTailNormSq b k ℓ' := hstep.symm
      _ = gramPrefixDet b ℓ.val * (gsoNormSq b ℓ * projTailNormSq b k ℓ') := by
          unfold gsoNormSq; ring
  rw [eq_div_iff hP_pos, mul_comm]
  exact hmul

/-- **Remark 4 (Two-position update)**: stepping the candidate insertion position from `j' = j + 1`
down to `j` changes only positions `j` and `j + 1` of the post-insertion squared GSO norms. -/
theorem gsoNormSq_deepInsertBasis_two_pos {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {k j j' i : Fin d} (hj' : (j' : ℕ) = j + 1) (hjk : j < k) (hij : i ≠ j) (hij' : i ≠ j') :
    gsoNormSq (deepInsertBasis b hjk.le) i =
      gsoNormSq (deepInsertBasis b (Fin.le_def.2 (by have := Fin.lt_def.1 hjk; omega) : j' ≤ k))
        i := by
  have hj'k : j' ≤ k := Fin.le_def.2 (by have := Fin.lt_def.1 hjk; omega)
  rcases lt_or_gt_of_ne hij with hilt | higt
  · have hilt' : i < j' := hilt.trans (Fin.lt_def.2 (by omega))
    simp [gsoNormSq, gramSchmidt_deepInsertBasis_of_lt b hjk.le hilt,
      gramSchmidt_deepInsertBasis_of_lt b hj'k hilt']
  · rcases le_or_gt i k with hik | hki
    · have hj'lt : j' < i := by
        have : j.val < i.val := higt
        have : i.val ≠ j'.val := fun h ↦ hij' (Fin.ext h)
        exact Fin.lt_def.2 (by omega)
      let ℓ : Fin d := ⟨i.val - 1, by omega⟩
      have hℓi : (i : ℕ) = ℓ + 1 := by simp [ℓ]; have := Fin.lt_def.1 hj'lt; omega
      have hℓk : ℓ < k := Fin.lt_def.2 (by have := Fin.le_def.1 hik; have := Fin.lt_def.1 hj'lt
                                           simp [ℓ]; omega)
      have hjℓ : j ≤ ℓ := Fin.le_def.2 (by have := Fin.lt_def.1 hj'lt; simp [ℓ]; omega)
      have hj'ℓ : j' ≤ ℓ := Fin.le_def.2 (by have := Fin.lt_def.1 hj'lt; simp [ℓ]; omega)
      rw [gsoNormSq_deepInsertBasis_mid hb hjℓ hℓi hℓk,
        gsoNormSq_deepInsertBasis_mid hb hj'ℓ hℓi hℓk]
    · simp [gsoNormSq, gramSchmidt_deepInsertBasis_of_gt b hjk.le hki,
        gramSchmidt_deepInsertBasis_of_gt b hj'k hki]

/-- **Remark 4, Eq. (13)**: for any linearly independent basis `b` and `j < k`, the SS-GG
(`α = 1`) score drop of deep-inserting `b_k` at position `j` equals
`∑_{ℓ=j}^{k-1} μ_{k,ℓ}² r_ℓ (r_ℓ / P_ℓ - 1)`. -/
theorem ssgg_deepInsert_drop_eq_sum {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {k j : Fin d} (hjk : j < k) :
    ∑ i, gsoNormSq b i - ∑ i, gsoNormSq (deepInsertBasis b hjk.le) i =
      ∑ ℓ ∈ Ico j k,
        gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ *
          (gsoNormSq b ℓ / projTailNormSq b k ℓ - 1) := by
  let b' := deepInsertBasis b hjk.le
  -- Step 1: reduce the difference of full sums to the window `Icc j k`.
  have hout : ∀ i ∈ univ, i ∉ Icc j k → gsoNormSq b i - gsoNormSq b' i = 0 := by
    intro i _ hi
    simp only [mem_Icc, not_and_or, not_le] at hi
    rcases hi with hij | hki
    · simp [b', gsoNormSq, gramSchmidt_deepInsertBasis_of_lt b hjk.le hij]
    · simp [b', gsoNormSq, gramSchmidt_deepInsertBasis_of_gt b hjk.le hki]
  rw [← sum_sub_distrib, ← sum_subset (subset_univ (Icc j k)) hout, sum_sub_distrib]
  -- Step 2: split `Icc j k` into `Ico j k ∪ {k}` on the old sum and `{j} ∪ Ioc j k` on the new sum.
  have hIcc_r : Icc j k = insert k (Ico j k) := by
    ext i; simp only [mem_Icc, mem_insert, mem_Ico]; constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, hlt⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hjk.le, le_rfl⟩
      · exact ⟨h1, h2.le⟩
  have hIcc_l : Icc j k = insert j (Ioc j k) := by
    ext i; simp only [mem_Icc, mem_insert, mem_Ioc]; constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hjk.le⟩
      · exact ⟨h1.le, h2⟩
  have hsum_old : ∑ i ∈ Icc j k, gsoNormSq b i = gsoNormSq b k + ∑ i ∈ Ico j k, gsoNormSq b i := by
    rw [hIcc_r, sum_insert (by simp)]
  have hsum_new : ∑ i ∈ Icc j k, gsoNormSq b' i =
      projTailNormSq b k j + ∑ i ∈ Ioc j k, gsoNormSq b' i := by
    rw [hIcc_l, sum_insert (by simp),
      show gsoNormSq b' j = projTailNormSq b k j from gsoNormSq_deepInsertBasis_at b hjk.le]
  rw [hsum_old, hsum_new]
  -- Step 3: reindex `Ioc j k` by `ℓ ↦ ℓ + 1` from `Ico j k` and apply the mid-window formula.
  let Pnext : Fin d → ℝ := fun ℓ ↦
    if h : ℓ.val + 1 < d then projTailNormSq b k ⟨ℓ.val + 1, h⟩ else 0
  have hIoc : ∑ i ∈ Ioc j k, gsoNormSq b' i =
      ∑ ℓ ∈ Ico j k, gsoNormSq b ℓ * Pnext ℓ / projTailNormSq b k ℓ := by
    refine sum_bij (fun i _ ↦ ⟨i.val - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Ioc, mem_Ico, Fin.lt_def, Fin.le_def] at hi ⊢
      omega
    · intro a ha u hu heq
      simp only [mem_Ioc, Fin.lt_def] at ha hu
      have hval : a.val - 1 = u.val - 1 := by simpa using congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro ℓ hℓ
      have hℓk : ℓ.val < k.val := (mem_Ico.1 hℓ).2
      refine ⟨⟨ℓ.val + 1, by omega⟩, ?_, by ext; simp⟩
      simp only [mem_Ioc, Fin.lt_def, Fin.le_def]
      have := Fin.le_def.1 (mem_Ico.1 hℓ).1; omega
    · intro i hi
      have hji : j.val < i.val := (mem_Ioc.1 hi).1
      have hik : i.val ≤ k.val := (mem_Ioc.1 hi).2
      let ℓ : Fin d := ⟨i.val - 1, by omega⟩
      have hjℓ : j ≤ ℓ := Fin.le_def.2 (by simp [ℓ]; omega)
      have hℓk : ℓ < k := Fin.lt_def.2 (by simp [ℓ]; omega)
      have hℓi : (i : ℕ) = ℓ + 1 := by simp [ℓ]; omega
      have hmid := gsoNormSq_deepInsertBasis_mid hb hjℓ hℓi hℓk
      have hlt_d : ℓ.val + 1 < d := by have := i.isLt; omega
      have hidx : (⟨ℓ.val + 1, hlt_d⟩ : Fin d) = i := Fin.ext (by simp [ℓ]; omega)
      have hPn : Pnext ℓ = projTailNormSq b k i := by
        simp only [Pnext, hlt_d, ↓reduceDIte, hidx]
      simpa [b', hPn, ℓ] using hmid
  -- Step 4: telescope `P_j - P_k = ∑_{ℓ ∈ Ico j k} μ_{k,ℓ}² r_ℓ`.
  have htelesc : projTailNormSq b k j - gsoNormSq b k =
      ∑ ℓ ∈ Ico j k, gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ := by
    rw [projTailNormSq_eq_sum]
    ring
  rw [hIoc]
  have hpair : ∑ ℓ ∈ Ico j k, gsoNormSq b ℓ -
      ∑ ℓ ∈ Ico j k, gsoNormSq b ℓ * Pnext ℓ / projTailNormSq b k ℓ =
      ∑ ℓ ∈ Ico j k,
        gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ * (gsoNormSq b ℓ / projTailNormSq b k ℓ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : ℓ < k := (mem_Ico.1 hℓ).2
    have hlt_d : ℓ.val + 1 < d := by have := Fin.lt_def.1 hℓk; omega
    let ℓ' : Fin d := ⟨ℓ.val + 1, hlt_d⟩
    have hrec := projTailNormSq_succ b (ℓ' := ℓ') rfl hℓk
    have hPn : Pnext ℓ = projTailNormSq b k ℓ' := by simp only [Pnext, hlt_d, ↓reduceDIte, ℓ']
    have hPpos : projTailNormSq b k ℓ ≠ 0 := (projTailNormSq_pos hb k ℓ).ne'
    have hsub : projTailNormSq b k ℓ - Pnext ℓ =
        gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ := by rw [hPn]; linarith
    calc gsoNormSq b ℓ - gsoNormSq b ℓ * Pnext ℓ / projTailNormSq b k ℓ
        = gsoNormSq b ℓ * (projTailNormSq b k ℓ - Pnext ℓ) /
            projTailNormSq b k ℓ := by field_simp
      _ = gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ *
            (gsoNormSq b ℓ / projTailNormSq b k ℓ) := by rw [hsub]; field_simp
  have hcombine : ∑ ℓ ∈ Ico j k,
        gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ *
          (gsoNormSq b ℓ / projTailNormSq b k ℓ - 1) =
      ∑ ℓ ∈ Ico j k,
        gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ * (gsoNormSq b ℓ / projTailNormSq b k ℓ) -
      ∑ ℓ ∈ Ico j k, gramSchmidtCoeff ℝ b k ℓ ^ 2 * gsoNormSq b ℓ := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ ↦ by ring
  linarith

end DeepInsertion

end Papers.arxiv_2604_27801
