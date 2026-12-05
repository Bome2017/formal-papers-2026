module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "A new lower bound for the
   kissing number in 19 dimensions", arXiv:2603.10425, https://arxiv.org/abs/2603.10425.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.ClosedBallKissing
public import Papers.arxiv_2603_10425.AmbientCode

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Cohn--Li Odd-Sign Construction in 19 Dimensions

Formalizes `ambientCodeD.euclideanDual` (`[19, 7, 8]`, size `128`), its `78` weight-`8` shortened
Steiner octads (`shortenedOctads`) satisfying `(Submodule.span (ZMod 2)
shortenedOctads).euclideanDual = ambientCodeD`, coordinate-permutation equivariance of
`oddSignCodeVec`, the `10,668`-point base kissing configuration `cohnLiBaseConfig` (`684` pair
vectors plus `9,984` odd-sign octad vectors), and the adjoining bound
`10668 + C.ncard ≤ EuclideanGeometry.kissingNumber 19` for any `C ⊆ ambientCodeD` of pairwise
Hamming distance at least `5`, under standard Lean axioms.

## Source correspondence

- `kissing_v2.tex`: Section 2 (`rem:ambient`, `rem:equiv`) and
  Section 5 (`Consequence for kissing numbers`, citing Cohn--Li Section 2).
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2603_10425

open Matrix TauCeti
open scoped Finset InnerProductSpace

private theorem zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private theorem zmod2_eq_of_sign_eq {a b : ZMod 2} {c : ℝ} (hc : c ≠ 0)
    (h : (if a = 0 then c else -c) = if b = 0 then c else -c) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    first | rfl | (simp only [one_ne_zero, ↓reduceIte] at h; exact absurd (by linarith) hc)
private theorem pi_zmod2_add_eq_zero {n : ℕ} {u v : Fin n → ZMod 2} (h : u + v = 0) : u = v :=
  funext fun k ↦ CharTwo.add_eq_zero.mp (congrFun h k)
private def fin19Sum5Equiv : Fin 19 ⊕ Fin 5 ≃ Fin 24 where
  toFun := Sum.elim (Fin.castAdd 5) (Fin.addNat · 19)
  invFun i := if h : i.val < 19 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 19, by omega⟩
  left_inv := by
    rintro (j | k) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte]
    · have hk : ¬ (k.val + 19 < 19) := by omega
      simp only [Fin.val_addNat, hk, ↓reduceDIte, add_tsub_cancel_right]
  right_inv i := by
    dsimp only; split_ifs with h
    · ext; simp
    · ext; simp; omega

/-! ### 1. Dual code `ambientCodeD.euclideanDual` and the `78` shortened Steiner octads -/

/-- The `7 × 12` kernel matrix annihilating the `5`-column tail matrix `matP`. -/
@[expose] def octadKerMat : Matrix (Fin 7) (Fin 12) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0], ![1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1]]

/-- The `7 × 19` basis matrix `octadKerMat * genMatG` of `ambientCodeD.euclideanDual`, whose seven
rows all have Hamming weight `8`. -/
@[expose] def octadBasisMat : Matrix (Fin 7) (Fin 19) (ZMod 2) := octadKerMat * genMatG

/-- Definitional unfolding of `octadBasisMat`. -/
theorem octadBasisMat_def : octadBasisMat = octadKerMat * genMatG := (rfl)

private def octadKerRightInv : Matrix (Fin 12) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 5 | 2, 1 | 3, 2 | 4, 3 | 5, 4 | 6, 0 | 6, 6 => 1 | _, _ => 0
private theorem octadKerMat_mul_rightInv : octadKerMat * octadKerRightInv = 1 := by decide
private theorem octadKerMat_mul_matP : octadKerMat * matP = 0 := by decide
private theorem genMatG_mul_transpose_eq_matP :
    genMatG * genMatG.transpose = matP * matP.transpose := by
  ext i j
  have h0 : (genMatGtilde * genMatGtilde.transpose) i j = 0 := by
    rw [genMatGtilde_mul_transpose]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h0 ⊢
  rw [← fin19Sum5Equiv.sum_comp, Fintype.sum_sum_type] at h0
  simp only [fin19Sum5Equiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    genMatGtilde_castAdd, genMatGtilde_addNat] at h0
  exact CharTwo.add_eq_zero.mp h0
private theorem vecMul_octadBasisMat_injective :
    Function.Injective (fun u : Fin 7 → ZMod 2 ↦ u ᵥ* octadBasisMat) := fun u v huv ↦ by
  have hker : u ᵥ* octadKerMat = v ᵥ* octadKerMat :=
    vecMul_genMatG_injective (by simpa only [octadBasisMat_def, Matrix.vecMul_vecMul] using huv)
  simpa only [Matrix.vecMul_vecMul, octadKerMat_mul_rightInv, Matrix.vecMul_one] using
    congrArg (· ᵥ* octadKerRightInv) hker

/-- `ambientCodeD.euclideanDual` has dimension `7` over `ZMod 2`. -/
@[simp] theorem finrank_ambientCodeD_euclideanDual :
    Module.finrank (ZMod 2) ambientCodeD.euclideanDual = 7 := by
  have h := Submodule.finrank_add_finrank_euclideanDual ambientCodeD
  rw [finrank_ambientCodeD, Fintype.card_fin] at h; omega

/-- `ambientCodeD.euclideanDual` has `128` codewords. -/
theorem natCard_ambientCodeD_euclideanDual : Nat.card ambientCodeD.euclideanDual = 128 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_ambientCodeD_euclideanDual]
  norm_num [Nat.card_eq_fintype_card]

/-- The dual code `ambientCodeD.euclideanDual` is generated by `octadBasisMat`. -/
theorem ambientCodeD_euclideanDual_eq_generatedBy :
    ambientCodeD.euclideanDual = octadBasisMat.generatedBy := by
  symm; refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [ambientCodeD_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.generatedBy_le_checkedBy_iff, octadBasisMat_def, Matrix.transpose_mul,
      ← Matrix.mul_assoc, genMatG_mul_transpose_eq_matP, Matrix.mul_assoc,
      ← Matrix.transpose_mul, octadKerMat_mul_matP, Matrix.transpose_zero, Matrix.mul_zero]
  · rw [Matrix.finrank_generatedBy,
      (Matrix.vecMul_injective_iff.mp vecMul_octadBasisMat_injective).rank_matrix,
      Fintype.card_fin, finrank_ambientCodeD_euclideanDual]

private theorem eight_le_hammingNorm_ambientCodeD_euclideanDual {b : Fin 19 → ZMod 2}
    (hb : b ∈ ambientCodeD.euclideanDual) (hb0 : b ≠ 0) : 8 ≤ hammingNorm b := by
  rw [ambientCodeD_euclideanDual_eq_shorten, mem_reindex] at hb
  obtain ⟨y, hy, hyb⟩ := hb; obtain ⟨x, hx, hx_out, hx_in⟩ := mem_shorten.mp hy
  have hxb : ∀ j : Fin 19, x (j.castAdd 5) = b j := fun j ↦ by
    rw [← fin19EquivPunctured_apply, hx_in (fin19EquivPunctured j), hyb j]
  have hx_add : ∀ k : Fin 5, x (k.addNat 19) = 0 := fun k ↦
    hx_out _ (by simp only [Set.mem_ofPred_eq, Fin.val_addNat]; omega)
  have h8 := eight_le_hammingNorm_extendedCodeDtilde hx
    fun h ↦ hb0 (funext fun j ↦ by rw [← hxb j, h]; rfl)
  have hnorm_eq : hammingNorm x = hammingNorm b := by
    simp only [hammingNorm, Finset.card_filter]
    rw [← fin19Sum5Equiv.sum_comp, Fintype.sum_sum_type]; simp [fin19Sum5Equiv, hxb, hx_add]
  omega

/-- The `78` blocks of the `5`-shortened Steiner system, defined as the weight-`8` codewords of
`ambientCodeD.euclideanDual`. -/
def shortenedOctads : Set (Fin 19 → ZMod 2) :=
  {b ∈ ambientCodeD.euclideanDual | hammingNorm b = 8}

/-- Definitional unfolding of `shortenedOctads`. -/
theorem shortenedOctads_def :
    shortenedOctads = {b ∈ ambientCodeD.euclideanDual | hammingNorm b = 8} := (rfl)

/-- Membership characterization for `shortenedOctads`. -/
@[simp] theorem mem_shortenedOctads_iff {b : Fin 19 → ZMod 2} :
    b ∈ shortenedOctads ↔ b ∈ ambientCodeD.euclideanDual ∧ hammingNorm b = 8 := (Iff.rfl)

private def octadRowBool (i : Fin 7) (k : Fin 19) : Bool :=
  let s : List ℕ := match i with
    | 0 => [1, 8, 9, 12, 16, 17, 18, 19] | 1 => [3, 7, 9, 13, 15, 16, 17, 19]
    | 2 => [4, 7, 8, 10, 12, 15, 16, 19] | 3 => [5, 10, 12, 13, 15, 16, 17, 18]
    | 4 => [6, 7, 8, 9, 10, 13, 16, 18]  | 5 => [1, 2, 3, 7, 11, 17, 18, 19]
    | 6 => [2, 3, 5, 13, 14, 15, 18, 19]
  decide (k.val + 1 ∈ s)
private theorem octadBasisMat_eq_octadRowBool (i : Fin 7) (k : Fin 19) :
    octadBasisMat i k = if octadRowBool i k then 1 else 0 := by
  fin_cases i <;> revert k <;> decide
private theorem hammingNorm_octadBasisMat_row (i : Fin 7) :
    hammingNorm (octadBasisMat.row i) = 8 := by
  rw [show octadBasisMat.row i = fun k ↦ if octadRowBool i k then 1 else 0 from
    funext (octadBasisMat_eq_octadRowBool i)]
  fin_cases i <;> decide
private def fin128ToVec7 (m : Fin 128) (i : Fin 7) : ZMod 2 :=
  if m.val.testBit i.val then 1 else 0
private theorem bijective_fin128ToVec7 : Function.Bijective fin128ToVec7 := by
  have hleft : ∀ m : Fin 128, (∑ i : Fin 7, if fin128ToVec7 m i = 0 then 0 else 2 ^ i.val) =
      m.val := by decide
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun m₁ m₂ h ↦ Fin.ext (by rw [← hleft m₁, ← hleft m₂, h]), by norm_num [ZMod.card]⟩
private def octadPopcount (m : Fin 128) : ℕ :=
  #{k : Fin 19 |
    ((m.val.testBit 0 && octadRowBool 0 k) ^^ (m.val.testBit 1 && octadRowBool 1 k) ^^
     (m.val.testBit 2 && octadRowBool 2 k) ^^ (m.val.testBit 3 && octadRowBool 3 k) ^^
     (m.val.testBit 4 && octadRowBool 4 k) ^^ (m.val.testBit 5 && octadRowBool 5 k) ^^
     (m.val.testBit 6 && octadRowBool 6 k)) = true}
private theorem hammingNorm_vecMul_octadBasisMat_eq_popcount (m : Fin 128) :
    hammingNorm (fin128ToVec7 m ᵥ* octadBasisMat) = octadPopcount m := by
  have hxor : ∀ a b : ZMod 2, decide (a + b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by decide
  have hand : ∀ b₁ b₂ : Bool,
      decide (((if b₁ then (1 : ZMod 2) else 0) * if b₂ then 1 else 0) ≠ 0) = (b₁ && b₂) := by
    decide
  have hbit : ∀ k : Fin 19, decide ((fin128ToVec7 m ᵥ* octadBasisMat) k ≠ 0) =
      ((m.val.testBit 0 && octadRowBool 0 k) ^^ (m.val.testBit 1 && octadRowBool 1 k) ^^
       (m.val.testBit 2 && octadRowBool 2 k) ^^ (m.val.testBit 3 && octadRowBool 3 k) ^^
       (m.val.testBit 4 && octadRowBool 4 k) ^^ (m.val.testBit 5 && octadRowBool 5 k) ^^
       (m.val.testBit 6 && octadRowBool 6 k)) := fun k ↦ by
    have hmul : ∀ i : Fin 7, decide (fin128ToVec7 m i * octadBasisMat i k ≠ 0) =
        (m.val.testBit i.val && octadRowBool i k) := fun i ↦ by
      rw [octadBasisMat_eq_octadRowBool i k, fin128ToVec7]; exact hand _ _
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_seven, hxor, hmul]; rfl
  simp only [hammingNorm, octadPopcount, ← hbit, decide_eq_true_eq]

/-- There are `78` shortened Steiner octads of weight `8` in `ambientCodeD.euclideanDual`. -/
theorem ncard_shortenedOctads : shortenedOctads.ncard = 78 := by
  have h78 : #{m : Fin 128 | octadPopcount m = 8} = 78 := by decide
  let f : Fin 128 → (Fin 19 → ZMod 2) := fun m ↦ fin128ToVec7 m ᵥ* octadBasisMat
  have hf_inj : Function.Injective f :=
    vecMul_octadBasisMat_injective.comp bijective_fin128ToVec7.1
  have himg : f '' ((Finset.univ.filter fun m : Fin 128 ↦ octadPopcount m = 8) : Set (Fin 128)) =
      shortenedOctads := by
    ext b; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_shortenedOctads_iff, ambientCodeD_euclideanDual_eq_generatedBy,
      Matrix.mem_generatedBy_iff]
    refine ⟨fun ⟨m, hm, hfm⟩ ↦ ⟨⟨fin128ToVec7 m, hfm⟩,
      hfm ▸ (hammingNorm_vecMul_octadBasisMat_eq_popcount m).trans hm⟩, ?_⟩
    rintro ⟨⟨u, rfl⟩, hnorm⟩; obtain ⟨m, rfl⟩ := bijective_fin128ToVec7.2 u
    exact ⟨m, (hammingNorm_vecMul_octadBasisMat_eq_popcount m).symm.trans hnorm, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, h78]

/-- The `78` shortened octads span `ambientCodeD.euclideanDual` over `ZMod 2`. -/
theorem span_shortenedOctads_eq_euclideanDual :
    Submodule.span (ZMod 2) shortenedOctads = ambientCodeD.euclideanDual := by
  refine le_antisymm (Submodule.span_le.mpr fun b hb ↦ hb.1) ?_
  rw [ambientCodeD_euclideanDual_eq_generatedBy, Matrix.generatedBy_eq_span_rows]
  refine Submodule.span_mono fun _ ⟨i, h⟩ ↦ h ▸ ?_
  rw [mem_shortenedOctads_iff, ambientCodeD_euclideanDual_eq_generatedBy]
  exact ⟨Matrix.row_mem_generatedBy octadBasisMat i, hammingNorm_octadBasisMat_row i⟩

/-- The Euclidean dual of the binary code generated by `shortenedOctads` equals `ambientCodeD`. -/
theorem euclideanDual_span_shortenedOctads :
    (Submodule.span (ZMod 2) shortenedOctads).euclideanDual = ambientCodeD := by
  rw [span_shortenedOctads_eq_euclideanDual, Submodule.euclideanDual_euclideanDual]

private theorem hammingNorm_add_add_two_mul_inter {n : ℕ} (u v : Fin n → ZMod 2) :
    hammingNorm (u + v) + 2 * #{k : Fin n | u k ≠ 0 ∧ v k ≠ 0} =
      hammingNorm u + hammingNorm v := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (if u k + v k ≠ 0 then 1 else 0) + 2 * (if u k ≠ 0 ∧ v k ≠ 0 then 1 else 0) = _
  rcases zmod2_eq_zero_or_one (u k) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v k) with hv | hv <;> simp [hu, hv, CharTwo.add_self_eq_zero]

/-- Any two distinct shortened octads share at most `4` support coordinates. -/
theorem card_support_inter_le_four_of_shortenedOctads {b₁ b₂ : Fin 19 → ZMod 2}
    (hb₁ : b₁ ∈ shortenedOctads) (hb₂ : b₂ ∈ shortenedOctads) (hne : b₁ ≠ b₂) :
    #{k : Fin 19 | b₁ k ≠ 0 ∧ b₂ k ≠ 0} ≤ 4 := by
  have h8 : 8 ≤ hammingNorm (b₁ + b₂) := eight_le_hammingNorm_ambientCodeD_euclideanDual
    (ambientCodeD.euclideanDual.add_mem hb₁.1 hb₂.1) fun h ↦ hne (pi_zmod2_add_eq_zero h)
  have hid := hammingNorm_add_add_two_mul_inter b₁ b₂; rw [hb₁.2, hb₂.2] at hid; omega

/-! ### 2. Coordinate-permutation isometry and odd-sign codeword map `v(c)` -/

/-- The odd-sign codeword vector `v(c) = √(8 / 19) ((-1)^{c_1}, ..., (-1)^{c_{19}})` in `ℝ¹⁹`. -/
noncomputable def oddSignCodeVec (c : Fin 19 → ZMod 2) : EuclideanSpace ℝ (Fin 19) :=
  WithLp.toLp 2 fun k ↦ Real.sqrt (8 / 19) * (if c k = 0 then 1 else -1)

/-- Definitional unfolding of `oddSignCodeVec`. -/
theorem oddSignCodeVec_def (c : Fin 19 → ZMod 2) :
    oddSignCodeVec c =
      WithLp.toLp 2 fun k ↦ Real.sqrt (8 / 19) * (if c k = 0 then 1 else -1) := (rfl)

/-- Coordinate evaluation of `oddSignCodeVec`. -/
@[simp] theorem oddSignCodeVec_ofLp (c : Fin 19 → ZMod 2) (k : Fin 19) :
    (oddSignCodeVec c).ofLp k = Real.sqrt (8 / 19) * (if c k = 0 then 1 else -1) := (rfl)

/-- Coordinate-axis permutation linear isometry equivalence on `EuclideanSpace ℝ (Fin 19)`. -/
noncomputable def coordPermIsometry (σ : Equiv.Perm (Fin 19)) :
    EuclideanSpace ℝ (Fin 19) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 19) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- Definitional unfolding of `coordPermIsometry`. -/
theorem coordPermIsometry_def (σ : Equiv.Perm (Fin 19)) :
    coordPermIsometry σ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ := (rfl)

/-- Coordinate evaluation of `coordPermIsometry`. -/
@[simp] theorem coordPermIsometry_ofLp (σ : Equiv.Perm (Fin 19)) (x : EuclideanSpace ℝ (Fin 19))
    (k : Fin 19) : (coordPermIsometry σ x).ofLp k = x.ofLp (σ.symm k) := (rfl)

/-- Inverse of `coordPermIsometry σ` equals `coordPermIsometry σ.symm`. -/
@[simp] theorem coordPermIsometry_symm (σ : Equiv.Perm (Fin 19)) :
    (coordPermIsometry σ).symm = coordPermIsometry σ.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm σ

/-- Permuting the `19` coordinate axes preserves kissing configurations around `0`. -/
theorem isKissingConfiguration_coordPermIsometry {r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 19))} (σ : Equiv.Perm (Fin 19)) :
    EuclideanGeometry.IsKissingConfiguration r 0 (coordPermIsometry σ '' S) ↔
      EuclideanGeometry.IsKissingConfiguration r 0 S := by
  have himg : ∀ (τ : Equiv.Perm (Fin 19)) {T : Set (EuclideanSpace ℝ (Fin 19))},
      EuclideanGeometry.IsKissingConfiguration r 0 T →
        EuclideanGeometry.IsKissingConfiguration r 0 (coordPermIsometry τ '' T) := by
    intro τ T hT; rw [EuclideanGeometry.isKissingConfiguration_iff]
    refine ⟨hT.isSpherePacking.image_linearIsometryEquiv (coordPermIsometry τ), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← map_zero (coordPermIsometry τ), (coordPermIsometry τ).dist_map, hT.dist_eq hy]
  refine ⟨fun h ↦ ?_, himg σ⟩
  have h' := himg σ.symm h
  rwa [← Set.image_comp, show coordPermIsometry σ.symm ∘ coordPermIsometry σ = id by
    ext x k; simp, Set.image_id] at h'

/-- Equivariance of `oddSignCodeVec` under `coordPermIsometry`. -/
@[simp] theorem coordPermIsometry_oddSignCodeVec (σ : Equiv.Perm (Fin 19)) (c : Fin 19 → ZMod 2) :
    coordPermIsometry σ (oddSignCodeVec c) = oddSignCodeVec (c ∘ σ.symm) := by ext k; simp

/-! ### 3. Explicit `10,668`-point base kissing configuration -/

/-- Radius-`√2` kissing configuration characterization around `0` in `ℝ^d` via squared norm `8`
and pairwise inner products at most `4`. -/
theorem isKissingConfiguration_sqrt_two_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    EuclideanGeometry.IsKissingConfiguration (Real.sqrt 2) 0 S ↔
      (∀ x ∈ S, ‖x‖ ^ 2 = 8) ∧ S.Pairwise fun x y ↦ ⟪x, y⟫_ℝ ≤ 4 := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2r_sq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [EuclideanGeometry.isKissingConfiguration_iff, EuclideanGeometry.isSpherePacking_iff]
  constructor
  · rintro ⟨⟨_, hpair⟩, hdist⟩
    have hnorm : ∀ x ∈ S, ‖x‖ ^ 2 = 8 := fun x hx ↦ by
      rw [show ‖x‖ = 2 * Real.sqrt 2 by simpa [dist_zero_left] using hdist x hx, h2r_sq]
    refine ⟨hnorm, fun x hx y hy hne ↦ ?_⟩
    have hd : 2 * Real.sqrt 2 ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hpair hx hy hne
    have hsq : 8 ≤ ‖x - y‖ ^ 2 := h2r_sq ▸ pow_le_pow_left₀ (by positivity) hd 2
    rw [norm_sub_sq_real, hnorm x hx, hnorm y hy] at hsq; linarith
  · rintro ⟨hnorm, hpair⟩; refine ⟨⟨hr, fun x hx y hy hne ↦ ?_⟩, fun x hx ↦ ?_⟩
    · have hin := hpair hx hy hne
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [h2r_sq, norm_sub_sq_real, hnorm x hx, hnorm y hy]; linarith
      dsimp only; rw [dist_eq_norm]; nlinarith [norm_nonneg (x - y), hr]
    · rw [dist_zero_left]; nlinarith [hnorm x hx, norm_nonneg x, hr, h2r_sq]

/-- The `684` pair kissing vectors in `ℝ¹⁹`, supported on two distinct coordinates `i < j` with
entries `±2` at `i, j` and `0` elsewhere. -/
def pairKissingVectors : Set (EuclideanSpace ℝ (Fin 19)) :=
  {v | ∃ i j : Fin 19, i < j ∧ (v.ofLp i = 2 ∨ v.ofLp i = -2) ∧
    (v.ofLp j = 2 ∨ v.ofLp j = -2) ∧ ∀ k, k ≠ i → k ≠ j → v.ofLp k = 0}

/-- Definitional unfolding of `pairKissingVectors`. -/
theorem pairKissingVectors_def :
    pairKissingVectors = {v | ∃ i j : Fin 19, i < j ∧ (v.ofLp i = 2 ∨ v.ofLp i = -2) ∧
      (v.ofLp j = 2 ∨ v.ofLp j = -2) ∧ ∀ k, k ≠ i → k ≠ j → v.ofLp k = 0} := (rfl)

/-- Membership characterization for `pairKissingVectors`. -/
@[simp] theorem mem_pairKissingVectors_iff {v : EuclideanSpace ℝ (Fin 19)} :
    v ∈ pairKissingVectors ↔ ∃ i j : Fin 19, i < j ∧ (v.ofLp i = 2 ∨ v.ofLp i = -2) ∧
      (v.ofLp j = 2 ∨ v.ofLp j = -2) ∧ ∀ k, k ≠ i → k ≠ j → v.ofLp k = 0 := (Iff.rfl)

private def pairVec (p : {p : Fin 19 × Fin 19 // p.1 < p.2} × (ZMod 2 × ZMod 2)) :
    EuclideanSpace ℝ (Fin 19) :=
  WithLp.toLp 2 fun k ↦
    if k = p.1.1.1 then (if p.2.1 = 0 then 2 else -2)
    else if k = p.1.1.2 then (if p.2.2 = 0 then 2 else -2) else 0
private def strictPairs19EquivSigma :
    {p : Fin 19 × Fin 19 // p.1 < p.2} ≃ Σ j : Fin 19, Fin j.val where
  toFun p := ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
  invFun q := ⟨(⟨q.2.val, q.2.isLt.trans q.1.isLt⟩, q.1), q.2.isLt⟩
  left_inv _ := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
  right_inv _ := Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

/-- There are `684` pair kissing vectors in `ℝ¹⁹`. -/
theorem ncard_pairKissingVectors : pairKissingVectors.ncard = 684 := by
  have hsupp : ∀ (p : {p : Fin 19 × Fin 19 // p.1 < p.2} × (ZMod 2 × ZMod 2)) (k : Fin 19),
      (pairVec p).ofLp k ≠ 0 ↔ k = p.1.1.1 ∨ k = p.1.1.2 := fun p k ↦ by
    dsimp only [pairVec, WithLp.ofLp_toLp]; by_cases h1 : k = p.1.1.1
    · subst h1; simp only [↓reduceIte, true_or, iff_true]; split_ifs <;> norm_num
    · by_cases h2 : k = p.1.1.2
      · subst h2; simp only [h1, ↓reduceIte, or_true, iff_true]; split_ifs <;> norm_num
      · simp [h1, h2]
  have hinj : Function.Injective pairVec := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨s₁, s₂⟩⟩ ⟨⟨⟨i', j'⟩, hij'⟩, ⟨s₁', s₂'⟩⟩ h; dsimp only at hij hij'
    have heq : ∀ k, k = i ∨ k = j ↔ k = i' ∨ k = j' := fun k ↦ by
      rw [← hsupp ⟨⟨(i, j), hij⟩, (s₁, s₂)⟩ k, h, hsupp ⟨⟨(i', j'), hij'⟩, (s₁', s₂')⟩ k]
    have hi := (heq i).mp (.inl rfl); have hj := (heq j).mp (.inr rfl)
    have hi' := (heq i').mpr (.inl rfl); have hj' := (heq j').mpr (.inr rfl)
    have hii' : i = i' := Fin.ext (by rcases hi with a | a <;> rcases hi' with b | b <;> omega)
    have hjj' : j = j' := Fin.ext (by rcases hj with a | a <;> rcases hj' with b | b <;> omega)
    subst hii' hjj'
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 19) ↦ v.ofLp i) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 19) ↦ v.ofLp j) h
    dsimp only [pairVec, WithLp.ofLp_toLp] at h1 h2; simp only [↓reduceIte, hij.ne'] at h1 h2
    exact Prod.ext rfl
      (Prod.ext (zmod2_eq_of_sign_eq (by norm_num) h1) (zmod2_eq_of_sign_eq (by norm_num) h2))
  have hrange : Set.range pairVec = pairKissingVectors := by
    ext v; simp only [Set.mem_range, mem_pairKissingVectors_iff, Prod.exists, Subtype.exists]
    refine ⟨?_, fun ⟨i, j, hij, hi, hj, hz⟩ ↦
      ⟨i, j, hij, if v.ofLp i = 2 then 0 else 1, if v.ofLp j = 2 then 0 else 1, ?_⟩⟩
    · rintro ⟨i, j, hij, s₁, s₂, rfl⟩; dsimp only [pairVec, WithLp.ofLp_toLp]
      refine ⟨i, j, hij, by simp only [↓reduceIte]; split_ifs <;> simp,
        by simp only [hij.ne', ↓reduceIte]; split_ifs <;> simp,
        fun k hki hkj ↦ by simp [hki, hkj]⟩
    · ext k; dsimp only [pairVec, WithLp.ofLp_toLp]; by_cases hki : k = i
      · subst hki; rcases hi with h | h <;> rw [h] <;> norm_num
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte]; rcases hj with h | h <;> rw [h] <;> norm_num
        · simp [hki, hkj, hz k hki hkj]
  have hcard171 : Fintype.card {p : Fin 19 × Fin 19 // p.1 < p.2} = 171 := by
    rw [Fintype.card_congr strictPairs19EquivSigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]; rfl
  rw [← hrange, Set.ncard_range_of_injective hinj, ← Fintype.card_eq_nat_card,
    Fintype.card_prod, Fintype.card_prod, hcard171]; norm_num [ZMod.card]

private theorem sum_pair_of_zero {f : Fin 19 → ℝ} {i j : Fin 19} (hij : i < j)
    (hz : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset _)), Finset.sum_pair hij.ne]
  intro k _ hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hz k hk.1 hk.2
private theorem norm_sq_of_mem_pairKissingVectors {v : EuclideanSpace ℝ (Fin 19)}
    (hv : v ∈ pairKissingVectors) : ‖v‖ ^ 2 = 8 := by
  rcases hv with ⟨i, j, hij, hi, hj, hz⟩
  rw [EuclideanSpace.norm_sq_eq, sum_pair_of_zero hij fun k h1 h2 ↦ by simp [hz k h1 h2]]
  have h1 : ‖v.ofLp i‖ ^ 2 = 4 := by rcases hi with h | h <;> simp [h] <;> norm_num
  have h2 : ‖v.ofLp j‖ ^ 2 = 4 := by rcases hj with h | h <;> simp [h] <;> norm_num
  linarith
private theorem inner_pairKissingVectors_le {u y : EuclideanSpace ℝ (Fin 19)}
    (hu : u ∈ pairKissingVectors) (hy : ∀ k, |y.ofLp k| ≤ 1) : ⟪u, y⟫_ℝ ≤ 4 := by
  rcases hu with ⟨i, j, hij, hi, hj, hz⟩
  rw [PiLp.inner_apply, sum_pair_of_zero hij fun k h1 h2 ↦ by simp [hz k h1 h2]]
  simp only [RCLike.inner_apply, conj_trivial]
  have hbd : ∀ k, u.ofLp k = 2 ∨ u.ofLp k = -2 → y.ofLp k * u.ofLp k ≤ 2 := fun k hk ↦ by
    have hyk := abs_le.mp (hy k); rcases hk with h | h <;> rw [h] <;> linarith
  linarith [hbd i hi, hbd j hj]
private theorem inner_pair_pair_le_four {u v : EuclideanSpace ℝ (Fin 19)}
    (hu : u ∈ pairKissingVectors) (hv : v ∈ pairKissingVectors) (hne : u ≠ v) :
    ⟪u, v⟫_ℝ ≤ 4 := by
  rcases hu with ⟨i, j, hij, hui, huj, huz⟩; rcases hv with ⟨i', j', hij', hvi', hvj', hvz⟩
  rw [PiLp.inner_apply, sum_pair_of_zero hij fun k h1 h2 ↦ by simp [huz k h1 h2]]
  simp only [RCLike.inner_apply, conj_trivial]
  have hterm : ∀ k, u.ofLp k = 2 ∨ u.ofLp k = -2 → v.ofLp k * u.ofLp k ≤ 0 ∨
      (v.ofLp k * u.ofLp k = 4 ∧ u.ofLp k = v.ofLp k ∧ (k = i' ∨ k = j')) := fun k huk ↦ by
    by_cases h1 : k = i'
    · subst h1; rcases huk with h | h <;> rcases hvi' with g | g <;> rw [h, g] <;> norm_num
    · by_cases h2 : k = j'
      · subst h2; rcases huk with h | h <;> rcases hvj' with g | g <;> rw [h, g] <;> norm_num
      · rw [hvz k h1 h2]; norm_num
  rcases hterm i hui with hi0 | ⟨hi4, huvi, hi_mem⟩ <;>
    rcases hterm j huj with hj0 | ⟨hj4, huvj, hj_mem⟩ <;> try linarith
  exfalso; apply hne
  have hii' : i = i' :=
    Fin.ext (by rcases hi_mem with h1 | h1 <;> rcases hj_mem with h2 | h2 <;> omega)
  have hjj' : j = j' :=
    Fin.ext (by rcases hi_mem with h1 | h1 <;> rcases hj_mem with h2 | h2 <;> omega)
  subst hii' hjj'; ext k; by_cases hki : k = i
  · exact hki ▸ huvi
  · by_cases hkj : k = j
    · exact hkj ▸ huvj
    · rw [huz k hki hkj, hvz k hki hkj]

/-- The `9,984` odd-sign octad vectors in `ℝ¹⁹`, obtained by placing `±1` with an odd number of
`-1` signs on each of the `78` shortened Steiner octads and `0` elsewhere. -/
def oddSignOctadVectors : Set (EuclideanSpace ℝ (Fin 19)) :=
  {w | ∃ b ∈ shortenedOctads, ∃ d : Fin 19 → ZMod 2,
    (∀ k, b k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧
    ∀ k, w.ofLp k = if b k = 0 then 0 else if d k = 0 then 1 else -1}

/-- Definitional unfolding of `oddSignOctadVectors`. -/
theorem oddSignOctadVectors_def :
    oddSignOctadVectors = {w | ∃ b ∈ shortenedOctads, ∃ d : Fin 19 → ZMod 2,
      (∀ k, b k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧
      ∀ k, w.ofLp k = if b k = 0 then 0 else if d k = 0 then 1 else -1} := (rfl)

/-- Membership characterization for `oddSignOctadVectors`. -/
@[simp] theorem mem_oddSignOctadVectors_iff {w : EuclideanSpace ℝ (Fin 19)} :
    w ∈ oddSignOctadVectors ↔ ∃ b ∈ shortenedOctads, ∃ d : Fin 19 → ZMod 2,
      (∀ k, b k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧
      ∀ k, w.ofLp k = if b k = 0 then 0 else if d k = 0 then 1 else -1 := (Iff.rfl)

private def octadVec (b d : Fin 19 → ZMod 2) : EuclideanSpace ℝ (Fin 19) :=
  WithLp.toLp 2 fun k ↦ if b k = 0 then 0 else if d k = 0 then 1 else -1
@[simp] private theorem octadVec_ofLp (b d : Fin 19 → ZMod 2) (k : Fin 19) :
    (octadVec b d).ofLp k = if b k = 0 then 0 else if d k = 0 then 1 else -1 := rfl
private theorem mem_oddSignOctadVectors_iff_eq {w : EuclideanSpace ℝ (Fin 19)} :
    w ∈ oddSignOctadVectors ↔ ∃ b ∈ shortenedOctads, ∃ d : Fin 19 → ZMod 2,
      (∀ k, b k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧ w = octadVec b d := by
  rw [mem_oddSignOctadVectors_iff]
  refine exists_congr fun b ↦ and_congr_right fun _ ↦ exists_congr fun d ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hw ↦ by ext k; exact hw k, ?_⟩
  rintro rfl k; rfl
private theorem octadVec_inj {b₁ d₁ b₂ d₂ : Fin 19 → ZMod 2}
    (hd₁ : ∀ k, b₁ k = 0 → d₁ k = 0) (hd₂ : ∀ k, b₂ k = 0 → d₂ k = 0)
    (h : octadVec b₁ d₁ = octadVec b₂ d₂) : b₁ = b₂ ∧ d₁ = d₂ := by
  have hb : b₁ = b₂ := funext fun k ↦ by
    have hk := congrArg (fun w : EuclideanSpace ℝ (Fin 19) ↦ w.ofLp k) h
    simp only [octadVec_ofLp] at hk
    rcases zmod2_eq_zero_or_one (b₁ k) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (b₂ k) with h2 | h2 <;> simp_all
    all_goals split_ifs at hk <;> norm_num at hk
  subst hb; refine ⟨rfl, funext fun k ↦ ?_⟩
  by_cases hbk : b₁ k = 0
  · rw [hd₁ k hbk, hd₂ k hbk]
  · have hk := congrArg (fun w : EuclideanSpace ℝ (Fin 19) ↦ w.ofLp k) h
    simp only [octadVec_ofLp, hbk, ↓reduceIte] at hk; exact zmod2_eq_of_sign_eq one_ne_zero hk
private theorem card_oddVec8 :
    Fintype.card {u : Fin 8 → ZMod 2 // Odd (hammingNorm u)} = 128 := by
  let e0 : Fin 8 → ZMod 2 := Pi.single 0 1
  have he0 : hammingNorm e0 = 1 := by decide
  have hflip_invol : ∀ u : Fin 8 → ZMod 2, u + e0 + e0 = u := fun u ↦ by
    ext i; simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hflip_odd : ∀ u : Fin 8 → ZMod 2, Odd (hammingNorm (u + e0)) ↔ ¬ Odd (hammingNorm u) :=
    fun u ↦ by
      have hid := hammingNorm_add_add_two_mul_inter u e0; rw [he0] at hid
      refine ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ by omega, fun hno ↦ ?_⟩
      rcases Nat.not_odd_iff_even.mp hno with ⟨b, _⟩
      exact ⟨b - #{k : Fin 8 | u k ≠ 0 ∧ e0 k ≠ 0}, by omega⟩
  have heq := Fintype.card_congr
    ({ toFun := fun u : {u : Fin 8 → ZMod 2 // Odd (hammingNorm u)} ↦
         ⟨u.1 + e0, fun h ↦ ((hflip_odd u.1).mp h) u.2⟩
       invFun := fun v : {u : Fin 8 → ZMod 2 // ¬ Odd (hammingNorm u)} ↦
         ⟨v.1 + e0, (hflip_odd v.1).mpr v.2⟩
       left_inv := fun u ↦ Subtype.ext (hflip_invol u.1)
       right_inv := fun v ↦ Subtype.ext (hflip_invol v.1) })
  have hcompl := Fintype.card_subtype_compl (fun u : Fin 8 → ZMod 2 ↦ Odd (hammingNorm u))
  have htot : Fintype.card (Fin 8 → ZMod 2) = 256 := by norm_num [ZMod.card]
  omega
private noncomputable def octadSuppEquiv (b : shortenedOctads) :
    Fin 8 ≃ {k : Fin 19 // b.1 k ≠ 0} :=
  (Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans b.2.2)).symm
private noncomputable def extOctad (b : shortenedOctads) (u : Fin 8 → ZMod 2) (k : Fin 19) :
    ZMod 2 := if hk : b.1 k ≠ 0 then u ((octadSuppEquiv b).symm ⟨k, hk⟩) else 0
private theorem hammingNorm_extOctad (b : shortenedOctads) (u : Fin 8 → ZMod 2) :
    hammingNorm (extOctad b u) = hammingNorm u := by
  symm; refine Finset.card_bij (fun (i : Fin 8) _ ↦ (octadSuppEquiv b i).1)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (octadSuppEquiv b).injective (Subtype.ext h))
    (fun k hk ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by simpa [extOctad, (octadSuppEquiv b i).2] using hi.2⟩
  · rw [Finset.mem_filter] at hk
    have hbk : b.1 k ≠ 0 := fun h0 ↦ hk.2 (by simp [extOctad, h0])
    refine ⟨(octadSuppEquiv b).symm ⟨k, hbk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by simp⟩
    simpa [extOctad, hbk] using hk.2

/-- There are `9,984 = 78 × 128` odd-sign octad vectors in `ℝ¹⁹`. -/
theorem ncard_oddSignOctadVectors : oddSignOctadVectors.ncard = 9984 := by
  let f : shortenedOctads × {u : Fin 8 → ZMod 2 // Odd (hammingNorm u)} →
      EuclideanSpace ℝ (Fin 19) := fun p ↦ octadVec p.1.1 (extOctad p.1 p.2.1)
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ h; dsimp only [f] at h
    have ⟨hb_val, hd⟩ := octadVec_inj (fun k hk ↦ by simp [extOctad, hk])
      (fun k hk ↦ by simp [extOctad, hk]) h
    have hb : b₁ = b₂ := Subtype.ext hb_val; subst hb
    refine Prod.ext rfl (Subtype.ext <| funext fun i ↦ ?_)
    simpa [extOctad, (octadSuppEquiv b₁ i).2] using congrFun hd (octadSuppEquiv b₁ i).1
  have hrange : Set.range f = oddSignOctadVectors := by
    ext w
    simp only [Set.mem_range, Prod.exists, Subtype.exists, mem_oddSignOctadVectors_iff_eq, f]
    refine ⟨fun ⟨b, hb, u, hu, hfw⟩ ↦ ⟨b, hb, extOctad ⟨b, hb⟩ u, fun k hk ↦ by
      simp [extOctad, hk], (hammingNorm_extOctad ⟨b, hb⟩ u).symm ▸ hu, hfw.symm⟩, ?_⟩
    rintro ⟨b, hb, d, hd_supp, hd_odd, rfl⟩
    let u : Fin 8 → ZMod 2 := fun i ↦ d (octadSuppEquiv ⟨b, hb⟩ i).1
    have hdu : extOctad ⟨b, hb⟩ u = d := by
      ext k; by_cases hk : b k = 0 <;> simp [extOctad, hk, u, hd_supp]
    exact ⟨b, hb, u, by rwa [← hammingNorm_extOctad ⟨b, hb⟩ u, hdu], by rw [hdu]⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_coe_set_eq,
    ncard_shortenedOctads, Nat.card_eq_fintype_card, card_oddVec8]

private theorem norm_sq_octadVec {b d : Fin 19 → ZMod 2} (hb : b ∈ shortenedOctads) :
    ‖octadVec b d‖ ^ 2 = 8 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hpt : ∀ k : Fin 19, ‖(octadVec b d).ofLp k‖ ^ 2 = if b k ≠ 0 then (1 : ℝ) else 0 :=
    fun k ↦ by
      simp only [octadVec_ofLp, Real.norm_eq_abs, sq_abs]; split_ifs <;> norm_num; simp_all
  simp_rw [hpt, Finset.sum_boole]; exact_mod_cast hb.2
private theorem abs_octadVec_le_one (b d : Fin 19 → ZMod 2) (k : Fin 19) :
    |(octadVec b d).ofLp k| ≤ 1 := by simp only [octadVec_ofLp]; split_ifs <;> norm_num
private theorem inner_oddSignOctad_oddSignOctad_le_four {w₁ w₂ : EuclideanSpace ℝ (Fin 19)}
    (hw₁ : w₁ ∈ oddSignOctadVectors) (hw₂ : w₂ ∈ oddSignOctadVectors) (hne : w₁ ≠ w₂) :
    ⟪w₁, w₂⟫_ℝ ≤ 4 := by
  rcases mem_oddSignOctadVectors_iff_eq.mp hw₁ with ⟨b₁, hb₁, d₁, hd₁_supp, hd₁_odd, rfl⟩
  rcases mem_oddSignOctadVectors_iff_eq.mp hw₂ with ⟨b₂, hb₂, d₂, hd₂_supp, hd₂_odd, rfl⟩
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  by_cases hb : b₁ ≠ b₂
  · have hle : ∑ k : Fin 19, (octadVec b₂ d₂).ofLp k * (octadVec b₁ d₁).ofLp k ≤
        ∑ k : Fin 19, if b₁ k ≠ 0 ∧ b₂ k ≠ 0 then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun k _ ↦ by
        simp only [octadVec_ofLp]; split_ifs <;> norm_num <;> simp_all
    rw [Finset.sum_boole] at hle
    exact hle.trans (by exact_mod_cast card_support_inter_le_four_of_shortenedOctads hb₁ hb₂ hb)
  · rw [not_ne_iff] at hb; subst hb
    have hpos : 0 < hammingNorm (d₁ + d₂) :=
      hammingNorm_pos_iff.mpr fun h ↦ hne (pi_zmod2_add_eq_zero h ▸ rfl)
    have hge2 : 2 ≤ hammingNorm (d₁ + d₂) := by
      have hid := hammingNorm_add_add_two_mul_inter d₁ d₂
      rcases hd₁_odd.add_odd hd₂_odd with ⟨m, _⟩; omega
    have hpt : ∀ k : Fin 19, (octadVec b₁ d₂).ofLp k * (octadVec b₁ d₁).ofLp k =
        (if b₁ k ≠ 0 then (1 : ℝ) else 0) - 2 * (if (d₁ + d₂) k ≠ 0 then (1 : ℝ) else 0) :=
      fun k ↦ by
        simp only [octadVec_ofLp]; by_cases hbk : b₁ k = 0
        · simp [hbk, hd₁_supp k hbk, hd₂_supp k hbk]
        · simp only [hbk, ↓reduceIte, ne_eq, not_false_eq_true, Pi.add_apply]
          rcases zmod2_eq_zero_or_one (d₁ k) with hu | hu <;>
            rcases zmod2_eq_zero_or_one (d₂ k) with hv | hv <;>
            simp [hu, hv, CharTwo.add_self_eq_zero] <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    have hb8 : (hammingNorm b₁ : ℝ) = 8 := by exact_mod_cast hb₁.2
    have hd2 : (2 : ℝ) ≤ (hammingNorm (d₁ + d₂) : ℝ) := by exact_mod_cast hge2
    change (hammingNorm b₁ : ℝ) - 2 * (hammingNorm (d₁ + d₂) : ℝ) ≤ 4; linarith

/-- The `10,668`-vector base Cohn--Li kissing configuration in `ℝ¹⁹` of radius `√2` around `0`. -/
def cohnLiBaseConfig : Set (EuclideanSpace ℝ (Fin 19)) :=
  pairKissingVectors ∪ oddSignOctadVectors

/-- Definitional unfolding of `cohnLiBaseConfig`. -/
theorem cohnLiBaseConfig_def :
    cohnLiBaseConfig = pairKissingVectors ∪ oddSignOctadVectors := (rfl)

/-- `pairKissingVectors` and `oddSignOctadVectors` are disjoint. -/
theorem disjoint_pair_oddSignOctad : Disjoint pairKissingVectors oddSignOctadVectors := by
  rw [Set.disjoint_left]; rintro v ⟨i, _, _, hi, _, _⟩ hv_oct
  rcases mem_oddSignOctadVectors_iff_eq.mp hv_oct with ⟨b, _, d, _, _, rfl⟩
  have h1 : |(octadVec b d).ofLp i| = 2 := by rcases hi with h | h <;> rw [h] <;> norm_num
  linarith [abs_octadVec_le_one b d i]

/-- The `10,668`-point base set `cohnLiBaseConfig` is a radius-`√2` kissing configuration
around `0` in `ℝ¹⁹`. -/
theorem isKissingConfiguration_cohnLiBaseConfig :
    EuclideanGeometry.IsKissingConfiguration (Real.sqrt 2) 0 cohnLiBaseConfig := by
  have hpo : ∀ {u w}, u ∈ pairKissingVectors → w ∈ oddSignOctadVectors → ⟪u, w⟫_ℝ ≤ 4 := by
    intro u w hu hw; rcases mem_oddSignOctadVectors_iff_eq.mp hw with ⟨b, _, d, _, _, rfl⟩
    exact inner_pairKissingVectors_le hu (abs_octadVec_le_one b d)
  rw [isKissingConfiguration_sqrt_two_iff]; refine ⟨?_, ?_⟩
  · rintro x (hx_pair | hx_oct)
    · exact norm_sq_of_mem_pairKissingVectors hx_pair
    · rcases mem_oddSignOctadVectors_iff_eq.mp hx_oct with ⟨b, hb, _, _, _, rfl⟩
      exact norm_sq_octadVec hb
  · rintro x (hx_pair | hx_oct) y (hy_pair | hy_oct) hne
    · exact inner_pair_pair_le_four hx_pair hy_pair hne
    · exact hpo hx_pair hy_oct
    · rw [real_inner_comm]; exact hpo hy_pair hx_oct
    · exact inner_oddSignOctad_oddSignOctad_le_four hx_oct hy_oct hne

/-- The base configuration `cohnLiBaseConfig` has cardinality `10,668`. -/
theorem ncard_cohnLiBaseConfig : cohnLiBaseConfig.ncard = 10668 := by
  have hfin := isKissingConfiguration_cohnLiBaseConfig.finite
  rw [cohnLiBaseConfig_def, Set.ncard_union_eq disjoint_pair_oddSignOctad
    (hfin.subset Set.subset_union_left) (hfin.subset Set.subset_union_right),
    ncard_pairKissingVectors, ncard_oddSignOctadVectors]

/-! ### 4. Adjoining odd-sign codeword vectors and `19`-dimensional kissing bound -/

/-- Squared norm of every odd-sign codeword vector `oddSignCodeVec c` equals `8`. -/
@[simp] theorem norm_sq_oddSignCodeVec (c : Fin 19 → ZMod 2) : ‖oddSignCodeVec c‖ ^ 2 = 8 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hpt : ∀ k : Fin 19, ‖(oddSignCodeVec c).ofLp k‖ ^ 2 = 8 / 19 := fun k ↦ by
    simp only [oddSignCodeVec_ofLp, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 / 19)]; split_ifs <;> norm_num
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- The odd-sign codeword map `oddSignCodeVec` is injective. -/
theorem oddSignCodeVec_injective : Function.Injective oddSignCodeVec := fun c₁ c₂ h ↦ by
  ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 19) ↦ v.ofLp k) h
  have hpos : (Real.sqrt (8 / 19) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact zmod2_eq_of_sign_eq one_ne_zero
    (mul_left_cancel₀ hpos (by simpa only [oddSignCodeVec_ofLp] using hk))

/-- For any binary set `C`, `cohnLiBaseConfig` is disjoint from `oddSignCodeVec '' C`. -/
theorem disjoint_cohnLiBaseConfig_oddSignCodeVec (C : Set (Fin 19 → ZMod 2)) :
    Disjoint cohnLiBaseConfig (oddSignCodeVec '' C) := by
  rw [Set.disjoint_left]; rintro x hx ⟨c, _, rfl⟩
  have hcode : ∀ k : Fin 19, ((oddSignCodeVec c).ofLp k) ^ 2 = 8 / 19 := fun k ↦ by
    simp only [oddSignCodeVec_ofLp, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 / 19)]
    split_ifs <;> norm_num
  rcases hx with ⟨i, _, _, hi, _, _⟩ | hx_oct
  · have hpair : ((oddSignCodeVec c).ofLp i) ^ 2 = 4 := by
      rcases hi with h | h <;> rw [h] <;> norm_num
    linarith [hcode i]
  · rcases mem_oddSignOctadVectors_iff_eq.mp hx_oct with ⟨b, _, d, _, _, heq⟩
    have hoct : ((oddSignCodeVec c).ofLp 0) ^ 2 = 0 ∨ ((oddSignCodeVec c).ofLp 0) ^ 2 = 1 := by
      rw [heq, octadVec_ofLp]; split_ifs <;> norm_num
    rcases hoct with h0 | h1 <;> linarith [hcode 0]

private theorem abs_oddSignCodeVec_le_one (c : Fin 19 → ZMod 2) (k : Fin 19) :
    |(oddSignCodeVec c).ofLp k| ≤ 1 := by
  simp only [oddSignCodeVec_ofLp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : |if c k = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  rw [hs, mul_one]; exact Real.sqrt_le_one.mpr (by norm_num)
private theorem inner_oddSignOctad_oddSignCodeVec_le_four {w : EuclideanSpace ℝ (Fin 19)}
    (hw : w ∈ oddSignOctadVectors) {c : Fin 19 → ZMod 2} (hc : c ∈ ambientCodeD) :
    ⟪w, oddSignCodeVec c⟫_ℝ ≤ 4 := by
  rcases mem_oddSignOctadVectors_iff_eq.mp hw with ⟨b, hb, d, hd_supp, hd_odd, rfl⟩
  let cB : Fin 19 → ZMod 2 := fun k ↦ b k * c k
  have hcB_even : Even (hammingNorm cB) := by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have hsum : ∑ k : Fin 19, cB k = (hammingNorm cB : ZMod 2) := by
      simp only [hammingNorm, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rcases zmod2_eq_zero_or_one (cB k) with h | h <;> simp [h]
    exact hsum ▸ Submodule.mem_euclideanDual'.mp hb.1 c hc
  have hge1 : 1 ≤ hammingNorm (d + cB) := by
    have hid := hammingNorm_add_add_two_mul_inter d cB
    rcases hd_odd.add_even hcB_even with ⟨m, _⟩; omega
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  have hpt : ∀ k : Fin 19, (oddSignCodeVec c).ofLp k * (octadVec b d).ofLp k =
      Real.sqrt (8 / 19) *
        ((if b k ≠ 0 then (1 : ℝ) else 0) - 2 * (if (d + cB) k ≠ 0 then (1 : ℝ) else 0)) :=
    fun k ↦ by
      simp only [oddSignCodeVec_ofLp, octadVec_ofLp, Pi.add_apply, cB]
      rcases zmod2_eq_zero_or_one (b k) with hbk | hbk
      · simp [hbk, hd_supp k hbk]
      · simp only [hbk, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, one_mul]
        rcases zmod2_eq_zero_or_one (d k) with hd | hd <;>
          rcases zmod2_eq_zero_or_one (c k) with hc0 | hc0 <;>
          simp [hd, hc0, CharTwo.add_self_eq_zero] <;> ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  change Real.sqrt (8 / 19) * ((hammingNorm b : ℝ) - 2 * (hammingNorm (d + cB) : ℝ)) ≤ 4
  have hb8 : (hammingNorm b : ℝ) = 8 := by exact_mod_cast hb.2
  have h1 : (1 : ℝ) ≤ (hammingNorm (d + cB) : ℝ) := by exact_mod_cast hge1
  have hsq : (6 * Real.sqrt (8 / 19)) ^ 2 ≤ 4 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 / 19)]; norm_num
  nlinarith [Real.sqrt_nonneg (8 / 19 : ℝ)]
private theorem inner_oddSignCodeVec_le_four {c₁ c₂ : Fin 19 → ZMod 2}
    (hdist : 5 ≤ hammingDist c₁ c₂) : ⟪oddSignCodeVec c₁, oddSignCodeVec c₂⟫_ℝ ≤ 4 := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  have hpt : ∀ k : Fin 19, (oddSignCodeVec c₂).ofLp k * (oddSignCodeVec c₁).ofLp k =
      (8 / 19 : ℝ) * (1 - 2 * (if c₁ k ≠ c₂ k then (1 : ℝ) else 0)) := fun k ↦ by
    simp only [oddSignCodeVec_ofLp]
    rcases zmod2_eq_zero_or_one (c₁ k) with hc1 | hc1 <;>
      rcases zmod2_eq_zero_or_one (c₂ k) with hc2 | hc2 <;>
      (rw [hc1, hc2]; ring_nf; rw [Real.sq_sqrt (by positivity)]; norm_num)
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  have hd5 : (5 : ℝ) ≤ (hammingDist c₁ c₂ : ℝ) := by exact_mod_cast hdist
  change (8 / 19 : ℝ) * (19 - 2 * (hammingDist c₁ c₂ : ℝ)) ≤ 4; linarith

/-- **Cohn--Li Odd-Sign Adjoining Theorem**: for any subset `C ⊆ ambientCodeD` whose distinct
codewords have Hamming distance at least `5`, adjoining `oddSignCodeVec '' C` to
`cohnLiBaseConfig` produces a radius-`√2` kissing configuration around `0` in `ℝ¹⁹`. -/
theorem isKissingConfiguration_cohnLiAdjoin {C : Set (Fin 19 → ZMod 2)}
    (hCD : C ⊆ (ambientCodeD : Set (Fin 19 → ZMod 2)))
    (hdist : C.Pairwise fun x y ↦ 5 ≤ hammingDist x y) :
    EuclideanGeometry.IsKissingConfiguration (Real.sqrt 2) 0
      (cohnLiBaseConfig ∪ oddSignCodeVec '' C) := by
  have hbc : ∀ {x c}, x ∈ cohnLiBaseConfig → c ∈ C → ⟪x, oddSignCodeVec c⟫_ℝ ≤ 4 := by
    rintro x c (hx_pair | hx_oct) hc
    · exact inner_pairKissingVectors_le hx_pair (abs_oddSignCodeVec_le_one c)
    · exact inner_oddSignOctad_oddSignCodeVec_le_four hx_oct (hCD hc)
  rw [isKissingConfiguration_sqrt_two_iff]
  have hbase := isKissingConfiguration_sqrt_two_iff.mp isKissingConfiguration_cohnLiBaseConfig
  refine ⟨?_, ?_⟩
  · rintro x (hx_base | ⟨c, _, rfl⟩)
    · exact hbase.1 x hx_base
    · exact norm_sq_oddSignCodeVec c
  · rintro x (hx_base | ⟨c₁, hc₁, rfl⟩) y (hy_base | ⟨c₂, hc₂, rfl⟩) hne
    · exact hbase.2 hx_base hy_base hne
    · exact hbc hx_base hc₂
    · rw [real_inner_comm]; exact hbc hy_base hc₁
    · exact inner_oddSignCodeVec_le_four (hdist hc₁ hc₂ fun h ↦ hne (congrArg oddSignCodeVec h))

/-- Cardinality of the adjoined configuration `cohnLiBaseConfig ∪ oddSignCodeVec '' C`. -/
theorem ncard_cohnLiAdjoin (C : Set (Fin 19 → ZMod 2)) :
    (cohnLiBaseConfig ∪ oddSignCodeVec '' C).ncard = 10668 + C.ncard := by
  rw [Set.ncard_union_eq (disjoint_cohnLiBaseConfig_oddSignCodeVec C)
    isKissingConfiguration_cohnLiBaseConfig.finite ((Set.toFinite C).image oddSignCodeVec),
    ncard_cohnLiBaseConfig, Set.ncard_image_of_injective C oddSignCodeVec_injective]

/-- Every subset `C ⊆ ambientCodeD` with pairwise Hamming distance at least `5` yields the
`19`-dimensional kissing number lower bound `10668 + C.ncard ≤ kissingNumber 19`. -/
theorem kissingNumber_nineteen_ge_of_code {C : Set (Fin 19 → ZMod 2)}
    (hCD : C ⊆ (ambientCodeD : Set (Fin 19 → ZMod 2)))
    (hdist : C.Pairwise fun x y ↦ 5 ≤ hammingDist x y) :
    10668 + C.ncard ≤ EuclideanGeometry.kissingNumber 19 :=
  ncard_cohnLiAdjoin C ▸ (isKissingConfiguration_cohnLiAdjoin hCD hdist).ncard_le_kissingNumber

/-- Convenience form of `isKissingConfiguration_cohnLiAdjoin` stated via `Set.hammingMinDist`. -/
theorem isKissingConfiguration_cohnLiAdjoin_of_hammingMinDist {C : Set (Fin 19 → ZMod 2)}
    (hCD : C ⊆ (ambientCodeD : Set (Fin 19 → ZMod 2)))
    (hC : C.Nontrivial) (hmin : 5 ≤ Set.hammingMinDist C) :
    EuclideanGeometry.IsKissingConfiguration (Real.sqrt 2) 0
      (cohnLiBaseConfig ∪ oddSignCodeVec '' C) :=
  isKissingConfiguration_cohnLiAdjoin hCD ((Set.le_hammingMinDist_iff hC).mp hmin)

/-- Convenience form of `kissingNumber_nineteen_ge_of_code` stated via `Set.hammingMinDist`. -/
theorem kissingNumber_nineteen_ge_of_hammingMinDist {C : Set (Fin 19 → ZMod 2)}
    (hCD : C ⊆ (ambientCodeD : Set (Fin 19 → ZMod 2)))
    (hC : C.Nontrivial) (hmin : 5 ≤ Set.hammingMinDist C) :
    10668 + C.ncard ≤ EuclideanGeometry.kissingNumber 19 :=
  kissingNumber_nineteen_ge_of_code hCD ((Set.le_hammingMinDist_iff hC).mp hmin)

end Papers.arxiv_2603_10425
