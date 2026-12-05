module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Modulus Bounds and Tang–Zhang Characteristic Quantities for arXiv:2608.15558

This module formalizes the foundational matrix-modulus positivity, Loewner monotonicity, and
universal sum bounds together with the Tang–Zhang characteristic root `x_{p,m}`, sharp constant
`C^TZ_{p,m}`, and equiangular inner-product parameter `s_{p,m}` for `arXiv:2608.15558`.

## Main declarations

- **Modulus sums, Loewner monotonicity, and universal `m`-bounds**:
  `Papers.arxiv_2608_15558.sum_abs_posSemidef`,
  `Papers.arxiv_2608_15558.sum_abs_eq_zero_iff`,
  `Papers.arxiv_2608_15558.sum_abs_ne_zero_of_ne_zero`,
  `Papers.arxiv_2608_15558.schattenNorm_sum_abs_pos`,
  `Papers.arxiv_2608_15558.l2_opNorm_sum_abs_pos`,
  `Papers.arxiv_2608_15558.schattenNorm_mono_of_posSemidef`,
  `Papers.arxiv_2608_15558.l2_opNorm_mono_of_posSemidef`,
  `Papers.arxiv_2608_15558.schattenNorm_one_of_posSemidef`,
  `Papers.arxiv_2608_15558.schattenNorm_abs`,
  `Papers.arxiv_2608_15558.schattenNorm_sum_le_card_mul_sum_abs`,
  `Papers.arxiv_2608_15558.l2_opNorm_sum_le_card_mul_sum_abs`.
- **Tang–Zhang root, constant, and equiangular inner-product parameter**:
  `Papers.arxiv_2608_15558.existsUnique_tangZhangRoot`,
  `Papers.arxiv_2608_15558.tangZhangRoot` (`_def`, `one_lt_tangZhangRoot`, `tangZhangRoot_pos`,
  `tangZhangRoot_sub_eq_zero`, `tangZhangRoot_rpow_eq`, `eq_tangZhangRoot_of_sub_eq_zero`,
  `tangZhangRoot_lt_iff`, `lt_tangZhangRoot_iff`),
  `Papers.arxiv_2608_15558.tangZhangConst` (`_def`, `tangZhangConst_pos`,
  `one_lt_tangZhangConst`),
  `Papers.arxiv_2608_15558.tangZhangInner` (`_def`, `tangZhangInner_pos`,
  `tangZhangInner_lt_one`).

## Source correspondence

Corresponds to Section 1 of `paper.tex` (`arXiv:2608.15558`):
- Denominator nonvanishing (Section 1): `sum_abs_eq_zero_iff`, `schattenNorm_sum_abs_pos`,
  `l2_opNorm_sum_abs_pos`.
- `\label{eq:root-general}` and `\label{eq:TZ}`: `existsUnique_tangZhangRoot`, `tangZhangRoot`,
  `tangZhangConst`, `tangZhangInner`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Filter Matrix Set Topology
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### Modulus Positivity, Loewner Monotonicity, and Universal Sum Bounds -/

section ModulusAndSumBounds

section ModulusBasic

attribute [local instance] Classical.decEq

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Any finite sum of matrix moduli `∑ k, CFC.abs (A k)` is positive semidefinite. -/
theorem sum_abs_posSemidef {α : Type*} [Fintype α] (A : α → Matrix ι ι 𝕜) :
    (∑ k : α, CFC.abs (A k)).PosSemidef :=
  posSemidef_sum _ fun k _ ↦ posSemidef_abs (A k)

/-- A finite sum of matrix moduli vanishes if and only if every summand matrix vanishes. -/
theorem sum_abs_eq_zero_iff {α : Type*} [Fintype α] (A : α → Matrix ι ι 𝕜) :
    (∑ k : α, CFC.abs (A k)) = 0 ↔ ∀ k, A k = 0 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ Finset.sum_eq_zero fun k _ ↦ by rw [h k, CFC.abs_zero]⟩
  have hle : CFC.abs (A k) ≤ ∑ j : α, CFC.abs (A j) :=
    Finset.single_le_sum (fun j _ ↦ CFC.abs_nonneg (A j)) (Finset.mem_univ k)
  have habs0 : CFC.abs (A k) = 0 := le_antisymm (h ▸ hle) (CFC.abs_nonneg (A k))
  have hgram : (A k)ᴴ * A k = 0 := by rw [← abs_mul_self (A k), habs0, mul_zero]
  exact conjTranspose_mul_self_eq_zero.mp hgram

/-- For a non-identically-zero finite family `A`, the sum of moduli `∑ k, CFC.abs (A k)` is
nonzero. -/
theorem sum_abs_ne_zero_of_ne_zero {α : Type*} [Fintype α] {A : α → Matrix ι ι 𝕜}
    (hA : A ≠ 0) : ∑ k : α, CFC.abs (A k) ≠ 0 := by
  intro h
  exact hA (funext ((sum_abs_eq_zero_iff A).mp h))

end ModulusBasic

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For `0 < p` and a nonzero finite family `A`, `schattenNorm p (∑ k, CFC.abs (A k))` is
strictly positive. -/
theorem schattenNorm_sum_abs_pos {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p)
    {A : α → Matrix ι ι 𝕜} (hA : A ≠ 0) :
    0 < schattenNorm p (∑ k : α, CFC.abs (A k)) :=
  lt_of_le_of_ne (schattenNorm_nonneg p _)
    (Ne.symm ((schattenNorm_eq_zero_iff hp).not.mpr (sum_abs_ne_zero_of_ne_zero hA)))

/-- For a nonzero finite family `A`, the Euclidean operator norm `‖∑ k, CFC.abs (A k)‖` is
strictly positive. -/
theorem l2_opNorm_sum_abs_pos {α : Type*} [Fintype α] {A : α → Matrix ι ι 𝕜} (hA : A ≠ 0) :
    0 < ‖∑ k : α, CFC.abs (A k)‖ :=
  norm_pos_iff.mpr (sum_abs_ne_zero_of_ne_zero hA)

private lemma singularValues_mono_of_posSemidef {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) (k : Fin (Fintype.card ι)) :
    A.toEuclideanLin.singularValues k ≤ B.toEuclideanLin.singularValues k := by
  rw [singularValues_toEuclideanLin_of_posSemidef hA k,
    singularValues_toEuclideanLin_of_posSemidef hB k]
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian)
    (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian) finrank_euclideanSpace (fun x ↦ ?_) k
  have hdiff : (B - A).PosSemidef := le_iff.mp hAB
  have hnonneg : 0 ≤ RCLike.re ⟪x, (B - A).toEuclideanLin x⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm]
    exact hdiff.re_dotProduct_nonneg x.ofLp
  have hsym (M : Matrix ι ι 𝕜) :
      RCLike.re ⟪M.toEuclideanLin x, x⟫_𝕜 = RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm]
  rw [hsym A, hsym B]
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub] at hnonneg
  linarith

/-- **Loewner monotonicity of the Schatten `p`-quasinorm** on positive semidefinite matrices for
`0 < p`. -/
theorem schattenNorm_mono_of_posSemidef {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) {p : ℝ} (hp : 0 < p) :
    schattenNorm p A ≤ schattenNorm p B := by
  rw [schattenNorm_def, schattenNorm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg i)
      (singularValues_mono_of_posSemidef hA hB hAB i) hp.le)
    (one_div_pos.mpr hp).le

/-- **Loewner monotonicity of the Euclidean operator norm** on positive semidefinite matrices. -/
theorem l2_opNorm_mono_of_posSemidef {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim A 0, norm_zero]; exact norm_nonneg _
  · rw [hA.l2_opNorm_eq_eigenvalues₀_zero, hB.l2_opNorm_eq_eigenvalues₀_zero,
      ← singularValues_toEuclideanLin_of_posSemidef hA,
      ← singularValues_toEuclideanLin_of_posSemidef hB]
    exact singularValues_mono_of_posSemidef hA hB hAB ⟨0, Fintype.card_pos⟩

/-- For a positive semidefinite matrix `A`, the nuclear norm `schattenNorm 1 A` equals
`re (trace A)`. -/
theorem schattenNorm_one_of_posSemidef {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    schattenNorm 1 A = RCLike.re A.trace := by
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hA, CFC.rpow_one A hA.nonneg, div_one,
    Real.rpow_one]

/-- For every real exponent `p` and square matrix `A`, the matrix modulus `CFC.abs A` has the
same Schatten `p`-quasinorm as `A`. -/
theorem schattenNorm_abs (p : ℝ) (A : Matrix ι ι 𝕜) :
    schattenNorm p (CFC.abs A) = schattenNorm p A := by
  rw [schattenNorm_eq_re_trace_rpow, schattenNorm_eq_re_trace_rpow, CFC.cfcAbs_cfcAbs]

/-- Triangle inequality for `Matrix.schattenNorm` over finite sums (`1 ≤ p`). -/
theorem schattenNorm_finset_sum_le {α : Type*} (s : Finset α) {p : ℝ} (hp : 1 ≤ p)
    (f : α → Matrix ι ι 𝕜) :
    schattenNorm p (∑ k ∈ s, f k) ≤ ∑ k ∈ s, schattenNorm p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schattenNorm_zero (zero_lt_one.trans_le hp)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenNorm_add_le hp _ _).trans (add_le_add le_rfl ih)

/-- **Universal `m`-bound for the Schatten `p`-norm** (`1 ≤ p`): for any `m`-tuple `A` of square
matrices, `schattenNorm p (∑ k, A k) ≤ m * schattenNorm p (∑ k, CFC.abs (A k))`. -/
theorem schattenNorm_sum_le_card_mul_sum_abs {p : ℝ} {m : ℕ} (hp : 1 ≤ p)
    (A : Fin m → Matrix ι ι 𝕜) :
    schattenNorm p (∑ k, A k) ≤ (m : ℝ) * schattenNorm p (∑ k, CFC.abs (A k)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc schattenNorm p (∑ k, A k)
      ≤ ∑ k : Fin m, schattenNorm p (A k) := schattenNorm_finset_sum_le Finset.univ hp A
    _ ≤ ∑ _k : Fin m, schattenNorm p (∑ j, CFC.abs (A j)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← schattenNorm_abs p (A k)]
        exact schattenNorm_mono_of_posSemidef (posSemidef_abs (A k)) (sum_abs_posSemidef A)
          (Finset.single_le_sum (fun j _ ↦ CFC.abs_nonneg (A j)) (Finset.mem_univ k)) hp0
    _ = (m : ℝ) * schattenNorm p (∑ j, CFC.abs (A j)) := by simp

/-- **Universal `m`-bound for the Euclidean operator norm**: for any `m`-tuple `A` of square
matrices, `‖∑ k, A k‖ ≤ m * ‖∑ k, CFC.abs (A k)‖`. -/
theorem l2_opNorm_sum_le_card_mul_sum_abs {m : ℕ} (A : Fin m → Matrix ι ι 𝕜) :
    ‖∑ k, A k‖ ≤ (m : ℝ) * ‖∑ k, CFC.abs (A k)‖ := by
  calc ‖∑ k, A k‖
      ≤ ∑ k : Fin m, ‖A k‖ := norm_sum_le Finset.univ A
    _ ≤ ∑ _k : Fin m, ‖∑ j, CFC.abs (A j)‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← norm_abs (A k)]
        exact l2_opNorm_mono_of_posSemidef (posSemidef_abs (A k)) (sum_abs_posSemidef A)
          (Finset.single_le_sum (fun j _ ↦ CFC.abs_nonneg (A j)) (Finset.mem_univ k))
    _ = (m : ℝ) * ‖∑ j, CFC.abs (A j)‖ := by simp

end ModulusAndSumBounds

/-! ### Tang–Zhang Root, Constant, and Equiangular Inner-Product Parameter -/

section TangZhangRootAndConst

private lemma tangZhangPoly_eq_mul {p : ℝ} (m : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ p - 2 * x - ((m : ℝ) - 1) = x * (x ^ (p - 1) - ((m : ℝ) - 1) / x - 2) := by
  have hrpow : x * x ^ (p - 1) = x ^ p := by
    calc x * x ^ (p - 1)
        = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (p - 1)) := (Real.rpow_add hx 1 (p - 1)).symm
      _ = x ^ p := by ring_nf
  have hdiv : x * (((m : ℝ) - 1) / x) = (m : ℝ) - 1 := mul_div_cancel₀ _ hx.ne'
  calc x ^ p - 2 * x - ((m : ℝ) - 1)
      = x * x ^ (p - 1) - x * (((m : ℝ) - 1) / x) - 2 * x := by rw [hrpow, hdiv]; ring
    _ = x * (x ^ (p - 1) - ((m : ℝ) - 1) / x - 2) := by ring

private lemma strictMonoOn_tangZhangAux {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    StrictMonoOn (fun x : ℝ ↦ x ^ (p - 1) - ((m : ℝ) - 1) / x - 2) (Ioi 0) := by
  intro x hx y hy hxy
  have hm1 : 0 ≤ (m : ℝ) - 1 := by
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hrpow : x ^ (p - 1) < y ^ (p - 1) :=
    Real.rpow_lt_rpow (le_of_lt hx) hxy (sub_pos.mpr hp)
  have hdiv : ((m : ℝ) - 1) / y ≤ ((m : ℝ) - 1) / x :=
    div_le_div_of_nonneg_left hm1 hx hxy.le
  linarith

/-- For every `1 < p` and `1 ≤ m`, the equation `x ^ p - 2 * x - (m - 1) = 0` has a unique real
solution `x > 1`. -/
theorem existsUnique_tangZhangRoot {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    ∃! x : ℝ, 1 < x ∧ x ^ p - 2 * x - ((m : ℝ) - 1) = 0 := by
  let φ : ℝ → ℝ := fun x ↦ x ^ (p - 1) - ((m : ℝ) - 1) / x - 2
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hm_cast : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
  let b : ℝ := ((m : ℝ) + 2) ^ (1 / (p - 1))
  have hb_gt : 1 < b := Real.one_lt_rpow (by linarith) (one_div_pos.mpr hp1)
  have hb_rpow : b ^ (p - 1) = (m : ℝ) + 2 := by
    dsimp only [b]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hφ1 : φ 1 < 0 := by
    simp only [φ, Real.one_rpow, div_one]; linarith
  have hφb : 0 < φ b := by
    have hdiv_le : ((m : ℝ) - 1) / b ≤ (m : ℝ) - 1 := div_le_self hm1 hb_gt.le
    dsimp only [φ]; rw [hb_rpow]; linarith
  have hcont : ContinuousOn φ (Icc 1 b) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx.1
    refine (((Real.continuousAt_rpow_const x (p - 1) (Or.inl hx0.ne')).sub
      (continuousAt_const.div continuousAt_id hx0.ne')).sub continuousAt_const).continuousWithinAt
  obtain ⟨x, hxIcc, hφx⟩ := intermediate_value_Icc hb_gt.le hcont ⟨hφ1.le, hφb.le⟩
  have hx1 : 1 < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by subst h; linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  dsimp only [φ] at hφx
  refine ⟨x, ⟨hx1, by rw [tangZhangPoly_eq_mul m hx0, hφx, mul_zero]⟩, ?_⟩
  rintro y ⟨hy1, hy0⟩
  have hy_pos : 0 < y := zero_lt_one.trans hy1
  have hφy : φ y = 0 := by
    rw [tangZhangPoly_eq_mul m hy_pos, mul_eq_zero] at hy0
    exact hy0.resolve_left hy_pos.ne'
  exact (strictMonoOn_tangZhangAux hp hm).injOn hy_pos hx0 (hφy.trans hφx.symm)

/-- The **Tang–Zhang characteristic root** `x_{p,m} > 1` solving `x^p - 2 x - (m - 1) = 0` for
`1 < p` and `1 ≤ m` (defaulting to `0` outside that domain). -/
def tangZhangRoot (p : ℝ) (m : ℕ) : ℝ :=
  if h : 1 < p ∧ 1 ≤ m then (existsUnique_tangZhangRoot h.1 h.2).choose else 0

/-- Definitional expansion of `tangZhangRoot`. -/
theorem tangZhangRoot_def (p : ℝ) (m : ℕ) :
    tangZhangRoot p m =
      if h : 1 < p ∧ 1 ≤ m then (existsUnique_tangZhangRoot h.1 h.2).choose else 0 := by
  delta tangZhangRoot; rfl

/-- For `1 < p` and `1 ≤ m`, `1 < tangZhangRoot p m`. -/
theorem one_lt_tangZhangRoot {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    1 < tangZhangRoot p m := by
  have heq : tangZhangRoot p m = (existsUnique_tangZhangRoot hp hm).choose := by
    simp only [tangZhangRoot_def, hp, hm, and_self, ↓reduceDIte]
  exact heq ▸ (existsUnique_tangZhangRoot hp hm).choose_spec.1.1

/-- For `1 < p` and `1 ≤ m`, `0 < tangZhangRoot p m`. -/
theorem tangZhangRoot_pos {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    0 < tangZhangRoot p m :=
  zero_lt_one.trans (one_lt_tangZhangRoot hp hm)

/-- Defining equation `(tangZhangRoot p m) ^ p - 2 * tangZhangRoot p m - (m - 1) = 0` for `1 < p`
and `1 ≤ m`. -/
theorem tangZhangRoot_sub_eq_zero {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    (tangZhangRoot p m) ^ p - 2 * tangZhangRoot p m - ((m : ℝ) - 1) = 0 := by
  have heq : tangZhangRoot p m = (existsUnique_tangZhangRoot hp hm).choose := by
    simp only [tangZhangRoot_def, hp, hm, and_self, ↓reduceDIte]
  exact heq ▸ (existsUnique_tangZhangRoot hp hm).choose_spec.1.2

/-- Power identity `(tangZhangRoot p m) ^ p = 2 * tangZhangRoot p m + (m - 1)` for `1 < p` and
`1 ≤ m`. -/
theorem tangZhangRoot_rpow_eq {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    (tangZhangRoot p m) ^ p = 2 * tangZhangRoot p m + ((m : ℝ) - 1) := by
  linarith [tangZhangRoot_sub_eq_zero hp hm]

/-- Uniqueness characterization of `tangZhangRoot`: any `x > 1` solving
`x ^ p - 2 * x - (m - 1) = 0` equals `tangZhangRoot p m` (`1 < p`, `1 ≤ m`). -/
theorem eq_tangZhangRoot_of_sub_eq_zero {p : ℝ} {m : ℕ} {x : ℝ} (hp : 1 < p) (hm : 1 ≤ m)
    (hx : 1 < x) (hsub : x ^ p - 2 * x - ((m : ℝ) - 1) = 0) :
    x = tangZhangRoot p m := by
  have heq : tangZhangRoot p m = (existsUnique_tangZhangRoot hp hm).choose := by
    simp only [tangZhangRoot_def, hp, hm, and_self, ↓reduceDIte]
  exact heq.symm ▸ (existsUnique_tangZhangRoot hp hm).choose_spec.2 x ⟨hx, hsub⟩

/-- Order characterization above `tangZhangRoot`: for `1 < p`, `1 ≤ m`, and `0 < y`,
`tangZhangRoot p m < y ↔ 0 < y ^ p - 2 * y - (m - 1)`. -/
theorem tangZhangRoot_lt_iff {p : ℝ} {m : ℕ} {y : ℝ} (hp : 1 < p) (hm : 1 ≤ m) (hy : 0 < y) :
    tangZhangRoot p m < y ↔ 0 < y ^ p - 2 * y - ((m : ℝ) - 1) := by
  set x₀ := tangZhangRoot p m
  have hx₀ : 0 < x₀ := tangZhangRoot_pos hp hm
  have hφ₀ : x₀ ^ (p - 1) - ((m : ℝ) - 1) / x₀ - 2 = 0 := by
    have h0 := tangZhangRoot_sub_eq_zero hp hm
    rw [tangZhangPoly_eq_mul m hx₀, mul_eq_zero] at h0
    exact h0.resolve_left hx₀.ne'
  rw [← (strictMonoOn_tangZhangAux hp hm).lt_iff_lt hx₀ hy, hφ₀, tangZhangPoly_eq_mul m hy,
    mul_pos_iff_of_pos_left hy]

/-- Order characterization below `tangZhangRoot`: for `1 < p`, `1 ≤ m`, and `0 < y`,
`y < tangZhangRoot p m ↔ y ^ p - 2 * y - (m - 1) < 0`. -/
theorem lt_tangZhangRoot_iff {p : ℝ} {m : ℕ} {y : ℝ} (hp : 1 < p) (hm : 1 ≤ m) (hy : 0 < y) :
    y < tangZhangRoot p m ↔ y ^ p - 2 * y - ((m : ℝ) - 1) < 0 := by
  set x₀ := tangZhangRoot p m
  have hx₀ : 0 < x₀ := tangZhangRoot_pos hp hm
  have hφ₀ : x₀ ^ (p - 1) - ((m : ℝ) - 1) / x₀ - 2 = 0 := by
    have h0 := tangZhangRoot_sub_eq_zero hp hm
    rw [tangZhangPoly_eq_mul m hx₀, mul_eq_zero] at h0
    exact h0.resolve_left hx₀.ne'
  rw [← (strictMonoOn_tangZhangAux hp hm).lt_iff_lt hy hx₀, hφ₀, tangZhangPoly_eq_mul m hy]
  exact ⟨mul_neg_of_pos_of_neg hy, fun h ↦ by nlinarith⟩

/-- The **Tang–Zhang constant**
`C^TZ_{p,m} = √(x_{p,m} * (x_{p,m} + m - 1)) / (x_{p,m}^p + m - 1)^(1 / p)`. -/
def tangZhangConst (p : ℝ) (m : ℕ) : ℝ :=
  √(tangZhangRoot p m * (tangZhangRoot p m + (m : ℝ) - 1)) /
    ((tangZhangRoot p m) ^ p + (m : ℝ) - 1) ^ (1 / p)

/-- Definitional expansion of `tangZhangConst`. -/
theorem tangZhangConst_def (p : ℝ) (m : ℕ) :
    tangZhangConst p m =
      √(tangZhangRoot p m * (tangZhangRoot p m + (m : ℝ) - 1)) /
        ((tangZhangRoot p m) ^ p + (m : ℝ) - 1) ^ (1 / p) := by
  delta tangZhangConst; rfl

/-- For `1 < p` and `1 ≤ m`, `0 < tangZhangConst p m`. -/
theorem tangZhangConst_pos {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    0 < tangZhangConst p m := by
  rw [tangZhangConst_def]
  have hx₀ : 0 < tangZhangRoot p m := tangZhangRoot_pos hp hm
  have hm_cast : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hnum : 0 < tangZhangRoot p m * (tangZhangRoot p m + (m : ℝ) - 1) :=
    mul_pos hx₀ (by linarith)
  have hden : 0 < (tangZhangRoot p m) ^ p + (m : ℝ) - 1 :=
    add_sub_assoc ((tangZhangRoot p m) ^ p) (m : ℝ) 1 ▸
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx₀ p) (by linarith)
  exact div_pos (Real.sqrt_pos.mpr hnum) (Real.rpow_pos_of_pos hden _)

private lemma hasDerivAt_tangZhangLog {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ Real.log (t * (t + μ)) / 2 - Real.log (t ^ p + μ) / p)
      (μ * (2 * y + μ - y ^ p) / (2 * y * (y + μ) * (y ^ p + μ))) y := by
  have hyμ : 0 < y + μ := add_pos hy hμ
  have hypμ : 0 < y ^ p + μ := add_pos (Real.rpow_pos_of_pos hy p) hμ
  have hd1 : HasDerivAt (fun t ↦ Real.log (t * (t + μ)) / 2)
      ((1 * (y + μ) + y * (1 + 0)) / (y * (y + μ)) / 2) y :=
    (((hasDerivAt_id y).mul ((hasDerivAt_id y).add (hasDerivAt_const y μ))).log
      (mul_pos hy hyμ).ne').div_const 2
  have hd2 : HasDerivAt (fun t ↦ Real.log (t ^ p + μ) / p)
      ((p * y ^ (p - 1) + 0) / (y ^ p + μ) / p) y :=
    (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).add
      (hasDerivAt_const y μ)).log hypμ.ne').div_const p
  refine (hd1.sub hd2).congr_deriv ?_
  have hy_rpow : y * y ^ (p - 1) = y ^ p := by
    calc y * y ^ (p - 1)
        = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
      _ = y ^ (1 + (p - 1)) := (Real.rpow_add hy 1 (p - 1)).symm
      _ = y ^ p := by ring_nf
  have hp_ne : p ≠ 0 := hp.ne'
  have hy_ne : y ≠ 0 := hy.ne'
  have hyμ_ne : y + μ ≠ 0 := hyμ.ne'
  have hypμ_ne : y ^ p + μ ≠ 0 := hypμ.ne'
  field_simp
  linear_combination -2 * (y + μ) * p * hy_rpow

private lemma tendsto_tangZhangLog_atTop {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) :
    Tendsto (fun y : ℝ ↦ Real.log (y * (y + μ)) / 2 - Real.log (y ^ p + μ) / p)
      atTop (𝓝 0) := by
  let g₁ : ℝ → ℝ := fun y ↦ Real.log (1 + μ / y) / 2 - Real.log (1 + μ / y ^ p) / p
  have heq :
      (fun y : ℝ ↦ Real.log (y * (y + μ)) / 2 - Real.log (y ^ p + μ) / p) =ᶠ[atTop] g₁ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy_ne : y ≠ 0 := hy.ne'
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
    have hyp_ne : y ^ p ≠ 0 := hyp.ne'
    have hp_ne : p ≠ 0 := hp.ne'
    have hfac1 : y * (y + μ) = y ^ 2 * (1 + μ / y) := by field_simp
    have hfac2 : y ^ p + μ = y ^ p * (1 + μ / y ^ p) := by field_simp
    have hpos1 : 0 < 1 + μ / y := by positivity
    have hpos2 : 0 < 1 + μ / y ^ p := by positivity
    rw [hfac1, Real.log_mul (pow_pos hy 2).ne' hpos1.ne', Real.log_pow, Nat.cast_ofNat,
      hfac2, Real.log_mul hyp_ne hpos2.ne', Real.log_rpow hy]
    dsimp only [g₁]
    field_simp
    ring
  have ht1 : Tendsto (fun y : ℝ ↦ 1 + μ / y) atTop (𝓝 1) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := μ)).div_atTop tendsto_id)
  have ht2 : Tendsto (fun y : ℝ ↦ 1 + μ / y ^ p) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := μ)).div_atTop (tendsto_rpow_atTop hp))
  have hlog1 : Tendsto (fun y : ℝ ↦ Real.log (1 + μ / y) / 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one, zero_div] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp ht1).div_const 2
  have hlog2 : Tendsto (fun y : ℝ ↦ Real.log (1 + μ / y ^ p) / p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one, zero_div] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp ht2).div_const p
  exact (by simpa only [sub_zero] using hlog1.sub hlog2 : Tendsto g₁ atTop (𝓝 0)).congr' heq.symm

/-- For every `1 < p` and `2 ≤ m`, `1 < tangZhangConst p m`. -/
theorem one_lt_tangZhangConst {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 2 ≤ m) :
    1 < tangZhangConst p m := by
  have hm1 : 1 ≤ m := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  let μ : ℝ := (m : ℝ) - 1
  have hμ : 0 < μ := by
    have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    dsimp only [μ]; linarith
  set x₀ := tangZhangRoot p m
  have hx₀ : 0 < x₀ := tangZhangRoot_pos hp hm1
  let g : ℝ → ℝ := fun y ↦ Real.log (y * (y + μ)) / 2 - Real.log (y ^ p + μ) / p
  let g' : ℝ → ℝ := fun y ↦ μ * (2 * y + μ - y ^ p) / (2 * y * (y + μ) * (y ^ p + μ))
  have hanti : StrictAntiOn g (Ici x₀) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := g') (convex_Ici x₀) ?_ ?_ ?_
    · intro y hy
      exact (hasDerivAt_tangZhangLog hp0 hμ (hx₀.trans_le hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hasDerivAt_tangZhangLog hp0 hμ (hx₀.trans hy)).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy_pos : 0 < y := hx₀.trans hy
      have hpoly : 0 < y ^ p - 2 * y - μ := (tangZhangRoot_lt_iff hp hm1 hy_pos).mp hy
      have hnum : μ * (2 * y + μ - y ^ p) < 0 := mul_neg_of_pos_of_neg hμ (by linarith)
      have hden : 0 < 2 * y * (y + μ) * (y ^ p + μ) :=
        mul_pos (mul_pos (by positivity) (add_pos hy_pos hμ))
          (add_pos (Real.rpow_pos_of_pos hy_pos p) hμ)
      exact div_neg_of_neg_of_pos hnum hden
  have hg_y1_lt : g (x₀ + 1) < g x₀ :=
    hanti self_mem_Ici (by simp only [mem_Ici]; linarith) (by linarith)
  have hg_y1_nonneg : 0 ≤ g (x₀ + 1) := by
    refine le_of_tendsto (tendsto_tangZhangLog_atTop hp0 hμ) ?_
    filter_upwards [eventually_gt_atTop (x₀ + 1)] with y hy
    exact (hanti (by simp only [mem_Ici]; linarith)
      (by simp only [mem_Ici]; linarith) hy).le
  have hg_pos : 0 < g x₀ := lt_of_le_of_lt hg_y1_nonneg hg_y1_lt
  have hlog_eq : Real.log (tangZhangConst p m) = g x₀ := by
    have hnum_pos : 0 < x₀ * (x₀ + μ) := mul_pos hx₀ (add_pos hx₀ hμ)
    have hden_pos : 0 < x₀ ^ p + μ := add_pos (Real.rpow_pos_of_pos hx₀ p) hμ
    have h1 : x₀ + (m : ℝ) - 1 = x₀ + μ := by dsimp only [μ]; ring
    have h2 : x₀ ^ p + (m : ℝ) - 1 = x₀ ^ p + μ := by dsimp only [μ]; ring
    rw [tangZhangConst_def, show tangZhangRoot p m = x₀ from rfl, h1, h2,
      Real.log_div (Real.sqrt_pos.mpr hnum_pos).ne' (Real.rpow_pos_of_pos hden_pos _).ne',
      Real.log_sqrt hnum_pos.le, Real.log_rpow hden_pos]
    dsimp only [g]; ring
  exact (Real.log_pos_iff (tangZhangConst_pos hp hm1).le).mp (hlog_eq ▸ hg_pos)

/-- The **Tang–Zhang equiangular inner-product parameter**
`s_{p,m} = (x_{p,m} - 1) / (x_{p,m} + m - 1)`. -/
def tangZhangInner (p : ℝ) (m : ℕ) : ℝ :=
  (tangZhangRoot p m - 1) / (tangZhangRoot p m + (m : ℝ) - 1)

/-- Definitional expansion of `tangZhangInner`. -/
theorem tangZhangInner_def (p : ℝ) (m : ℕ) :
    tangZhangInner p m = (tangZhangRoot p m - 1) / (tangZhangRoot p m + (m : ℝ) - 1) := by
  delta tangZhangInner; rfl

/-- For `1 < p` and `1 ≤ m`, `0 < tangZhangInner p m`. -/
theorem tangZhangInner_pos {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    0 < tangZhangInner p m := by
  rw [tangZhangInner_def]
  have hx := one_lt_tangZhangRoot hp hm
  have hm_cast : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  exact div_pos (by linarith) (by linarith)

/-- For `1 < p` and `2 ≤ m`, `tangZhangInner p m < 1`. -/
theorem tangZhangInner_lt_one {p : ℝ} {m : ℕ} (hp : 1 < p) (hm : 2 ≤ m) :
    tangZhangInner p m < 1 := by
  rw [tangZhangInner_def]
  have hm1 : 1 ≤ m := by omega
  have hx := one_lt_tangZhangRoot hp hm1
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  exact (div_lt_one (by linarith)).mpr (by linarith)

end TangZhangRootAndConst

end Papers.arxiv_2608_15558
