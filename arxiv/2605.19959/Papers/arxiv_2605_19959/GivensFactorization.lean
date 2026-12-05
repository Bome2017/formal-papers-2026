module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RealSchur
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2605_19959.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Givens Plane Rotation Factorization for $SO(n)$ and $\mathcal{SO}(\mathrm{fin})$

This module proves that every matrix in `Matrix.specialOrthogonalGroup (Fin n) ℝ` decomposes into
a finite product of coordinate-plane Givens rotations `givensRot n p q θ`, and lifts this
factorization to arbitrary real Hilbert spaces to show that every operator in `soFin H` is a
finite product of exponentials of rank-2 skew-adjoint operators `rankTwoSkewOp u v`.

## Main declarations

- `Papers.«arxiv-2605.19959».givensGen`, `Papers.«arxiv-2605.19959».givensRot`,
  `Papers.«arxiv-2605.19959».givensGen_transpose`,
  `Papers.«arxiv-2605.19959».givensRot_mem_specialOrthogonalGroup`
- `Papers.«arxiv-2605.19959».givensRot_mulVec_single_left`,
  `Papers.«arxiv-2605.19959».givensRot_mulVec_single_right`,
  `Papers.«arxiv-2605.19959».givensRot_mulVec_single_of_ne`
- `Papers.«arxiv-2605.19959».exists_prod_givensRot_of_mem_specialOrthogonalGroup`,
  `Papers.«arxiv-2605.19959».exists_prod_exp_rankTwoSkewOp_of_mem_soFin`

## Source correspondence

- `appendix/existence_proof.tex` (`\label{appx:theorem1-proof}`, Eqs. 18–19, lines 35–41): Givens
  matrix generators/rotations, $SO(n)$ factorization, and $\mathcal{SO}(\mathrm{fin})$
  factorization.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2605_19959

section GivensMatrix

/-- The coordinate-plane skew-symmetric generator
`θ • (E_{p,q} - E_{q,p}) : Matrix (Fin n) (Fin n) ℝ`. -/
def givensGen (n : ℕ) (p q : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  θ • (Matrix.single p q 1 - Matrix.single q p 1)

/-- Definitional expansion of `givensGen`. -/
theorem givensGen_def (n : ℕ) (p q : Fin n) (θ : ℝ) :
    givensGen n p q θ = θ • (Matrix.single p q 1 - Matrix.single q p 1) := by
  unfold givensGen; rfl

@[simp, grind =]
theorem givensGen_apply (n : ℕ) (p q : Fin n) (θ : ℝ) (i j : Fin n) :
    givensGen n p q θ i j =
      θ * ((if p = i ∧ q = j then (1 : ℝ) else 0) -
        (if q = i ∧ p = j then (1 : ℝ) else 0)) := by
  simp [givensGen_def, Matrix.single_apply]

/-- `givensGen` is skew-symmetric: `(givensGen n p q θ)ᵀ = -givensGen n p q θ`. -/
theorem givensGen_transpose (n : ℕ) (p q : Fin n) (θ : ℝ) :
    (givensGen n p q θ)ᵀ = -givensGen n p q θ := by
  ext i j; change givensGen n p q θ j i = -givensGen n p q θ i j
  simp only [givensGen_apply, and_comm]; ring

/-- The coordinate-plane Givens rotation `exp (givensGen n p q θ)`. -/
noncomputable def givensRot (n : ℕ) (p q : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (givensGen n p q θ)

/-- Definitional expansion of `givensRot`. -/
theorem givensRot_def (n : ℕ) (p q : Fin n) (θ : ℝ) :
    givensRot n p q θ = NormedSpace.exp (givensGen n p q θ) := by
  unfold givensRot; rfl

/-- Every Givens rotation `givensRot n p q θ` belongs to
`Matrix.specialOrthogonalGroup (Fin n) ℝ`. -/
theorem givensRot_mem_specialOrthogonalGroup (n : ℕ) (p q : Fin n) (θ : ℝ) :
    givensRot n p q θ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨by rw [givensRot_def, ← exp_transpose, givensGen_transpose, exp_mul_exp_neg], ?_⟩
  have htr : (givensGen n p q θ).trace = 0 := by
    have h := Matrix.trace_transpose (givensGen n p q θ)
    rw [givensGen_transpose, Matrix.trace_neg] at h; linarith
  rw [givensRot_def, Matrix.det_exp, htr, NormedSpace.exp_zero]

private lemma givensGen_mul_apply {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (givensGen n p q θ * M) i j =
      if i = p then θ * M q j else if i = q then -θ * M p j else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add p q hpq]
  · by_cases hip : i = p
    · subst hip; simp [hpq, hpq.symm]
    · by_cases hiq : i = q
      · subst hiq; simp [hpq, hpq.symm]
      · simp [Ne.symm hip, Ne.symm hiq, hip, hiq]
  · intro x ⟨hxp, hxq⟩; simp [Ne.symm hxp, Ne.symm hxq]

private lemma givensGen_pow_plane {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) :
    ∀ (k : ℕ) (a b : Fin 2),
      (givensGen n p q θ ^ k) (![p, q] a) (![p, q] b) = (Matrix.rotGen2 (-θ) ^ k) a b := by
  intro k; induction k with
  | zero => intro a b; fin_cases a <;> fin_cases b <;> simp [hpq, hpq.symm]
  | succ k ih =>
    have h00 := ih 0 0; have h01 := ih 0 1; have h10 := ih 1 0; have h11 := ih 1 1
    dsimp at h00 h01 h10 h11
    intro a b; rw [pow_succ', pow_succ', givensGen_mul_apply hpq]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hpq.symm, h00, h01, h10, h11]

private lemma givensGen_pow_eq_zero_of_row_ne {n : ℕ} {p q i j : Fin n} (hpq : p ≠ q)
    (hip : i ≠ p) (hiq : i ≠ q) (θ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (givensGen n p q θ ^ k) i j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ', givensGen_mul_apply hpq]; simp [hip, hiq]

private lemma givensRot_plane_apply {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) (a b : Fin 2) :
    givensRot n p q θ (![p, q] a) (![p, q] b) =
      (Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]) a b := by
  rw [givensRot_def, Matrix.exp_apply_eq_of_forall_pow_apply_eq
    (givensGen n p q θ) (Matrix.rotGen2 (-θ)) (![p, q] a) (![p, q] b) a b
    (fun k ↦ givensGen_pow_plane hpq θ k a b), Matrix.exp_rotGen2]
  fin_cases a <;> fin_cases b <;> simp

/-- Outside the `{p, q} × {p, q}` block, `givensRot n p q θ` coincides with the identity matrix. -/
theorem givensRot_apply_of_ne {n : ℕ} {p q i j : Fin n} (hpq : p ≠ q)
    (h : (i ≠ p ∧ i ≠ q) ∨ (j ≠ p ∧ j ≠ q)) (θ : ℝ) :
    givensRot n p q θ i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [givensRot_def]
  refine (Matrix.exp_series_hasSum_exp_apply (givensGen n p q θ) i j).unique ?_
  simpa using hasSum_single (0 : ℕ) (f := fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
    (givensGen n p q θ ^ k) i j) fun k hk ↦ by
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rcases h with ⟨hip, hiq⟩ | ⟨hjp, hjq⟩
    · simp [givensGen_pow_eq_zero_of_row_ne hpq hip hiq θ hk1]
    · have ht := congrFun (congrFun (Matrix.transpose_pow (givensGen n p q θ) k) j) i
      have hneg : -givensGen n p q θ = givensGen n p q (-θ) := by simp [givensGen_def, neg_smul]
      rw [givensGen_transpose, hneg, givensGen_pow_eq_zero_of_row_ne hpq hjp hjq (-θ) hk1,
        transpose_apply] at ht
      simp [ht]

/-- Action of `givensRot n p q θ` (`p ≠ q`) on the `p`-th standard basis vector `Pi.single p 1`. -/
theorem givensRot_mulVec_single_left {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) :
    givensRot n p q θ *ᵥ Pi.single p 1 =
      Real.cos θ • Pi.single p 1 - Real.sin θ • Pi.single q 1 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hip : i = p
  · subst hip; simpa [hpq] using givensRot_plane_apply hpq θ 0 0
  · by_cases hiq : i = q
    · subst hiq; simpa [hpq.symm] using givensRot_plane_apply hpq θ 1 0
    · rw [givensRot_apply_of_ne hpq (Or.inl ⟨hip, hiq⟩)]; simp [hip, hiq]

/-- Action of `givensRot n p q θ` (`p ≠ q`) on the `q`-th standard basis vector `Pi.single q 1`. -/
theorem givensRot_mulVec_single_right {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) :
    givensRot n p q θ *ᵥ Pi.single q 1 =
      Real.sin θ • Pi.single p 1 + Real.cos θ • Pi.single q 1 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hip : i = p
  · subst hip; simpa [hpq] using givensRot_plane_apply hpq θ 0 1
  · by_cases hiq : i = q
    · subst hiq; simpa [hpq.symm] using givensRot_plane_apply hpq θ 1 1
    · rw [givensRot_apply_of_ne hpq (Or.inl ⟨hip, hiq⟩)]; simp [hip, hiq]

/-- Action of `givensRot n p q θ` (`p ≠ q`) on `Pi.single i 1` (`i ≠ p`, `i ≠ q`). -/
theorem givensRot_mulVec_single_of_ne {n : ℕ} {p q i : Fin n} (hpq : p ≠ q)
    (hip : i ≠ p) (hiq : i ≠ q) (θ : ℝ) :
    givensRot n p q θ *ᵥ Pi.single i 1 = Pi.single i 1 := by
  ext j; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [givensRot_apply_of_ne hpq (Or.inr ⟨hip, hiq⟩)]
  by_cases hji : j = i <;> simp [Matrix.one_apply, hji]

private lemma givensRot_zero_mul_apply {k : ℕ} {q : Fin (k + 1)} (hq : (0 : Fin (k + 1)) ≠ q)
    (θ : ℝ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (i c : Fin (k + 1)) :
    (givensRot (k + 1) 0 q θ * M) i c =
      if i = 0 then Real.cos θ * M 0 c + Real.sin θ * M q c
      else if i = q then -Real.sin θ * M 0 c + Real.cos θ * M q c else M i c := by
  rw [Matrix.mul_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fintype.sum_eq_add (0 : Fin (k + 1)) q hq]
    · simpa using congrArg₂ (· + ·) (congrArg (· * M 0 c) (givensRot_plane_apply hq θ 0 0))
        (congrArg (· * M q c) (givensRot_plane_apply hq θ 0 1))
    · intro x ⟨hx0, hxq⟩; rw [givensRot_apply_of_ne hq (Or.inr ⟨hx0, hxq⟩)]; simp [Ne.symm hx0]
  · by_cases hiq : i = q
    · subst hiq
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Fintype.sum_eq_add (0 : Fin (k + 1)) i hq]
      · simpa using congrArg₂ (· + ·) (congrArg (· * M 0 c) (givensRot_plane_apply hq θ 1 0))
          (congrArg (· * M i c) (givensRot_plane_apply hq θ 1 1))
      · intro x ⟨hx0, hxq⟩; rw [givensRot_apply_of_ne hq (Or.inr ⟨hx0, hxq⟩)]; simp [Ne.symm hxq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0, ite_eq_right_iff.mpr fun h ↦ absurd h hiq]
      have hrow : ∀ x, givensRot (k + 1) 0 q θ i x * M x c = if i = x then M x c else 0 :=
        fun x ↦ by
          rw [givensRot_apply_of_ne hq (Or.inl ⟨hi0, hiq⟩), Matrix.one_apply]; split_ifs <;> simp
      simp_rw [hrow]; simp

end GivensMatrix

section SONFactorization

private lemma exists_angle_rot_zero (x y : ℝ) :
    ∃ θ : ℝ, Real.cos θ * x + Real.sin θ * y = Real.sqrt (x ^ 2 + y ^ 2) ∧
      -Real.sin θ * x + Real.cos θ * y = 0 := by
  let z : ℂ := ⟨x, y⟩
  by_cases hz : z = 0
  · have hx : x = 0 := congrArg Complex.re hz; have hy : y = 0 := congrArg Complex.im hz
    subst hx hy; exact ⟨0, by simp⟩
  · refine ⟨Complex.arg z, ?_, ?_⟩
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsq : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_mk]; ring
      rw [Complex.cos_arg hz, Complex.sin_arg, ← hsq, Real.sqrt_sq (norm_nonneg z)]
      change x / ‖z‖ * x + y / ‖z‖ * y = ‖z‖; field_simp [hnorm_pos.ne']; linarith [hsq]
    · rw [Complex.cos_arg hz, Complex.sin_arg]; change -(y / ‖z‖) * x + x / ‖z‖ * y = 0; ring

private def liftSO {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private lemma liftSO_list_prod {m : ℕ} (L : List (Matrix (Fin m) (Fin m) ℝ)) :
    liftSO L.prod = (L.map liftSO).prod := by
  induction L with
  | nil =>
    ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [liftSO, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  | cons M L ih =>
    simp only [List.prod_cons, List.map_cons, ← ih]
    ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [liftSO, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma liftSO_givensRot {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (θ : ℝ) :
    liftSO (givensRot m p q θ) = givensRot (m + 1) p.succ q.succ θ := by
  have hpq' : p.succ ≠ q.succ := (Fin.succ_injective m).ne hpq
  have hpow : ∀ (k : ℕ) (i' j' : Fin m),
      (givensGen m p q θ ^ k) i' j' = (givensGen (m + 1) p.succ q.succ θ ^ k) i'.succ j'.succ := by
    intro k; induction k with
    | zero => intro i' j'; simp [Matrix.one_apply, Fin.succ_inj]
    | succ k ih =>
      intro i' j'; rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
      have h0 : givensGen (m + 1) p.succ q.succ θ i'.succ 0 = 0 := by simp [Fin.succ_ne_zero]
      rw [h0, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← ih r j']; simp [Fin.succ_inj]
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [givensRot_apply_of_ne hpq' (Or.inl ⟨(Fin.succ_ne_zero p).symm, (Fin.succ_ne_zero q).symm⟩)]
    simp [liftSO]
  · rw [givensRot_apply_of_ne hpq' (Or.inl ⟨(Fin.succ_ne_zero p).symm, (Fin.succ_ne_zero q).symm⟩)]
    simp [liftSO, (Fin.succ_ne_zero j').symm]
  · rw [givensRot_apply_of_ne hpq' (Or.inr ⟨(Fin.succ_ne_zero p).symm, (Fin.succ_ne_zero q).symm⟩)]
    simp [liftSO, Fin.succ_ne_zero]
  · simp only [liftSO, of_apply, Fin.cases_succ, givensRot_def]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ i' j' i'.succ j'.succ
      (fun k ↦ hpow k i' j')

private lemma clear_first_col_aux {k : ℕ} (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin (k + 1)) ℝ) :
    ∀ s : ℕ, s ≤ k →
      ∃ (L : List (Fin (k + 1) × Fin (k + 1) × ℝ)) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
        (∀ g ∈ L, g.1 ≠ g.2.1) ∧
        B ∈ Matrix.specialOrthogonalGroup (Fin (k + 1)) ℝ ∧
        (0 < s → 0 ≤ B 0 0) ∧
        (∀ r : Fin k, r.1 < s → B r.succ 0 = 0) ∧
        U = (L.map fun g ↦ givensRot (k + 1) g.1 g.2.1 g.2.2).prod * B := by
  intro s; induction s with
  | zero =>
    exact fun _ ↦ ⟨[], U, by simp, hU, fun h ↦ absurd h (lt_irrefl 0),
      fun _ hr ↦ absurd hr (Nat.not_lt_zero _), by simp⟩
  | succ s ih =>
    intro hsk; obtain ⟨L, B, hL, hB, _, hB_zero, hUB⟩ := ih (Nat.le_of_succ_le hsk)
    let idx : Fin k := ⟨s, hsk⟩
    have hq : (0 : Fin (k + 1)) ≠ idx.succ := (Fin.succ_ne_zero idx).symm
    obtain ⟨θ, hcos_sin, hzero⟩ := exists_angle_rot_zero (B 0 0) (B idx.succ 0)
    refine ⟨L ++ [(0, idx.succ, -θ)], givensRot (k + 1) 0 idx.succ θ * B, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg; rcases List.mem_append.mp hg with hg | hg
      · exact hL g hg
      · obtain rfl := List.mem_singleton.mp hg; exact hq
    · exact Submonoid.mul_mem _ (givensRot_mem_specialOrthogonalGroup _ _ _ _) hB
    · intro _; rw [givensRot_zero_mul_apply hq]; simp [hcos_sin, Real.sqrt_nonneg]
    · intro r hr; rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · have hr_ne : r.succ ≠ idx.succ := fun h ↦ by
          have : r.1 = s := congrArg Fin.val (Fin.succ_injective k h); omega
        rw [givensRot_zero_mul_apply hq]; simp [Fin.succ_ne_zero r, hr_ne, hB_zero r hlt]
      · obtain rfl : r = idx := Fin.ext heq
        rw [givensRot_zero_mul_apply hq, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero _),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hzero]
    · have hinv : givensRot (k + 1) 0 idx.succ (-θ) * givensRot (k + 1) 0 idx.succ θ = 1 := by
        rw [givensRot_def, givensRot_def, givensGen_def, givensGen_def, neg_smul,
          Matrix.exp_neg_mul_exp]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Matrix.mul_assoc, ← Matrix.mul_assoc (givensRot (k + 1) 0 idx.succ (-θ)),
        hinv, Matrix.one_mul, ← hUB]

private lemma submatrix_succ_mem_specialOrthogonalGroup {k : ℕ}
    {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin (k + 1)) ℝ)
    (hB00_nonneg : 0 ≤ B 0 0) (hcol : ∀ r : Fin k, B r.succ 0 = 0) :
    B = liftSO (B.submatrix Fin.succ Fin.succ) ∧
      B.submatrix Fin.succ Fin.succ ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ := by
  have hBtB : Bᵀ * B = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hB.1
  have hBBt : B * Bᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hB.1
  have hB00 : B 0 0 = 1 := by
    have h00 := congrFun (congrFun hBtB 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_eq] at h00
    simp only [transpose_apply, hcol, mul_zero, Finset.sum_const_zero, add_zero] at h00; nlinarith
  have hrow : ∀ c : Fin k, B 0 c.succ = 0 := by
    have h00 := congrFun (congrFun hBBt 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_eq] at h00
    simp only [transpose_apply, hB00, mul_one] at h00
    have hsum : ∑ x : Fin k, B 0 x.succ ^ 2 = 0 := by
      simpa [sq] using (show ∑ x : Fin k, B 0 x.succ * B 0 x.succ = 0 by linarith)
    exact fun c ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      sq_nonneg (B 0 x.succ)).mp hsum c (Finset.mem_univ c))
  refine ⟨?_, ?_⟩
  · ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [liftSO, hB00, hrow, hcol]
  · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]; refine ⟨?_, ?_⟩
    · ext i j; have hij := congrFun (congrFun hBBt i.succ) j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
      simp only [transpose_apply, hcol, zero_mul, zero_add] at hij
      rw [Matrix.mul_apply]; simpa [Matrix.one_apply, Fin.succ_inj] using hij
    · have hdet : B.det = 1 := hB.2
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ] at hdet
      simpa [hB00, Fin.succAbove_zero, hcol] using hdet

/-- Every special orthogonal matrix `U ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ` decomposes into
a finite product of coordinate-plane Givens rotations `givensRot n p q θ` with `p ≠ q`. -/
theorem exists_prod_givensRot_of_mem_specialOrthogonalGroup {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ L : List (Fin n × Fin n × ℝ),
      (∀ g ∈ L, g.1 ≠ g.2.1) ∧
      U = (L.map fun g ↦ givensRot n g.1 g.2.1 g.2.2).prod := by
  induction n with
  | zero => exact ⟨[], by simp, Subsingleton.elim _ _⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨[], by simp, ?_⟩
      have hdet : U 0 0 = 1 := by simpa [Matrix.det_fin_one] using (show U.det = 1 from hU.2)
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simpa using hdet
    | succ m =>
      obtain ⟨L₁, B, hL₁, hB, hB00_pos, hcol, hUB⟩ := clear_first_col_aux U hU (m + 1) (le_refl _)
      obtain ⟨hB_lift, hB_sub⟩ := submatrix_succ_mem_specialOrthogonalGroup hB
        (hB00_pos (Nat.succ_pos m)) (fun r ↦ hcol r r.2)
      obtain ⟨L₂, hL₂, hsub_eq⟩ := ih hB_sub
      let L₂' := L₂.map fun g ↦ (g.1.succ, g.2.1.succ, g.2.2)
      refine ⟨L₁ ++ L₂', fun g hg ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hg with hg | hg
        · exact hL₁ g hg
        · rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
          exact (Fin.succ_injective (m + 1)).ne (hL₂ g₀ hg₀)
      · have hB_prod : B = (L₂'.map fun g ↦ givensRot (m + 2) g.1 g.2.1 g.2.2).prod := by
          rw [hB_lift, hsub_eq, liftSO_list_prod]; congr 1; rw [List.map_map, List.map_map]
          exact List.map_congr_left fun g hg ↦ liftSO_givensRot (hL₂ g hg) g.2.2
        rw [List.map_append, List.prod_append, ← hB_prod, hUB]

end SONFactorization

section SOFinFactorization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma det_eq_one_of_mem_orthogonalGroup_of_no_neg_one_eig {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hno : ∀ v : Fin m → ℝ, v ≠ 0 → A *ᵥ v ≠ -v) : A.det = 1 := by
  have hAAt : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hA
  have hdet_sq : A.det * A.det = 1 := by
    have h := congrArg Matrix.det hAAt; rwa [Matrix.det_mul, Matrix.det_transpose, det_one] at h
  rcases mul_self_eq_one_iff.mp hdet_sq with h1 | hm1
  · exact h1
  · exfalso; have hdet_sum : (A + 1).det = 0 := by
      have h := congrArg Matrix.det (show A * (Aᵀ + 1) = A + 1 by
        rw [Matrix.mul_add, hAAt, Matrix.mul_one, add_comm])
      rw [Matrix.det_mul, show Aᵀ + 1 = (A + 1)ᵀ by rw [transpose_add, transpose_one],
        Matrix.det_transpose, hm1] at h; linarith
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_sum
    rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg] at hv_ker
    exact hno v hv_ne hv_ker

private lemma orthogonal_toMatrix_orthonormalBasis {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (T : U →ₗ[ℝ] U)
    (hT : ∀ x y : U, ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U) :
    LinearMap.toMatrix b.toBasis b.toBasis T ∈
      Matrix.orthogonalGroup (Fin (Module.finrank ℝ U)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∀ r c, LinearMap.toMatrix b.toBasis b.toBasis T r c = ⟪b r, T (b c)⟫_ℝ :=
    fun r c ↦ by rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      b.coe_toBasis, b.repr_apply_apply]
  simp_rw [transpose_apply, hentry]
  calc
    ∑ k, ⟪b k, T (b i)⟫_ℝ * ⟪b k, T (b j)⟫_ℝ
      = ⟪∑ k, ⟪b k, T (b i)⟫_ℝ • b k, T (b j)⟫_ℝ := by rw [sum_inner]; simp [inner_smul_left]
    _ = ⟪T (b i), T (b j)⟫_ℝ := by congr 1; simpa [b.repr_apply_apply] using b.sum_repr (T (b i))
    _ = if i = j then 1 else 0 := by rw [hT, orthonormal_iff_ite.mp b.orthonormal i j]

private lemma det_restrict_eq_one_of_mem_soFin {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H)
    {V : Submodule ℝ H} [FiniteDimensional ℝ V] (hV : ∀ v ∈ Vᗮ, Q v = v)
    (QV : V →ₗ[ℝ] V) (hQV : ∀ v : V, (QV v : H) = Q (v : H)) : LinearMap.det QV = 1 := by
  rw [mem_soHS_iff] at hQ; obtain ⟨K, hK_skew, hK_hs, rfl⟩ := hQ
  have hQ_so : NormedSpace.exp K ∈ soHS H := mem_soHS_iff.mpr ⟨K, hK_skew, hK_hs, rfl⟩
  let Q₁ : H →L[ℝ] H := NormedSpace.exp ((1 / 2 : ℝ) • K)
  have hrad : ((1 / 2 : ℝ) • K) ∈
      Metric.eball (0 : H →L[ℝ] H) (NormedSpace.expSeries ℝ (H →L[ℝ] H)).radius :=
    (NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℝ] H)).symm ▸ edist_lt_top _ _
  have hQ₁_sq : Q₁ * Q₁ = NormedSpace.exp K := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl _) hrad hrad, ← add_smul]
    norm_num
  let E : Submodule ℝ V := LinearMap.ker (QV + LinearMap.id)
  have hE_iff : ∀ v : V, v ∈ E ↔ NormedSpace.exp K (v : H) = -(v : H) := fun v ↦ by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, Subtype.ext_iff,
      Submodule.coe_add, Submodule.coe_zero, hQV, add_eq_zero_iff_eq_neg]
  have hQ₁_memV : ∀ v : E, Q₁ (v.1 : H) ∈ V ∧
      NormedSpace.exp K (Q₁ (v.1 : H)) = -Q₁ (v.1 : H) := fun v ↦ by
    have hv : NormedSpace.exp K (v.1 : H) = -(v.1 : H) := (hE_iff v.1).mp v.2
    have hQ_Q₁ : NormedSpace.exp K (Q₁ (v.1 : H)) = -Q₁ (v.1 : H) :=
      (show NormedSpace.exp K (Q₁ (v.1 : H)) = Q₁ ((Q₁ * Q₁) (v.1 : H)) by
        rw [← hQ₁_sq]; rfl).trans (by rw [hQ₁_sq, hv, map_neg])
    refine ⟨(Submodule.orthogonal_orthogonal V).le fun u hu ↦ ?_, hQ_Q₁⟩
    have h1 := (inner_of_mem_soHS hQ_so u (Q₁ (v.1 : H))).symm
    rw [hV u hu, hQ_Q₁, inner_neg_right] at h1; linarith
  let J : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ ⟨⟨Q₁ (v.1 : H), (hQ₁_memV v).1⟩, (hE_iff _).mpr (hQ₁_memV v).2⟩
      map_add' := fun _ _ ↦ by ext1; ext1; simp
      map_smul' := fun _ _ ↦ by ext1; ext1; simp }
  have hdet_neg_E : LinearMap.det (-LinearMap.id : E →ₗ[ℝ] E) = (-1 : ℝ) ^ Module.finrank ℝ E := by
    let b := (stdOrthonormalBasis ℝ E).toBasis
    rw [← LinearMap.det_toMatrix b, map_neg, LinearMap.toMatrix_id, Matrix.det_neg,
      Matrix.det_one, Fintype.card_fin, mul_one]
  have hJ_sq : J ∘ₗ J = -LinearMap.id := by
    ext v; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
      Submodule.coe_neg]
    exact (show Q₁ (Q₁ (v.1 : H)) = (Q₁ * Q₁) (v.1 : H) from rfl).trans
      (by rw [hQ₁_sq, (hE_iff v.1).mp v.2])
  have heven_E : Even (Module.finrank ℝ E) := by
    have hdetJ := congrArg LinearMap.det hJ_sq; rw [LinearMap.det_comp, hdet_neg_E] at hdetJ
    by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
    rw [Odd.neg_one_pow hodd] at hdetJ; nlinarith [sq_nonneg (LinearMap.det J)]
  let W : Submodule ℝ V := Eᗮ
  have hQV_orth : ∀ u w : V, ⟪QV u, QV w⟫_ℝ = ⟪u, w⟫_ℝ := fun u w ↦ by
    change ⟪(QV u : H), (QV w : H)⟫_ℝ = ⟪(u : H), (w : H)⟫_ℝ; rw [hQV, hQV, inner_of_mem_soHS hQ_so]
  have hE_neg : ∀ e : V, e ∈ E → QV e = -e := fun e he ↦
    Subtype.ext (by rw [hQV, (hE_iff e).mp he, Submodule.coe_neg])
  let QW : W →ₗ[ℝ] W := QV.restrict fun w hw e he ↦ by
    have h1 : ⟪e, QV w⟫_ℝ = -⟪QV e, QV w⟫_ℝ := by rw [hE_neg e he, inner_neg_left, neg_neg]
    rw [h1, hQV_orth, hw e he, neg_zero]
  let bW := stdOrthonormalBasis ℝ W
  let AW := LinearMap.toMatrix bW.toBasis bW.toBasis QW
  have hAW_orth := orthogonal_toMatrix_orthonormalBasis QW (fun u w ↦ hQV_orth u w) bW
  have hdet_QW : LinearMap.det QW = 1 := by
    rw [← LinearMap.det_toMatrix bW.toBasis QW]
    refine det_eq_one_of_mem_orthogonalGroup_of_no_neg_one_eig hAW_orth fun u hu hneg ↦ ?_
    let w : W := bW.toBasis.equivFun.symm u
    have hw_ne : w ≠ 0 := fun h0 ↦ hu <| by
      rw [← bW.toBasis.equivFun.apply_symm_apply u, show bW.toBasis.equivFun.symm u = 0 from h0,
        map_zero]
    have hQW_w : QW w = -w := bW.toBasis.equivFun.injective <| by
      have hm := LinearMap.toMatrix_mulVec_repr bW.toBasis bW.toBasis QW w
      have huw : bW.toBasis.equivFun w = u := bW.toBasis.equivFun.apply_symm_apply u
      change AW *ᵥ bW.toBasis.equivFun w = bW.toBasis.equivFun (QW w) at hm
      rw [← hm, huw, hneg, map_neg, huw]
    have hwE : (w : V) ∈ E := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        show QV (w : V) = -(w : V) from congrArg Subtype.val hQW_w, neg_add_cancel]
    exact hw_ne (Subtype.ext ((Submodule.mem_bot ℝ).mp
      (Submodule.inf_orthogonal_eq_bot E ▸ ⟨hwE, w.2⟩)))
  let QE : E →ₗ[ℝ] E := QV.restrict fun e he ↦ by rw [hE_neg e he]; exact E.neg_mem he
  have hQE_eq : QE = -LinearMap.id := by ext e; exact congrArg Subtype.val (hE_neg e.1 e.2)
  have hdet_QE : LinearMap.det QE = 1 := by rw [hQE_eq, hdet_neg_E, Even.neg_one_pow heven_E]
  let equivEW : (E × W) ≃ₗ[ℝ] V :=
    Submodule.prodEquivOfIsCompl E W (Submodule.isCompl_orthogonal E)
  have hconj : equivEW.symm.toLinearMap ∘ₗ QV ∘ₗ equivEW.toLinearMap = QE.prodMap QW := by
    apply LinearMap.ext; rintro ⟨e, w⟩; apply equivEW.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, equivEW.apply_symm_apply]
    have happ : ∀ p : E × W, equivEW p = (p.1 : V) + (p.2 : V) := fun _ ↦ rfl
    rw [happ, happ, map_add]; rfl
  rw [← LinearMap.det_conj QV equivEW.symm, LinearEquiv.symm_symm, hconj, LinearMap.det_prodMap,
    hdet_QE, hdet_QW, mul_one]

private lemma exp_rankTwoSkewOp_basis_intertwine {n : ℕ} {e : Fin n → H} (he : Orthonormal ℝ e)
    {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) (x : Fin n → ℝ) :
    NormedSpace.exp (rankTwoSkewOp (θ • e p) (e q)) (∑ i : Fin n, x i • e i) =
      ∑ i : Fin n, (givensRot n p q θ *ᵥ x) i • e i := by
  let ι : (Fin n → ℝ) →L[ℝ] H := ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (e i)
  have hι_apply : ∀ y : Fin n → ℝ, ι y = ∑ i : Fin n, y i • e i := fun y ↦ by
    simp [ι, ContinuousLinearMap.smulRight_apply]
  let A : H →L[ℝ] H := rankTwoSkewOp (θ • e p) (e q)
  let G : Matrix (Fin n) (Fin n) ℝ := givensGen n p q θ
  have hstep : ∀ y : Fin n → ℝ, A (ι y) = ι (G *ᵥ y) := fun y ↦ by
    rw [hι_apply, hι_apply, map_sum, Fintype.sum_eq_add p q hpq, Fintype.sum_eq_add p q hpq]
    · have hap : A (y p • e p) = -(θ * y p) • e q := by
        rw [map_smul, rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real]
        simp [orthonormal_iff_ite.mp he, he.1 p, hpq.symm, smul_smul, neg_smul, mul_comm]
      have haq : A (y q • e q) = (θ * y q) • e p := by
        rw [map_smul, rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real]
        simp [orthonormal_iff_ite.mp he, he.1 q, hpq, smul_smul, mul_comm]
      have hGp : (G *ᵥ y) p = θ * y q := by
        rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq]
        · simp [G, hpq, hpq.symm]
        · intro j ⟨hjp, hjq⟩; simp [G, Ne.symm hjp, Ne.symm hjq]
      have hGq : (G *ᵥ y) q = -(θ * y p) := by
        rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq]
        · simp [G, hpq, hpq.symm]
        · intro j ⟨hjp, hjq⟩; simp [G, Ne.symm hjp, Ne.symm hjq]
      rw [hap, haq, hGp, hGq, add_comm]
    · intro i ⟨hip, hiq⟩; simp [show (G *ᵥ y) i = 0 by
        rw [mulVec, dotProduct]; exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [G, Ne.symm hip, Ne.symm hiq]]
    · intro j ⟨hjp, hjq⟩; rw [map_smul, rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real]
      simp [orthonormal_iff_ite.mp he, Ne.symm hjp, Ne.symm hjq]
  have hpow : ∀ (k : ℕ) (y : Fin n → ℝ), (A ^ k) (ι y) = ι ((G ^ k) *ᵥ y) := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ih, hstep, mulVec_mulVec]
  have hexpA : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (A ^ k) (ι x))
      ((NormedSpace.exp A) (ι x)) := by
    simpa using (ContinuousLinearMap.apply ℝ H (ι x)).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hexpG_vec : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ((G ^ k) *ᵥ x))
      ((NormedSpace.exp G) *ᵥ x) := by
    rw [Pi.hasSum]; intro i; simp only [Pi.smul_apply, mulVec, dotProduct, Finset.smul_sum]
    refine hasSum_sum fun j _ ↦ ?_
    have hij : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) * (G ^ k) i j) ((NormedSpace.exp G) i j) :=
      by simpa [Rat.smul_def] using exp_series_hasSum_exp_apply G i j
    simpa [smul_eq_mul, mul_assoc] using hij.mul_right (x j)
  have hexpG : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ι ((G ^ k) *ᵥ x))
      (ι ((NormedSpace.exp G) *ᵥ x)) := by simpa using ι.hasSum hexpG_vec
  simp_rw [hpow] at hexpA; simpa [hι_apply, A, G, givensRot_def] using hexpA.unique hexpG

private lemma exp_rankTwoSkewOp_eq_self_of_orthogonal {u v z : H}
    (hu : ⟪u, z⟫_ℝ = 0) (hv : ⟪v, z⟫_ℝ = 0) : NormedSpace.exp (rankTwoSkewOp u v) z = z := by
  have hz0 : rankTwoSkewOp u v z = 0 := by simp [hu, hv]
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (rankTwoSkewOp u v ^ k) z)
      (NormedSpace.exp (rankTwoSkewOp u v) z) := by
    simpa using (ContinuousLinearMap.apply ℝ H z).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (rankTwoSkewOp u v))
  refine hexp.unique (by
    simpa using hasSum_single (0 : ℕ)
      (f := fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (rankTwoSkewOp u v ^ k) z) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hk)
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hz0,
        map_zero, smul_zero])

private lemma list_prod_exp_rankTwoSkewOp_basis {n : ℕ} {e : Fin n → H} (he : Orthonormal ℝ e) :
    ∀ (L : List (Fin n × Fin n × ℝ)), (∀ g ∈ L, g.1 ≠ g.2.1) → ∀ x : Fin n → ℝ,
      ((L.map fun g ↦ NormedSpace.exp (rankTwoSkewOp (g.2.2 • e g.1) (e g.2.1))).prod)
        (∑ i : Fin n, x i • e i) =
        ∑ i : Fin n, ((L.map fun g ↦ givensRot n g.1 g.2.1 g.2.2).prod *ᵥ x) i • e i := by
  intro L; induction L with
  | nil => intro _ x; simp
  | cons g L ih =>
    intro hL x; simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    rw [ih (fun g' hg' ↦ hL g' (List.mem_cons_of_mem _ hg')),
      exp_rankTwoSkewOp_basis_intertwine he (hL g List.mem_cons_self), Matrix.mulVec_mulVec]

private lemma list_prod_exp_rankTwoSkewOp_orthogonal {V : Submodule ℝ H} {n : ℕ}
    (bV : OrthonormalBasis (Fin n) ℝ V) {z : H} (hz : z ∈ Vᗮ) :
    ∀ L : List (Fin n × Fin n × ℝ),
      ((L.map fun g ↦ NormedSpace.exp
        (rankTwoSkewOp (g.2.2 • (bV g.1 : H)) (bV g.2.1 : H))).prod) z = z := by
  intro L; induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih]
    refine exp_rankTwoSkewOp_eq_self_of_orthogonal ?_ ?_
    · rw [inner_smul_left, RCLike.conj_to_real,
        (Submodule.mem_orthogonal V z).mp hz _ (bV g.1).2, mul_zero]
    · exact (Submodule.mem_orthogonal V z).mp hz _ (bV g.2.1).2

/-- Every operator `Q ∈ soFin H` on a real Hilbert space `H` decomposes into a finite product of
exponentials of rank-2 skew-adjoint operators `rankTwoSkewOp u v`. -/
theorem exists_prod_exp_rankTwoSkewOp_of_mem_soFin {Q : H →L[ℝ] H} (hQ : Q ∈ soFin H) :
    ∃ L : List (H × H),
      Q = (L.map fun ⟨u, v⟩ ↦ NormedSpace.exp (rankTwoSkewOp u v)).prod := by
  rw [mem_soFin_iff] at hQ; obtain ⟨hQ_so, V, hV_fin, hV_orth⟩ := hQ
  have hQ_pres : ∀ x ∈ V, Q x ∈ V := fun x hx ↦
    (Submodule.orthogonal_orthogonal V).le fun u hu ↦ by
      rw [← hV_orth u hu, inner_of_mem_soHS hQ_so u x, real_inner_comm,
        (Submodule.mem_orthogonal V u).mp hu x hx]
  let QV : V →ₗ[ℝ] V :=
    { toFun := fun v ↦ ⟨Q (v : H), hQ_pres v.1 v.2⟩
      map_add' := fun _ _ ↦ by ext1; simp
      map_smul' := fun _ _ ↦ by ext1; simp }
  let bV := stdOrthonormalBasis ℝ V
  let M := LinearMap.toMatrix bV.toBasis bV.toBasis QV
  have hM_so : M ∈ Matrix.specialOrthogonalGroup (Fin (Module.finrank ℝ V)) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨orthogonal_toMatrix_orthonormalBasis QV
      (fun u w ↦ inner_of_mem_soHS hQ_so (u : H) (w : H)) bV, ?_⟩
    rw [LinearMap.det_toMatrix]; exact det_restrict_eq_one_of_mem_soFin hQ_so hV_orth QV fun _ ↦ rfl
  obtain ⟨L₀, hL₀_ne, hM_prod⟩ := exists_prod_givensRot_of_mem_specialOrthogonalGroup hM_so
  let e : Fin (Module.finrank ℝ V) → H := fun i ↦ (bV i : H)
  have he_orth : Orthonormal ℝ e := bV.orthonormal.comp_linearIsometry
    { V.subtype with norm_map' := fun _ ↦ rfl }
  refine ⟨L₀.map fun g ↦ (g.2.2 • e g.1, e g.2.1), ?_⟩; rw [List.map_map]
  let P : H →L[ℝ] H :=
    (L₀.map fun g ↦ NormedSpace.exp (rankTwoSkewOp (g.2.2 • e g.1) (e g.2.1))).prod
  have hP_V : ∀ v : V, P (v : H) = Q (v : H) := fun v ↦ by
    let x := bV.toBasis.equivFun v
    have hv_eq : (v : H) = ∑ i, x i • e i := by
      simpa [x, e] using congrArg (Subtype.val : V → H) (bV.toBasis.sum_equivFun v).symm
    have hQv_eq : Q (v : H) = ∑ i, (M *ᵥ x) i • e i := by
      have hm := LinearMap.toMatrix_mulVec_repr bV.toBasis bV.toBasis QV v
      change M *ᵥ x = bV.toBasis.equivFun (QV v) at hm
      have hsum := bV.toBasis.sum_equivFun (QV v)
      rw [← hm] at hsum; simpa [e, QV] using congrArg (Subtype.val : V → H) hsum.symm
    calc
      P (v : H) = P (∑ i, x i • e i) := by rw [hv_eq]
      _ = ∑ i, (M *ᵥ x) i • e i := by
        rw [list_prod_exp_rankTwoSkewOp_basis he_orth L₀ hL₀_ne x, ← hM_prod]
      _ = Q (v : H) := hQv_eq.symm
  ext z
  have hsplit : z = (V.starProjection z : H) + (Vᗮ.starProjection z : H) := by
    rw [Submodule.starProjection_add_starProjection_orthogonal]
  have hzV : V.starProjection z ∈ V := Submodule.starProjection_apply_mem V z
  have hzVo : Vᗮ.starProjection z ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ z
  have hPo : P (Vᗮ.starProjection z) = Vᗮ.starProjection z :=
    list_prod_exp_rankTwoSkewOp_orthogonal bV hzVo L₀
  calc
    Q z = Q (V.starProjection z) + Q (Vᗮ.starProjection z) := by
      conv_lhs => rw [hsplit]
      rw [map_add]
    _ = P (V.starProjection z) + P (Vᗮ.starProjection z) := by
      rw [← hP_V ⟨V.starProjection z, hzV⟩, hV_orth _ hzVo, hPo]
    _ = P z := by rw [← map_add]; conv_rhs => rw [hsplit]

end SOFinFactorization

end Papers.arxiv_2605_19959
