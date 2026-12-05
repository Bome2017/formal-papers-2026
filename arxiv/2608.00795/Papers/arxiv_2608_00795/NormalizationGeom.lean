module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.ConvexBody
public import Papers.arxiv_2608_00795.Flatness
public import Papers.arxiv_2608_00795.ThinReductionGeom
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A Normalization, Polar Difference Body, and General-Norm SVP Existence (Lemmas 22 & 23)

This module proves the pure convex-geometric foundations of Lemmas 22 and 23 of Woo and Shin
(*Exact Algorithms for Minimum Steiner Point Trees with Bounded Edge Length*, `arXiv:2608.00795`):

* **Upper-triangular inverse bound (`upperTriangular_unitDiag_norm_le`, `main.tex:750`)**:
  `‖u‖₂ ≤ r^{r-1} ‖V u‖₂` by elementary back-substitution.
* **Lemma 22 geometry (`rational_normalization_geom`, `main.tex:745–769`)**: rational matrix `G`,
  Hahn–Banach support-function perturbation `B₂(c, 1/(4 r^r)) ⊆ S(C) ⊆ B₂(c, 3√r)`, and
  nonsingularity of `G`.
* **Lemma 23 geometry (`diffBody`, `polarBody`, `minkowskiGauge`, `WellCenteredBody`)**:
  Euclidean sandwiching, gauge-to-width identity `‖G⁻ᵀ a‖_{D*} = dirWidth C a`, and unconditional
  existence of a shortest nonzero lattice vector (`exists_shortest_lattice_vector`).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

open scoped Matrix

/-! ## Lemma 22 Geometry: Upper-Triangular Normalization and Rational Rounding -/

/-- Back-substitution inverse norm bound (`main.tex:750`): if `V` is upper triangular with unit
diagonal and all entries in `[-1, 1]`, then `‖u‖₂ ≤ r^{r-1} ‖V u‖₂` for all `u : Fin r → ℝ`. -/
theorem upperTriangular_unitDiag_norm_le {r : ℕ} (hr : 1 ≤ r) (V : Matrix (Fin r) (Fin r) ℝ)
    (hupper : ∀ i j : Fin r, j < i → V i j = 0) (hdiag : ∀ i : Fin r, V i i = 1)
    (hbound : ∀ i j : Fin r, |V i j| ≤ 1) (u : Fin r → ℝ) :
    euclidNorm u ≤ (r : ℝ) ^ (r - 1) * euclidNorm (V.mulVec u) := by
  let y : Fin r → ℝ := V.mulVec u
  have hrow : ∀ i : Fin r, u i = y i - ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
      V i j * u j := fun i ↦ by
    have hyi : y i = ∑ j : Fin r, V i j * u j := rfl
    have hsplit : ∑ j : Fin r, V i j * u j =
        V i i * u i + ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), V i j * u j := by
      have hunion : Finset.univ =
          insert i (Finset.univ.filter (fun j : Fin r ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin r ↦ j < i)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
      have hdisj1 : i ∉ Finset.univ.filter (fun j : Fin r ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin r ↦ j < i) := by simp
      have hdisj2 : Disjoint (Finset.univ.filter (fun j : Fin r ↦ i < j))
          (Finset.univ.filter (fun j : Fin r ↦ j < i)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j < i), V i j * u j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hupper i j (Finset.mem_filter.mp hj).2, zero_mul]
      rw [hzero, add_zero]
    rw [hyi, hsplit, hdiag i, one_mul]
    ring
  -- Backward induction on `d = r - 1 - i.val`: `|u i| ≤ 2 ^ d * ‖y‖₂`.
  have hcoord : ∀ d : ℕ, ∀ i : Fin r, r - 1 - i.val = d →
      |u i| ≤ (2 : ℝ) ^ d * euclidNorm y := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      rw [hrow i]
      have hyi : |y i| ≤ euclidNorm y := by
        have hsq : |y i| ^ 2 ≤ (euclidNorm y) ^ 2 := by
          rw [sq_abs, euclidNorm_sq]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        nlinarith [abs_nonneg (y i), euclidNorm_nonneg y]
      have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), V i j * u j| ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
            (2 : ℝ) ^ (r - 1 - j.val) * euclidNorm y := by
        calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), |V i j * u j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
                (2 : ℝ) ^ (r - 1 - j.val) * euclidNorm y := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
              have hlt : r - 1 - j.val < d := by have := j.isLt; omega
              rw [abs_mul]
              calc |V i j| * |u j|
                  ≤ 1 * |u j| := mul_le_mul_of_nonneg_right (hbound i j) (abs_nonneg _)
                _ = |u j| := one_mul _
                _ ≤ (2 : ℝ) ^ (r - 1 - j.val) * euclidNorm y := ih (r - 1 - j.val) hlt j rfl
      have hgeom : (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
          (2 : ℝ) ^ (r - 1 - j.val)) = (2 : ℝ) ^ d - 1 := by
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (2 : ℝ) ^ (r - 1 - j.val) =
            ∑ m ∈ Finset.range d, (2 : ℝ) ^ m := by
          refine Finset.sum_bij (fun j _ ↦ r - 1 - j.val) ?_ ?_ ?_ ?_
          · intro j hj
            have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
            have := j.isLt
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := j₁.isLt; have h2 := j₂.isLt
            exact Fin.ext (by omega)
          · intro m hm
            have hmd : m < d := Finset.mem_range.mp hm
            refine ⟨⟨r - 1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change i.val < r - 1 - m; omega
            · dsimp; omega
          · intro _ _; rfl
        rw [hbij]
        have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) d
        linarith
      calc |y i - ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), V i j * u j|
          ≤ |y i| + |∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), V i j * u j| := abs_sub _ _
        _ ≤ euclidNorm y + ((2 : ℝ) ^ d - 1) * euclidNorm y := by
            rw [← Finset.sum_mul] at hsum_le
            rw [hgeom] at hsum_le
            linarith
        _ = (2 : ℝ) ^ d * euclidNorm y := by ring
  -- Split `r = 1`, `r = 2`, and `r ≥ 3`.
  by_cases hr1 : r = 1
  · subst hr1
    have hu0 : u 0 = y 0 := by
      have h := hrow 0
      have hemp : Finset.univ.filter (fun j : Fin 1 ↦ (0 : Fin 1) < j) = ∅ := by
        ext j; fin_cases j; simp
      rw [hemp, Finset.sum_empty, sub_zero] at h
      exact h
    have hsq : (euclidNorm u) ^ 2 = (euclidNorm y) ^ 2 := by
      rw [euclidNorm_sq, euclidNorm_sq, Fin.sum_univ_one, Fin.sum_univ_one, hu0]
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
    nlinarith [euclidNorm_nonneg u, euclidNorm_nonneg y]
  · by_cases hr2 : r = 2
    · subst hr2
      have hu1 : u 1 = y 1 := by
        have h := hrow 1
        have hemp : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by
          ext j; fin_cases j <;> simp
        rw [hemp, Finset.sum_empty, sub_zero] at h
        exact h
      have hu0 : |u 0| ≤ |y 0| + |y 1| := by
        have h := hrow 0
        have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by
          ext j; fin_cases j <;> simp
        rw [hfilt, Finset.sum_singleton, hu1] at h
        rw [h]
        calc |y 0 - V 0 1 * y 1| ≤ |y 0| + |V 0 1 * y 1| := abs_sub _ _
          _ = |y 0| + |V 0 1| * |y 1| := by rw [abs_mul]
          _ ≤ |y 0| + 1 * |y 1| := by
              linarith [mul_le_mul_of_nonneg_right (hbound 0 1) (abs_nonneg (y 1))]
          _ = |y 0| + |y 1| := by ring
      have hsq : (euclidNorm u) ^ 2 ≤ ((2 : ℝ) ^ 1 * euclidNorm y) ^ 2 := by
        rw [euclidNorm_sq, mul_pow, euclidNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, hu1]
        have h0 : (u 0) ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
          rw [← sq_abs (u 0)]
          exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
        have hab : 2 * |y 0| * |y 1| ≤ |y 0| ^ 2 + |y 1| ^ 2 := by
          nlinarith [sq_nonneg (|y 0| - |y 1|)]
        nlinarith [sq_abs (y 0), sq_abs (y 1)]
      simpa using (show euclidNorm u ≤ (2 : ℝ) ^ 1 * euclidNorm y by
        nlinarith [euclidNorm_nonneg u, euclidNorm_nonneg y])
    · have hr3 : 3 ≤ r := by omega
      have hsum_sq : (euclidNorm u) ^ 2 ≤ ((4 : ℝ) ^ r / 3) * (euclidNorm y) ^ 2 := by
        rw [euclidNorm_sq]
        have h1 : ∑ i : Fin r, (u i) ^ 2 ≤
            ∑ i : Fin r, (4 : ℝ) ^ (r - 1 - i.val) * (euclidNorm y) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (u i)]
          have hc := hcoord (r - 1 - i.val) i rfl
          calc |u i| ^ 2 ≤ ((2 : ℝ) ^ (r - 1 - i.val) * euclidNorm y) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hc 2
            _ = (4 : ℝ) ^ (r - 1 - i.val) * (euclidNorm y) ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm (r - 1 - i.val) 2, pow_mul]; norm_num
        have hbij : ∑ i : Fin r, (4 : ℝ) ^ (r - 1 - i.val) = ∑ m ∈ Finset.range r, (4 : ℝ) ^ m := by
          refine Finset.sum_bij (fun i _ ↦ r - 1 - i.val) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_range.mpr (by omega)
          · intro i₁ _ i₂ _ heq; have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega)
          · intro m hm
            have := Finset.mem_range.mp hm
            exact ⟨⟨r - 1 - m, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro _ _; rfl
        have hg := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) r
        rw [← Finset.sum_mul, hbij] at h1
        have hgeom_le : ∑ m ∈ Finset.range r, (4 : ℝ) ^ m ≤ (4 : ℝ) ^ r / 3 := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hgeom_le (sq_nonneg _))
      have h4_le : (4 : ℝ) ^ r / 3 ≤ ((r : ℝ) ^ (r - 1)) ^ 2 := by
        have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
        have hbase : (9 : ℝ) ^ (r - 1) ≤ ((r : ℝ) ^ (r - 1)) ^ 2 := by
          rw [← pow_mul, mul_comm (r - 1) 2, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by nlinarith) (r - 1)
        have h49 : (4 : ℝ) ^ r ≤ 3 * (9 : ℝ) ^ (r - 1) := by
          have hr_eq : r = (r - 1) + 1 := by omega
          have hpow : (4 : ℝ) ^ (r - 1) ≤ (9 : ℝ) ^ (r - 1) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hr2_ge : 2 ≤ r - 1 := by omega
          have hratio : 4 * (4 : ℝ) ^ (r - 1) ≤ 3 * (9 : ℝ) ^ (r - 1) := by
            have hstep : ∀ k : ℕ, 2 ≤ k → 4 * (4 : ℝ) ^ k ≤ 3 * (9 : ℝ) ^ k := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => norm_num
              | succ m hm ihm =>
                rw [pow_succ, pow_succ]
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) m]
            exact hstep (r - 1) hr2_ge
          conv_lhs => rw [hr_eq, pow_succ]
          linarith
        linarith
      have hsq : (euclidNorm u) ^ 2 ≤ ((r : ℝ) ^ (r - 1) * euclidNorm y) ^ 2 := by
        rw [mul_pow]
        exact hsum_sq.trans (mul_le_mul_of_nonneg_right h4_le (sq_nonneg _))
      nlinarith [euclidNorm_nonneg u,
        mul_nonneg (pow_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)) (r - 1))
          (euclidNorm_nonneg y)]

/-- Pure geometric core of Lemma 22 (`lemrationalnormalization`, `main.tex:745–769`):
from maximal-residual points `x₀, x₁, ..., x_r ∈ C` with orthonormal residual directions `e_i`
and positive lengths `h_i`, constructs an invertible rational matrix `G : Matrix (Fin r) (Fin r) ℚ`,
offset `g : Fin r → ℝ`, and center `c : Fin r → ℝ` such that
`euclidBall c (1 / (4 * r^r)) ⊆ S(C) ⊆ euclidBall c (3 * √r)` where `S(y) = G y + g`. -/
theorem rational_normalization_geom {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hcomp : IsCompact C) (hconv : Convex ℝ C) {a₀ x₀ : Fin r → ℝ} {Rout : ℝ} (hRout : 0 ≤ Rout)
    (hball : C ⊆ euclidBall a₀ Rout) (hx₀ : x₀ ∈ C)
    (x : Fin r → (Fin r → ℝ)) (hx : ∀ j, x j ∈ C)
    (e : Fin r → (Fin r → ℝ))
    (h : Fin r → ℝ) (hh : ∀ i, 0 < h i)
    (hupper : ∀ i j : Fin r, j < i → ∑ m, e i m * (x j m - x₀ m) = 0)
    (hdiag : ∀ i : Fin r, ∑ m, e i m * (x i m - x₀ m) = h i)
    (hmax : ∀ y ∈ C, ∀ i : Fin r, |∑ m, e i m * (y m - x₀ m)| ≤ h i) :
    let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i m ↦ e i m / h i
    let T : (Fin r → ℝ) → (Fin r → ℝ) := fun y ↦ A.mulVec (y - x₀)
    let V : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ T (x j) i
    let c : Fin r → ℝ := V.mulVec (fun _ ↦ 1 / ((r : ℝ) + Real.sqrt (r : ℝ)))
    let ε : ℝ := 1 / (8 * (r : ℝ) ^ r)
    let N : ℕ := Nat.ceil ((r : ℝ) * (Rout + 1) / ε) + 1
    let G : Matrix (Fin r) (Fin r) ℚ := roundMatrixRat N A
    let GR : Matrix (Fin r) (Fin r) ℝ := G.map Rat.cast
    let g : Fin r → ℝ := T a₀ - GR.mulVec a₀
    let S : (Fin r → ℝ) → (Fin r → ℝ) := fun y ↦ GR.mulVec y + g
    IsUnit GR.det ∧
      euclidBall c (1 / (4 * (r : ℝ) ^ r)) ⊆ S '' C ∧
      S '' C ⊆ euclidBall c (3 * Real.sqrt (r : ℝ)) := by
  classical
  intro A T V c ε N G GR g S
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrr_pos : 0 < (r : ℝ) ^ r := pow_pos hr_pos r
  have hε_pos : 0 < ε := by positivity
  -- Step 1: Properties of `T(C)` and `V`.
  have hT_box : ∀ y ∈ C, ∀ i : Fin r, |T y i| ≤ 1 := fun y hy i ↦ by
    have hTi : T y i = (∑ m, e i m * (y m - x₀ m)) / h i := by
      simp only [T, A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hTi, abs_div, abs_of_pos (hh i), div_le_one (hh i)]
    exact hmax y hy i
  have hV_upper : ∀ i j : Fin r, j < i → V i j = 0 := fun i j hji ↦ by
    have hTi : T (x j) i = (∑ m, e i m * (x j m - x₀ m)) / h i := by
      simp only [T, A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp only [V, Matrix.of_apply, hTi, hupper i j hji, zero_div]
  have hV_diag : ∀ i : Fin r, V i i = 1 := fun i ↦ by
    have hTi : T (x i) i = (∑ m, e i m * (x i m - x₀ m)) / h i := by
      simp only [T, A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp only [V, Matrix.of_apply, hTi, hdiag i, div_self (hh i).ne']
  have hV_bound : ∀ i j : Fin r, |V i j| ≤ 1 := fun i j ↦ hT_box (x j) (hx j) i
  have hV_unit : IsUnit V.det := by
    have htri : V.BlockTriangular id := fun i j hji ↦ hV_upper i j hji
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hV_diag]
  -- Step 2: `euclidBall c (1 / (2 r^r)) ⊆ T '' C ⊆ euclidBall c (2 √r)`.
  have hT_inball : euclidBall c (1 / (2 * (r : ℝ) ^ r)) ⊆ T '' C := by
    intro z hz
    let c₀ : Fin r → ℝ := fun _ ↦ 1 / ((r : ℝ) + Real.sqrt (r : ℝ))
    let u : Fin r → ℝ := V⁻¹.mulVec z
    have hVu : V.mulVec u = z := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mulVec]
    have hu_in : u ∈ euclidBall c₀ (1 / ((r : ℝ) + Real.sqrt (r : ℝ))) := by
      rw [mem_euclidBall_iff]
      have hdiff : V.mulVec (u - c₀) = z - c := by
        rw [Matrix.mulVec_sub, hVu]
      have hlow := upperTriangular_unitDiag_norm_le hr V hV_upper hV_diag hV_bound (u - c₀)
      rw [hdiff] at hlow
      have hsqrt_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
        nlinarith [Real.sq_sqrt hr_pos.le, Real.sqrt_nonneg (r : ℝ)]
      have hrad_le : (r : ℝ) ^ (r - 1) * (1 / (2 * (r : ℝ) ^ r)) ≤
          1 / ((r : ℝ) + Real.sqrt (r : ℝ)) := by
        have hrr : (r : ℝ) ^ r = (r : ℝ) ^ (r - 1) * (r : ℝ) := by
          rw [← pow_succ, show r - 1 + 1 = r by omega]
        rw [hrr]
        have h1 : (r : ℝ) ^ (r - 1) * (1 / (2 * ((r : ℝ) ^ (r - 1) * (r : ℝ)))) =
            1 / (2 * (r : ℝ)) := by
          have hp : (r : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
          field_simp [hp, hr_pos.ne']
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hz' : euclidNorm (z - c) ≤ 1 / (2 * (r : ℝ) ^ r) := mem_euclidBall_iff.mp hz
      exact hlow.trans ((mul_le_mul_of_nonneg_left hz' (by positivity)).trans hrad_le)
    obtain ⟨hu_nn, hu_sum⟩ := stdSimplex_contains_inball hr u hu_in
    let pts : Fin (r + 1) → (Fin r → ℝ) := Fin.cons x₀ x
    let w : Fin (r + 1) → ℝ := Fin.cons (1 - ∑ j, u j) u
    let y : Fin r → ℝ := ∑ idx : Fin (r + 1), w idx • pts idx
    have hy_mem : y ∈ C := by
      refine hconv.sum_mem (fun idx _ ↦ ?_) ?_ (fun idx _ ↦ ?_)
      · refine Fin.cases (by simp [w]; linarith) (fun j ↦ by simp [w, hu_nn j]) idx
      · rw [Fin.sum_univ_succ]; simp [w]
      · refine Fin.cases (by simp [pts, hx₀]) (fun j ↦ by simp [pts, hx j]) idx
    refine ⟨y, hy_mem, ?_⟩
    have hy_sub : y - x₀ = ∑ j : Fin r, u j • (x j - x₀) := by
      ext m
      simp only [y, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Fin.sum_univ_succ, w, pts,
        Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have hre : ∑ j : Fin r, u j * (x j m - x₀ m) =
          (∑ j : Fin r, u j * x j m) - (∑ j : Fin r, u j) * x₀ m := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hre]; ring
    have hTy : T y = V.mulVec u := by
      ext i
      simp only [T, hy_sub]
      have hlin : A.mulVec (∑ j : Fin r, u j • (x j - x₀)) =
          ∑ j : Fin r, u j • A.mulVec (x j - x₀) := by
        change A.mulVecLin (∑ j : Fin r, u j • (x j - x₀)) = _
        simp [map_sum, map_smul]
      rw [hlin, Finset.sum_apply]
      simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl
    rw [hTy, hVu]
  have hc_in_T : c ∈ T '' C :=
    hT_inball (mem_euclidBall_iff.mpr (by rw [sub_self, euclidNorm_zero]; positivity))
  have hc_box : ∀ i : Fin r, |c i| ≤ 1 := by
    rcases hc_in_T with ⟨yc, hyc, hyc_eq⟩
    rw [← hyc_eq]
    exact hT_box yc hyc
  have hT_outball : T '' C ⊆ euclidBall c (2 * Real.sqrt (r : ℝ)) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_euclidBall_iff]
    have hsq : (euclidNorm (T y - c)) ^ 2 ≤ (2 * Real.sqrt (r : ℝ)) ^ 2 := by
      rw [euclidNorm_sq, mul_pow, Real.sq_sqrt hr_pos.le]
      calc ∑ i : Fin r, (T y i - c i) ^ 2
          ≤ ∑ _i : Fin r, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 : |T y i - c i| ≤ 2 :=
              (abs_sub _ _).trans (by linarith [hT_box y hy i, hc_box i])
            rw [← sq_abs (T y i - c i)]; nlinarith [abs_nonneg (T y i - c i)]
        _ = 2 ^ 2 * (r : ℝ) := by simp; ring
    nlinarith [euclidNorm_nonneg (T y - c), Real.sqrt_nonneg (r : ℝ)]
  -- Step 3: Rounding error `sup_{y ∈ C} ‖S(y) - T(y)‖₂ < ε`.
  have hS_err : ∀ y ∈ C, euclidNorm (S y - T y) < ε := by
    intro y hy
    have hdiff : S y - T y = (GR - A).mulVec (y - a₀) := by
      have hTA : T y = A.mulVec (y - a₀) + T a₀ := by
        dsimp only [T]
        rw [← Matrix.mulVec_add]; congr 1; ext i; simp [sub_add_sub_cancel]
      have hSA : S y = GR.mulVec (y - a₀) + T a₀ := by
        dsimp only [S, g]
        rw [Matrix.mulVec_sub]; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hSA, hTA, Matrix.sub_mulVec]
      ext i; simp
    rw [hdiff]
    have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
    have hN_gt : (r : ℝ) * (Rout + 1) / ε < (N : ℝ) := by
      have h1 := Nat.le_ceil ((r : ℝ) * (Rout + 1) / ε)
      have h2 : (Nat.ceil ((r : ℝ) * (Rout + 1) / ε) : ℝ) < (N : ℝ) := by
        dsimp only [N]; push_cast; linarith
      linarith
    have hfrob : frobNorm (GR - A) ≤ (r : ℝ) / (N : ℝ) := by
      change frobNorm ((roundMatrixRat N A).map Rat.cast - A) ≤ (r : ℝ) / (N : ℝ)
      rw [← roundMatrix_eq_map N A]
      exact frobNorm_roundMatrix_sub_le hN_pos A
    have hmul_lt : (r : ℝ) / (N : ℝ) * Rout < ε := by
      have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h1 := (div_lt_iff₀ hε_pos).mp hN_gt
      have h2 : (r : ℝ) * Rout < ε * (N : ℝ) := by nlinarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hN_rpos]
      linarith
    calc euclidNorm ((GR - A).mulVec (y - a₀))
        ≤ frobNorm (GR - A) * euclidNorm (y - a₀) := euclidNorm_mulVec_le_frobNorm _ _
      _ ≤ (r : ℝ) / (N : ℝ) * Rout :=
          mul_le_mul hfrob (mem_euclidBall_iff.mp (hball hy)) (euclidNorm_nonneg _) (by positivity)
      _ < ε := hmul_lt
  -- Step 4: Outer ball of `S '' C`.
  have hS_outball : S '' C ⊆ euclidBall c (3 * Real.sqrt (r : ℝ)) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_euclidBall_iff]
    have htri : euclidNorm (S y - c) ≤ euclidNorm (S y - T y) + euclidNorm (T y - c) :=
      euclidNorm_sub_le _ _ _
    have hε_le1 : ε ≤ Real.sqrt (r : ℝ) := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
      have h1 : (1 : ℝ) ≤ (r : ℝ) ^ r := one_le_pow₀ hr1
      have h2 : ε ≤ 1 / 8 := by
        dsimp only [ε]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hTy : euclidNorm (T y - c) ≤ 2 * Real.sqrt (r : ℝ) :=
      mem_euclidBall_iff.mp (hT_outball ⟨y, hy, rfl⟩)
    linarith [hS_err y hy]
  -- Step 5: Inner ball of `S '' C` via Hahn–Banach separation.
  have hS_cont : Continuous S := continuous_pi fun i ↦ by
    simp only [S, Matrix.mulVec, dotProduct, Pi.add_apply]
    exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)).add
      continuous_const
  have hSC_closed : IsClosed (S '' C) := (hcomp.image hS_cont).isClosed
  have hSC_conv : Convex ℝ (S '' C) := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hconv hy₁ hy₂ ha hb hab, ?_⟩
    ext i
    simp only [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have h1 : ∑ j : Fin r, GR i j * (a * y₁ j + b * y₂ j) =
        a * (∑ j : Fin r, GR i j * y₁ j) + b * (∑ j : Fin r, GR i j * y₂ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    have hg : g i = (a + b) * g i := by rw [hab, one_mul]
    linarith
  have hS_inball : euclidBall c (1 / (4 * (r : ℝ) ^ r)) ⊆ S '' C := by
    intro z hz
    by_contra hz_not
    let toE := (EuclideanSpace.equiv (Fin r) ℝ).symm
    let K : Set (EuclideanSpace ℝ (Fin r)) := toE '' (S '' C)
    have hK_conv : Convex ℝ K := hSC_conv.linear_image toE.toLinearMap
    have hK_closed : IsClosed K := by
      have hK_eq : K = (toE ∘ S) '' C := Set.image_image toE S C
      rw [hK_eq]
      exact (hcomp.image (toE.continuous_toFun.comp hS_cont)).isClosed
    have hz_notK : toE z ∉ K := fun ⟨w, hw, heq⟩ ↦ hz_not (toE.injective heq ▸ hw)
    obtain ⟨f, sep, hfz, hfK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hz_notK
    let uRaw : Fin r → ℝ := fun i ↦ f (toE (Pi.single i 1))
    have hf_eq : ∀ v : Fin r → ℝ, f (toE v) = ∑ i : Fin r, uRaw i * v i := fun v ↦ by
      have hv : v = ∑ i : Fin r, v i • (Pi.single i (1 : ℝ) : Fin r → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, uRaw]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hu_ne : uRaw ≠ 0 := by
      intro h0
      have hcz : f (toE (S x₀)) = 0 := by rw [hf_eq, h0]; simp
      have hzz : f (toE z) = 0 := by rw [hf_eq, h0]; simp
      have h1 := hfK (toE (S x₀)) ⟨S x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
      linarith
    have hu_pos : 0 < euclidNorm uRaw := by
      rcases lt_or_eq_of_le (euclidNorm_nonneg uRaw) with h | h
      · exact h
      · exact absurd ((euclidNorm_eq_zero_iff uRaw).mp h.symm) hu_ne
    let u : Fin r → ℝ := (euclidNorm uRaw)⁻¹ • uRaw
    have hu_norm : euclidNorm u = 1 := by
      rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
    let target : Fin r → ℝ := c - (1 / (2 * (r : ℝ) ^ r)) • u
    have htarget_in : target ∈ euclidBall c (1 / (2 * (r : ℝ) ^ r)) := by
      rw [mem_euclidBall_iff]
      have hsub : target - c = -((1 / (2 * (r : ℝ) ^ r)) • u) := by
        dsimp only [target]; ext i; simp
      rw [hsub, euclidNorm_neg, euclidNorm_smul, hu_norm, mul_one,
        abs_of_pos (by positivity)]
    obtain ⟨yStar, hyStar, hTyStar⟩ := hT_inball htarget_in
    have hf_lt : ∑ i, u i * z i < ∑ i, u i * S yStar i := by
      have h1 : f (toE z) < f (toE (S yStar)) :=
        lt_trans hfz (hfK (toE (S yStar)) ⟨S yStar, ⟨yStar, hyStar, rfl⟩, rfl⟩)
      rw [hf_eq z, hf_eq (S yStar)] at h1
      have hscale : ∀ v : Fin r → ℝ, ∑ i, u i * v i = (euclidNorm uRaw)⁻¹ * ∑ i, uRaw i * v i :=
        fun v ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [u, Pi.smul_apply, smul_eq_mul]; ring
      rw [hscale z, hscale (S yStar)]
      exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hu_pos)
    have hcs_sub : ∀ v : Fin r → ℝ, |∑ i, u i * v i| ≤ euclidNorm v := fun v ↦ by
      have h1 := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
      rw [← euclidNorm_eq_piLp_norm, ← euclidNorm_eq_piLp_norm, hu_norm, one_mul] at h1
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h1
    have hdot_Ty : ∑ i, u i * T yStar i = (∑ i, u i * c i) - 1 / (2 * (r : ℝ) ^ r) := by
      rw [hTyStar]
      have h1 : ∑ i, u i * (c i - (1 / (2 * (r : ℝ) ^ r)) * u i) =
          (∑ i, u i * c i) - (1 / (2 * (r : ℝ) ^ r)) * ∑ i, (u i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hsq : ∑ i, (u i) ^ 2 = 1 := by rw [← euclidNorm_sq, hu_norm, one_pow]
      simpa [target, hsq] using h1
    have hdot_Sy : ∑ i, u i * S yStar i < (∑ i, u i * c i) - 1 / (2 * (r : ℝ) ^ r) + ε := by
      have hdiff : ∑ i, u i * S yStar i - ∑ i, u i * T yStar i =
          ∑ i, u i * (S yStar i - T yStar i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hbd : ∑ i, u i * (S yStar i - T yStar i) ≤ euclidNorm (S yStar - T yStar) :=
        (le_abs_self _).trans (hcs_sub (S yStar - T yStar))
      linarith [hS_err yStar hyStar]
    have hdot_z : (∑ i, u i * c i) - 1 / (4 * (r : ℝ) ^ r) ≤ ∑ i, u i * z i := by
      have hdiff : ∑ i, u i * (c i - z i) = ∑ i, u i * c i - ∑ i, u i * z i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hbd : ∑ i, u i * (c i - z i) ≤ euclidNorm (c - z) :=
        (le_abs_self _).trans (hcs_sub (c - z))
      have hz' : euclidNorm (c - z) ≤ 1 / (4 * (r : ℝ) ^ r) := by
        rw [euclidNorm_sub_comm]; exact mem_euclidBall_iff.mp hz
      linarith
    have hε_val : 1 / (2 * (r : ℝ) ^ r) - ε = 3 / (8 * (r : ℝ) ^ r) := by
      dsimp only [ε]; field_simp [hrr_pos.ne']; ring
    have hgap : 1 / (4 * (r : ℝ) ^ r) < 3 / (8 * (r : ℝ) ^ r) := by
      have : 0 < 1 / (8 * (r : ℝ) ^ r) := by positivity
      have h1 : 3 / (8 * (r : ℝ) ^ r) - 1 / (4 * (r : ℝ) ^ r) = 1 / (8 * (r : ℝ) ^ r) := by
        field_simp [hrr_pos.ne']; ring
      linarith
    linarith
  -- Step 6: Nonsingularity of `GR` follows from `euclidBall c (1/(4 r^r)) ⊆ S '' C`.
  have hGR_unit : IsUnit GR.det := by
    by_contra hnot
    have hdet0 : GR.det = 0 := by simpa [isUnit_iff_ne_zero] using hnot
    have hTdet0 : GRᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨uRaw, hu_ne, huKer⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hTdet0
    have hu_pos : 0 < euclidNorm uRaw := by
      rcases lt_or_eq_of_le (euclidNorm_nonneg uRaw) with h | h
      · exact h
      · exact absurd ((euclidNorm_eq_zero_iff uRaw).mp h.symm) hu_ne
    let u : Fin r → ℝ := (euclidNorm uRaw)⁻¹ • uRaw
    have hu_norm : euclidNorm u = 1 := by
      rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
    have hu_ker : GRᵀ.mulVec u = 0 := by
      rw [Matrix.mulVec_smul, huKer, smul_zero]
    have hconst : ∀ y : Fin r → ℝ, ∑ i, u i * S y i = ∑ i, u i * g i := fun y ↦ by
      have h1 : ∑ i, u i * (GR.mulVec y) i = 0 := by
        have hdot : dotProduct u (GR.mulVec y) = dotProduct (GRᵀ.mulVec u) y := by
          rw [Matrix.dotProduct_mulVec]
          have hv : Matrix.vecMul u GR = GRᵀ.mulVec u := by
            ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          rw [hv]
        change dotProduct u (GR.mulVec y) = 0
        rw [hdot, hu_ker, zero_dotProduct]
      calc ∑ i, u i * S y i
          = (∑ i, u i * (GR.mulVec y) i) + ∑ i, u i * g i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [S, mul_add]
        _ = ∑ i, u i * g i := by rw [h1, zero_add]
    let rad : ℝ := 1 / (4 * (r : ℝ) ^ r)
    have hrad_pos : 0 < rad := by positivity
    obtain ⟨y1, _, hy1⟩ := hS_inball (mem_euclidBall_iff.mpr (by
      rw [add_sub_cancel_left, euclidNorm_smul, hu_norm, mul_one, abs_of_pos hrad_pos]))
    obtain ⟨y2, _, hy2⟩ := hS_inball (mem_euclidBall_iff.mpr (by
      rw [sub_sub_cancel_left, euclidNorm_neg, euclidNorm_smul, hu_norm, mul_one,
        abs_of_pos hrad_pos]))
    have heq12 : ∑ i, u i * (c + rad • u) i = ∑ i, u i * (c - rad • u) i := by
      rw [← hy1, ← hy2, hconst y1, hconst y2]
    have hdiff : (∑ i, u i * (c + rad • u) i) - (∑ i, u i * (c - rad • u) i) = 2 * rad := by
      rw [← Finset.sum_sub_distrib]
      have h2 : ∑ i, (u i * (c + rad • u) i - u i * (c - rad • u) i) =
          2 * rad * ∑ i, (u i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
      rw [h2, ← euclidNorm_sq, hu_norm, one_pow, mul_one]
    linarith
  exact ⟨hGR_unit, hS_inball, hS_outball⟩

/-! ## Lemma 23 Geometry: Difference Body, Polar Body, Minkowski Gauge, and General-Norm SVP -/

/-- Difference body `D = K - K = {u - v | u ∈ K, v ∈ K}` (`main.tex:779`). -/
def diffBody {r : ℕ} (K : Set (Fin r → ℝ)) : Set (Fin r → ℝ) :=
  {z | ∃ u ∈ K, ∃ v ∈ K, z = u - v}

/-- Polar body `D* = {y ∈ ℝ^r | ∀ z ∈ D, yᵀ z ≤ 1}` (`main.tex:781`). -/
def polarBody {r : ℕ} (D : Set (Fin r → ℝ)) : Set (Fin r → ℝ) :=
  {y | ∀ z ∈ D, ∑ i, y i * z i ≤ 1}

/-- Minkowski gauge `‖y‖_K = inf {t > 0 | y ∈ t • K}` of a convex body `K ⊆ ℝ^r`. -/
noncomputable def minkowskiGauge {r : ℕ} (K : Set (Fin r → ℝ)) (y : Fin r → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ w ∈ K, y = t • w}

/-- Difference body Euclidean sandwiching from `B₂(c, r_in) ⊆ K ⊆ B₂(c, r_out)`. -/
theorem diffBody_sandwich {r : ℕ} {K : Set (Fin r → ℝ)} {c : Fin r → ℝ} {rIn rOut : ℝ}
    (hIn : euclidBall c rIn ⊆ K) (hOut : K ⊆ euclidBall c rOut) :
    euclidBall 0 (2 * rIn) ⊆ diffBody K ∧ diffBody K ⊆ euclidBall 0 (2 * rOut) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz' : euclidNorm z ≤ 2 * rIn := by simpa [mem_euclidBall_iff] using hz
    let u : Fin r → ℝ := c + (1 / 2 : ℝ) • z
    let v : Fin r → ℝ := c - (1 / 2 : ℝ) • z
    have hu : u ∈ K := hIn (mem_euclidBall_iff.mpr (by
      have : u - c = (1 / 2 : ℝ) • z := by dsimp only [u]; ext i; simp
      rw [this, euclidNorm_smul, abs_of_pos (by norm_num)]
      linarith))
    have hv : v ∈ K := hIn (mem_euclidBall_iff.mpr (by
      have : v - c = -((1 / 2 : ℝ) • z) := by dsimp only [v]; ext i; simp
      rw [this, euclidNorm_neg, euclidNorm_smul, abs_of_pos (by norm_num)]
      linarith))
    exact ⟨u, hu, v, hv, by ext i; simp [u, v]; ring⟩
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [mem_euclidBall_iff, sub_zero]
    have h1 : euclidNorm (u - c) ≤ rOut := mem_euclidBall_iff.mp (hOut hu)
    have h2 : euclidNorm (v - c) ≤ rOut := mem_euclidBall_iff.mp (hOut hv)
    calc euclidNorm (u - v) ≤ euclidNorm (u - c) + euclidNorm (c - v) := euclidNorm_sub_le u c v
      _ = euclidNorm (u - c) + euclidNorm (v - c) := by rw [euclidNorm_sub_comm c v]
      _ ≤ 2 * rOut := by linarith

/-- Polar body Euclidean sandwiching from `B₂(0, r_in) ⊆ D ⊆ B₂(0, r_out)` (`r_in, r_out > 0`). -/
theorem polarBody_sandwich {r : ℕ} {D : Set (Fin r → ℝ)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hrOut : 0 < rOut)
    (hIn : euclidBall 0 rIn ⊆ D) (hOut : D ⊆ euclidBall 0 rOut) :
    euclidBall 0 rOut⁻¹ ⊆ polarBody D ∧ polarBody D ⊆ euclidBall 0 rIn⁻¹ := by
  refine ⟨?_, ?_⟩
  · intro y hy z hz
    have hy' : euclidNorm y ≤ rOut⁻¹ := by simpa [mem_euclidBall_iff] using hy
    have hz' : euclidNorm z ≤ rOut := by simpa [mem_euclidBall_iff] using hOut hz
    have hcs : ∑ i, y i * z i ≤ euclidNorm y * euclidNorm z := by
      have h1 := real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 z)
      rw [← euclidNorm_eq_piLp_norm, ← euclidNorm_eq_piLp_norm] at h1
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h1
    calc ∑ i, y i * z i ≤ euclidNorm y * euclidNorm z := hcs
      _ ≤ rOut⁻¹ * rOut := mul_le_mul hy' hz' (euclidNorm_nonneg z) (by positivity)
      _ = 1 := inv_mul_cancel₀ hrOut.ne'
  · intro y hy
    rw [mem_euclidBall_iff, sub_zero]
    by_cases hy0 : y = 0
    · rw [hy0, euclidNorm_zero]; positivity
    · have hyn_pos : 0 < euclidNorm y := by
        rcases lt_or_eq_of_le (euclidNorm_nonneg y) with h | h
        · exact h
        · exact absurd ((euclidNorm_eq_zero_iff y).mp h.symm) hy0
      let z : Fin r → ℝ := (rIn / euclidNorm y) • y
      have hz_in : z ∈ D := hIn (mem_euclidBall_iff.mpr (by
        rw [sub_zero, euclidNorm_smul, abs_of_pos (div_pos hrIn hyn_pos),
          div_mul_cancel₀ _ hyn_pos.ne']))
      have hle := hy z hz_in
      have hval : ∑ i, y i * z i = rIn * euclidNorm y := by
        have h1 : ∑ i, y i * z i = (rIn / euclidNorm y) * ∑ i, (y i) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [z, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1, ← euclidNorm_sq]
        field_simp [hyn_pos.ne']
      rw [hval] at hle
      rw [← one_div, le_div_iff₀ hrIn]
      linarith

/-- Well-centeredness of a symmetric convex body `K`: `euclidBall 0 r_in ⊆ K ⊆ euclidBall 0 r_out`
with `0 < r_in ≤ r_out`. -/
structure WellCenteredBody (r : ℕ) where
  /-- The underlying convex body `K ⊆ ℝ^r`. -/
  carrier : Set (Fin r → ℝ)
  /-- Convexity of `K`. -/
  convex : Convex ℝ carrier
  /-- Closedness of `K`. -/
  isClosed : IsClosed carrier
  /-- Central symmetry of `K`. -/
  symm : ∀ y ∈ carrier, -y ∈ carrier
  /-- Inner Euclidean ball radius `r_in > 0`. -/
  rIn : ℝ
  /-- Outer Euclidean ball radius `r_out > 0`. -/
  rOut : ℝ
  /-- Positivity of `r_in`. -/
  rIn_pos : 0 < rIn
  /-- Positivity of `r_out`. -/
  rOut_pos : 0 < rOut
  /-- Inner Euclidean ball containment `B₂(0, r_in) ⊆ K`. -/
  inBall : euclidBall 0 rIn ⊆ carrier
  /-- Outer Euclidean ball containment `K ⊆ B₂(0, r_out)`. -/
  outBall : carrier ⊆ euclidBall 0 rOut

/-- Gauge bounds `rOut⁻¹ * ‖y‖₂ ≤ ‖y‖_K ≤ rIn⁻¹ * ‖y‖₂` for any `WellCenteredBody`. -/
theorem WellCenteredBody.gauge_bounds {r : ℕ} (K : WellCenteredBody r) (y : Fin r → ℝ) :
    K.rOut⁻¹ * euclidNorm y ≤ minkowskiGauge K.carrier y ∧
      minkowskiGauge K.carrier y ≤ K.rIn⁻¹ * euclidNorm y := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ ∃ w ∈ K.carrier, y = t • w}
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.le⟩
  have hS_ne : S.Nonempty := by
    let t : ℝ := K.rIn⁻¹ * euclidNorm y + 1
    have ht_pos : 0 < t := by have := euclidNorm_nonneg y; have := K.rIn_pos; positivity
    refine ⟨t, ht_pos, t⁻¹ • y, K.inBall ?_, ?_⟩
    · rw [mem_euclidBall_iff, sub_zero, euclidNorm_smul, abs_of_pos (inv_pos.mpr ht_pos)]
      rw [inv_mul_le_iff₀ ht_pos]
      have h1 : K.rIn * (K.rIn⁻¹ * euclidNorm y + 1) = euclidNorm y + K.rIn := by
        field_simp [K.rIn_pos.ne']
      linarith [K.rIn_pos]
    · rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  refine ⟨?_, ?_⟩
  · refine le_csInf hS_ne ?_
    rintro t ⟨ht, w, hwK, rfl⟩
    have hw_out : euclidNorm w ≤ K.rOut := by simpa [mem_euclidBall_iff] using K.outBall hwK
    rw [euclidNorm_smul, abs_of_pos ht, inv_mul_le_iff₀ K.rOut_pos]
    nlinarith
  · by_cases hy0 : y = 0
    · subst hy0
      rw [euclidNorm_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      exact csInf_le hS_bdd ⟨hε, 0, K.inBall (mem_euclidBall_iff.mpr (by
        rw [sub_self, euclidNorm_zero]; exact K.rIn_pos.le)), by simp⟩
    · have hyn_pos : 0 < euclidNorm y := by
        rcases lt_or_eq_of_le (euclidNorm_nonneg y) with h | h
        · exact h
        · exact absurd ((euclidNorm_eq_zero_iff y).mp h.symm) hy0
      let t : ℝ := K.rIn⁻¹ * euclidNorm y
      have ht_pos : 0 < t := mul_pos (inv_pos.mpr K.rIn_pos) hyn_pos
      refine csInf_le hS_bdd ⟨ht_pos, t⁻¹ • y, K.inBall ?_, ?_⟩
      · rw [mem_euclidBall_iff, sub_zero, euclidNorm_smul, abs_of_pos (inv_pos.mpr ht_pos)]
        dsimp only [t]
        field_simp [K.rIn_pos.ne', hyn_pos.ne']
        exact le_rfl
      · rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]

/-- For a polar body `D*` of a compact body `D` containing an inner ball around `0`,
`minkowskiGauge D* y = sSup ((fun z ↦ ∑ i, y i * z i) '' D)`. -/
theorem minkowskiGauge_polarBody_eq_sup {r : ℕ} {D : Set (Fin r → ℝ)}
    (hDcomp : IsCompact D) {rIn : ℝ} (hrIn : 0 < rIn)
    (hIn : euclidBall 0 rIn ⊆ D) (y : Fin r → ℝ) :
    minkowskiGauge (polarBody D) y = sSup ((fun z : Fin r → ℝ ↦ ∑ i, y i * z i) '' D) := by
  have hD0 : (0 : Fin r → ℝ) ∈ D :=
    hIn (mem_euclidBall_iff.mpr (by rw [sub_self, euclidNorm_zero]; exact hrIn.le))
  have hDne : D.Nonempty := ⟨0, hD0⟩
  have hcont : Continuous (fun z : Fin r → ℝ ↦ ∑ i, y i * z i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hImgComp : IsCompact ((fun z : Fin r → ℝ ↦ ∑ i, y i * z i) '' D) := hDcomp.image hcont
  set M := sSup ((fun z : Fin r → ℝ ↦ ∑ i, y i * z i) '' D)
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ (fun z : Fin r → ℝ ↦ ∑ i, y i * z i) '' D := ⟨0, hD0, by simp⟩
    exact le_csSup hImgComp.bddAbove h0
  have hM_ge : ∀ z ∈ D, ∑ i, y i * z i ≤ M := fun z hz ↦
    le_csSup hImgComp.bddAbove ⟨z, hz, rfl⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ ∃ w ∈ polarBody D, y = t • w}
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.le⟩
  have hS_ne : S.Nonempty := by
    refine ⟨M + 1, by linarith, (M + 1)⁻¹ • y, ?_, ?_⟩
    · intro z hz
      have h1 : ∑ i, ((M + 1)⁻¹ • y) i * z i = (M + 1)⁻¹ * ∑ i, y i * z i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
      rw [h1, inv_mul_le_iff₀ (by linarith)]
      linarith [hM_ge z hz]
    · rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine csInf_le hS_bdd ⟨by linarith, (M + ε)⁻¹ • y, ?_, ?_⟩
    · intro z hz
      have h1 : ∑ i, ((M + ε)⁻¹ • y) i * z i = (M + ε)⁻¹ * ∑ i, y i * z i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
      rw [h1, inv_mul_le_iff₀ (by linarith)]
      linarith [hM_ge z hz]
    · rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  · refine le_csInf hS_ne ?_
    rintro t ⟨ht, w, hw, rfl⟩
    refine csSup_le (hDne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ∑ i, (t • w) i * z i = t * ∑ i, w i * z i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
    dsimp only
    rw [h1]
    have h2 := hw z hz
    nlinarith

/-- Polar difference body `D*` built from an affine normalization `S(y) = G y + g` of a
full-dimensional compact convex body `C` (`main.tex:779–788`), bundled as a `WellCenteredBody`. -/
noncomputable def polarDiffBody {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (G : Matrix (Fin r) (Fin r) ℝ) (g c : Fin r → ℝ)
    (hIn : euclidBall c (1 / (4 * (r : ℝ) ^ r)) ⊆ (fun y ↦ G.mulVec y + g) '' C)
    (hOut : (fun y ↦ G.mulVec y + g) '' C ⊆ euclidBall c (3 * Real.sqrt (r : ℝ))) :
    WellCenteredBody r where
  carrier := polarBody (diffBody ((fun y ↦ G.mulVec y + g) '' C))
  convex := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab z hz
    have h1 : ∑ i, (a • y₁ + b • y₂) i * z i =
        a * (∑ i, y₁ i * z i) + b * (∑ i, y₂ i * z i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
    rw [h1]
    nlinarith [hy₁ z hz, hy₂ z hz]
  isClosed := by
    have heq : polarBody (diffBody ((fun y ↦ G.mulVec y + g) '' C)) =
        ⋂ z ∈ diffBody ((fun y ↦ G.mulVec y + g) '' C), {y : Fin r → ℝ | ∑ i, y i * z i ≤ 1} := by
      ext y; simp [polarBody]
    rw [heq]
    exact isClosed_biInter fun z _ ↦
      isClosed_le (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)
        continuous_const
  symm := fun y hy z ⟨u, hu, v, hv, hzv⟩ ↦ by
    have hneg : -z ∈ diffBody ((fun y ↦ G.mulVec y + g) '' C) := ⟨v, hv, u, hu, by rw [hzv]; simp⟩
    have h1 := hy (-z) hneg
    have h2 : ∑ i, (-y) i * z i = ∑ i, y i * (-z) i :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    rwa [h2]
  rIn := (6 * Real.sqrt (r : ℝ))⁻¹
  rOut := 2 * (r : ℝ) ^ r
  rIn_pos := by have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr; positivity
  rOut_pos := by have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr; positivity
  inBall := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hd := diffBody_sandwich hIn hOut
    have hp := polarBody_sandwich (by positivity) (by positivity) hd.1 hd.2
    have heq : 2 * (3 * Real.sqrt (r : ℝ)) = 6 * Real.sqrt (r : ℝ) := by ring
    rw [heq] at hp
    exact hp.1
  outBall := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hd := diffBody_sandwich hIn hOut
    have hp := polarBody_sandwich (by positivity) (by positivity) hd.1 hd.2
    have heq : (2 * (1 / (4 * (r : ℝ) ^ r)))⁻¹ = 2 * (r : ℝ) ^ r := by
      field_simp [hr_pos.ne']; ring
    rw [heq] at hp
    exact hp.2

/-- Gauge-to-width identity of Lemma 23 (`main.tex:784–786`):
`‖G⁻ᵀ a‖_{D*} = dirWidth C a` for every `a ∈ ℤ^r`. -/
theorem minkowskiGauge_polarDiffBody_eq_dirWidth {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hcomp : IsCompact C) (G : Matrix (Fin r) (Fin r) ℝ) (hG : IsUnit G.det) (g c : Fin r → ℝ)
    (hIn : euclidBall c (1 / (4 * (r : ℝ) ^ r)) ⊆ (fun y ↦ G.mulVec y + g) '' C)
    (hOut : (fun y ↦ G.mulVec y + g) '' C ⊆ euclidBall c (3 * Real.sqrt (r : ℝ)))
    (a : Fin r → ℤ) :
    minkowskiGauge (polarDiffBody hr G g c hIn hOut).carrier
        (G⁻¹ᵀ.mulVec (fun i ↦ (a i : ℝ))) =
      dirWidth C a := by
  let S : (Fin r → ℝ) → (Fin r → ℝ) := fun y ↦ G.mulVec y + g
  let D : Set (Fin r → ℝ) := diffBody (S '' C)
  have hS_cont : Continuous S := continuous_pi fun i ↦ by
    simp only [S, Matrix.mulVec, dotProduct, Pi.add_apply]
    exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)).add
      continuous_const
  have hSC_comp : IsCompact (S '' C) := hcomp.image hS_cont
  have hD_comp : IsCompact D := by
    have heq : D = (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ p.1 - p.2) '' ((S '' C) ×ˢ (S '' C)) := by
      ext z
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact ⟨u, hu, v, hv, rfl⟩
    rw [heq]
    exact (hSC_comp.prod hSC_comp).image (continuous_fst.sub continuous_snd)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd := diffBody_sandwich hIn hOut
  have hgauge := minkowskiGauge_polarBody_eq_sup hD_comp (by positivity)
    hd.1 (G⁻¹ᵀ.mulVec (fun i ↦ (a i : ℝ)))
  change minkowskiGauge (polarBody D) (G⁻¹ᵀ.mulVec (fun i ↦ (a i : ℝ))) = dirWidth C a
  rw [hgauge]
  have hC_ne : C.Nonempty := by
    obtain ⟨y, hy, _⟩ := hIn (mem_euclidBall_iff.mpr (by
      rw [sub_self, euclidNorm_zero]; positivity))
    exact ⟨y, hy⟩
  obtain ⟨xMin, hxMin, xMax, hxMax, hmin, hmax, hwidth⟩ := exists_dirWidth_extrema hcomp hC_ne a
  have hdot_eq : ∀ x₁ x₂ : Fin r → ℝ,
      (∑ i, (G⁻¹ᵀ.mulVec (fun j ↦ (a j : ℝ))) i * (S x₁ - S x₂) i) =
        (∑ i, (a i : ℝ) * x₁ i) - (∑ i, (a i : ℝ) * x₂ i) := fun x₁ x₂ ↦ by
    have hSdiff : S x₁ - S x₂ = G.mulVec (x₁ - x₂) := by
      dsimp only [S]; rw [Matrix.mulVec_sub]; ext i; simp
    rw [hSdiff]
    have h1 : dotProduct (G⁻¹ᵀ.mulVec (fun j ↦ (a j : ℝ))) (G.mulVec (x₁ - x₂)) =
        dotProduct (fun j ↦ (a j : ℝ)) (x₁ - x₂) := by
      rw [Matrix.dotProduct_mulVec]
      have h2 : Matrix.vecMul (G⁻¹ᵀ.mulVec (fun j ↦ (a j : ℝ))) G = fun j ↦ (a j : ℝ) := by
        have htr : Matrix.vecMul (G⁻¹ᵀ.mulVec (fun j ↦ (a j : ℝ))) G =
            Gᵀ.mulVec (G⁻¹ᵀ.mulVec (fun j ↦ (a j : ℝ))) := by
          ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [htr, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul G hG,
          Matrix.transpose_one, Matrix.one_mulVec]
      rw [h2]
    change dotProduct (G⁻¹ᵀ.mulVec (fun j ↦ (a j : ℝ))) (G.mulVec (x₁ - x₂)) = _
    rw [h1, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_sub]
  rw [hwidth]
  have hD_ne : D.Nonempty :=
    ⟨S xMax - S xMin, ⟨S xMax, ⟨xMax, hxMax, rfl⟩, S xMin, ⟨xMin, hxMin, rfl⟩, rfl⟩⟩
  have hImgComp : IsCompact
      ((fun z : Fin r → ℝ ↦ ∑ i, (G⁻¹ᵀ.mulVec (fun j ↦ (a j : ℝ))) i * z i) '' D) :=
    hD_comp.image (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))
  refine le_antisymm ?_ ?_
  · refine csSup_le (hD_ne.image _) ?_
    rintro _ ⟨z, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, rfl⟩
    dsimp only
    rw [hdot_eq x₁ x₂]
    linarith [hmax x₁ hx₁, hmin x₂ hx₂]
  · refine le_csSup hImgComp.bddAbove ?_
    refine ⟨S xMax - S xMin, ⟨S xMax, ⟨xMax, hxMax, rfl⟩, S xMin, ⟨xMin, hxMin, rfl⟩, rfl⟩, ?_⟩
    exact hdot_eq xMax xMin

/-- Unconditional existence of a shortest nonzero lattice vector `M z` (`z ∈ ℤ^r \ {0}`) under the
Minkowski gauge of any `WellCenteredBody K` (`r ≥ 1`, invertible `M`). This powers the honest
mathematical interpreter for Theorem 3 (`thmgeneralnormsvp`). -/
theorem exists_shortest_lattice_vector {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M.det) (K : WellCenteredBody r) :
    ∃ z : Fin r → ℤ, z ≠ 0 ∧
      ∀ w : Fin r → ℤ, w ≠ 0 →
        minkowskiGauge K.carrier (M.mulVec (fun i ↦ (z i : ℝ))) ≤
          minkowskiGauge K.carrier (M.mulVec (fun i ↦ (w i : ℝ))) := by
  classical
  let e₀ : Fin r → ℤ := Pi.single ⟨0, hr⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, hr⟩; simp [e₀] at this
  let val₀ : ℝ := minkowskiGauge K.carrier (M.mulVec (fun i ↦ (e₀ i : ℝ)))
  let B : ℕ := Nat.ceil (frobNorm M⁻¹ * K.rOut * val₀) + 1
  let box : Finset (Fin r → ℤ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun z ↦ z ≠ 0)
  have he₀_mem : e₀ ∈ box := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, he₀⟩
    by_cases hi : i = ⟨0, hr⟩
    · subst hi; simp only [e₀, Pi.single_eq_same]; omega
    · simp only [e₀, Pi.single_eq_of_ne hi]; omega
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    box.exists_min_image (fun z ↦ minkowskiGauge K.carrier (M.mulVec (fun i ↦ (z i : ℝ))))
      ⟨e₀, he₀_mem⟩
  refine ⟨zStar, (Finset.mem_filter.mp hzStar_mem).2, fun w hw ↦ ?_⟩
  by_cases hle : minkowskiGauge K.carrier (M.mulVec (fun i ↦ (w i : ℝ))) ≤ val₀
  · refine hzStar_min w (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hw⟩)
    rw [Finset.mem_Icc]
    have hnorm_Mw : euclidNorm (M.mulVec (fun j ↦ (w j : ℝ))) ≤ K.rOut * val₀ := by
      have hg := (K.gauge_bounds (M.mulVec (fun j ↦ (w j : ℝ)))).1
      have h1 : K.rOut⁻¹ * euclidNorm (M.mulVec (fun j ↦ (w j : ℝ))) ≤ val₀ := hg.trans hle
      exact (inv_mul_le_iff₀ K.rOut_pos).mp h1
    have hnorm_w : euclidNorm (fun j ↦ (w j : ℝ)) ≤ frobNorm M⁻¹ * K.rOut * val₀ := by
      have heq : (fun j ↦ (w j : ℝ)) = M⁻¹.mulVec (M.mulVec (fun j ↦ (w j : ℝ))) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
      conv_lhs => rw [heq]
      calc euclidNorm (M⁻¹.mulVec (M.mulVec (fun j ↦ (w j : ℝ))))
          ≤ frobNorm M⁻¹ * euclidNorm (M.mulVec (fun j ↦ (w j : ℝ))) :=
            euclidNorm_mulVec_le_frobNorm _ _
        _ ≤ frobNorm M⁻¹ * (K.rOut * val₀) :=
            mul_le_mul_of_nonneg_left hnorm_Mw (frobNorm_nonneg _)
        _ = frobNorm M⁻¹ * K.rOut * val₀ := (mul_assoc _ _ _).symm
    have hcoord : |(w i : ℝ)| ≤ euclidNorm (fun j ↦ (w j : ℝ)) := by
      have hsq : |(w i : ℝ)| ^ 2 ≤ (euclidNorm (fun j ↦ (w j : ℝ))) ^ 2 := by
        rw [sq_abs, euclidNorm_sq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j : ℝ)) (Finset.mem_univ i)
      nlinarith [abs_nonneg (w i : ℝ), euclidNorm_nonneg (fun j ↦ (w j : ℝ))]
    have hB : |(w i : ℝ)| ≤ (B : ℝ) := by
      have hceil := Nat.le_ceil (frobNorm M⁻¹ * K.rOut * val₀)
      dsimp only [B]; push_cast; linarith
    have hZ : |w i| ≤ (B : ℤ) := by exact_mod_cast hB
    exact abs_le.mp hZ
  · exact (hzStar_min e₀ he₀_mem).trans (le_of_not_ge hle)

end Papers.arxiv_2608_00795
