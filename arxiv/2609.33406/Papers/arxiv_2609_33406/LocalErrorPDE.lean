module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.LocalErrorTheorem
public import Papers.arxiv_2609_33406.TruncationErrorBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# End-to-End 1D SYM L1 PDE Regularity Bridges and Concrete Witness

Bridges continuous PDE regularity (`u(·, t) ∈ C^4([0, L₁])` with homogeneous Dirichlet boundary
conditions and piecewise-in-time `BlockReg` bounds on `u`, `v`, and `∇ u`) directly to the
1D SYM L1 convergence and local-error theorems from `arXiv:2609.33406v1` under standard Lean
axioms:

1. `centeredSecondDiff_within_error_le` and `dirichletLaplacian1D_consistency_le`: $O(h_1^2)$
   spatial consistency of `dirichletLaplacian1DCLM` via `iteratedDerivWithin` on `[0, L₁]`.
2. `blockReg_discreteL2_1D_of_pointwise` and `blockReg_discreteGrad1DCLM_of_pointwise`: transfers of
   pointwise temporal `BlockReg` and spatial gradient bounds to `DiscreteL2Space (Fin m) h₁`.
3. `symL1_1D_unconditional_convergence_of_regularity` (`Theorem thm-conv-1`),
   `symL1_1D_local_error_of_regularity` (`Theorem thm-error`, repaired Case 4), and
   `symL1_1D_local_error_away_from_singularity_of_regularity` / `_max_of_regularity`
   (`Corollary Local error` verbatim on `[t_*, ℓτ]`).
4. `symL1_1D_local_error_concrete_witness`: non-degenerate PDE solution witness on
   `u(x, t) = sin(x) t^2` verifying every hypothesis jointly.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 3.2 `Theorem thm-conv-1`, L724–731;
  Section 4.2 `Theorem thm-error`, L1302–1317; `Corollary Local error`, L1431–1446).

## Formalization Notes

None (see `LocalError.lean` and `LocalErrorCounterexample.lean` for `Theorem thm-error` Case 4
refutation and repair).
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. 1D Second-Order Spatial Consistency on `[0, L₁]` (`Lemma L-3`) -/

section SpatialConsistency1D

private lemma iteratedDerivWithin_uIcc_eq_1D {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x) {n k : ℕ}
    (hk : k ≤ n) (hf : ContDiffAt ℝ (n + 1) f a) :
    iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hx)
      (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) Set.left_mem_uIcc]

private lemma taylorWithinEval_three_eq_sum_1D {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 4 f a) : taylorWithinEval f 3 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) + (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (x - a) ^ 3 := by
  have hid : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a :=
    fun k hk ↦ iteratedDerivWithin_uIcc_eq_1D hx hk hf
  rw [taylor_within_apply]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    smul_eq_mul, pow_zero, pow_one, mul_one, hid 0 (by omega), hid 1 (by omega),
    hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]; ring

/-- **1D second-order centered second-difference error bound** using `iteratedDerivWithin` on
`[x - h₁, x + h₁]` (so boundary-adjacent stencils require only `ContDiffOn ℝ 4 f`). -/
theorem centeredSecondDiff_within_error_le {f : ℝ → ℝ} {x h₁ M₄ : ℝ} (hh₁ : 0 < h₁)
    (hf : ContDiffOn ℝ 4 f (Icc (x - h₁) (x + h₁)))
    (hM : ∀ t ∈ Icc (x - h₁) (x + h₁),
      |iteratedDerivWithin 4 f (Icc (x - h₁) (x + h₁)) t| ≤ M₄) :
    |(f (x + h₁) - 2 * f x + f (x - h₁)) / h₁ ^ 2 -
        iteratedDerivWithin 2 f (Icc (x - h₁) (x + h₁)) x| ≤ (M₄ / 12) * h₁ ^ 2 := by
  let s := Icc (x - h₁) (x + h₁)
  have hs_ud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hfx : ContDiffAt ℝ 4 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc x (x + h₁) ⊆ s := by
    rw [Set.uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc x (x - h₁) ⊆ s := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  obtain ⟨ξ₁, hξ₁m, hξ₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) (by linarith : x ≠ x + h₁)
      (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂m, hξ₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) (by linarith : x ≠ x - h₁)
      (hf.mono hsub_m)
  rw [taylorWithinEval_three_eq_sum_1D (by linarith) hfx] at hξ₁
  rw [taylorWithinEval_three_eq_sum_1D (by linarith) hfx] at hξ₂
  have hξ₁_oo : ξ₁ ∈ Ioo (x - h₁) (x + h₁) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁m; exact ⟨by linarith [hξ₁m.1], hξ₁m.2⟩
  have hξ₂_oo : ξ₂ ∈ Ioo (x - h₁) (x + h₁) := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂m; exact ⟨hξ₂m.1, by linarith [hξ₂m.2]⟩
  have hid4 : ∀ t ∈ Ioo (x - h₁) (x + h₁), iteratedDeriv 4 f t = iteratedDerivWithin 4 f s t :=
    fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv hs_ud
      (hf.contDiffAt (Icc_mem_nhds ht.1 ht.2)) ⟨ht.1.le, ht.2.le⟩).symm
  have hid2_x : iteratedDerivWithin 2 f s x = iteratedDeriv 2 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hs_ud (hfx.of_le (by norm_num))
      ⟨by linarith, by linarith⟩
  rw [hid2_x]; rw [hid4 ξ₁ hξ₁_oo] at hξ₁; rw [hid4 ξ₂ hξ₂_oo] at hξ₂
  rw [show ((3 + 1 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]] at hξ₁ hξ₂
  have hsub : (x - h₁) - x = -h₁ := by ring
  rw [add_sub_cancel_left] at hξ₁; rw [hsub] at hξ₂
  have hrem1 : f (x + h₁) - (f x + iteratedDeriv 1 f x * h₁ +
      (1 / 2 : ℝ) * iteratedDeriv 2 f x * h₁ ^ 2 + (1 / 6 : ℝ) * iteratedDeriv 3 f x * h₁ ^ 3) =
      iteratedDerivWithin 4 f s ξ₁ * h₁ ^ 4 / 24 := by linarith
  have hrem2 : f (x - h₁) - (f x - iteratedDeriv 1 f x * h₁ +
      (1 / 2 : ℝ) * iteratedDeriv 2 f x * h₁ ^ 2 - (1 / 6 : ℝ) * iteratedDeriv 3 f x * h₁ ^ 3) =
      iteratedDerivWithin 4 f s ξ₂ * h₁ ^ 4 / 24 := by
    have : (-h₁) ^ 2 = h₁ ^ 2 := by ring
    have : (-h₁) ^ 3 = -(h₁ ^ 3) := by ring
    have : (-h₁) ^ (3 + 1) = h₁ ^ 4 := by ring
    linarith
  have hdiff : (f (x + h₁) - 2 * f x + f (x - h₁)) / h₁ ^ 2 - iteratedDeriv 2 f x =
      (iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂) * h₁ ^ 2 / 24 := by
    have hsum : f (x + h₁) - 2 * f x + f (x - h₁) - iteratedDeriv 2 f x * h₁ ^ 2 =
        (iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂) * h₁ ^ 4 / 24 := by linarith
    field_simp [hh₁.ne']; linarith
  rw [hdiff, abs_div, abs_mul, abs_pow, abs_of_pos hh₁, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have b1 := hM ξ₁ (Ioo_subset_Icc_self hξ₁_oo)
  have b2 := hM ξ₂ (Ioo_subset_Icc_self hξ₂_oo)
  calc |iteratedDerivWithin 4 f s ξ₁ + iteratedDerivWithin 4 f s ξ₂| * h₁ ^ 2 / 24
      ≤ (|iteratedDerivWithin 4 f s ξ₁| + |iteratedDerivWithin 4 f s ξ₂|) * h₁ ^ 2 / 24 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (M₄ + M₄) * h₁ ^ 2 / 24 := by gcongr
    _ = (M₄ / 12) * h₁ ^ 2 := by ring

private lemma poissonTridiag_mulVec_apply_1D (m : ℕ) (u : Fin m → ℝ) (i : Fin m) :
    (Matrix.poissonTridiag m *ᵥ u) i = 2 * u i -
      (if 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0) -
      (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else 0) := by
  have hs : ∀ (k : Fin m) (P : Fin m → Prop) [DecidablePred P], P k → (∀ j, P j → j = k) →
      (∑ j : Fin m, if P j then u j else 0) = u k := fun k P _ hk hu ↦
    (Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hu j h) hj)
      (fun hm ↦ (hm (Finset.mem_univ k)).elim)).trans (ite_eq_left_iff.mpr fun h ↦ absurd hk h)
  have hpt : ∀ j : Fin m, Matrix.poissonTridiag m i j * u j = (if i = j then 2 * u j else 0) -
      (if j.1 + 1 = i.1 then u j else 0) - (if i.1 + 1 = j.1 then u j else 0) := fun j ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;> by_cases h3 : i.1 + 1 = j.1
    all_goals (try exact False.elim (by omega))
    all_goals simp [Fin.ext_iff, h1, h2, h3]
  rw [Matrix.mulVec, dotProduct]; simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]; congr 1
  · congr 1; split_ifs with hi
    · exact hs ⟨i.1 - 1, by omega⟩ _ (by dsimp; omega) (fun _ hj ↦ Fin.ext (by dsimp; omega))
    · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · split_ifs with hi
    · exact hs ⟨i.1 + 1, hi⟩ _ rfl (fun _ hj ↦ Fin.ext (by dsimp; omega))
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hi

/-- **1D second-order finite-difference spatial consistency** on `[0, L₁]` under homogeneous
Dirichlet boundary conditions and `C⁴` spatial regularity. -/
theorem dirichletLaplacian1D_consistency_le {m : ℕ} {L₁ h₁ M₄ : ℝ} [Fact (0 < h₁)]
    (hL₁ : 0 < L₁) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hM₄ : 0 ≤ M₄) (f : ℝ → ℝ)
    (hf0 : f 0 = 0) (hfL : f L₁ = 0) (hf : ContDiffOn ℝ 4 f (Icc 0 L₁))
    (hM : ∀ t ∈ Icc 0 L₁, |iteratedDerivWithin 4 f (Icc 0 L₁) t| ≤ M₄) :
    let x₁ : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let uGrid : DiscreteL2Space (Fin m) h₁ := ⟨fun i ↦ f (x₁ i)⟩
    let negUxxGrid : DiscreteL2Space (Fin m) h₁ :=
      ⟨fun i ↦ -iteratedDerivWithin 2 f (Icc 0 L₁) (x₁ i)⟩
    ‖dirichletLaplacian1DCLM m h₁ uGrid - negUxxGrid‖ ≤
      ((M₄ / 12) * Real.sqrt L₁) * h₁ ^ 2 := by
  intro x₁ uGrid negUxxGrid
  have hw : (0 : ℝ) < h₁ := Fact.out
  have hpt : ∀ i : Fin m, |(dirichletLaplacian1DCLM m h₁ uGrid - negUxxGrid) i| ≤
      (M₄ / 12) * h₁ ^ 2 := fun i ↦ by
    have hx_lo : 0 ≤ x₁ i - h₁ := by dsimp [x₁]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
    have hx_hi : x₁ i + h₁ ≤ L₁ := by
      have : (i : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : i.1 + 2 ≤ m + 1)
      calc x₁ i + h₁ = ((i : ℝ) + 2) * h₁ := by dsimp [x₁]; ring
        _ ≤ ((m : ℝ) + 1) * h₁ := mul_le_mul_of_nonneg_right this hw.le
        _ = L₁ := by rw [hh₁]; field_simp
    have hsub : Icc (x₁ i - h₁) (x₁ i + h₁) ⊆ Icc 0 L₁ := Icc_subset_Icc hx_lo hx_hi
    have hs_ud := uniqueDiffOn_Icc hL₁
    have hsub_ud := uniqueDiffOn_Icc (by linarith : x₁ i - h₁ < x₁ i + h₁)
    have hwithin_sub : ∀ k ≤ 4, ∀ t ∈ Icc (x₁ i - h₁) (x₁ i + h₁),
        iteratedDerivWithin k f (Icc (x₁ i - h₁) (x₁ i + h₁)) t =
          iteratedDerivWithin k f (Icc 0 L₁) t := fun k hk t ht ↦ by
      by_cases ht_int : t ∈ Ioo 0 L₁
      · have hft := (hf.contDiffAt (Icc_mem_nhds ht_int.1 ht_int.2)).of_le
          (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ 4)
        rw [iteratedDerivWithin_eq_iteratedDeriv hsub_ud hft ht,
          iteratedDerivWithin_eq_iteratedDeriv hs_ud hft (hsub ht)]
      · have ht0L := hsub ht; simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
        rcases eq_or_lt_of_le ht0L.1 with rfl | hgt
        · have hinter : Icc (x₁ i - h₁) (x₁ i + h₁) ∩ Iio (x₁ i + h₁) =
              Icc 0 L₁ ∩ Iio (x₁ i + h₁) := by
            ext z
            exact ⟨fun ⟨hza, hz⟩ ↦ ⟨⟨hx_lo.trans hza.1, hz.le.trans hx_hi⟩, hz⟩,
              fun ⟨hzm, hz⟩ ↦ ⟨⟨ht.1.trans hzm.1, hz.le⟩, hz⟩⟩
          rw [← iteratedFDerivWithin_inter_open isOpen_Iio
              (by change (0 : ℝ) < x₁ i + h₁; linarith),
            hinter, iteratedFDerivWithin_inter_open isOpen_Iio
              (by change (0 : ℝ) < x₁ i + h₁; linarith)]
        · have htL : t = L₁ := le_antisymm ht0L.2 (not_lt.mp fun hlt ↦ ht_int ⟨hgt, hlt⟩)
          have hinter : Icc (x₁ i - h₁) (x₁ i + h₁) ∩ Ioi (x₁ i - h₁) =
              Icc 0 L₁ ∩ Ioi (x₁ i - h₁) := by
            ext z
            exact ⟨fun ⟨hza, hz⟩ ↦ ⟨⟨hx_lo.trans hz.le, hza.2.trans hx_hi⟩, hz⟩,
              fun ⟨hzm, hz⟩ ↦ ⟨⟨hz.le, by linarith [ht.2, hzm.2, htL]⟩, hz⟩⟩
          rw [← iteratedFDerivWithin_inter_open isOpen_Ioi (by change x₁ i - h₁ < t; linarith),
            hinter, iteratedFDerivWithin_inter_open isOpen_Ioi (by change x₁ i - h₁ < t; linarith)]
    have huL : (if 0 < i.1 then uGrid ⟨i.1 - 1, by omega⟩ else 0) = f (x₁ i - h₁) := by
      split_ifs with hi
      · dsimp [uGrid, x₁]; rw [Nat.cast_sub hi, Nat.cast_one]; ring_nf
      · have hi0 : i.1 = 0 := by omega
        rw [show x₁ i - h₁ = 0 by dsimp [x₁]; rw [hi0]; simp, hf0]
    have huR : (if hlt : i.1 + 1 < m then uGrid ⟨i.1 + 1, hlt⟩ else 0) = f (x₁ i + h₁) := by
      split_ifs with hlt
      · dsimp [uGrid, x₁]; push_cast; ring_nf
      · have him : i.1 + 1 = m := by omega
        rw [show x₁ i + h₁ = L₁ by
          dsimp [x₁]; rw [show (i : ℝ) + 1 = m by exact_mod_cast him, hh₁]; field_simp, hfL]
    have heq : (dirichletLaplacian1DCLM m h₁ uGrid - negUxxGrid) i =
        -((f (x₁ i + h₁) - 2 * f (x₁ i) + f (x₁ i - h₁)) / h₁ ^ 2 -
          iteratedDerivWithin 2 f (Icc (x₁ i - h₁) (x₁ i + h₁)) (x₁ i)) := by
      rw [DiscreteL2Space.sub_apply, dirichletLaplacian1DCLM_apply, Matrix.dirichletLaplacian1D_def,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, poissonTridiag_mulVec_apply_1D,
        huL, huR, hwithin_sub 2 (by omega) (x₁ i) ⟨by linarith, by linarith⟩]
      dsimp [uGrid, negUxxGrid]; ring
    rw [heq, abs_neg]
    exact centeredSecondDiff_within_error_le hw (hf.mono hsub)
      fun t ht ↦ (hwithin_sub 4 le_rfl t ht) ▸ hM t (hsub ht)
  have hm_le : (m : ℝ) * h₁ ≤ L₁ := by
    rw [hh₁, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  let d := dirichletLaplacian1DCLM m h₁ uGrid - negUxxGrid
  have hsum : ∑ i : Fin m, d i ^ 2 ≤ ∑ _i : Fin m, ((M₄ / 12) * h₁ ^ 2) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs (d i)]
      exact sq_le_sq' (by linarith [abs_nonneg (d i), hpt i]) (hpt i)
  have hsq : ‖d‖ ^ 2 ≤ (((M₄ / 12) * Real.sqrt L₁) * h₁ ^ 2) ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum]
    calc h₁ * ∑ i : Fin m, d i ^ 2
        ≤ h₁ * ∑ _i : Fin m, ((M₄ / 12) * h₁ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsum hw.le
      _ = ((m : ℝ) * h₁) * ((M₄ / 12) * h₁ ^ 2) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ L₁ * ((M₄ / 12) * h₁ ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
      _ = (((M₄ / 12) * Real.sqrt L₁) * h₁ ^ 2) ^ 2 := by
          conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt hL₁.le]
          ring
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

end SpatialConsistency1D

/-! ### 2. 1D Grid-Pointwise `BlockReg` and Discrete Gradient Transfers -/

section GridRegularityTransfers1D

private noncomputable def coordCLM1D {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)] (p : ι) :
    DiscreteL2Space ι w →L[ℝ] ℝ :=
  (LinearMap.proj p ∘ₗ DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap

private lemma basis_repr_discreteL2_1D {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ}
    (f : ℝ → ι → ℝ) (r : ℝ) :
    (⟨fun p ↦ f r p⟩ : DiscreteL2Space ι w) =
      ∑ p : ι, f r p • (⟨fun q ↦ if q = p then 1 else 0⟩ : DiscreteL2Space ι w) := by
  ext q
  rw [DiscreteL2Space.coe_mk, ← DiscreteL2Space.toFunLinearEquiv_apply, map_sum, Finset.sum_apply]
  simp [DiscreteL2Space.toFunLinearEquiv_apply, DiscreteL2Space.mk_apply]

private lemma gridStep_pos_mem_Ioo_1D {m : ℕ} {L h : ℝ} (hL : 0 < L)
    (hh : h = L / ((m : ℝ) + 1)) :
    0 < h ∧ (m : ℝ) * h ≤ L ∧ ∀ i : Fin m, ((i : ℝ) + 1) * h ∈ Ioo 0 L := by
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hm_le : (m : ℝ) * h ≤ L := by
    rw [hh, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨hh_pos, hm_le, fun i ↦ ⟨by positivity, ?_⟩⟩
  have hi : (i : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  calc ((i : ℝ) + 1) * h < ((m : ℝ) + 1) * h := mul_lt_mul_of_pos_right hi hh_pos
    _ = L := by rw [hh]; field_simp

private lemma coordCLM1D_iteratedDeriv_two_eq {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {a b : ℝ} {wGrid : ℝ → DiscreteL2Space ι w} (hcd : ContDiffOn ℝ 2 wGrid (Ioo a b))
    (hcoord : ∀ p : ι, ∀ r ∈ Ioo a b, deriv wGrid r p = deriv (fun s ↦ wGrid s p) r) :
    ∀ r ∈ Ioo a b, ∀ p : ι,
      iteratedDeriv 2 wGrid r p = iteratedDeriv 2 (fun s ↦ wGrid s p) r := fun r hr p ↦ by
  have hev : (fun s ↦ coordCLM1D (w := w) p (deriv wGrid s)) =ᶠ[𝓝 r]
      deriv (fun z ↦ wGrid z p) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ hcoord p s hs
  have hd1 : HasDerivAt (fun s ↦ coordCLM1D (w := w) p (deriv wGrid s))
      (coordCLM1D (w := w) p (iteratedDeriv 2 wGrid r)) r :=
    (coordCLM1D p).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hcd hr).2
  conv_rhs => rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← hev.deriv_eq, hd1.deriv]; rfl

/-- Transfers pointwise `BlockReg C σ a b` on `(0, L₁)` into `DiscreteL2Space (Fin m) h₁` with
spatial `L^2` scale factor `√L₁ * C`. -/
theorem blockReg_discreteL2_1D_of_pointwise {m : ℕ} {L₁ h₁ C σ a b : ℝ} [Fact (0 < h₁)]
    (hL₁ : 0 < L₁) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hC : 0 ≤ C) (w : ℝ → ℝ → ℝ)
    (hw : ∀ x ∈ Ioo 0 L₁, BlockReg C σ a b (fun s ↦ w x s)) :
    let x₁ : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    BlockReg (Real.sqrt L₁ * C) σ a b
      (fun s ↦ (⟨fun i ↦ w (x₁ i) s⟩ : DiscreteL2Space (Fin m) h₁)) := by
  intro x₁
  obtain ⟨_, hm_le, hx_mem⟩ := gridStep_pos_mem_Ioo_1D hL₁ hh₁
  let e : Fin m → DiscreteL2Space (Fin m) h₁ := fun p ↦ ⟨fun q ↦ if q = p then 1 else 0⟩
  let wGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ w (x₁ i) s⟩
  have heq : wGrid = fun s ↦ ∑ i : Fin m, w (x₁ i) s • e i :=
    funext fun s ↦ basis_repr_discreteL2_1D (fun r (i : Fin m) ↦ w (x₁ i) r) s
  have hcont : ContinuousOn wGrid (Icc a b) := by
    rw [heq]
    exact Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun i s hi ih ↦ by
      simp only [Finset.sum_insert hi]
      exact ((hw _ (hx_mem i)).1.smul continuousOn_const).add ih
  have hcd : ContDiffOn ℝ 2 wGrid (Ioo a b) := by
    rw [heq]; exact ContDiffOn.sum fun i _ ↦ (hw _ (hx_mem i)).2.1.smul contDiffOn_const
  have hcoord_d1 : ∀ r ∈ Ioo a b, ∀ i : Fin m,
      deriv wGrid r i = deriv (fun s ↦ w (x₁ i) s) r := fun r hr i ↦
    ((coordCLM1D i (w := h₁)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_of_contDiffOn_two hcd hr).1).deriv.symm
  have hcoord_d2 := coordCLM1D_iteratedDeriv_two_eq hcd fun i r hr ↦ hcoord_d1 r hr i
  have hl2_pt : ∀ (v : DiscreteL2Space (Fin m) h₁) {B : ℝ}, 0 ≤ B → (∀ i, |v i| ≤ B) →
      ‖v‖ ≤ Real.sqrt L₁ * B := fun v B hB hpt ↦ by
    have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt L₁ * B) ^ 2 := by
      rw [DiscreteL2Space.norm_sq_eq_sum, mul_pow, Real.sq_sqrt hL₁.le]
      calc h₁ * ∑ i : Fin m, v i ^ 2
          ≤ h₁ * ∑ _i : Fin m, B ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs (v i)]; exact sq_le_sq' (by linarith [abs_nonneg (v i), hpt i]) (hpt i))
            (Fact.out : 0 < h₁).le
        _ = ((m : ℝ) * h₁) * B ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ L₁ * B ^ 2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg B)
    exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))
  refine ⟨hcont, hcd, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hnn : 0 ≤ C * (1 + (r - a) ^ (σ - 1)) := by
      have : 0 ≤ (r - a) ^ (σ - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    refine (hl2_pt _ hnn fun i ↦ ?_).trans_eq (by ring)
    rw [hcoord_d1 r hr i]; exact (hw _ (hx_mem i)).2.2.1 r hr
  · have hnn : 0 ≤ C * (1 + (r - a) ^ (σ - 2)) := by
      have : 0 ≤ (r - a) ^ (σ - 2) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    refine (hl2_pt _ hnn fun i ↦ ?_).trans_eq (by ring)
    rw [hcoord_d2 r hr i]; exact (hw _ (hx_mem i)).2.2.2 r hr

private lemma diffBidiag_mulVec_grid_eq_1D (m : ℕ) {L h : ℝ} (hL : 0 < L)
    (hh : h = L / ((m : ℝ) + 1)) (g : ℝ → ℝ) (hg0 : g 0 = 0) (hgL : g L = 0)
    (j : Fin (m + 1)) :
    h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (fun i : Fin m ↦ g (((i : ℝ) + 1) * h))) j =
      (g (((j : ℝ) + 1) * h) - g ((j : ℝ) * h)) / h := by
  have hsum : ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (fun i : Fin m ↦ g (((i : ℝ) + 1) * h))) j =
      (if hj : j.1 < m then g (((j.1 : ℝ) + 1) * h) else 0) -
        (if h0 : 0 < j.1 then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Matrix.diffBidiagMatrix_apply]
    have hterm : ∀ i : Fin m, (if i.1 = j.1 then (1 : ℝ) else if i.1 + 1 = j.1 then -1 else 0) *
          g (((i : ℝ) + 1) * h) =
        (if i.1 = j.1 then g (((j.1 : ℝ) + 1) * h) else 0) -
          (if i.1 + 1 = j.1 then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0) := fun i ↦ by
      by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.1 + 1 = j.1
      · omega
      · rw [ite_eq_left h1, one_mul, ite_eq_left h1, ite_eq_right h2, sub_zero, h1]
      · have hi : i.1 = j.1 - 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, hi]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, zero_mul, ite_eq_right h1, ite_eq_right h2,
          sub_self]
    simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
    · split_ifs with hj
      · have hcon : (∑ i : Fin m, if i.1 = j.1 then g (((j.1 : ℝ) + 1) * h) else 0) =
            ∑ i : Fin m, if i = ⟨j.1, hj⟩ then g (((j.1 : ℝ) + 1) * h) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases h : i = ⟨j.1, hj⟩
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (fun heq ↦ h (Fin.ext heq)), ite_eq_right h]
        rw [hcon]; simp
      · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.isLt) hj
    · split_ifs with h0
      · have hjm : j.1 - 1 < m := by omega
        have hcon : (∑ i : Fin m, if i.1 + 1 = j.1 then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0) =
            ∑ i : Fin m, if i = ⟨j.1 - 1, hjm⟩ then g ((((j.1 - 1 : ℕ) : ℝ) + 1) * h) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases h : i = ⟨j.1 - 1, hjm⟩
            · subst h; rw [ite_eq_left (by dsimp; omega), ite_eq_left rfl]
            · rw [ite_eq_right (fun heq ↦ h (Fin.ext (by dsimp; omega))), ite_eq_right h]
        rw [hcon]; simp
      · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hsum, div_eq_inv_mul]; congr 1; congr 1
  · split_ifs with hj
    · rfl
    · have hjm : j.1 = m := by omega
      rw [hjm, show ((m : ℝ) + 1) * h = L by rw [hh]; field_simp, hgL]
  · split_ifs with h0
    · rw [Nat.cast_sub h0, Nat.cast_one]; ring_nf
    · have hj0 : j.1 = 0 := by omega
      rw [hj0]; simp [hg0]

/-- Bounds the 1D discrete gradient norm `‖∇_h g_h‖` on `[0, L₁]` by `√L₁ * sup |g'|`. -/
theorem norm_discreteGrad1DCLM_grid_le_of_deriv {m : ℕ} {L₁ h₁ M : ℝ} [Fact (0 < h₁)]
    (hL₁ : 0 < L₁) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hM : 0 ≤ M) (g : ℝ → ℝ)
    (hg_bd : g 0 = 0 ∧ g L₁ = 0) (hg_c : ContinuousOn g (Icc 0 L₁))
    (hg_d : DifferentiableOn ℝ g (Ioo 0 L₁)) (hg_m : ∀ x ∈ Ioo 0 L₁, |deriv g x| ≤ M) :
    let x₁ : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    ‖discreteGrad1DCLM m h₁ ⟨fun i ↦ g (x₁ i)⟩‖ ≤ Real.sqrt L₁ * M := by
  intro x₁
  obtain ⟨hh₁_pos, _, _⟩ := gridStep_pos_mem_Ioo_1D hL₁ hh₁
  let G := discreteGrad1DCLM m h₁ ⟨fun i ↦ g (x₁ i)⟩
  have hcomp : ∀ q : Fin (m + 1), |G q| ≤ M := fun q ↦ by
    dsimp only [G]
    rw [discreteGrad1DCLM_apply, DiscreteL2Space.coe_mk]
    dsimp only [x₁]
    rw [diffBidiag_mulVec_grid_eq_1D m hL₁ hh₁ g hg_bd.1 hg_bd.2 q]
    have hb_le : ((q : ℝ) + 1) * h₁ ≤ L₁ := by
      calc ((q : ℝ) + 1) * h₁ ≤ ((m : ℝ) + 1) * h₁ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp q.isLt)) hh₁_pos.le
        _ = L₁ := by rw [hh₁]; field_simp
    have ha_nn : 0 ≤ (q : ℝ) * h₁ := by positivity
    have hab : (q : ℝ) * h₁ < ((q : ℝ) + 1) * h₁ := by linarith
    have hsub_cc : Icc ((q : ℝ) * h₁) (((q : ℝ) + 1) * h₁) ⊆ Icc 0 L₁ := Icc_subset_Icc ha_nn hb_le
    have hsub_oo : Ioo ((q : ℝ) * h₁) (((q : ℝ) + 1) * h₁) ⊆ Ioo 0 L₁ := Ioo_subset_Ioo ha_nn hb_le
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hab (hg_c.mono hsub_cc)
      fun z hz ↦ ((hg_d z (hsub_oo hz)).differentiableAt
        (Ioo_mem_nhds (hsub_oo hz).1 (hsub_oo hz).2)).hasDerivAt
    have hdiff : ((q : ℝ) + 1) * h₁ - (q : ℝ) * h₁ = h₁ := by ring
    rw [hdiff] at hslope
    rw [← hslope]; exact hg_m ξ (hsub_oo hξ)
  have hsq : ‖G‖ ^ 2 ≤ (Real.sqrt L₁ * M) ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum, mul_pow, Real.sq_sqrt hL₁.le]
    calc h₁ * ∑ q : Fin (m + 1), G q ^ 2
        ≤ h₁ * ∑ _q : Fin (m + 1), M ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ ↦ by
            rw [← sq_abs (G q)]
            exact sq_le_sq' (by linarith [abs_nonneg (G q), hcomp q]) (hcomp q)) hh₁_pos.le
      _ = (((m : ℝ) + 1) * h₁) * M ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ = L₁ * M ^ 2 := by rw [hh₁]; field_simp
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

/-- Transfers pointwise space-time `BlockReg` and spatial derivative bounds of `u` into
`BlockReg (Real.sqrt L₁ * C) (l * α)` for `discreteGrad1DCLM m h₁ uGrid`. -/
theorem blockReg_discreteGrad1DCLM_of_pointwise {m : ℕ} {L₁ h₁ τ C α : ℝ} {K l : ℕ}
    [Fact (0 < h₁)] (hL₁ : 0 < L₁) (hτ : 0 < τ) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hC : 0 ≤ C)
    (hl1 : 1 ≤ l) (hlK : l ≤ K) (u : ℝ → ℝ → ℝ)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_reg : ∀ x ∈ Ioo 0 L₁,
      BlockReg C ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    (hu_grad1 : ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1)))
    (hu_grad2 : ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) :
    let x₁ : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let uGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ u (x₁ i) s⟩
    BlockReg (Real.sqrt L₁ * C) ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
      (fun s ↦ discreteGrad1DCLM m h₁ (uGrid s)) := by
  intro x₁ uGrid
  have hw_u := blockReg_discreteL2_1D_of_pointwise hL₁ hh₁ hC u hu_reg
  have hw_c := hw_u.comp_clm (discreteGrad1DCLM m h₁)
  let a := ((l : ℝ) - 1) * τ; let b := (l : ℝ) * τ
  have ha0 : 0 ≤ a := mul_nonneg (by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    linarith) hτ.le
  have hbK : b ≤ (K : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlK) hτ.le
  have hsub_ab : Ioo a b ⊆ Icc 0 ((K : ℝ) * τ) := fun s hs ↦ ⟨ha0.trans hs.1.le, hs.2.le.trans hbK⟩
  have hcd_u := hw_u.2.1
  have hcoord_d1 : ∀ r ∈ Ioo a b, ∀ i : Fin m,
      deriv uGrid r i = deriv (fun s ↦ u (x₁ i) s) r := fun r hr i ↦
    ((coordCLM1D i (w := h₁)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_of_contDiffOn_two hcd_u hr).1).deriv.symm
  have hcoord_d2 := coordCLM1D_iteratedDeriv_two_eq hcd_u fun i r hr ↦ hcoord_d1 r hr i
  have hbd0 : ∀ s ∈ Ioo a b,
      (deriv (fun r ↦ u 0 r) s = 0 ∧ deriv (fun r ↦ u L₁ r) s = 0) ∧
      (iteratedDeriv 2 (fun r ↦ u 0 r) s = 0 ∧
        iteratedDeriv 2 (fun r ↦ u L₁ r) s = 0) := fun s hs ↦ by
    have hnh : Ioo a b ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
    have h0 : (fun r ↦ u 0 r) =ᶠ[𝓝 s] 0 :=
      Filter.eventuallyEq_of_mem hnh fun r hr ↦ (hu_bd r (hsub_ab hr)).1
    have hL : (fun r ↦ u L₁ r) =ᶠ[𝓝 s] 0 :=
      Filter.eventuallyEq_of_mem hnh fun r hr ↦ (hu_bd r (hsub_ab hr)).2
    exact ⟨⟨by simp [h0.deriv_eq], by simp [hL.deriv_eq]⟩,
      ⟨by simp [h0.iteratedDeriv_eq 2], by simp [hL.iteratedDeriv_eq 2]⟩⟩
  let D := discreteGrad1DCLM m h₁
  refine ⟨hw_c.1, hw_c.2.1, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hd_eq : deriv (fun s ↦ D (uGrid s)) r = D (deriv uGrid r) :=
      (D.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hcd_u hr).1).deriv
    have hgu_eq : deriv uGrid r = ⟨fun i ↦ deriv (fun s ↦ u (x₁ i) s) r⟩ := by
      ext i; exact hcoord_d1 r hr i
    have hnn : 0 ≤ C * (1 + (r - a) ^ ((l : ℝ) * α - 1)) := by
      have : 0 ≤ (r - a) ^ ((l : ℝ) * α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    obtain ⟨hc1, hd1, hm1⟩ := hu_grad1 r hr
    rw [hd_eq, hgu_eq]
    exact (norm_discreteGrad1DCLM_grid_le_of_deriv hL₁ hh₁ hnn _ (hbd0 r hr).1 hc1 hd1 hm1).trans_eq
      (by ring)
  · have hev : (fun s ↦ deriv (fun z ↦ D (uGrid z)) s) =ᶠ[𝓝 r] fun s ↦ D (deriv uGrid s) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦
        (D.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_of_contDiffOn_two hcd_u hs).1).deriv
    have hd2_has : HasDerivAt (fun s ↦ D (deriv uGrid s)) (D (iteratedDeriv 2 uGrid r)) r :=
      D.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_of_contDiffOn_two hcd_u hr).2
    have hd2_eq : iteratedDeriv 2 (fun s ↦ D (uGrid s)) r = D (iteratedDeriv 2 uGrid r) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd2_has.deriv]
    have hgu2_eq : iteratedDeriv 2 uGrid r =
        ⟨fun i ↦ iteratedDeriv 2 (fun s ↦ u (x₁ i) s) r⟩ := by
      ext i; exact hcoord_d2 r hr i
    have hnn : 0 ≤ C * (1 + (r - a) ^ ((l : ℝ) * α - 2)) := by
      have : 0 ≤ (r - a) ^ ((l : ℝ) * α - 2) := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      positivity
    obtain ⟨hc2, hd2, hm2⟩ := hu_grad2 r hr
    rw [hd2_eq, hgu2_eq]
    exact (norm_discreteGrad1DCLM_grid_le_of_deriv hL₁ hh₁ hnn _ (hbd0 r hr).2 hc2 hd2 hm2).trans_eq
      (by ring)

end GridRegularityTransfers1D

/-! ### 3. End-to-End 1D Convergence and Local Error from PDE Regularity -/

section PDERegularityBridges1D

private lemma pde_error_system_1D {m N K : ℕ} {L₁ h₁ τ γ α β C_u C_v : ℝ} [Fact (0 < h₁)]
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 0 < γ) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hN : 1 ≤ N) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (u v a₀ f : ℝ → ℝ → ℝ) (hv0 : ∀ x, v x 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-τ) 0, u x s = a₀ x s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) + u x (s - τ) = f x s)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    {U V : ℕ → DiscreteL2Space (Fin m) h₁}
    (hsch : IsSymL1Scheme1D m h₁ τ γ β K N
      (fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩)
      (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩) U V) :
    let t := symGradedNode τ γ N
    let x₁ : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let uGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ u (x₁ i) s⟩
    let vGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ v (x₁ i) s⟩
    let R_s : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦
      dirichletLaplacian1DCLM m h₁ (uGrid (t k)) -
        ⟨fun i ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (t k)) (Icc 0 L₁) (x₁ i)⟩
    IsSymL1ErrorSystem1D m h₁ τ γ β K N
      (fun k ↦ l1CaputoError τ γ β N k uGrid) (fun k ↦ l1CaputoError τ γ β N k vGrid) R_s
      (fun k ↦ uGrid (t k) - U k) (fun k ↦ vGrid (t k) - V k) := by
  intro t x₁ uGrid vGrid R_s
  let negDeltaU : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦
    ⟨fun i ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (t k)) (Icc 0 L₁) (x₁ i)⟩
  obtain ⟨_, _, hx_mem⟩ := gridStep_pos_mem_Ioo_1D hL₁ hh₁
  have ht_mono : StrictMono t := strictMono_symGradedNode hτ hγ hN
  have ht_Ioc : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), t k ∈ Ioc 0 ((K : ℝ) * τ) :=
    fun k hk ↦ by
      have hkm := Finset.mem_Icc.mp hk
      have ht0 : t (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
      have htK : t (2 * (K + 1) * N) = (K : ℝ) * τ := by
        simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
      exact ⟨ht0 ▸ ht_mono (by omega), htK ▸ ht_mono.monotone hkm.2⟩
  have hu_reg_l2 : ∀ l ∈ Finset.Icc 1 K,
      BlockReg (Real.sqrt L₁ * C_u) ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
        uGrid := fun l hl ↦
    blockReg_discreteL2_1D_of_pointwise hL₁ hh₁ hCu u (hu_reg l hl)
  have hv_reg_l2 : ∀ l ∈ Finset.Icc 1 K,
      BlockReg (Real.sqrt L₁ * C_v) ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
        vGrid := fun l hl ↦
    blockReg_discreteL2_1D_of_pointwise hL₁ hh₁ hCv v (hv_reg l hl)
  have hσ_v : ∀ l ∈ Finset.Icc 1 K, 0 < (l : ℝ) * β := fun l hl ↦
    mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hl).1) hβ0
  have hσ_u : ∀ l ∈ Finset.Icc 1 K, 0 < (l : ℝ) * α := fun l hl ↦
    mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hl).1) hα0
  have hv_grid0 : vGrid 0 = 0 := by ext i; exact hv0 (x₁ i)
  have hu_grid_hist : ∀ k ∈ Finset.Icc 1 (2 * N), uGrid (t k) = ⟨fun i ↦ a₀ (x₁ i) (t k)⟩ :=
    fun k hk ↦ by
      have hkm := Finset.mem_Icc.mp hk
      have htk_mem : t k ∈ Icc (-τ) 0 :=
        ⟨symGradedNode_zero τ γ N ▸ ht_mono.monotone (Nat.zero_le k),
          symGradedNode_two_mul τ hN hγ.ne' ▸ ht_mono.monotone hkm.2⟩
      ext i; exact hu_hist (x₁ i) (hx_mem i) (t k) htk_mem
  have hv_grid_eq : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      vGrid (t k) = caputoDeriv β 0 uGrid (t k) := fun k hk ↦ by
    have hkm := Finset.mem_Icc.mp hk
    ext i
    have hc := clm_caputoDeriv_eq_of_blockReg (coordCLM1D (w := h₁) i) hτ hγ hβ1
      (by positivity) hN (by omega) hkm.2 hσ_u hu_reg_l2
    rw [coordCLM1D] at hc; dsimp at hc
    rw [hc]; exact hv_eq (x₁ i) (hx_mem i) (t k) (ht_Ioc k hk)
  have hpde_grid : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 vGrid (t k) + dirichletLaplacian1DCLM m h₁ (uGrid (t k)) + uGrid (t k - τ) =
        ⟨fun i ↦ f (x₁ i) (t k)⟩ + R_s k := fun k hk ↦ by
    have hkm := Finset.mem_Icc.mp hk
    have hcont_pde : caputoDeriv β 0 vGrid (t k) + negDeltaU k + uGrid (t k - τ) =
        ⟨fun i ↦ f (x₁ i) (t k)⟩ := by
      ext i
      have hc := clm_caputoDeriv_eq_of_blockReg (coordCLM1D (w := h₁) i) hτ hγ hβ1
        (by positivity) hN (by omega) hkm.2 hσ_v hv_reg_l2
      rw [coordCLM1D] at hc; dsimp at hc
      rw [DiscreteL2Space.add_apply, DiscreteL2Space.add_apply, hc]
      exact hpde (x₁ i) (hx_mem i) (t k) (ht_Ioc k hk)
    rw [← hcont_pde]; dsimp [R_s, negDeltaU]; abel
  exact symL1ErrorSystem1D_of_scheme hγ.ne' hN hv_grid0 hu_grid_hist hv_grid_eq hpde_grid hsch

private lemma pde_hRs_1D {m N K : ℕ} {L₁ h₁ τ γ M₄ : ℝ} [Fact (0 < h₁)]
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 0 < γ) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hN : 1 ≤ N)
    (hM₄ : 0 ≤ M₄) (u : ℝ → ℝ → ℝ)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄) :
    let t := symGradedNode τ γ N
    let x₁ : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖dirichletLaplacian1DCLM m h₁ (⟨fun i ↦ u (x₁ i) (t j)⟩ : DiscreteL2Space (Fin m) h₁) -
        ⟨fun i ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (t j)) (Icc 0 L₁) (x₁ i)⟩‖ ≤
        ((M₄ / 12) * Real.sqrt L₁) * h₁ ^ 2 := by
  intro t x₁ j hj
  have ht_mono : StrictMono t := strictMono_symGradedNode hτ hγ hN
  have hkm := Finset.mem_Icc.mp hj
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  have htK : t (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
  have htj_cc : t j ∈ Icc 0 ((K : ℝ) * τ) :=
    ⟨show 0 ≤ t j by rw [← ht0]; exact (ht_mono (by omega)).le, htK ▸ ht_mono.monotone hkm.2⟩
  exact dirichletLaplacian1D_consistency_le hL₁ hh₁ hM₄ (fun x ↦ u x (t j))
    (hu_bd _ htj_cc).1 (hu_bd _ htj_cc).2 (hu_cd _ htj_cc).1 (hu_cd _ htj_cc).2

private lemma pde_clm_l1CaputoError_grad_eq {m N K : ℕ} {L₁ h₁ τ γ α β C_u : ℝ}
    [Fact (0 < h₁)] (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 0 < γ) (hα0 : 0 < α) (hβ1 : β < 1)
    (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hN : 1 ≤ N) (hCu : 0 ≤ C_u) (u : ℝ → ℝ → ℝ)
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    {j : ℕ} (hj : j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    let uGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩
    discreteGrad1DCLM m h₁ (l1CaputoError τ γ β N j uGrid) =
      l1CaputoError τ γ β N j (fun s ↦ discreteGrad1DCLM m h₁ (uGrid s)) := by
  have hjm := Finset.mem_Icc.mp hj
  have hu_reg_l2 : ∀ l ∈ Finset.Icc 1 K,
      BlockReg (Real.sqrt L₁ * C_u) ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ)
        (fun s ↦ (⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩ : DiscreteL2Space (Fin m) h₁)) :=
    fun l hl ↦ blockReg_discreteL2_1D_of_pointwise hL₁ hh₁ hCu u (hu_reg l hl)
  have hσ_u : ∀ l ∈ Finset.Icc 1 K, 0 < (l : ℝ) * α := fun l hl ↦
    mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hl).1) hα0
  exact clm_l1CaputoError_eq (discreteGrad1DCLM m h₁) hτ hγ hβ1 (by positivity) hN
    (by omega) hjm.2 hσ_u hu_reg_l2

private lemma pde_hRu_1D {m N K : ℕ} {L₁ h₁ τ γ α β C_u : ℝ} [Fact (0 < h₁)]
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 0 < γ) (hα0 : 0 < α) (hβ1 : β < 1)
    (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hN : 1 ≤ N) (hCu : 0 ≤ C_u) (u : ℝ → ℝ → ℝ)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1)))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2)))
    {C_du : ℝ}
    (hdu : ∀ {p j : ℕ}, 1 ≤ p → p ≤ K → 2 * p * N + 1 ≤ j → j ≤ 2 * (p + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg (Real.sqrt L₁ * C_u) ((l : ℝ) * α) (((l : ℝ) - 1) * τ)
        ((l : ℝ) * τ) (fun s ↦ discreteGrad1DCLM m h₁ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩)) →
      ‖l1CaputoError τ γ β N j
          (fun s ↦ discreteGrad1DCLM m h₁ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩)‖ ≤
        C_du * ∑ l ∈ Finset.Icc 1 p,
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
            (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
              min ((l : ℝ) * α + 1) ((2 - β) / γ)) :
    let t := symGradedNode τ γ N
    let R_u : ℕ → DiscreteL2Space (Fin m) h₁ :=
      fun k ↦ l1CaputoError τ γ β N k (fun s ↦ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩)
    ∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_du * ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
          (symGradedRho τ γ N / (t j - ((l : ℝ) - 1) * τ)) ^
            min ((l : ℝ) * α + 1) ((2 - β) / γ) := by
  intro t R_u p hp j hj
  have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
  have hj_all : j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
    Finset.mem_Icc.mpr ⟨by nlinarith [hpm.1, hjm.1], by nlinarith [hpm.2, hjm.2]⟩
  dsimp [R_u]
  rw [pde_clm_l1CaputoError_grad_eq hL₁ hτ hγ hα0 hβ1 hh₁ hN hCu u hu_reg hj_all]
  exact hdu hpm.1 hpm.2 hjm.1 hjm.2 fun l hl ↦ by
    have hlm := Finset.mem_Icc.mp hl
    exact blockReg_discreteGrad1DCLM_of_pointwise hL₁ hτ hh₁ hCu hlm.1 hlm.2 u hu_bd
      (hu_reg l hl) (hu_grad1 l hl) (hu_grad2 l hl)

private lemma pde_local_setup_1D {m N K : ℕ} {L₁ h₁ τ γ α β C_u C_v M₄ C_du C_dv : ℝ}
    [Fact (0 < h₁)] (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 0 < γ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (hN : 1 ≤ N) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hM₄ : 0 ≤ M₄) (u v a₀ f : ℝ → ℝ → ℝ) (hv0 : ∀ x, v x 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-τ) 0, u x s = a₀ x s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) + u x (s - τ) = f x s)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1)))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2)))
    (hdu : ∀ {p j : ℕ}, 1 ≤ p → p ≤ K → 2 * p * N + 1 ≤ j → j ≤ 2 * (p + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg (Real.sqrt L₁ * C_u) ((l : ℝ) * α) (((l : ℝ) - 1) * τ)
        ((l : ℝ) * τ) (fun s ↦ discreteGrad1DCLM m h₁ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩)) →
      ‖l1CaputoError τ γ β N j
          (fun s ↦ discreteGrad1DCLM m h₁ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩)‖ ≤
        C_du * ∑ l ∈ Finset.Icc 1 p,
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
            (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
              min ((l : ℝ) * α + 1) ((2 - β) / γ))
    (hdv : ∀ {p j : ℕ}, 1 ≤ p → p ≤ K → 2 * p * N + 1 ≤ j → j ≤ 2 * (p + 1) * N →
      (∀ l ∈ Finset.Icc 1 K, BlockReg (Real.sqrt L₁ * C_v) ((l : ℝ) * β) (((l : ℝ) - 1) * τ)
        ((l : ℝ) * τ)
        (fun s ↦ (⟨fun i ↦ v (((i : ℝ) + 1) * h₁) s⟩ : DiscreteL2Space (Fin m) h₁))) →
      ‖l1CaputoError τ γ β N j (fun s ↦ (⟨fun i ↦ v (((i : ℝ) + 1) * h₁) s⟩ :
          DiscreteL2Space (Fin m) h₁))‖ ≤
        C_dv * ∑ l ∈ Finset.Icc 1 p,
          (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
            (symGradedRho τ γ N / (symGradedNode τ γ N j - ((l : ℝ) - 1) * τ)) ^
              min ((l : ℝ) * β + 1) ((2 - β) / γ))
    {U V : ℕ → DiscreteL2Space (Fin m) h₁}
    (hsch : IsSymL1Scheme1D m h₁ τ γ β K N
      (fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩)
      (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩) U V) :
    let t := symGradedNode τ γ N; let x₁ : Fin m → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let uGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ u (x₁ i) s⟩
    let vGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ v (x₁ i) s⟩
    let R_v : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦ l1CaputoError τ γ β N k vGrid
    let R_u : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦ l1CaputoError τ γ β N k uGrid
    let R_s : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦
      dirichletLaplacian1DCLM m h₁ (uGrid (t k)) -
        ⟨fun i ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (t k)) (Icc 0 L₁) (x₁ i)⟩
    IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s
      (fun k ↦ uGrid (t k) - U k) (fun k ↦ vGrid (t k) - V k) ∧
    (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_du * ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * α) *
          (symGradedRho τ γ N / (t j - ((l : ℝ) - 1) * τ)) ^
            min ((l : ℝ) * α + 1) ((2 - β) / γ)) ∧
    (∀ p ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * p * N + 1) (2 * (p + 1) * N),
      ‖R_v j‖ ≤ C_dv * ∑ l ∈ Finset.Icc 1 p,
        (t j - ((l : ℝ) - 1) * τ) ^ (((l : ℝ) - 1) * β) *
          (symGradedRho τ γ N / (t j - ((l : ℝ) - 1) * τ)) ^
            min ((l : ℝ) * β + 1) ((2 - β) / γ)) ∧
    (∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖R_s j‖ ≤ ((M₄ / 12) * Real.sqrt L₁) * h₁ ^ 2) := by
  refine ⟨pde_error_system_1D hL₁ hτ hγ hα0 hβ0 hβ1 hh₁ hN hCu hCv
      u v a₀ f hv0 hu_hist hv_eq hpde hv_reg hu_reg hsch,
    pde_hRu_1D hL₁ hτ hγ hα0 hβ1 hh₁ hN hCu u hu_bd hu_reg hu_grad1 hu_grad2 hdu,
    fun p hp j hj ↦ ?_, pde_hRs_1D hL₁ hτ hγ hh₁ hN hM₄ u hu_bd hu_cd⟩
  have hpm := Finset.mem_Icc.mp hp; have hjm := Finset.mem_Icc.mp hj
  exact hdv hpm.1 hpm.2 hjm.1 hjm.2 fun l hl ↦
    blockReg_discreteL2_1D_of_pointwise hL₁ hh₁ hCv v (hv_reg l hl)

private lemma symL1ConvConst1D_pos {τ β : ℝ} {K : ℕ} {L₁ C_u C_v C_s : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 1 ≤ K) (hL₁ : 0 < L₁)
    (_hCu : 0 < C_u) (hCv : 0 < C_v) (_hCs : 0 ≤ C_s) :
    0 < symL1ConvConst1D τ β K L₁ C_u C_v C_s := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  let M_P : ℝ := ((((K' + 1 : ℕ) : ℝ) * τ) ^ β) / Real.Gamma (1 + β)
  have hMP_nn : 0 ≤ M_P := div_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hA_pos : 0 < 4 * max (max C_v C_u) (M_P * C_s) := by positivity
  have hq_nn : 0 ≤ 2 * L₁ * M_P := by positivity
  rw [symL1ConvConst1D_def, Function.iterate_succ_apply']
  let step : ℝ → ℝ := fun x ↦ 4 * max (max C_v C_u)
      (((((K' + 1 : ℕ) : ℝ) * τ) ^ β / Real.Gamma (1 + β)) * C_s) +
    (2 * L₁ * ((((K' + 1 : ℕ) : ℝ) * τ) ^ β / Real.Gamma (1 + β))) * x
  have hiter : ∀ n : ℕ, 0 ≤ step^[n] 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']; dsimp [step]
      exact add_nonneg hA_pos.le (mul_nonneg hq_nn ih)
  change 0 < step (step^[K'] 0)
  have hit := hiter K'; dsimp [step]
  nlinarith [mul_nonneg hq_nn hit]

/-- **Mesh-independent 1D unconditional convergence from PDE regularity** (`Theorem thm-conv-1`):
given a `C^4`-in-space and piecewise `BlockReg`-in-time solution `(u, v)` of the 1D SFOR system,
produces a constant `C > 0` independent of `m, N, h₁` bounding `‖v_h^n - V_h^n‖ + ‖∇_h (u_h^n -
U_h^n)‖` by `C * (N ^ (-min (γ * β) (2 - β)) + N ^ (-min (γ * α) (2 - β)) + h₁ ^ 2)`. -/
theorem symL1_1D_unconditional_convergence_of_regularity {L₁ τ γ α β C_u C_v M₄ : ℝ} {K : ℕ}
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (hM₄ : 0 ≤ M₄) (u v a₀ f : ℝ → ℝ → ℝ)
    (hv0 : ∀ x, v x 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-τ) 0, u x s = a₀ x s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) + u x (s - τ) = f x s)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1)))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      h₁ = L₁ / ((m : ℝ) + 1) → 1 ≤ N →
      ∀ {U V : ℕ → DiscreteL2Space (Fin m) h₁},
      IsSymL1Scheme1D m h₁ τ γ β K N
        (fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩)
        (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩) U V →
      ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
        let u_h : DiscreteL2Space (Fin m) h₁ :=
          ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩
        let v_h : DiscreteL2Space (Fin m) h₁ :=
          ⟨fun i ↦ v (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩
        ‖v_h - V n‖ + ‖discreteGrad1DCLM m h₁ (u_h - U n)‖ ≤
          C * ((N : ℝ) ^ (-min (γ * β) (2 - β)) + (N : ℝ) ^ (-min (γ * α) (2 - β)) + h₁ ^ 2) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_v_sum, hCv_sum, hv_sum⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos_hilbert
    (σ_blk := fun l ↦ (l : ℝ) * β) hτ hγ hβ0 hβ1 (by positivity : 0 ≤ Real.sqrt L₁ * C_v)
    hK hβ0 (fun l hl ↦ le_mul_of_one_le_left hβ0.le (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  obtain ⟨C_u_sum, hCu_sum, hu_sum⟩ := sum_l1CompKernelP_mul_l1CaputoError_le_of_pos_hilbert
    (σ_blk := fun l ↦ (l : ℝ) * α) hτ hγ hβ0 hβ1 (by positivity : 0 ≤ Real.sqrt L₁ * C_u)
    hK hα0 (fun l hl ↦ le_mul_of_one_le_left hα0.le (by exact_mod_cast (Finset.mem_Icc.mp hl).1))
  let C_s := (M₄ / 12) * Real.sqrt L₁
  have hCs_nn : 0 ≤ C_s := by positivity
  refine ⟨symL1ConvConst1D τ β K L₁ C_u_sum C_v_sum C_s,
    symL1ConvConst1D_pos hτ hβ0 hβ1 hK hL₁ hCu_sum hCv_sum hCs_nn,
    fun {m N h₁ _} hh₁ hN {U V} hsch n hn ↦ ?_⟩
  intro u_h v_h
  let t := symGradedNode τ γ N
  let uGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) s⟩
  let vGrid : ℝ → DiscreteL2Space (Fin m) h₁ := fun s ↦ ⟨fun i ↦ v (((i : ℝ) + 1) * h₁) s⟩
  let R_u : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦ l1CaputoError τ γ β N k uGrid
  let R_v : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦ l1CaputoError τ γ β N k vGrid
  let R_s : ℕ → DiscreteL2Space (Fin m) h₁ := fun k ↦
    dirichletLaplacian1DCLM m h₁ (uGrid (t k)) -
      ⟨fun i ↦ -iteratedDerivWithin 2 (fun x' ↦ u x' (t k)) (Icc 0 L₁) (((i : ℝ) + 1) * h₁)⟩
  have herr : IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s
      (fun k ↦ uGrid (t k) - U k) (fun k ↦ vGrid (t k) - V k) :=
    pde_error_system_1D hL₁ hτ hγ0 hα0 hβ0 hβ1 hh₁ hN hCu hCv
      u v a₀ f hv0 hu_hist hv_eq hpde hv_reg hu_reg hsch
  have hRu : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        l1CompKernelP t β (2 * N) k j * ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤
        C_u_sum * (N : ℝ) ^ (-min (γ * α) (2 - β)) :=
    fun k hk ↦ by
      have hkm := Finset.mem_Icc.mp hk
      have hcongr : ∑ j ∈ Finset.Icc (2 * N + 1) k,
            l1CompKernelP t β (2 * N) k j * ‖discreteGrad1DCLM m h₁ (R_u j)‖ =
          ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j *
            ‖l1CaputoError τ γ β N j (fun s ↦ discreteGrad1DCLM m h₁ (uGrid s))‖ :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjm := Finset.mem_Icc.mp hj
          dsimp only [R_u]
          rw [pde_clm_l1CaputoError_grad_eq hL₁ hτ hγ0 hα0 hβ1 hh₁ hN hCu u hu_reg
            (Finset.mem_Icc.mpr ⟨hjm.1, hjm.2.trans hkm.2⟩)]
      rw [hcongr]
      exact hu_sum hN hkm.1 hkm.2 fun l hl ↦ by
        have hlm := Finset.mem_Icc.mp hl
        exact blockReg_discreteGrad1DCLM_of_pointwise hL₁ hτ hh₁ hCu hlm.1 hlm.2 u hu_bd
          (hu_reg l hl) (hu_grad1 l hl) (hu_grad2 l hl)
  have hRv : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j * ‖R_v j‖ ≤
        C_v_sum * (N : ℝ) ^ (-min (γ * β) (2 - β)) := fun k hk ↦
    hv_sum hN (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 fun l hl ↦
      blockReg_discreteL2_1D_of_pointwise hL₁ hh₁ hCv v (hv_reg l hl)
  have hRs : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2 :=
    pde_hRs_1D hL₁ hτ hγ0 hh₁ hN hM₄ u hu_bd hu_cd
  exact symL1_1D_unconditional_convergence (α := α) hL₁ (le_of_eq (by rw [hh₁]; field_simp))
    hτ hγ0 hβ0 hβ1 hN hCs_nn herr hRu hRv hRs n hn

/-- **Mesh-independent 1D SYM L1 local error from PDE regularity** (`Theorem thm-error`, repaired
Case 4): produces `C > 0` independent of `m, N, h₁` bounding `‖v_h^n - V_h^n‖ + ‖∇_h (u_h^n -
U_h^n)‖ ≤ C * (t_n ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N ℓ n)`. -/
theorem symL1_1D_local_error_of_regularity {L₁ τ γ α β C_u C_v M₄ : ℝ} {K : ℕ}
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hβα : β ≤ α) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hM₄ : 0 ≤ M₄) (u v a₀ f : ℝ → ℝ → ℝ)
    (hv0 : ∀ x, v x 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-τ) 0, u x s = a₀ x s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) + u x (s - τ) = f x s)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1)))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      h₁ = L₁ / ((m : ℝ) + 1) → 1 ≤ N →
      ∀ {U V : ℕ → DiscreteL2Space (Fin m) h₁},
      IsSymL1Scheme1D m h₁ τ γ β K N
        (fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩)
        (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩) U V →
      ∀ ℓ ∈ Finset.Icc 1 K, ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
        let u_h : DiscreteL2Space (Fin m) h₁ :=
          ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩
        let v_h : DiscreteL2Space (Fin m) h₁ :=
          ⟨fun i ↦ v (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩
        ‖v_h - V n‖ + ‖discreteGrad1DCLM m h₁ (u_h - U n)‖ ≤
          C * (symGradedNode τ γ N n ^ β * h₁ ^ 2 + localErrorMRepaired τ γ β N ℓ n) := by
  have hγ0 : 0 < γ := by linarith
  have hβ1 : β < 1 := by linarith
  obtain ⟨C_du, hCdu, hdu⟩ := norm_l1CaputoError_symGraded_le_multi_delay_hilbert
    hτ hγ hβ0 hβ1 (by positivity : 0 ≤ Real.sqrt L₁ * C_u) hK hβα hα2
  obtain ⟨C_dv, hCdv, hdv⟩ := norm_l1CaputoError_symGraded_le_multi_delay_hilbert
    hτ hγ hβ0 hβ1 (by positivity : 0 ≤ Real.sqrt L₁ * C_v) hK le_rfl (by linarith : β ≤ 2)
  let C_s := (M₄ / 12) * Real.sqrt L₁
  obtain ⟨C, hC, hloc⟩ := symL1_1D_local_error hL₁ hτ hγ hα0 hβ0 hβ_half hβα hK
    hCdu.le hCdv.le (by positivity : 0 ≤ C_s)
  refine ⟨C, hC, fun {m N h₁ _} hh₁ hN {U V} hsch ℓ hℓ n hn ↦ ?_⟩
  obtain ⟨herr, hRu, hRv, hRs⟩ := pde_local_setup_1D hL₁ hτ hγ0 hα0 hβ0 hβ1 hh₁ hN hCu hCv hM₄
    u v a₀ f hv0 hu_hist hv_eq hpde hu_bd hu_cd hv_reg hu_reg hu_grad1 hu_grad2
    (fun {p j} hp1 hpK hj1 hj2 hw ↦ hdu hN hp1 hpK hj1 hj2 hw)
    (fun {p j} hp1 hpK hj1 hj2 hw ↦ hdv hN hp1 hpK hj1 hj2 hw) hsch
  exact hloc (le_of_eq (by rw [hh₁]; field_simp)) hN herr hRu hRv hRs ℓ hℓ n hn

/-- **Pointwise local error away from block-corner singularities from PDE regularity**
(`Corollary Local error`, L1431–1446) on `t_* ≤ t_n ≤ ℓτ` (`((ℓ : ℝ) - 1) * τ < t_*`). -/
theorem symL1_1D_local_error_away_from_singularity_of_regularity
    {L₁ τ γ α β C_u C_v M₄ t_star : ℝ} {K ℓ : ℕ}
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hβα : β ≤ α) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hM₄ : 0 ≤ M₄) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (ht_star : ((ℓ : ℝ) - 1) * τ < t_star)
    (u v a₀ f : ℝ → ℝ → ℝ)
    (hv0 : ∀ x, v x 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-τ) 0, u x s = a₀ x s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) + u x (s - τ) = f x s)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1)))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      h₁ = L₁ / ((m : ℝ) + 1) → 1 ≤ N →
      ∀ {U V : ℕ → DiscreteL2Space (Fin m) h₁},
      IsSymL1Scheme1D m h₁ τ γ β K N
        (fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩)
        (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩) U V →
      ∀ n ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
        t_star ≤ symGradedNode τ γ N n →
        let u_h : DiscreteL2Space (Fin m) h₁ :=
          ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩
        let v_h : DiscreteL2Space (Fin m) h₁ :=
          ⟨fun i ↦ v (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩
        ‖v_h - V n‖ + ‖discreteGrad1DCLM m h₁ (u_h - U n)‖ ≤
          C * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
  have hγ0 : 0 < γ := by linarith
  have hβ1 : β < 1 := by linarith
  obtain ⟨C_du, hCdu, hdu⟩ := norm_l1CaputoError_symGraded_le_multi_delay_hilbert
    hτ hγ hβ0 hβ1 (by positivity : 0 ≤ Real.sqrt L₁ * C_u) hK hβα hα2
  obtain ⟨C_dv, hCdv, hdv⟩ := norm_l1CaputoError_symGraded_le_multi_delay_hilbert
    hτ hγ hβ0 hβ1 (by positivity : 0 ≤ Real.sqrt L₁ * C_v) hK le_rfl (by linarith : β ≤ 2)
  let C_s := (M₄ / 12) * Real.sqrt L₁
  obtain ⟨C, hC, haway⟩ := symL1_1D_local_error_away_from_singularity hL₁ hτ hγ hα0 hβ0 hβ_half
    hβα hK hCdu.le hCdv.le (by positivity : 0 ≤ C_s) hℓ1 hℓK ht_star
  refine ⟨C, hC, fun {m N h₁ _} hh₁ hN {U V} hsch n hn htn ↦ ?_⟩
  obtain ⟨herr, hRu, hRv, hRs⟩ := pde_local_setup_1D hL₁ hτ hγ0 hα0 hβ0 hβ1 hh₁ hN hCu hCv hM₄
    u v a₀ f hv0 hu_hist hv_eq hpde hu_bd hu_cd hv_reg hu_reg hu_grad1 hu_grad2
    (fun {p j} hp1 hpK hj1 hj2 hw ↦ hdu hN hp1 hpK hj1 hj2 hw)
    (fun {p j} hp1 hpK hj1 hj2 hw ↦ hdv hN hp1 hpK hj1 hj2 hw) hsch
  exact haway (le_of_eq (by rw [hh₁]; field_simp)) hN herr hRu hRv hRs n hn htn

/-- **Maximum-norm-in-time `Corollary Local error` from PDE regularity** (`L1434–1439`):
produces mesh-independent `C > 0` bounding `max_{t_* ≤ t_n ≤ ℓτ} ‖eV n‖ +
max_{t_* ≤ t_n ≤ ℓτ} ‖∇_h eU n‖ ≤ C * (h₁ ^ 2 + localErrorAwayRate γ β N)`. -/
theorem symL1_1D_local_error_away_from_singularity_max_of_regularity
    {L₁ τ γ α β C_u C_v M₄ t_star : ℝ} {K ℓ : ℕ}
    (hL₁ : 0 < L₁) (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hβα : β ≤ α) (hK : 1 ≤ K) (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hM₄ : 0 ≤ M₄) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (ht_star_lo : ((ℓ : ℝ) - 1) * τ < t_star)
    (ht_star_hi : t_star ≤ (ℓ : ℝ) * τ) (u v a₀ f : ℝ → ℝ → ℝ)
    (hv0 : ∀ x, v x 0 = 0)
    (hu_hist : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-τ) 0, u x s = a₀ x s)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 ((K : ℝ) * τ),
      caputoDeriv β 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) + u x (s - τ) = f x s)
    (hu_bd : ∀ s ∈ Icc 0 ((K : ℝ) * τ), u 0 s = 0 ∧ u L₁ s = 0)
    (hu_cd : ∀ s ∈ Icc 0 ((K : ℝ) * τ),
      ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄)
    (hv_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_v ((l : ℝ) * β) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ v x s))
    (hu_reg : ∀ l ∈ Finset.Icc 1 K, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * α) (((l : ℝ) - 1) * τ) ((l : ℝ) * τ) (fun s ↦ u x s))
    (hu_grad1 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 1)))
    (hu_grad2 : ∀ l ∈ Finset.Icc 1 K, ∀ s ∈ Ioo (((l : ℝ) - 1) * τ) ((l : ℝ) * τ),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * τ) ^ ((l : ℝ) * α - 2))) :
    ∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      h₁ = L₁ / ((m : ℝ) + 1) → 1 ≤ N →
      ∀ {U V : ℕ → DiscreteL2Space (Fin m) h₁},
      IsSymL1Scheme1D m h₁ τ γ β K N
        (fun n ↦ ⟨fun i ↦ a₀ (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩)
        (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (symGradedNode τ γ N n)⟩) U V →
      let S := (Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N)).filter
        (fun n ↦ t_star ≤ symGradedNode τ γ N n)
      S.Nonempty ∧ ∀ (hS : S.Nonempty),
        S.sup' hS (fun n ↦ ‖(⟨fun i ↦ v (((i : ℝ) + 1) * h₁)
            (symGradedNode τ γ N n)⟩ : DiscreteL2Space (Fin m) h₁) - V n‖) +
          S.sup' hS (fun n ↦ ‖discreteGrad1DCLM m h₁ ((⟨fun i ↦ u (((i : ℝ) + 1) * h₁)
            (symGradedNode τ γ N n)⟩ : DiscreteL2Space (Fin m) h₁) - U n)‖) ≤
          C * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C₀, hC₀, hpt⟩ := symL1_1D_local_error_away_from_singularity_of_regularity
    hL₁ hτ hγ hα0 hα2 hβ0 hβ_half hβα hK hCu hCv hM₄ hℓ1 hℓK ht_star_lo
    u v a₀ f hv0 hu_hist hv_eq hpde hu_bd hu_cd hv_reg hu_reg hu_grad1 hu_grad2
  refine ⟨2 * C₀, mul_pos two_pos hC₀, fun {m N h₁ _} hh₁ hN {U V} hsch ↦ ?_⟩
  intro S
  have h_end_mem : 2 * (ℓ + 1) * N ∈ S := by
    dsimp [S]; rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, le_rfl⟩, ?_⟩
    have ht_end := symGradedNode_two_mul_mul τ hN hγ0.ne' (ℓ + 1)
    push_cast at ht_end; linarith
  refine ⟨⟨2 * (ℓ + 1) * N, h_end_mem⟩, fun hS ↦ ?_⟩
  have hsup_v : S.sup' hS (fun n ↦ ‖(⟨fun i ↦ v (((i : ℝ) + 1) * h₁)
      (symGradedNode τ γ N n)⟩ : DiscreteL2Space (Fin m) h₁) - V n‖) ≤
      C₀ * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    dsimp [S] at hn; rw [Finset.mem_filter] at hn
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hpt hh₁ hN hsch n hn.1 hn.2)
  have hsup_u : S.sup' hS (fun n ↦ ‖discreteGrad1DCLM m h₁ ((⟨fun i ↦ u (((i : ℝ) + 1) * h₁)
      (symGradedNode τ γ N n)⟩ : DiscreteL2Space (Fin m) h₁) - U n)‖) ≤
      C₀ * (h₁ ^ 2 + localErrorAwayRate γ β N) := by
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    dsimp [S] at hn; rw [Finset.mem_filter] at hn
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hpt hh₁ hN hsch n hn.1 hn.2)
  linarith

end PDERegularityBridges1D

/-! ### 4. Concrete PDE Regularity and Local-Error Witness (`u(x, t) = sin(x) t^2`) -/

section ConcretePDEWitness1D

/-- **Non-vacuity and concrete PDE local-error witness**: on `Ω = (0, π)`, `τ = 1/2`, `K = 2`,
`α = 1/2`, `β = 1/4`, `γ = 2`, `ℓ = 2`, `t_* = 3/4`, the non-degenerate solution
`u(x, t) = sin(x) * t ^ 2`, `v(x, t) = sin(x) * ((2 / Γ(11/4)) * t ^ (7/4))` (`t ≥ 0`)
jointly satisfies every PDE, boundary, and `BlockReg` hypothesis of
`symL1_1D_local_error_away_from_singularity_max_of_regularity`, yields a mesh-independent `C > 0`
holding across all `(m, N)`, and admits an `m = 1, N = 1` discrete solution with `0 < ‖v_h‖` and
`0 < ‖∇_h u_h‖`. -/
theorem symL1_1D_local_error_concrete_witness :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin x * t ^ 2
    let c₀ : ℝ := 2 / Real.Gamma (11 / 4)
    let v : ℝ → ℝ → ℝ := fun x t ↦ if 0 ≤ t then Real.sin x * (c₀ * t ^ (7 / 4 : ℝ)) else 0
    let f : ℝ → ℝ → ℝ := fun x t ↦
      Real.sin x * ((2 / Real.Gamma (5 / 2)) * t ^ (3 / 2 : ℝ) + t ^ 2 + (t - 1 / 2) ^ 2)
    (∃ C > 0, ∀ {m N : ℕ} {h₁ : ℝ} [Fact (0 < h₁)],
      h₁ = Real.pi / ((m : ℝ) + 1) → 1 ≤ N →
      ∀ {U V : ℕ → DiscreteL2Space (Fin m) h₁},
      IsSymL1Scheme1D m h₁ (1 / 2) 2 (1 / 4) 2 N
        (fun n ↦ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (symGradedNode (1 / 2) 2 N n)⟩)
        (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (symGradedNode (1 / 2) 2 N n)⟩) U V →
      let S := (Finset.Icc (2 * 2 * N + 1) (2 * (2 + 1) * N)).filter
        (fun n ↦ (3 / 4 : ℝ) ≤ symGradedNode (1 / 2) 2 N n)
      S.Nonempty ∧ ∀ (hS : S.Nonempty),
        S.sup' hS (fun n ↦ ‖(⟨fun i ↦ v (((i : ℝ) + 1) * h₁)
            (symGradedNode (1 / 2) 2 N n)⟩ : DiscreteL2Space (Fin m) h₁) - V n‖) +
          S.sup' hS (fun n ↦ ‖discreteGrad1DCLM m h₁ ((⟨fun i ↦ u (((i : ℝ) + 1) * h₁)
            (symGradedNode (1 / 2) 2 N n)⟩ : DiscreteL2Space (Fin m) h₁) - U n)‖) ≤
          C * (h₁ ^ 2 + localErrorAwayRate 2 (1 / 4) N)) ∧
    (let h₁ : ℝ := Real.pi / 2
     let hfact : Fact (0 < h₁) := ⟨by dsimp [h₁]; positivity⟩
     let t := symGradedNode (1 / 2) 2 1
     let u_h : DiscreteL2Space (Fin 1) h₁ := ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (t 6)⟩
     let v_h : DiscreteL2Space (Fin 1) h₁ := ⟨fun i ↦ v (((i : ℝ) + 1) * h₁) (t 6)⟩
     0 < ‖v_h‖ ∧ 0 < ‖discreteGrad1DCLM 1 h₁ u_h‖ ∧
     ∃ U V : ℕ → DiscreteL2Space (Fin 1) h₁,
       IsSymL1Scheme1D 1 h₁ (1 / 2) 2 (1 / 4) 2 1
         (fun n ↦ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (t n)⟩)
         (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (t n)⟩) U V) := by
  intro u c₀ v f
  have hc0_pos : 0 < c₀ := div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num))
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    have h21 : (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h21, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hv_eq : ∀ x ∈ Ioo 0 Real.pi, ∀ s ∈ Ioc (0 : ℝ) ((2 : ℕ) * (1 / 2 : ℝ)),
      v x s = caputoDeriv (1 / 4) 0 (fun r ↦ u x r) s := fun x _ s hs ↦ by
    have hpow : (fun r : ℝ ↦ u x r) = Real.sin x • fun r : ℝ ↦ (r - 0) ^ (2 : ℝ) := by
      ext r; dsimp [u]; rw [sub_zero, Real.rpow_two]
    rw [hpow, ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
      caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs.1, hG3]
    dsimp [v, c₀]
    rw [ite_eq_left hs.1.le, sub_zero, show (2 : ℝ) + 1 - 1 / 4 = 11 / 4 by norm_num,
      show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num]
  have hcap_v : ∀ x : ℝ, ∀ s : ℝ, 0 < s →
      caputoDeriv (1 / 4) 0 (fun r ↦ v x r) s =
        Real.sin x * ((2 / Real.Gamma (5 / 2)) * s ^ (3 / 2 : ℝ)) := by
    intro x s hs
    have hcap_congr : caputoDeriv (1 / 4) 0 (fun r ↦ v x r) s =
        caputoDeriv (1 / 4) 0 (fun r ↦ (Real.sin x * c₀) * (r - 0) ^ (7 / 4 : ℝ)) s := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      congr 1
      have hr_pos : 0 < r := hr.1
      have hsub : (fun z ↦ v x z) =ᶠ[𝓝 r] fun z ↦ (Real.sin x * c₀) * (z - 0) ^ (7 / 4 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr_pos (lt_trans hr.2 (lt_add_one s)))
          fun z hz ↦ by dsimp [v]; rw [ite_eq_left hz.1.le, sub_zero]; ring
      rw [hsub.deriv_eq]
    rw [hcap_congr, show (fun r : ℝ ↦ (Real.sin x * c₀) * (r - 0) ^ (7 / 4 : ℝ)) =
        (Real.sin x * c₀) • fun r : ℝ ↦ (r - 0) ^ (7 / 4 : ℝ) by ext r; rfl,
      ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
      caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs]
    have hG11 : Real.Gamma (11 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    dsimp [c₀]; simp only [sub_zero]; norm_num; field_simp [hG11]
  have hsin_d2 : ∀ x : ℝ, iteratedDeriv 2 Real.sin x = -Real.sin x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv Real.sin = Real.cos := funext fun z ↦ Real.hasDerivAt_sin z |>.deriv
    rw [h1]; exact (Real.hasDerivAt_cos x).deriv
  have hsin_d4 : ∀ x : ℝ, iteratedDeriv 4 Real.sin x = Real.sin x := fun x ↦ by
    rw [show (4 : ℕ) = 2 + 2 by rfl, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
    have hd2 : iteratedDeriv 2 Real.sin = fun z ↦ -Real.sin z := funext hsin_d2
    rw [hd2, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun z ↦ -Real.sin z) = -Real.cos := funext fun z ↦
      (Real.hasDerivAt_sin z).neg.deriv
    rw [h1]; exact (((Real.hasDerivAt_cos x).neg).deriv).trans (neg_neg _)
  have hpde : ∀ x ∈ Ioo 0 Real.pi, ∀ s ∈ Ioc (0 : ℝ) ((2 : ℕ) * (1 / 2 : ℝ)),
      caputoDeriv (1 / 4) 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 Real.pi) x) + u x (s - 1 / 2) = f x s := by
    intro x hx s hs
    have hux_within : iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 Real.pi) x =
        -Real.sin x * s ^ 2 := by
      have hcd : ContDiff ℝ 2 (fun x' ↦ u x' s) := Real.contDiff_sin.mul contDiff_const
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc Real.pi_pos) hcd.contDiffAt
        (Ioo_subset_Icc_self hx)]
      have hfn : (fun x' ↦ u x' s) = fun x' ↦ (s ^ 2) * Real.sin x' := by ext x'; dsimp [u]; ring
      rw [hfn, show (fun x' ↦ s ^ 2 * Real.sin x') = (s ^ 2) • Real.sin by ext x'; rfl,
        iteratedDeriv_const_smul (h := Real.contDiff_sin.contDiffAt), hsin_d2, smul_eq_mul]; ring
    rw [hcap_v x s hs.1, hux_within]; dsimp [u, f]; ring
  have hu_cd : ∀ s ∈ Icc (0 : ℝ) ((2 : ℕ) * (1 / 2 : ℝ)),
      ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 Real.pi) ∧
        ∀ x ∈ Icc 0 Real.pi, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 Real.pi) x| ≤ 1 := by
    intro s hs
    have hcd : ContDiff ℝ 4 (fun x ↦ u x s) := Real.contDiff_sin.mul contDiff_const
    refine ⟨hcd.contDiffOn, fun x hx ↦ ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc Real.pi_pos) hcd.contDiffAt hx]
    have hfn : (fun x' ↦ u x' s) = (s ^ 2) • Real.sin := by ext x'; dsimp [u]; simp [mul_comm]
    rw [hfn, iteratedDeriv_const_smul (h := Real.contDiff_sin.contDiffAt), hsin_d4,
      smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
    have hs1 : s ^ 2 ≤ 1 := by
      have : s ≤ 1 := by simpa using hs.2
      nlinarith [hs.1]
    exact (mul_le_mul hs1 (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  let C_u : ℝ := 2
  let C_v : ℝ := c₀ * (7 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) + 1
  have hCu_nn : 0 ≤ C_u := by norm_num
  have hCv_nn : 0 ≤ C_v := by positivity
  have hu_reg : ∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 Real.pi,
      BlockReg C_u ((l : ℝ) * (1 / 2)) (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2))
        (fun s ↦ u x s) := by
    intro l hl x _
    have hlm := Finset.mem_Icc.mp hl
    have ha0 : 0 ≤ ((l : ℝ) - 1) * (1 / 2) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlm.1)) (by norm_num)
    have hb1 : (l : ℝ) * (1 / 2) ≤ 1 := by
      have : (l : ℝ) ≤ 2 := by exact_mod_cast hlm.2
      linarith
    have hcd : ContDiff ℝ 2 (fun s ↦ u x s) := contDiff_const.mul (contDiff_id.pow 2)
    refine ⟨hcd.continuous.continuousOn, hcd.contDiffOn, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hdr : deriv (fun s ↦ u x s) r = Real.sin x * (2 * r) := by
        exact ((hasDerivAt_id' r).pow 2 |>.const_mul (Real.sin x)).deriv.trans (by ring)
      rw [Real.norm_eq_abs, hdr, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (ha0.trans hr.1.le)]
      have hr1 : r ≤ 1 := hr.2.le.trans hb1
      have h1 : |Real.sin x| * (2 * r) ≤ 1 * 2 := mul_le_mul (Real.abs_sin_le_one x)
        (by linarith) (by linarith [ha0, hr.1]) zero_le_one
      have h_pow : 0 ≤ (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 2) - 1) :=
        Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      dsimp [C_u]; linarith
    · have hd2 : iteratedDeriv 2 (fun s ↦ u x s) r = Real.sin x * 2 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hfn : deriv (fun s ↦ u x s) = fun s ↦ (2 * Real.sin x) * s := funext fun s ↦
          ((hasDerivAt_id' s).pow 2 |>.const_mul (Real.sin x)).deriv.trans (by ring)
        rw [hfn, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]; ring
      rw [Real.norm_eq_abs, hd2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |Real.sin x| * 2 ≤ 2 := by
        simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x) (by norm_num : (0 : ℝ) ≤ 2)
      have h_pow : 0 ≤ (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 2) - 2) :=
        Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      dsimp [C_u]; linarith
  have hu_grad1 : ∀ l ∈ Finset.Icc (1 : ℕ) 2,
      ∀ s ∈ Ioo (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2)),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 Real.pi) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 Real.pi) ∧
      ∀ x ∈ Ioo 0 Real.pi, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 2) - 1)) := by
    intro l hl s hs
    have hlm := Finset.mem_Icc.mp hl
    have ha0 : 0 ≤ ((l : ℝ) - 1) * (1 / 2) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlm.1)) (by norm_num)
    have hb1 : (l : ℝ) * (1 / 2) ≤ 1 := by
      have : (l : ℝ) ≤ 2 := by exact_mod_cast hlm.2
      linarith
    have hfn : (fun x ↦ deriv (fun r ↦ u x r) s) = fun x ↦ (2 * s) * Real.sin x := funext fun x ↦
      ((hasDerivAt_id' s).pow 2 |>.const_mul (Real.sin x)).deriv.trans (by ring)
    rw [hfn]
    refine ⟨(continuous_const.mul Real.continuous_sin).continuousOn,
      (differentiable_const _ |>.mul Real.differentiable_sin).differentiableOn, fun x _ ↦ ?_⟩
    have hdr : deriv (fun z ↦ (2 * s) * Real.sin z) x = (2 * s) * Real.cos x :=
      ((Real.hasDerivAt_sin x).const_mul (2 * s)).deriv
    rw [hdr, abs_mul, abs_of_nonneg (by linarith [ha0, hs.1])]
    have h1 : 2 * s * |Real.cos x| ≤ 2 * 1 * 1 := mul_le_mul
      (by linarith [hs.2.le, hb1]) (Real.abs_cos_le_one x) (abs_nonneg _) (by norm_num)
    have h_pow : 0 ≤ (s - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 2) - 1) :=
      Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _
    dsimp [C_u]; linarith
  have hu_grad2 : ∀ l ∈ Finset.Icc (1 : ℕ) 2,
      ∀ s ∈ Ioo (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2)),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 Real.pi) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 Real.pi) ∧
      ∀ x ∈ Ioo 0 Real.pi, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 2) - 2)) := by
    intro l _ s hs
    have hfn : (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) = fun x ↦ 2 * Real.sin x :=
      funext fun x ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd : deriv (fun r ↦ u x r) = fun r ↦ (2 * Real.sin x) * r := funext fun r ↦
          ((hasDerivAt_id' r).pow 2 |>.const_mul (Real.sin x)).deriv.trans (by ring)
        rw [hd, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    rw [hfn]
    refine ⟨(continuous_const.mul Real.continuous_sin).continuousOn,
      (differentiable_const _ |>.mul Real.differentiable_sin).differentiableOn, fun x _ ↦ ?_⟩
    have hdr : deriv (fun z ↦ 2 * Real.sin z) x = 2 * Real.cos x :=
      ((Real.hasDerivAt_sin x).const_mul 2).deriv
    rw [hdr, abs_mul, abs_of_pos zero_lt_two]
    have h1 : 2 * |Real.cos x| ≤ 2 := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) zero_le_two
    have h_pow : 0 ≤ (s - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 2) - 2) :=
      Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _
    dsimp [C_u]; linarith
  have hv_reg : ∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 Real.pi,
      BlockReg C_v ((l : ℝ) * (1 / 4)) (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2))
        (fun s ↦ v x s) := by
    intro l hl x _
    have hlm := Finset.mem_Icc.mp hl
    have ha0 : 0 ≤ ((l : ℝ) - 1) * (1 / 2) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlm.1)) (by norm_num)
    have hb1 : (l : ℝ) * (1 / 2) ≤ 1 := by
      have : (l : ℝ) ≤ 2 := by exact_mod_cast hlm.2
      linarith
    let g : ℝ → ℝ := fun s ↦ Real.sin x * (c₀ * s ^ (7 / 4 : ℝ))
    have hg_cont : ContinuousOn g (Icc (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2))) :=
      (continuous_const.mul (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))).continuousOn
    have hv_congr : ContinuousOn (fun s ↦ v x s)
        (Icc (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2))) :=
      hg_cont.congr fun s hs ↦ by dsimp [v, g]; rw [ite_eq_left (ha0.trans hs.1)]
    have hg_cd : ContDiffOn ℝ 2 g (Ioo (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2))) := by
      refine ContDiffOn.mul contDiffOn_const (ContDiffOn.mul contDiffOn_const ?_)
      exact contDiffOn_id.rpow_const_of_ne fun s hs ↦ (ha0.trans_lt hs.1).ne'
    have hv_cd : ContDiffOn ℝ 2 (fun s ↦ v x s)
        (Ioo (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2))) :=
      hg_cd.congr fun s hs ↦ by dsimp [v, g]; rw [ite_eq_left (ha0.trans hs.1.le)]
    have hev : ∀ r ∈ Ioo (((l : ℝ) - 1) * (1 / 2)) ((l : ℝ) * (1 / 2)),
        (fun s ↦ v x s) =ᶠ[𝓝 r] g := fun r hr ↦
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ by
        dsimp [v, g]; rw [ite_eq_left (ha0.trans hs.1.le)]
    have hgd1 : ∀ r : ℝ, 0 < r → deriv g r = Real.sin x * c₀ * (7 / 4) * r ^ (3 / 4 : ℝ) := by
      intro r hr
      have h1 := ((hasDerivAt_id' r).rpow_const (p := 7 / 4) (Or.inl hr.ne')).const_mul
        (Real.sin x * c₀)
      simpa [g, show (7 / 4 : ℝ) - 1 = 3 / 4 by norm_num, mul_assoc] using h1.deriv
    have hgd2 : ∀ r : ℝ, 0 < r →
        iteratedDeriv 2 g r = Real.sin x * c₀ * (7 / 4) * (3 / 4) * r ^ (-1 / 4 : ℝ) := by
      intro r hr
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfe : deriv g =ᶠ[𝓝 r] fun s ↦ Real.sin x * c₀ * (7 / 4) * s ^ (3 / 4 : ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ hgd1 s hs
      rw [hfe.deriv_eq]
      have h2 := ((hasDerivAt_id' r).rpow_const (p := 3 / 4) (Or.inl hr.ne')).const_mul
        (Real.sin x * c₀ * (7 / 4))
      simpa [show (3 / 4 : ℝ) - 1 = -1 / 4 by norm_num, mul_assoc] using h2.deriv
    refine ⟨hv_congr, hv_cd, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hr_pos : 0 < r := ha0.trans_lt hr.1
      rw [Real.norm_eq_abs, (hev r hr).deriv_eq, hgd1 r hr_pos, abs_mul, abs_mul, abs_mul,
        abs_of_pos hc0_pos, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4),
        abs_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
      have hr34 : r ^ (3 / 4 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow hr_pos.le (hr.2.le.trans hb1) (by norm_num)).trans_eq (Real.one_rpow _)
      have h1 : |Real.sin x| * c₀ * (7 / 4) * r ^ (3 / 4 : ℝ) ≤ 1 * c₀ * (7 / 4) * 1 := by
        gcongr; exact Real.abs_sin_le_one x
      have h_le_cv : c₀ * (7 / 4) ≤ C_v := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
        dsimp [C_v]; nlinarith
      have h_pow : 0 ≤ (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 4) - 1) :=
        Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
      nlinarith
    · have hr_pos : 0 < r := ha0.trans_lt hr.1
      rw [Real.norm_eq_abs, (hev r hr).iteratedDeriv_eq 2, hgd2 r hr_pos, abs_mul, abs_mul,
        abs_mul, abs_mul, abs_of_pos hc0_pos, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
        abs_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
      have hr_pow_bd : r ^ (-1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) *
          (1 + (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 4) - 2)) := by
        rcases eq_or_lt_of_le hlm.1 with rfl | hgt
        · simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul]
          have h1 : r ^ (-1 / 4 : ℝ) ≤ r ^ (-7 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hr_pos (hr.2.le.trans (by norm_num)) (by norm_num)
          have h_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
          have : r ^ (-7 / 4 : ℝ) = r ^ ((1 / 4 : ℝ) - 2) := by norm_num
          nlinarith [Real.rpow_nonneg hr_pos.le ((1 / 4 : ℝ) - 2)]
        · have hl2 : l = 2 := by omega
          subst hl2
          have hr_ge : (1 / 2 : ℝ) ≤ r := by linarith [hr.1]
          have h1 : r ^ (-1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hr_ge (by norm_num)
          have h2 : (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; norm_num
          have h_pow : 0 ≤ (r - (((2 : ℕ) : ℝ) - 1) * (1 / 2)) ^ (((2 : ℕ) : ℝ) * (1 / 4) - 2) :=
            Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _
          nlinarith [Real.rpow_pos_of_pos zero_lt_two (1 / 4 : ℝ)]
      have h_sin : |Real.sin x| * c₀ * (7 / 4) * (3 / 4) * r ^ (-1 / 4 : ℝ) ≤
          1 * c₀ * (7 / 4) * (3 / 4) * r ^ (-1 / 4 : ℝ) := by
        gcongr; exact Real.abs_sin_le_one x
      have h_cv : c₀ * (7 / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ C_v := by dsimp [C_v]; linarith
      have h_nonneg : 0 ≤ 1 + (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 4) - 2) :=
        add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _)
      calc |Real.sin x| * c₀ * (7 / 4) * (3 / 4) * r ^ (-1 / 4 : ℝ)
          ≤ c₀ * (7 / 4) * (3 / 4) * r ^ (-1 / 4 : ℝ) := by linarith
        _ ≤ c₀ * (7 / 4) * 1 * r ^ (-1 / 4 : ℝ) := by gcongr; norm_num
        _ = c₀ * (7 / 4) * r ^ (-1 / 4 : ℝ) := by ring
        _ ≤ c₀ * (7 / 4) * ((2 : ℝ) ^ (1 / 4 : ℝ) *
              (1 + (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 4) - 2))) := by gcongr
        _ = (c₀ * (7 / 4) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
              (1 + (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 4) - 2)) := by ring
        _ ≤ C_v * (1 + (r - ((l : ℝ) - 1) * (1 / 2)) ^ ((l : ℝ) * (1 / 4) - 2)) := by gcongr
  obtain ⟨C, hC, hthm⟩ := symL1_1D_local_error_away_from_singularity_max_of_regularity
    Real.pi_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2)
    hCu_nn hCv_nn zero_le_one (by omega : 1 ≤ 2) le_rfl
    (by norm_num : (((2 : ℕ) : ℝ) - 1) * (1 / 2) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ (2 : ℕ) * (1 / 2)) u v u f
    (fun x ↦ by dsimp [v]; simp) (fun _ _ _ _ ↦ rfl) hv_eq hpde
    (fun s _ ↦ ⟨by simp [u], by simp [u]⟩) hu_cd hv_reg hu_reg hu_grad1 hu_grad2
  refine ⟨⟨C, hC, fun {m N h₁ _} hh₁ hN {U V} hsch ↦ hthm hh₁ hN hsch⟩, ?_⟩
  intro h₁ hfact t u_h v_h
  have ht6 : t 6 = 1 := by
    have h := symGradedNode_two_mul_mul (1 / 2 : ℝ) (γ := 2) (N := 1) le_rfl (by norm_num) 3
    dsimp [t]; linarith
  have hv_pos : 0 < ‖v_h‖ := by
    have hv_val : v_h 0 = c₀ := by
      simp [v_h, v, ht6, h₁, Real.sin_pi_div_two]
    have hsq : ‖v_h‖ ^ 2 = h₁ * c₀ ^ 2 := by
      rw [DiscreteL2Space.norm_sq_eq_sum, Fin.sum_univ_one, hv_val]
    have hpos : 0 < ‖v_h‖ ^ 2 := by rw [hsq]; exact mul_pos Fact.out (sq_pos_of_pos hc0_pos)
    exact (sq_pos_iff.mp hpos |> fun h ↦ lt_of_le_of_ne (norm_nonneg _) h.symm)
  have hu_pos : 0 < ‖discreteGrad1DCLM 1 h₁ u_h‖ := by
    have hpoinc := norm_le_domain_mul_discreteGrad1DCLM (m := 1) (h₁ := h₁) (L₁ := Real.pi)
      Real.pi_pos (by dsimp [h₁]; linarith) u_h
    have hu0 : u_h 0 = 1 := by
      simp [u_h, u, ht6, h₁, Real.sin_pi_div_two]
    have hsq : ‖u_h‖ ^ 2 = h₁ := by rw [DiscreteL2Space.norm_sq_eq_sum, Fin.sum_univ_one, hu0]; simp
    have hpos : 0 < ‖u_h‖ := by
      have : 0 < ‖u_h‖ ^ 2 := by rw [hsq]; exact Fact.out
      exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp this).symm
    nlinarith [Real.pi_pos]
  obtain ⟨U, V, hsch⟩ := exists_isSymL1Scheme1D 1 h₁ 2 (τ := 1 / 2) (γ := 2) (β := 1 / 4)
    (N := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun n ↦ ⟨fun i ↦ u (((i : ℝ) + 1) * h₁) (t n)⟩)
    (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (t n)⟩)
  exact ⟨hv_pos, hu_pos, U, V, hsch⟩

end ConcretePDEWitness1D

end Papers.arxiv_2609_33406
