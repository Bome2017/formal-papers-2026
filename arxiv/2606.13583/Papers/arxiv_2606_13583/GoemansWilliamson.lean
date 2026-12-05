module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13583.Defs
import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Goemans–Williamson Rounding for Nearly Bipartite Graphs (`thm:GW`)

This module proves Theorem 2.2 (`thm:GW`, citing Goemans–Williamson 1995, Theorem 3.1.1)
and Remark 2 (equivalence of `X_{ii} ≤ 1` and `X_{ii} = 1` diagonal constraints in
`BasicSDP_A`) unconditionally under standard Lean axioms, building directly on
`TauCeti.Analysis.Matrix.GramFactorization` and
`CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson`.

## Main results

- `exists_unitDiag_of_isBasicSDPFeasible`: raising the diagonal entries of any feasible PSD
  matrix `X` to `1` preserves positive semidefiniteness and leaves `sdpObjective A X` unchanged.
- `goemans_williamson_of_feasible`: if a feasible solution `X` achieves `sdpObjective A X ≥ 1 - ε`,
  then `maxCutVal A ≥ 1 - √ε`.
- `goemans_williamson_near_bipartite` (`thm:GW`): if `basicSDPOpt A ≥ 1 - ε` for `ε ≥ 0`,
  then `maxCutVal A ≥ 1 - √ε`.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
open Cslib.WeightedCut Cslib.Algorithms.Lean.MaxCut

section GoemansWilliamson

/-- Jordan-type lower bound on the random-hyperplane separation probability:
for every `t ∈ [-1, 1]`, `1 - √((1 + t) / 2) ≤ arccos t / π`. -/
private theorem one_sub_sqrt_le_arccos_div_pi {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    1 - Real.sqrt ((1 + t) / 2) ≤ Real.arccos t / Real.pi := by
  set θ := Real.arccos (-t)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg (-t)
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi (-t)
  have hneg : Real.arccos t = Real.pi - θ := by
    have := Real.arccos_neg (-t)
    simpa [θ] using this
  rw [hneg, sub_div, div_self Real.pi_pos.ne']
  have hjordan : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp [Real.pi_pos.ne']
    linarith
  have hsin_eq : Real.sin (θ / 2) = Real.sqrt ((1 + t) / 2) := by
    have hcos : Real.cos θ = -t := Real.cos_arccos (by linarith) (by linarith)
    have hsq : Real.sin (θ / 2) ^ 2 = (1 + t) / 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2θ : 2 * (θ / 2) = θ := by ring
      rw [h2θ, hcos] at h2
      linarith
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [← hsq, Real.sqrt_sq hsin_nn]
  linarith

/-- Remark (Section 2.1): replacing the diagonal entries of a feasible `BasicSDP_A` matrix `X`
by `1` produces a PSD matrix `Y` with `Y_{ii} = 1` and identical objective value (since `A` has
zero diagonal). -/
theorem exists_unitDiag_of_isBasicSDPFeasible {V : Type*} [Fintype V]
    {A : V → V → ℕ} (hA : IsMultigraph A) {X : Matrix V V ℝ} (hX : IsBasicSDPFeasible X) :
    ∃ Y : Matrix V V ℝ, Y.PosSemidef ∧ (∀ i, Y i i = 1) ∧ sdpObjective A Y = sdpObjective A X := by
  classical
  let D : Matrix V V ℝ := Matrix.diagonal fun i ↦ 1 - X i i
  refine ⟨X + D, ?_, ?_, ?_⟩
  · have hD : D.PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by linarith [hX.diag_le_one i]
    exact hX.posSemidef.add hD
  · intro i
    simp [D]
  · rw [sdpObjective_eq, sdpObjective_eq]
    congr 2
    rw [Matrix.mul_add, Matrix.trace_add]
    have htrD : Matrix.trace (adjMatrix A * D) = 0 := by
      rw [Matrix.trace]
      refine sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [adjMatrix_apply, hA.2]
      · simp [D, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    rw [htrD, add_zero]

/-- Goemans–Williamson rounding for an explicit feasible solution `X` of `BasicSDP_A`. -/
theorem goemans_williamson_of_feasible {V : Type*} [Fintype V]
    {A : V → V → ℕ} (hA : IsMultigraph A) (hE : 0 < totalDoubledWeight A)
    {X : Matrix V V ℝ} (hX : IsBasicSDPFeasible X) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hobj : 1 - ε ≤ sdpObjective A X) :
    1 - Real.sqrt ε ≤ maxCutVal A := by
  classical
  obtain ⟨Y, hYpsd, hYdiag, hYobj⟩ := exists_unitDiag_of_isBasicSDPFeasible hA hX
  rw [← hYobj] at hobj
  obtain ⟨B, hBY⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hYpsd
  let v : V → EuclideanSpace ℝ V := fun i ↦ WithLp.toLp 2 (fun k ↦ B k i)
  have hinner : ∀ i j : V, ⟪v i, v j⟫ = Y i j := by
    intro i j
    rw [hBY, Matrix.mul_apply]
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.conjTranspose_apply,
      star_trivial]
    refine sum_congr rfl fun k _ ↦ by ring
  have hnorm : ∀ i : V, ‖v i‖ = 1 := by
    intro i
    have hsq : ‖v i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner i i, hYdiag i]
    nlinarith [norm_nonneg (v i)]
  have hEpos : (0 : ℝ) < totalDoubledWeight A := by exact_mod_cast hE
  let w : V × V → ℝ := fun e ↦ (A e.1 e.2 : ℝ)
  have hsum_w : ∑ e : V × V, w e = (totalDoubledWeight A : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [w, totalDoubledWeight, rowDeg]
  have hint := Cslib.Algorithms.Lean.MaxCut.integral_cutValue_hyperplaneSide
    (ι := V × V) (V := V) (F := EuclideanSpace ℝ V) id w hnorm
  have hint_le : ∫ r, cutValue id w (hyperplaneSide v r) ∂stdGaussian (EuclideanSpace ℝ V) ≤
      maxCutVal A * (totalDoubledWeight A : ℝ) := by
    have hpt : ∀ r : EuclideanSpace ℝ V,
        cutValue id w (hyperplaneSide v r) ≤ maxCutVal A * (totalDoubledWeight A : ℝ) := by
      intro r
      have hcut : cutValue id w (hyperplaneSide v r) =
          cutFrac A (hyperplaneSide v r) * (totalDoubledWeight A : ℝ) := by
        rw [cutFrac_mul_totalDoubledWeight hE, cutValue, Fintype.sum_prod_type]
        rfl
      rw [hcut]
      exact mul_le_mul_of_nonneg_right (cutFrac_le_maxCutVal A _) hEpos.le
    have hmono := MeasureTheory.integral_mono
      (Cslib.Algorithms.Lean.MaxCut.integrable_cutValue_hyperplaneSide id w v
        (stdGaussian (EuclideanSpace ℝ V)))
      (MeasureTheory.integrable_const (maxCutVal A * (totalDoubledWeight A : ℝ))) hpt
    rw [MeasureTheory.integral_const, Measure.real_def, MeasureTheory.measure_univ,
      ENNReal.toReal_one, one_smul] at hmono
    exact hmono
  have hinner_bounds : ∀ i j : V, -1 ≤ ⟪v i, v j⟫ ∧ ⟪v i, v j⟫ ≤ 1 := by
    intro i j
    have hcs := abs_real_inner_le_norm (v i) (v j)
    rw [hnorm i, hnorm j, mul_one] at hcs
    exact abs_le.mp hcs
  have hsum_ge : ∑ e : V × V, w e * (1 - Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2)) ≤
      ∑ e : V × V, w e * (Real.arccos ⟪v e.1, v e.2⟫ / Real.pi) := by
    refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact one_sub_sqrt_le_arccos_div_pi (hinner_bounds e.1 e.2).1 (hinner_bounds e.1 e.2).2
  have hsum_y : ∑ e : V × V, w e * ((1 + ⟪v e.1, v e.2⟫) / 2) =
      (1 - sdpObjective A Y) * (totalDoubledWeight A : ℝ) := by
    have htr : Matrix.trace (adjMatrix A * Y) = ∑ e : V × V, w e * ⟪v e.1, v e.2⟫ := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      have hsymm : Y j i = Y i j := by
        have := congr_fun (congr_fun hYpsd.1 i) j
        simpa using this
      simp only [adjMatrix_apply, w, hinner i j, hsymm]
    rw [sdpObjective_eq, htr]
    have hsplit : ∑ e : V × V, w e * ((1 + ⟪v e.1, v e.2⟫) / 2) =
        (1 / 2 : ℝ) * (∑ e : V × V, w e) +
        (1 / 2 : ℝ) * (∑ e : V × V, w e * ⟪v e.1, v e.2⟫) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ by ring
    rw [hsplit, hsum_w]
    field_simp [hEpos.ne']
    ring
  have hcs_sqrt : (∑ e : V × V, w e * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2)) ^ 2 ≤
      (totalDoubledWeight A : ℝ) *
        (∑ e : V × V, w e * ((1 + ⟪v e.1, v e.2⟫) / 2)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
      (fun e ↦ Real.sqrt (w e))
      (fun e ↦ Real.sqrt (w e) * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2))
    have hL : (∑ e : V × V, Real.sqrt (w e) *
        (Real.sqrt (w e) * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2))) =
        ∑ e : V × V, w e * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2) := by
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hR1 : (∑ e : V × V, Real.sqrt (w e) ^ 2) = (totalDoubledWeight A : ℝ) := by
      rw [← hsum_w]
      exact sum_congr rfl fun e _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    have hR2 : (∑ e : V × V,
        (Real.sqrt (w e) * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2)) ^ 2) =
        ∑ e : V × V, w e * ((1 + ⟪v e.1, v e.2⟫) / 2) := by
      refine sum_congr rfl fun e _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (by linarith [(hinner_bounds e.1 e.2).1])]
    rwa [hL, hR1, hR2] at hcs
  have hsqrt_le : ∑ e : V × V, w e * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2) ≤
      Real.sqrt ε * (totalDoubledWeight A : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hε0]
    have h1 : 1 - sdpObjective A Y ≤ ε := by linarith
    have h2 : ∑ e : V × V, w e * ((1 + ⟪v e.1, v e.2⟫) / 2) ≤
        ε * (totalDoubledWeight A : ℝ) := by
      rw [hsum_y]
      exact mul_le_mul_of_nonneg_right h1 hEpos.le
    calc (∑ e : V × V, w e * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2)) ^ 2
        ≤ (totalDoubledWeight A : ℝ) * (∑ e : V × V, w e * ((1 + ⟪v e.1, v e.2⟫) / 2)) :=
          hcs_sqrt
      _ ≤ (totalDoubledWeight A : ℝ) * (ε * (totalDoubledWeight A : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hEpos.le
      _ = ε * (totalDoubledWeight A : ℝ) ^ 2 := by ring
  have hfinal : (1 - Real.sqrt ε) * (totalDoubledWeight A : ℝ) ≤
      maxCutVal A * (totalDoubledWeight A : ℝ) := by
    have hexpand : ∑ e : V × V, w e * (1 - Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2)) =
        (totalDoubledWeight A : ℝ) -
        ∑ e : V × V, w e * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2) := by
      rw [← hsum_w]
      simp_rw [mul_sub, mul_one, sum_sub_distrib]
    calc (1 - Real.sqrt ε) * (totalDoubledWeight A : ℝ)
        = (totalDoubledWeight A : ℝ) - Real.sqrt ε * (totalDoubledWeight A : ℝ) := by ring
      _ ≤ (totalDoubledWeight A : ℝ) -
            ∑ e : V × V, w e * Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2) := by linarith
      _ = ∑ e : V × V, w e * (1 - Real.sqrt ((1 + ⟪v e.1, v e.2⟫) / 2)) := hexpand.symm
      _ ≤ ∑ e : V × V, w e * (Real.arccos ⟪v e.1, v e.2⟫ / Real.pi) := hsum_ge
      _ = ∫ r, cutValue id w (hyperplaneSide v r) ∂stdGaussian (EuclideanSpace ℝ V) := hint.symm
      _ ≤ maxCutVal A * (totalDoubledWeight A : ℝ) := hint_le
  exact le_of_mul_le_mul_right hfinal hEpos

/-- **Theorem 2.2 (Goemans–Williamson 1995, Theorem 3.1.1)** (`thm:GW`):
for any `\varepsilon \ge 0` (in particular `\varepsilon \in [0, 1]`), if the optimal value of
`BasicSDP_A` is at least `1 - \varepsilon`, then the Max-Cut value of `G` is at least
`1 - \sqrt{\varepsilon}`. -/
theorem goemans_williamson_near_bipartite {V : Type*} [Fintype V]
    {A : V → V → ℕ} (hA : IsMultigraph A) (hE : 0 < totalDoubledWeight A)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hopt : 1 - ε ≤ basicSDPOpt A) :
    1 - Real.sqrt ε ≤ maxCutVal A := by
  have hall : ∀ δ : ℝ, 0 < δ → 1 - Real.sqrt (ε + δ) ≤ maxCutVal A := by
    intro δ hδ
    have hlt : 1 - (ε + δ) < basicSDPOpt A := by linarith
    obtain ⟨X, hX, hr⟩ := exists_feasible_of_lt_basicSDPOpt hlt
    exact goemans_williamson_of_feasible hA hE hX (by linarith) hr.le
  have htend : Filter.Tendsto (fun δ : ℝ ↦ 1 - Real.sqrt (ε + δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - Real.sqrt ε)) := by
    have hc : Continuous (fun δ : ℝ ↦ 1 - Real.sqrt (ε + δ)) :=
      continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    simpa only [add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hall δ hδ)

end GoemansWilliamson

end Papers.arxiv_2606_13583
