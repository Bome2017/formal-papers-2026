module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pezzella Mario, "Stable Positive Integral
   Deferred Correction Methods for Positive Dynamical Systems", arXiv:2606.29523,
   https://arxiv.org/abs/2606.29523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29523.ErrorAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2606_29523.QuadratureAndEquilibria

/-!
# Counterexample to the `C⁰(Ω)` Formulation of `\label{lem:SPIDeC_invariant_set}`

This module formalizes an explicit 2D counterexample showing that Lemma
`\label{lem:SPIDeC_invariant_set}` (`Preprint.tex:650-682`) of `arXiv:2606.29523v1` is false under
the stated `f ∈ C⁰(Ω)` continuity hypothesis, even under standing Assumption `\ref{ass:Positivity}`
(`IsPositiveInvariant f T`) and on uniform partitions `h = T / N_t` (repaired under `C¹(Ω)` in
`Papers.arxiv_2606_29523.Convergence`):

1. **Counterexample field (`sqrtDriftField`)**: globally continuous on `EuclideanSpace ℝ (Fin 2)`
   (`continuous_sqrtDriftField`) and forward positive invariant on `strictPosOrthant 2` for every
   horizon `T : ℝ` (`isPositiveInvariant_sqrtDriftField`).
2. **Exact solution & compact box (`sqrtDriftExactSol`, `sqrtDriftBox`)**: `y(t) = (exp t,
   exp (t^2))` solves `y' = sqrtDriftField y` on `[0, 1]` with `trajCoordBox y 1 ⊆ interior
   sqrtDriftBox` (`sqrtDriftBox = [1/2, 4]²`).
3. **Numerical boundary exit (`sqrtDriftField_spidecTrajectory_not_mem`,
   `not_spidec_invariant_set_grid_of_continuousOn`,
   `not_spidec_invariant_set_of_continuousOn`)**: for every admissible `IsSPIDeCNodes τ`, zero
   sweeps (`N_k = 0`), and every `N_t ≥ 6` (`h = 1 / N_t`), the SPIDeC iterate at step `N_t` exits
   `sqrtDriftBox`.

## Main declarations

* `Papers.arxiv_2606_29523.sqrtDriftField`, `Papers.arxiv_2606_29523.continuous_sqrtDriftField`,
  `Papers.arxiv_2606_29523.isPositiveInvariant_sqrtDriftField`: globally continuous, positively
  invariant counterexample ODE field.
* `Papers.arxiv_2606_29523.sqrtDriftExactSol`,
  `Papers.arxiv_2606_29523.isODESolutionOn_sqrtDriftExactSol`,
  `Papers.arxiv_2606_29523.sqrtDriftBox`,
  `Papers.arxiv_2606_29523.trajCoordBox_sqrtDriftExactSol_subset_interior`: exact trajectory and
  interior compact enclosure.
* `Papers.arxiv_2606_29523.sqrtDriftField_spidecTrajectory_not_mem`,
  `Papers.arxiv_2606_29523.not_spidec_invariant_set_grid_of_continuousOn`,
  `Papers.arxiv_2606_29523.not_spidec_invariant_set_of_continuousOn`: disproof of the `C⁰(Ω)`
  invariant-set lemma.

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`), Section 4:
  - `\label{lem:SPIDeC_invariant_set}` (`Preprint.tex:650-682`): disproved by
    `not_spidec_invariant_set_grid_of_continuousOn` and
    `not_spidec_invariant_set_of_continuousOn`.

## Formalization Notes

* In `arXiv:2606.29523v1`, Lemma `\label{lem:SPIDeC_invariant_set}` (`Preprint.tex:650-682`)
  assumes only `f ∈ C⁰(Ω)` and attempts induction on `n` deriving `y^{n+1} ∈ Ω_{2δ}` from
  `y^n ∈ Ω_δ`, which does not re-establish `y^{n+1} ∈ Ω_δ` for step `n + 1`. As witnessed by
  `sqrtDriftField`, Peano non-uniqueness under `C⁰(Ω)` allows numerical iterates with `h = 1 / N_t`
  to exit `Ω` for arbitrarily large `N_t ≥ 6`.
-/

public section

namespace Papers.arxiv_2606_29523

open Finset Filter Set
open scoped Topology

private lemma sqrt_le_one_add {u : ℝ} (hu : 0 ≤ u) : Real.sqrt u ≤ 1 + u := by
  nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u]

/-- Counterexample vector field `f(y) = (y₀, y₁ (2 log max(y₀, 1/4) - 20 √|log|y₁| - (log max(y₀,
1/4))²|))` on `EuclideanSpace ℝ (Fin 2)` for `\label{lem:SPIDeC_invariant_set}`: globally
continuous and forward positive, yet `N_k = 0` SPIDeC trajectories exit `[1/2, 4]²` for every
`N_t ≥ 6` (`h = 1 / N_t`). -/
noncomputable def sqrtDriftField (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![y 0,
      y 1 * (2 * Real.log (max (y 0) (1 / 4)) -
        20 * Real.sqrt (abs (Real.log |y 1| - (Real.log (max (y 0) (1 / 4))) ^ 2)))]

theorem sqrtDriftField_def (y : EuclideanSpace ℝ (Fin 2)) :
    sqrtDriftField y = WithLp.toLp 2
      ![y 0,
        y 1 * (2 * Real.log (max (y 0) (1 / 4)) -
          20 * Real.sqrt (abs (Real.log |y 1| - (Real.log (max (y 0) (1 / 4))) ^ 2)))] := by
  rfl

@[simp, grind =]
theorem sqrtDriftField_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    sqrtDriftField y 0 = y 0 := by rfl

@[simp, grind =]
theorem sqrtDriftField_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    sqrtDriftField y 1 =
      y 1 * (2 * Real.log (max (y 0) (1 / 4)) -
        20 * Real.sqrt (abs (Real.log |y 1| - (Real.log (max (y 0) (1 / 4))) ^ 2))) := by
  rfl

/-- `sqrtDriftField` is globally continuous on `EuclideanSpace ℝ (Fin 2)` (hence continuous on
every subset `Ω`). -/
theorem continuous_sqrtDriftField : Continuous sqrtDriftField := by
  have heq : sqrtDriftField = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 ↦ if i = 0 then sqrtDriftField y 0 else sqrtDriftField y 1) := by
    ext y i
    fin_cases i <;> simp
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using PiLp.continuous_apply 2 (fun _ ↦ ℝ) (0 : Fin 2)
  · change Continuous (fun y ↦ sqrtDriftField y 1)
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.log (max (z 0) (1 / 4))
    have hc_cont : Continuous c := by
      refine Continuous.log ?_ fun z ↦ by linarith [le_max_right (z 0) (1 / 4 : ℝ)]
      exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).max continuous_const)
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy1 : y 1 = 0
    · have hgy : sqrtDriftField y 1 = 0 := by simp [sqrtDriftField_apply_one, hy1]
      rw [ContinuousAt, hgy]
      let M₀ : ℝ := |c y| + 1
      have hM₀_pos : 0 < M₀ := by positivity
      have hev_c : ∀ᶠ z in 𝓝 y, |c z| ≤ M₀ := by
        have hball : Metric.ball (c y) 1 ∈ 𝓝 (c y) := Metric.ball_mem_nhds _ zero_lt_one
        filter_upwards [hc_cont.continuousAt.preimage_mem_nhds hball] with z hz
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
        have : |c z| ≤ |c y| + |c z - c y| := by
          calc |c z| = |(c z - c y) + c y| := by ring_nf
            _ ≤ |c z - c y| + |c y| := abs_add_le _ _
            _ = |c y| + |c z - c y| := add_comm _ _
        linarith
      let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
        (2 * M₀ + 20 + 20 * M₀ ^ 2) * |z 1| + 20 * abs (|z 1| * Real.log |z 1|)
      have hbound_lim : Filter.Tendsto bound (𝓝 y) (𝓝 0) := by
        have hz1_lim : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) (𝓝 y) (𝓝 0) := by
          simpa [hy1] using
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).abs.continuousAt (x := y)).tendsto
        have hmul_log_lim :
            Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ abs (|z 1| * Real.log |z 1|))
              (𝓝 y) (𝓝 0) := by
          have h0 : abs ((0 : ℝ) * Real.log 0) = 0 := by simp
          have ht := (Real.continuous_mul_log.abs.tendsto 0).comp hz1_lim
          rw [h0] at ht
          exact ht
        have hcomb := (hz1_lim.const_mul (2 * M₀ + 20 + 20 * M₀ ^ 2)).add
          (hmul_log_lim.const_mul 20)
        simpa [bound] using hcomb
      have hle : ∀ᶠ z in 𝓝 y, sqrtDriftField z 1 ∈ Set.Icc (-bound z) (bound z) := by
        filter_upwards [hev_c] with z hcz
        have hcz_sq : c z ^ 2 ≤ M₀ ^ 2 := by
          nlinarith [sq_abs (c z), abs_nonneg (c z)]
        have hsqrt_le : Real.sqrt (abs (Real.log |z 1| - c z ^ 2)) ≤
            1 + abs (Real.log |z 1|) + M₀ ^ 2 := by
          have h1 := sqrt_le_one_add (abs_nonneg (Real.log |z 1| - c z ^ 2))
          have h2 : abs (Real.log |z 1| - c z ^ 2) ≤ abs (Real.log |z 1|) + M₀ ^ 2 :=
            (abs_sub _ _).trans (by
              rw [abs_pow]
              exact add_le_add le_rfl (by simpa [sq_abs] using hcz_sq))
          linarith
        have hfactor : abs (2 * c z - 20 * Real.sqrt (abs (Real.log |z 1| - c z ^ 2))) ≤
            2 * M₀ + 20 + 20 * M₀ ^ 2 + 20 * abs (Real.log |z 1|) := by
          have hsqrt_nn : 0 ≤ Real.sqrt (abs (Real.log |z 1| - c z ^ 2)) := Real.sqrt_nonneg _
          have htri : abs (2 * c z - 20 * Real.sqrt (abs (Real.log |z 1| - c z ^ 2))) ≤
              2 * |c z| + 20 * Real.sqrt (abs (Real.log |z 1| - c z ^ 2)) := by
            calc abs (2 * c z - 20 * Real.sqrt (abs (Real.log |z 1| - c z ^ 2)))
                ≤ |2 * c z| + abs (20 * Real.sqrt (abs (Real.log |z 1| - c z ^ 2))) :=
                  abs_sub _ _
              _ = 2 * |c z| + 20 * Real.sqrt (abs (Real.log |z 1| - c z ^ 2)) := by
                  rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_mul,
                    show |(20 : ℝ)| = 20 by norm_num, abs_of_nonneg hsqrt_nn]
          linarith
        have habs_g : |sqrtDriftField z 1| ≤ bound z := by
          rw [sqrtDriftField_apply_one, abs_mul]
          calc |z 1| * abs (2 * c z - 20 * Real.sqrt (abs (Real.log |z 1| - c z ^ 2)))
              ≤ |z 1| * (2 * M₀ + 20 + 20 * M₀ ^ 2 + 20 * abs (Real.log |z 1|)) :=
                mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)
            _ = (2 * M₀ + 20 + 20 * M₀ ^ 2) * |z 1| +
                  20 * (|z 1| * abs (Real.log |z 1|)) := by ring
            _ = bound z := by
                dsimp only [bound]
                rw [abs_mul, abs_abs]
        exact abs_le.mp habs_g
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbound_lim.neg) hbound_lim
        (hle.mono fun _ hz ↦ by simpa using hz.1) (hle.mono fun _ hz ↦ hz.2)
    · have hy1_abs : |y 1| ≠ 0 := abs_ne_zero.mpr hy1
      have hlog_abs : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log |z 1|) y :=
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).abs.continuousAt (x := y)).log hy1_abs
      have hz1_at : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) y :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt
      have hc_at : ContinuousAt c y := hc_cont.continuousAt
      exact hz1_at.mul ((hc_at.const_mul 2).sub
        (((hlog_abs.sub (hc_at.pow 2)).abs.sqrt).const_mul 20))

private lemma exists_first_exit_orthant {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hy₀ : y 0 ∈ strictPosOrthant N)
    (ht_bad : ∃ t ∈ Set.Icc 0 T, ¬ y t ∈ strictPosOrthant N) :
    ∃ t₁ ∈ Set.Icc 0 T, 0 < t₁ ∧ (∀ s ∈ Set.Ico 0 t₁, y s ∈ strictPosOrthant N) ∧
      (∀ i : Fin N, 0 ≤ y t₁ i) ∧ (∃ i : Fin N, y t₁ i = 0) := by
  let S : Set ℝ := {s ∈ Set.Icc 0 T | ¬ y s ∈ strictPosOrthant N}
  have hS_ne : S.Nonempty := ht_bad
  have hS_closed_coord : ∀ i : Fin N,
      IsClosed {s ∈ Set.Icc 0 T | y s i ≤ 0} := fun i ↦ by
    have hcont_i : ContinuousOn (fun s ↦ y s i) (Set.Icc 0 T) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hy_cont
    exact hcont_i.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_eq : S = ⋃ i : Fin N, {s ∈ Set.Icc 0 T | y s i ≤ 0} := by
    ext s
    simp [S, mem_strictPosOrthant_iff]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    refine IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T))
      (isClosed_iUnion_of_finite hS_closed_coord) ?_
    intro s hs
    rw [Set.mem_iUnion] at hs
    rcases hs with ⟨i, hi⟩
    exact hi.1
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_compact.sInf_mem hS_ne
  have ht₁_pos : 0 < t₁ := by
    have hle : 0 ≤ t₁ := ht₁_mem.1.1
    refine hle.lt_of_ne ?_
    intro h0
    rw [← h0] at ht₁_mem
    exact ht₁_mem.2 hy₀
  have hico_pos : ∀ s ∈ Set.Ico 0 t₁, y s ∈ strictPosOrthant N := by
    intro s hs
    by_contra hs_bad
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hs_bad⟩
    exact absurd (csInf_le hS_compact.bddBelow hs_mem) (not_le_of_gt hs.2)
  have hnonneg : ∀ i : Fin N, 0 ≤ y t₁ i := fun i ↦ by
    have : (𝓝[Set.Ico 0 t₁] t₁).NeBot := right_nhdsWithin_Ico_neBot ht₁_pos
    have hsub : Set.Ico 0 t₁ ⊆ Set.Icc 0 T :=
      fun s hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩
    have hcont_i : ContinuousWithinAt (fun s ↦ y s i) (Set.Ico 0 t₁) t₁ :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hy_cont t₁
        ht₁_mem.1).mono hsub
    have hev : ∀ᶠ s in 𝓝[Set.Ico 0 t₁] t₁, 0 ≤ y s i :=
      eventually_nhdsWithin_of_forall fun s hs ↦
        (mem_strictPosOrthant_iff.mp (hico_pos s hs) i).le
    exact ge_of_tendsto hcont_i hev
  have hex_zero : ∃ i : Fin N, y t₁ i = 0 := by
    have hnot := ht₁_mem.2
    rw [mem_strictPosOrthant_iff, not_forall] at hnot
    rcases hnot with ⟨i, hi⟩
    exact ⟨i, le_antisymm (not_lt.mp hi) (hnonneg i)⟩
  exact ⟨t₁, ht₁_mem.1, ht₁_pos, hico_pos, hnonneg, hex_zero⟩

/-- `strictPosOrthant 2` is forward invariant under `sqrtDriftField` for every time horizon
`T : ℝ` (so standing Assumption `\ref{ass:Positivity}` holds). -/
theorem isPositiveInvariant_sqrtDriftField (T : ℝ) :
    IsPositiveInvariant sqrtDriftField T := by
  rw [isPositiveInvariant_def]
  intro y₀ hy₀ y hy0 hy_ode t ht
  by_contra hbad
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy_ode).1
  have hy0_pos : y 0 ∈ strictPosOrthant 2 := hy0 ▸ hy₀
  obtain ⟨t₁, ht₁_mem, ht₁_pos, hico_pos, _, hex_zero⟩ :=
    exists_first_exit_orthant hy_cont hy0_pos ⟨t, ht, hbad⟩
  have hT : 0 < T := ht₁_pos.trans_le ht₁_mem.2
  have hsub_t1 : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁_mem.2
  have hy_deriv_coord : ∀ (i : Fin 2) {s : ℝ}, s ∈ Set.Ioo 0 t₁ →
      HasDerivAt (fun τ ↦ y τ i) (sqrtDriftField (y s) i) s := fun i s hs ↦ by
    have hs_mem : s ∈ Set.Icc 0 T := hsub_t1 ⟨hs.1.le, hs.2.le⟩
    have hs_lt : s < T := hs.2.trans_le ht₁_mem.2
    have hy_d : HasDerivAt y (sqrtDriftField (y s)) s :=
      ((isODESolutionOn_iff.mp hy_ode).2 s hs_mem).hasDerivAt (Icc_mem_nhds hs.1 hs_lt)
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      hy_d
  let u₀ : ℝ → ℝ := fun s ↦ Real.log (y s 0)
  let u₁ : ℝ → ℝ := fun s ↦ Real.log (y s 1)
  have hu₀_deriv : ∀ s ∈ Set.Ioo 0 t₁, HasDerivAt u₀ 1 s := fun s hs ↦ by
    have hpos0 : 0 < y s 0 := mem_strictPosOrthant_iff.mp (hico_pos s ⟨hs.1.le, hs.2⟩) 0
    have hd := (hy_deriv_coord 0 hs).log hpos0.ne'
    refine hd.congr_deriv ?_
    rw [sqrtDriftField_apply_zero, div_self hpos0.ne']
  have hu₀_eq : ∀ s ∈ Set.Ico 0 t₁, u₀ s = u₀ 0 + s := fun s hs ↦ by
    let g : ℝ → ℝ := fun τ ↦ u₀ τ - τ
    have hg_cont : ContinuousOn g (Set.Icc 0 s) := by
      have hy0_cont : ContinuousOn (fun τ ↦ y τ 0) (Set.Icc 0 s) :=
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn hy_cont).mono
          (Set.Icc_subset_Icc_right (hs.2.le.trans ht₁_mem.2))
      have hne : ∀ τ ∈ Set.Icc 0 s, y τ 0 ≠ 0 := fun τ hτ ↦
        (mem_strictPosOrthant_iff.mp (hico_pos τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩) 0).ne'
      exact (hy0_cont.log hne).sub continuousOn_id
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [u₀]
    · have hg_deriv : ∀ τ ∈ Set.Ioo 0 s, HasDerivAt g 0 τ := fun τ hτ ↦ by
        simpa [g] using (hu₀_deriv τ ⟨hτ.1, hτ.2.trans hs.2⟩).fun_sub (hasDerivAt_id τ)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hs_pos hg_cont hg_deriv
      have hg_eq : g s = g 0 :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hs_pos.ne'))
      dsimp only [g] at hg_eq
      linarith
  have hy0_lower : ∀ s ∈ Set.Ico 0 t₁, y₀ 0 ≤ y s 0 := fun s hs ↦ by
    have hpos0 : 0 < y s 0 := mem_strictPosOrthant_iff.mp (hico_pos s hs) 0
    have hy00_pos : 0 < y₀ 0 := mem_strictPosOrthant_iff.mp hy₀ 0
    have hexp := congrArg Real.exp (hu₀_eq s hs)
    dsimp only [u₀] at hexp
    rw [Real.exp_log hpos0, Real.exp_add, hy0, Real.exp_log hy00_pos] at hexp
    have h1 : 1 ≤ Real.exp s := Real.one_le_exp hs.1
    rw [hexp]
    nlinarith
  let M_m : ℝ := |Real.log (1 / 4)| + |Real.log (y₀ 0)| + T
  have hm_bd : ∀ s ∈ Set.Ioo 0 t₁, |Real.log (max (y s 0) (1 / 4))| ≤ M_m := fun s hs ↦ by
    have hpos0 : 0 < y s 0 := mem_strictPosOrthant_iff.mp (hico_pos s ⟨hs.1.le, hs.2⟩) 0
    have hlog_eq : Real.log (max (y s 0) (1 / 4)) = max (u₀ s) (Real.log (1 / 4)) := by
      rcases le_total (y s 0) (1 / 4) with hle | hge
      · rw [max_eq_right hle, max_eq_right (Real.log_le_log hpos0 hle)]
      · rw [max_eq_left hge, max_eq_left (Real.log_le_log (by norm_num) hge)]
    rw [hlog_eq, hu₀_eq s ⟨hs.1.le, hs.2⟩]
    dsimp only [u₀]
    rw [hy0]
    have hu_bd : |Real.log (y₀ 0) + s| ≤ |Real.log (y₀ 0)| + T := by
      calc |Real.log (y₀ 0) + s|
          ≤ |Real.log (y₀ 0)| + |s| := abs_add_le _ _
        _ ≤ |Real.log (y₀ 0)| + T := by
            rw [abs_of_pos hs.1]
            linarith [hs.2.le.trans ht₁_mem.2]
    rcases le_total (Real.log (y₀ 0) + s) (Real.log (1 / 4)) with hle | hge
    · rw [max_eq_right hle]
      linarith [abs_nonneg (Real.log (y₀ 0)), hT.le]
    · rw [max_eq_left hge]
      linarith [abs_nonneg (Real.log (1 / 4 : ℝ))]
  let A : ℝ := 2 * M_m + 20 * (1 + M_m ^ 2)
  let C_gr : ℝ := A + 40
  have hC_gr_nonneg : 0 ≤ C_gr := by
    have hM_nn : 0 ≤ M_m := by positivity
    positivity
  let W : ℝ → ℝ := fun s ↦ Real.exp (-C_gr * s) * (u₁ s ^ 2 + 1)
  have hW_cont : ∀ t' ∈ Set.Ioo 0 t₁, ContinuousOn W (Set.Icc 0 t') := fun t' ht' ↦ by
    have hy1_cont : ContinuousOn (fun τ ↦ y τ 1) (Set.Icc 0 t') :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn hy_cont).mono
        (Set.Icc_subset_Icc_right (ht'.2.le.trans ht₁_mem.2))
    have hne1 : ∀ τ ∈ Set.Icc 0 t', y τ 1 ≠ 0 := fun τ hτ ↦
      (mem_strictPosOrthant_iff.mp (hico_pos τ ⟨hτ.1, hτ.2.trans_lt ht'.2⟩) 1).ne'
    have hu1_cont : ContinuousOn u₁ (Set.Icc 0 t') := hy1_cont.log hne1
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hu1_cont.pow 2).add continuousOn_const)
  have hW_deriv : ∀ s ∈ Set.Ioo 0 t₁,
      HasDerivAt W (Real.exp (-C_gr * s) *
        (2 * u₁ s * (2 * Real.log (max (y s 0) (1 / 4)) -
          20 * Real.sqrt (abs (u₁ s - (Real.log (max (y s 0) (1 / 4))) ^ 2))) -
          C_gr * (u₁ s ^ 2 + 1))) s := fun s hs ↦ by
    have hpos1 : 0 < y s 1 := mem_strictPosOrthant_iff.mp (hico_pos s ⟨hs.1.le, hs.2⟩) 1
    have hu₁_d : HasDerivAt u₁ (2 * Real.log (max (y s 0) (1 / 4)) -
        20 * Real.sqrt (abs (u₁ s - (Real.log (max (y s 0) (1 / 4))) ^ 2))) s := by
      refine ((hy_deriv_coord 1 hs).log hpos1.ne').congr_deriv ?_
      rw [sqrtDriftField_apply_one, abs_of_pos hpos1, mul_div_cancel_left₀ _ hpos1.ne']
    have hv_d : HasDerivAt (fun τ ↦ u₁ τ ^ 2 + 1)
        (2 * u₁ s * (2 * Real.log (max (y s 0) (1 / 4)) -
          20 * Real.sqrt (abs (u₁ s - (Real.log (max (y s 0) (1 / 4))) ^ 2)))) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hu₁_d.pow 2).add_const 1
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-C_gr * τ))
        (Real.exp (-C_gr * s) * (-C_gr)) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -C_gr * τ) (-C_gr) s := by
        simpa using (hasDerivAt_id s).const_mul (-C_gr)
      exact (Real.hasDerivAt_exp (-C_gr * s)).comp s hlin
    refine (hexp_d.mul hv_d).congr_deriv ?_
    ring
  have hW_nonpos : ∀ t' ∈ Set.Ioo 0 t₁, W t' ≤ W 0 := fun t' ht' ↦ by
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope W _ ht'.1 (hW_cont t' ht')
      fun s hs ↦ hW_deriv s ⟨hs.1, hs.2.trans ht'.2⟩
    have hc_in : c ∈ Set.Ioo 0 t₁ := ⟨hc.1, hc.2.trans ht'.2⟩
    have hm_c := hm_bd c hc_in
    have hmc_sq : (Real.log (max (y c 0) (1 / 4))) ^ 2 ≤ M_m ^ 2 := by
      nlinarith [sq_abs (Real.log (max (y c 0) (1 / 4))),
        abs_nonneg (Real.log (max (y c 0) (1 / 4)))]
    have hsqrt_le : Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2)) ≤
        1 + |u₁ c| + M_m ^ 2 := by
      have h1 := sqrt_le_one_add
        (abs_nonneg (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2))
      have h2 : abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2) ≤ |u₁ c| + M_m ^ 2 :=
        (abs_sub _ _).trans (by
          rw [abs_pow]
          exact add_le_add le_rfl (by simpa [sq_abs] using hmc_sq))
      linarith
    have hd_abs : abs (2 * Real.log (max (y c 0) (1 / 4)) -
        20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2))) ≤
        A + 20 * |u₁ c| := by
      have htri : abs (2 * Real.log (max (y c 0) (1 / 4)) -
          20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2))) ≤
          2 * |Real.log (max (y c 0) (1 / 4))| +
            20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2)) := by
        calc abs (2 * Real.log (max (y c 0) (1 / 4)) -
                20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2)))
            ≤ |2 * Real.log (max (y c 0) (1 / 4))| +
                abs (20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2))) :=
              abs_sub _ _
          _ = 2 * |Real.log (max (y c 0) (1 / 4))| +
                20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2)) := by
              rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_mul,
                show |(20 : ℝ)| = 20 by norm_num, abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [A]
      linarith
    have hprod_le : 2 * u₁ c * (2 * Real.log (max (y c 0) (1 / 4)) -
        20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2))) ≤
        C_gr * (u₁ c ^ 2 + 1) := by
      have h1 : 2 * u₁ c * (2 * Real.log (max (y c 0) (1 / 4)) -
          20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2))) ≤
          2 * |u₁ c| * (A + 20 * |u₁ c|) := by
        calc 2 * u₁ c * _ ≤ abs (2 * u₁ c * _) := le_abs_self _
          _ = 2 * |u₁ c| * abs (2 * Real.log (max (y c 0) (1 / 4)) -
                20 * Real.sqrt (abs (u₁ c - (Real.log (max (y c 0) (1 / 4))) ^ 2))) := by
              rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          _ ≤ 2 * |u₁ c| * (A + 20 * |u₁ c|) :=
              mul_le_mul_of_nonneg_left hd_abs (by positivity)
      have h2 : 2 * |u₁ c| ≤ u₁ c ^ 2 + 1 := by
        nlinarith [sq_nonneg (|u₁ c| - 1), sq_abs (u₁ c)]
      have hA_nn : 0 ≤ A := by
        have hM_nn : 0 ≤ M_m := by positivity
        dsimp only [A]
        positivity
      have h3 : 2 * |u₁ c| * (A + 20 * |u₁ c|) ≤ C_gr * (u₁ c ^ 2 + 1) := by
        dsimp only [C_gr]
        nlinarith [sq_abs (u₁ c)]
      exact h1.trans h3
    have hslope_le : (W t' - W 0) / (t' - 0) ≤ 0 := by
      rw [← hc_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hdiff_pos : 0 < t' - 0 := sub_pos.mpr ht'.1
    have := mul_nonpos_of_nonpos_of_nonneg hslope_le hdiff_pos.le
    rw [div_mul_cancel₀ _ hdiff_pos.ne'] at this
    linarith
  let R_u : ℝ := Real.sqrt (Real.exp (C_gr * T) * (u₁ 0 ^ 2 + 1))
  have hy1_lower : ∀ s ∈ Set.Ioo 0 t₁, Real.exp (-R_u) ≤ y s 1 := fun s hs ↦ by
    have hWs := hW_nonpos s hs
    have hu1_sq : u₁ s ^ 2 + 1 ≤ Real.exp (C_gr * s) * (u₁ 0 ^ 2 + 1) := by
      have hW0 : W 0 = u₁ 0 ^ 2 + 1 := by simp [W]
      have hmul := mul_le_mul_of_nonneg_left (hWs.trans_eq hW0) (Real.exp_pos (C_gr * s)).le
      have hcancel : Real.exp (C_gr * s) * W s = u₁ s ^ 2 + 1 := by
        dsimp only [W]
        rw [← mul_assoc, ← Real.exp_add, show C_gr * s + -C_gr * s = 0 by ring,
          Real.exp_zero, one_mul]
      linarith
    have hu1_le_T : u₁ s ^ 2 ≤ Real.exp (C_gr * T) * (u₁ 0 ^ 2 + 1) := by
      have hexp_le : Real.exp (C_gr * s) ≤ Real.exp (C_gr * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.le.trans ht₁_mem.2) hC_gr_nonneg)
      have hprod : Real.exp (C_gr * s) * (u₁ 0 ^ 2 + 1) ≤
          Real.exp (C_gr * T) * (u₁ 0 ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
      linarith
    have habs_u1 : |u₁ s| ≤ R_u := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hu1_le_T
    have hneg : -R_u ≤ u₁ s := (abs_le.mp habs_u1).1
    have hpos1 : 0 < y s 1 := mem_strictPosOrthant_iff.mp (hico_pos s ⟨hs.1.le, hs.2⟩) 1
    simpa [u₁, Real.exp_log hpos1] using Real.exp_le_exp.mpr hneg
  rcases hex_zero with ⟨i_bad, hi_bad⟩
  have htend : Filter.Tendsto (fun s ↦ y s i_bad) (𝓝[Set.Ioo 0 t₁] t₁) (𝓝 (y t₁ i_bad)) := by
    have hsub : Set.Ioo 0 t₁ ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₁_mem.2⟩
    exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i_bad).continuousAt.comp_continuousWithinAt
      (hy_cont t₁ ht₁_mem)).mono_left (nhdsWithin_mono t₁ hsub)
  have hnb : (𝓝[Set.Ioo 0 t₁] t₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₁_pos.ne]
    exact ⟨ht₁_pos.le, le_rfl⟩
  fin_cases i_bad
  · have hy0_pos : 0 < y₀ 0 := mem_strictPosOrthant_iff.mp hy₀ 0
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_nhdsWithin_of_forall (s := Set.Ioo 0 t₁) fun s hs ↦ hy0_lower s ⟨hs.1.le, hs.2⟩)
    linarith
  · have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_nhdsWithin_of_forall (s := Set.Ioo 0 t₁) fun s hs ↦ hy1_lower s hs)
    have hexp_pos : 0 < Real.exp (-R_u) := Real.exp_pos _
    linarith

/-- Smooth exact solution `y(t) = (exp t, exp (t^2))` of `y' = sqrtDriftField y` on `[0, 1]`. -/
noncomputable def sqrtDriftExactSol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp t, Real.exp (t ^ 2)]

theorem sqrtDriftExactSol_def (t : ℝ) :
    sqrtDriftExactSol t = WithLp.toLp 2 ![Real.exp t, Real.exp (t ^ 2)] := by rfl

@[simp, grind =]
theorem sqrtDriftExactSol_apply_zero (t : ℝ) : sqrtDriftExactSol t 0 = Real.exp t := by rfl

@[simp, grind =]
theorem sqrtDriftExactSol_apply_one (t : ℝ) : sqrtDriftExactSol t 1 = Real.exp (t ^ 2) := by rfl

theorem sqrtDriftExactSol_mem_strictPosOrthant (t : ℝ) :
    sqrtDriftExactSol t ∈ strictPosOrthant 2 := by
  rw [mem_strictPosOrthant_iff]
  intro i
  fin_cases i
  · exact Real.exp_pos t
  · exact Real.exp_pos (t ^ 2)

theorem isODESolutionOn_sqrtDriftExactSol :
    IsODESolutionOn sqrtDriftField sqrtDriftExactSol 1 := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt sqrtDriftExactSol (sqrtDriftField (sqrtDriftExactSol t)) t := by
    intro t ht
    have h0 : HasDerivAt (fun s : ℝ ↦ sqrtDriftExactSol s 0)
        (sqrtDriftField (sqrtDriftExactSol t) 0) t := by
      simpa using Real.hasDerivAt_exp t
    have h1 : HasDerivAt (fun s : ℝ ↦ sqrtDriftExactSol s 1)
        (sqrtDriftField (sqrtDriftExactSol t) 1) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id t).fun_pow 2
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2)) (Real.exp (t ^ 2) * (2 * t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (t ^ 2)).comp t hsq
      refine hexp.congr_deriv ?_
      have hge : (1 / 4 : ℝ) ≤ Real.exp t := le_trans (by norm_num) (Real.one_le_exp ht.1)
      rw [sqrtDriftField_apply_one, sqrtDriftExactSol_apply_zero, sqrtDriftExactSol_apply_one,
        max_eq_left hge, Real.log_exp, abs_of_pos (Real.exp_pos (t ^ 2)), Real.log_exp]
      simp
    have hpi : HasFDerivAt (fun s (i : Fin 2) ↦ sqrtDriftExactSol s i)
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.smulRight
          (ContinuousLinearMap.id ℝ ℝ) (sqrtDriftField (sqrtDriftExactSol t) i)) t :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact h0.hasFDerivAt
        · exact h1.hasFDerivAt
    have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp t hpi
    have heq_f : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        fun s (i : Fin 2) ↦ sqrtDriftExactSol s i) = sqrtDriftExactSol := by
      ext s i; rfl
    have hd := hcomp.hasDerivAt
    rw [heq_f] at hd
    exact hd.congr_deriv (by ext i; simp)
  rw [isODESolutionOn_iff]
  refine ⟨?_, fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩
  have hpi : Continuous (fun s : ℝ ↦ fun i : Fin 2 ↦ sqrtDriftExactSol s i) :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_exp
      · exact Real.continuous_exp.comp (continuous_pow 2)
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi).continuousOn

/-- Compact domain box `Ω = [1/2, 4]²` enclosing `sqrtDriftExactSol` on `[0, 1]`. -/
def sqrtDriftBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ i : Fin 2, (1 / 2 : ℝ) ≤ z i ∧ z i ≤ 4}

theorem sqrtDriftBox_def :
    sqrtDriftBox = {z : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, (1 / 2 : ℝ) ≤ z i ∧ z i ≤ 4} :=
  by rfl

@[simp, grind =]
theorem mem_sqrtDriftBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ sqrtDriftBox ↔ ∀ i : Fin 2, (1 / 2 : ℝ) ≤ y i ∧ y i ≤ 4 := by rfl

theorem isCompact_sqrtDriftBox : IsCompact sqrtDriftBox := by
  have heq : sqrtDriftBox =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (1 / 2 : ℝ) 4) := by
    ext z
    constructor
    · intro hz
      exact ⟨EuclideanSpace.equiv (Fin 2) ℝ z, fun i _ ↦ (mem_sqrtDriftBox_iff.mp hz) i, by simp⟩
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

theorem sqrtDriftBox_subset_strictPosOrthant : sqrtDriftBox ⊆ strictPosOrthant 2 := by
  intro _ hy
  rw [mem_strictPosOrthant_iff]
  intro i
  linarith [(mem_sqrtDriftBox_iff.mp hy i).1]

theorem trajCoordBox_sqrtDriftExactSol_subset_interior :
    trajCoordBox sqrtDriftExactSol 1 ⊆ interior sqrtDriftBox := by
  have hcont := (isODESolutionOn_iff.mp isODESolutionOn_sqrtDriftExactSol).1
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hmin_ge : 1 ≤ trajMin sqrtDriftExactSol 1 := by
    obtain ⟨i, t, ht, hval⟩ := by
      have hne : (⋃ i : Fin 2, (fun s ↦ |sqrtDriftExactSol s i|) '' Set.Icc 0 1).Nonempty :=
        ⟨|sqrtDriftExactSol 0 0|, Set.mem_iUnion.mpr ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩⟩
      have hkc : IsCompact (⋃ i : Fin 2, (fun s ↦ |sqrtDriftExactSol s i|) '' Set.Icc 0 1) :=
        isCompact_iUnion fun j ↦ isCompact_Icc.image_of_continuousOn
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hcont).abs
      have hm := hkc.sInf_mem hne
      rwa [← trajMin_def, Set.mem_iUnion] at hm
    dsimp only at hval
    rw [← hval]
    fin_cases i
    · change 1 ≤ |sqrtDriftExactSol t 0|
      rw [sqrtDriftExactSol_apply_zero, abs_of_pos (Real.exp_pos t)]
      exact Real.one_le_exp ht.1
    · change 1 ≤ |sqrtDriftExactSol t 1|
      rw [sqrtDriftExactSol_apply_one, abs_of_pos (Real.exp_pos (t ^ 2))]
      exact Real.one_le_exp (sq_nonneg t)
  have hmax_le : trajMax sqrtDriftExactSol 1 ≤ 3 := by
    obtain ⟨i, t, ht, hval⟩ := by
      have hne : (⋃ i : Fin 2, (fun s ↦ |sqrtDriftExactSol s i|) '' Set.Icc 0 1).Nonempty :=
        ⟨|sqrtDriftExactSol 0 0|, Set.mem_iUnion.mpr ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩⟩
      have hkc : IsCompact (⋃ i : Fin 2, (fun s ↦ |sqrtDriftExactSol s i|) '' Set.Icc 0 1) :=
        isCompact_iUnion fun j ↦ isCompact_Icc.image_of_continuousOn
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp_continuousOn hcont).abs
      have hm := hkc.sSup_mem hne
      rwa [← trajMax_def, Set.mem_iUnion] at hm
    dsimp only at hval
    rw [← hval]
    fin_cases i
    · change |sqrtDriftExactSol t 0| ≤ 3
      rw [sqrtDriftExactSol_apply_zero, abs_of_pos (Real.exp_pos t)]
      exact (Real.exp_le_exp.mpr ht.2).trans hexp3.le
    · change |sqrtDriftExactSol t 1| ≤ 3
      rw [sqrtDriftExactSol_apply_one, abs_of_pos (Real.exp_pos (t ^ 2))]
      exact (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])).trans hexp3.le
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | ∀ i : Fin 2, (1 / 2 : ℝ) < z i ∧ z i < 4}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin 2, {z : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) < z i ∧ z i < 4} :=
      by ext z; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)).inter
        (isOpen_lt (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i) continuous_const)
  have hU_sub : U ⊆ sqrtDriftBox := fun z hz i ↦ ⟨(hz i).1.le, (hz i).2.le⟩
  intro z hz
  refine interior_maximal hU_sub hU_open fun i ↦ ?_
  rcases (mem_trajCoordBox_iff.mp hz) i with ⟨hz1, hz2⟩
  exact ⟨by linarith, by linarith⟩

/-- For every admissible `IsSPIDeCNodes τ` and every `N_t ≥ 6` (`h = 1 / N_t`), the zero-sweep
SPIDeC iterate on `sqrtDriftField` starting from `sqrtDriftExactSol 0 = (1, 1)` leaves
`sqrtDriftBox = [1/2, 4]²` at step `N_t`. -/
theorem sqrtDriftField_spidecTrajectory_not_mem {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : IsSPIDeCNodes τ) {Nt : ℕ} (hNt : 6 ≤ Nt) :
    spidecTrajectory sqrtDriftField τ (1 / (Nt : ℝ)) 0 (sqrtDriftExactSol 0) Nt ∉
      sqrtDriftBox := by
  have hNt_pos : (0 : ℝ) < Nt := by positivity
  let h : ℝ := 1 / (Nt : ℝ)
  have hh_pos : 0 < h := by positivity
  have hτM : τ (Fin.last M) = 1 := (isSPIDeCNodes_iff.mp hτ).2.2
  let Yn : ℕ → EuclideanSpace ℝ (Fin 2) :=
    spidecTrajectory sqrtDriftField τ h 0 (sqrtDriftExactSol 0)
  have hYn_pos : ∀ n : ℕ, Yn n ∈ strictPosOrthant 2 :=
    spidecTrajectory_mem_strictPosOrthant sqrtDriftField τ h 0
      (sqrtDriftExactSol_mem_strictPosOrthant 0)
  let u₀ : ℕ → ℝ := fun n ↦ Real.log (Yn n 0)
  let u₁ : ℕ → ℝ := fun n ↦ Real.log (Yn n 1)
  let err : ℕ → ℝ := fun n ↦ ((n : ℝ) * h) ^ 2 - u₁ n
  have hu₀_eq : ∀ n : ℕ, u₀ n = (n : ℝ) * h := fun n ↦ by
    induction n with
    | zero => simp [u₀, Yn]
    | succ n ih =>
      have hy0_pos : 0 < Yn n 0 := mem_strictPosOrthant_iff.mp (hYn_pos n) 0
      have hstep : Yn (n + 1) 0 = Yn n 0 * Real.exp h := by
        dsimp [Yn]
        rw [spidecTrajectory_succ, spidecStep_apply, spidecStage_zero, spidecPredictor_apply,
          hτM, mul_one, growthRate_apply, sqrtDriftField_apply_zero, div_self hy0_pos.ne',
          mul_one]
      dsimp only [u₀] at ih ⊢
      rw [hstep, Real.log_mul hy0_pos.ne' (Real.exp_ne_zero h), Real.log_exp, ih]
      push_cast
      ring
  have herr_rec : ∀ n : ℕ, err (n + 1) = err n + h ^ 2 + 20 * h * Real.sqrt |err n| := fun n ↦ by
    have hy0_ge1 : (1 : ℝ) ≤ Yn n 0 := by
      have hpos0 : 0 < Yn n 0 := mem_strictPosOrthant_iff.mp (hYn_pos n) 0
      have hlu0 : Real.log (Yn n 0) = (n : ℝ) * h := hu₀_eq n
      rw [← Real.exp_log hpos0]
      exact Real.one_le_exp (by rw [hlu0]; positivity)
    have hmax_eq : max (Yn n 0) (1 / 4) = Yn n 0 := max_eq_left (by linarith)
    have hy1_pos : 0 < Yn n 1 := mem_strictPosOrthant_iff.mp (hYn_pos n) 1
    have hstep1 : Yn (n + 1) 1 = Yn n 1 * Real.exp
        (h * (2 * ((n : ℝ) * h) - 20 * Real.sqrt |err n|)) := by
      dsimp [Yn]
      rw [spidecTrajectory_succ, spidecStep_apply, spidecStage_zero, spidecPredictor_apply,
        hτM, mul_one, growthRate_apply, sqrtDriftField_apply_one,
        mul_div_cancel_left₀ _ hy1_pos.ne', hmax_eq, abs_of_pos hy1_pos]
      have hlu0 : Real.log (Yn n 0) = (n : ℝ) * h := hu₀_eq n
      rw [hlu0]
      have herr_eq : Real.log (Yn n 1) - ((n : ℝ) * h) ^ 2 = -err n := by
        dsimp [err, u₁]
        ring
      rw [herr_eq, abs_neg]
    have hu1_succ : u₁ (n + 1) = u₁ n + 2 * (n : ℝ) * h ^ 2 - 20 * h * Real.sqrt |err n| := by
      dsimp [u₁]
      rw [hstep1, Real.log_mul hy1_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
      ring
    dsimp [err]
    rw [hu1_succ]
    push_cast
    ring
  have herr_nonneg : ∀ n : ℕ, 0 ≤ err n := fun n ↦ by
    induction n with
    | zero => simp [err, u₁, Yn]
    | succ n ih =>
      rw [herr_rec n]
      positivity
  have herr_0 : err 0 = 0 := by simp [err, u₁, Yn]
  have herr_1 : err 1 = h ^ 2 := by
    rw [herr_rec 0, herr_0]
    simp
  have herr_2 : err 2 = 22 * h ^ 2 := by
    rw [herr_rec 1, herr_1, abs_of_nonneg (sq_nonneg h), Real.sqrt_sq hh_pos.le]
    ring
  have herr_3_ge : (10 * h) ^ 2 ≤ err 3 := by
    rw [herr_rec 2, herr_2, abs_of_nonneg (by positivity)]
    have hsqrt_22 : 4 < Real.sqrt 22 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq_eq : Real.sqrt (22 * h ^ 2) = Real.sqrt 22 * h := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hh_pos.le]
    rw [hsq_eq]
    nlinarith [sq_nonneg h]
  have herr_lower : ∀ n : ℕ, 3 ≤ n → (5 * (n : ℝ) - 5) * h ≤ Real.sqrt (err n) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      have hbase : (5 * ((3 : ℕ) : ℝ) - 5) * h = 10 * h := by norm_num
      rw [hbase]
      exact Real.le_sqrt_of_sq_le herr_3_ge
    | succ k hk ih =>
      have hk3 : (10 : ℝ) * h ≤ (5 * (k : ℝ) - 5) * h := by
        have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hsq_step : (Real.sqrt (err k) + 5 * h) ^ 2 ≤ err (k + 1) := by
        rw [herr_rec k, abs_of_nonneg (herr_nonneg k)]
        nlinarith [Real.sq_sqrt (herr_nonneg k)]
      have hsqrt_succ : Real.sqrt (err k) + 5 * h ≤ Real.sqrt (err (k + 1)) :=
        Real.le_sqrt_of_sq_le hsq_step
      push_cast
      linarith
  have hNt_3 : 3 ≤ Nt := by omega
  have hsqrt_Nt : (4 : ℝ) < Real.sqrt (err Nt) := by
    have h1 := herr_lower Nt hNt_3
    have hNt6 : (6 : ℝ) ≤ Nt := by exact_mod_cast hNt
    have h4 : (4 : ℝ) < (5 * (Nt : ℝ) - 5) * h := by
      dsimp [h]
      field_simp [hNt_pos.ne']
      linarith
    linarith
  have herr_Nt_gt16 : 16 < err Nt := by
    have hpos : 0 ≤ err Nt := herr_nonneg Nt
    have hsq := mul_self_lt_mul_self (by norm_num) hsqrt_Nt
    rw [Real.mul_self_sqrt hpos] at hsq
    linarith
  have hNh1 : (Nt : ℝ) * h = 1 := by
    dsimp [h]
    field_simp [hNt_pos.ne']
  have hu1_lt : u₁ Nt < -15 := by
    dsimp only [err] at herr_Nt_gt16
    rw [hNh1, one_pow] at herr_Nt_gt16
    linarith
  have hexp_lt : Real.exp (u₁ Nt) < 1 / 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith)
    have hexp_mono : Real.exp (u₁ Nt) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    exact hexp_mono.trans_lt hexp_neg1
  intro hmem
  have hpos1 : 0 < Yn Nt 1 := mem_strictPosOrthant_iff.mp (hYn_pos Nt) 1
  have hy1_eq : Yn Nt 1 = Real.exp (u₁ Nt) := (Real.exp_log hpos1).symm
  have hlower := (mem_sqrtDriftBox_iff.mp hmem 1).1
  change (1 / 2 : ℝ) ≤ Yn Nt 1 at hlower
  linarith

/-- Disproof of the `C⁰(Ω)` grid-step invariant-set claim (`\label{lem:SPIDeC_invariant_set}`,
`Preprint.tex:650-682`). -/
theorem not_spidec_invariant_set_grid_of_continuousOn :
    ¬ (∀ {N M : ℕ} {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
        {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
        {Ω : Set (EuclideanSpace ℝ (Fin N))} (Nk : ℕ),
        0 < T → IsPositiveInvariant f T → IsODESolutionOn f y T → y 0 ∈ strictPosOrthant N →
        IsSPIDeCNodes τ → IsCompact Ω → Ω ⊆ strictPosOrthant N →
        trajCoordBox y T ⊆ interior Ω → ContinuousOn f Ω →
        ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ Nt : ℕ, N₀ ≤ Nt → ∀ n ≤ Nt,
          spidecTrajectory f τ (T / Nt) Nk (y 0) n ∈ Ω ∧
            ∀ k ≤ Nk, ∀ m : Fin (M + 1),
              spidecStage f τ (T / Nt) k (spidecTrajectory f τ (T / Nt) Nk (y 0) n) m ∈ Ω) := by
  intro hclaim
  obtain ⟨N₀, _, hbound⟩ := hclaim (N := 2) (M := 0) (f := sqrtDriftField)
    (τ := Quadrature.radauRightUnitNodes 0) (y := sqrtDriftExactSol) (T := 1) (Ω := sqrtDriftBox)
    0 zero_lt_one (isPositiveInvariant_sqrtDriftField 1) isODESolutionOn_sqrtDriftExactSol
    (sqrtDriftExactSol_mem_strictPosOrthant 0) (isSPIDeCNodes_radauRightUnitNodes 0)
    isCompact_sqrtDriftBox sqrtDriftBox_subset_strictPosOrthant
    trajCoordBox_sqrtDriftExactSol_subset_interior continuous_sqrtDriftField.continuousOn
  let Nt := max N₀ 6
  have hmem := (hbound Nt (le_max_left _ _) Nt le_rfl).1
  exact sqrtDriftField_spidecTrajectory_not_mem (isSPIDeCNodes_radauRightUnitNodes 0)
    (le_max_right N₀ 6) hmem

/-- Disproof of the `C⁰(Ω)` continuous-`h` invariant-set claim (`\label{lem:SPIDeC_invariant_set}`,
`Preprint.tex:650-682`). -/
theorem not_spidec_invariant_set_of_continuousOn :
    ¬ (∀ {N M : ℕ} {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
        {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
        {Ω : Set (EuclideanSpace ℝ (Fin N))} (Nk : ℕ),
        0 < T → IsPositiveInvariant f T → IsODESolutionOn f y T → y 0 ∈ strictPosOrthant N →
        IsSPIDeCNodes τ → IsCompact Ω → Ω ⊆ strictPosOrthant N →
        trajCoordBox y T ⊆ interior Ω → ContinuousOn f Ω →
        ∃ hStar > 0, ∀ h ∈ Set.Ioc 0 hStar, ∀ n : ℕ, (n : ℝ) * h ≤ T →
          spidecTrajectory f τ h Nk (y 0) n ∈ Ω ∧
            ∀ k ≤ Nk, ∀ m : Fin (M + 1),
              spidecStage f τ h k (spidecTrajectory f τ h Nk (y 0) n) m ∈ Ω) := by
  intro hclaim
  obtain ⟨hStar, hhStar, hbound⟩ := hclaim (N := 2) (M := 0) (f := sqrtDriftField)
    (τ := Quadrature.radauRightUnitNodes 0) (y := sqrtDriftExactSol) (T := 1) (Ω := sqrtDriftBox)
    0 zero_lt_one (isPositiveInvariant_sqrtDriftField 1) isODESolutionOn_sqrtDriftExactSol
    (sqrtDriftExactSol_mem_strictPosOrthant 0) (isSPIDeCNodes_radauRightUnitNodes 0)
    isCompact_sqrtDriftBox sqrtDriftBox_subset_strictPosOrthant
    trajCoordBox_sqrtDriftExactSol_subset_interior continuous_sqrtDriftField.continuousOn
  let Nt : ℕ := max (Nat.floor (1 / hStar) + 1) 6
  have hNt6 : 6 ≤ Nt := le_max_right _ _
  have hNt_pos : (0 : ℝ) < Nt := by positivity
  have hNt_gt : 1 / hStar < (Nt : ℝ) := by
    have h1 : 1 / hStar < ((Nat.floor (1 / hStar) + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / hStar)
    have h2 : ((Nat.floor (1 / hStar) + 1 : ℕ) : ℝ) ≤ (Nt : ℝ) := by
      exact_mod_cast le_max_left (Nat.floor (1 / hStar) + 1) 6
    exact h1.trans_le h2
  have hh_mem : 1 / (Nt : ℝ) ∈ Set.Ioc 0 hStar := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hNt_pos]
    have h1 : 1 < hStar * (Nt : ℝ) := (div_lt_iff₀' hhStar).mp hNt_gt
    exact h1.le
  have hnh : (Nt : ℝ) * (1 / (Nt : ℝ)) ≤ 1 := by
    rw [mul_one_div_cancel hNt_pos.ne']
  exact sqrtDriftField_spidecTrajectory_not_mem (isSPIDeCNodes_radauRightUnitNodes 0) hNt6
    (hbound (1 / (Nt : ℝ)) hh_mem Nt hnh).1

end Papers.arxiv_2606_29523
