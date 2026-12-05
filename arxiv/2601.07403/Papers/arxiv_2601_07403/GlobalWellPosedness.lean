module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2601_07403.PositivityClamp

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Non-Negative Existence and Uniqueness (`arXiv:2601.07403`, Section 3)

This module proves global non-negative existence, uniqueness on finite intervals `[0, T]`, and
the canonical `ODE.IsGlobalForwardODESol` formulation on `admissibleSet` for the 14-compartment
host–vector dengue ODE `vectorField p`.

## Main declarations

- `Papers.arxiv_2601_07403.exists_nonneg_global_solution`: global existence and admissibility on
  $[0, \infty)$ for every initial state satisfying `IsAdmissibleState`.
- `Papers.arxiv_2601_07403.exists_globalForwardODESol`: existence of an
  `ODE.IsGlobalForwardODESol (vectorField p) admissibleSet x₀ γ`.
- `Papers.arxiv_2601_07403.eq_on_nonneg_of_hasDerivAt`: uniqueness of admissible solutions on
  `[0, T]`.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section `\label{Sec:Prelim}`
(lines 426–436).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology
open scoped NNReal

private lemma eq_of_hasDerivAt_zero_on_Icc {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s) :
    g t = g 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
  have hgt : (g t - g 0) / (t - 0) = 0 := hc.symm
  rw [div_eq_zero_iff] at hgt
  rcases hgt with hnum | hden
  · linarith
  · linarith

private lemma norm_sub_le_of_ode_pert {v : DengueState → DengueState} {K : ℝ≥0}
    (hv : LipschitzWith K v) (ε : ℝ) (oneVec : DengueState)
    (x₀ : DengueState) (t : ℝ) (ht : 0 ≤ t) :
    ‖ODE.globalSolution (fun z ↦ v z + ε • oneVec) (hv.add (LipschitzWith.const _))
        (x₀ + ε • oneVec) t -
      ODE.globalSolution v hv x₀ t‖ ^ 2 ≤
      (‖ε • oneVec‖ ^ 2 + ‖ε • oneVec‖ ^ 2 / (2 * (K : ℝ) + 1)) *
        Real.exp ((2 * (K : ℝ) + 1) * t) := by
  let vε : DengueState → DengueState := fun z ↦ v z + ε • oneVec
  let hvε : LipschitzWith (K + 0) vε := hv.add (LipschitzWith.const _)
  let γ := ODE.globalSolution v hv x₀
  let γε := ODE.globalSolution vε hvε (x₀ + ε • oneVec)
  let c : ℝ := ‖ε • oneVec‖ ^ 2
  let a : ℝ := 2 * (K : ℝ) + 1
  have ha : 0 < a := by positivity
  let f : ℝ → ℝ := fun s ↦ ‖γε s - γ s‖ ^ 2 + c / a
  have hf_diff : ∀ s, HasDerivAt (fun r ↦ ‖γε r - γ r‖ ^ 2)
      (2 * inner ℝ (γε s - γ s) (vε (γε s) - v (γ s))) s := fun s ↦ by
    have hd : HasDerivAt (fun r ↦ γε r - γ r) (vε (γε s) - v (γ s)) s :=
      (ODE.hasDerivAt_globalSolution vε hvε (x₀ + ε • oneVec) s).sub
        (ODE.hasDerivAt_globalSolution v hv x₀ s)
    exact hd.norm_sq
  have hf' : ∀ s ∈ Ioo 0 t, HasDerivAt f (2 * inner ℝ (γε s - γ s) (vε (γε s) - v (γ s))) s :=
    fun s _ ↦ (hf_diff s).add_const (c / a)
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    refine (((ODE.continuous_globalSolution_apply vε hvε _).sub
      (ODE.continuous_globalSolution_apply v hv x₀)).norm.pow 2).add continuous_const
      |>.continuousOn
  have hineq : ∀ s ∈ Ioo 0 t, 2 * inner ℝ (γε s - γ s) (vε (γε s) - v (γ s)) ≤ a * f s := by
    intro s _
    have hsplit : vε (γε s) - v (γ s) = (v (γε s) - v (γ s)) + ε • oneVec := by
      simp [vε, sub_add_eq_add_sub, add_sub_assoc]
    have hLip : ‖v (γε s) - v (γ s)‖ ≤ K * ‖γε s - γ s‖ := by
      simpa [dist_eq_norm] using hv.dist_le_mul (γε s) (γ s)
    have hcs1 : inner ℝ (γε s - γ s) (v (γε s) - v (γ s)) ≤ K * ‖γε s - γ s‖ ^ 2 := by
      calc inner ℝ (γε s - γ s) (v (γε s) - v (γ s))
          ≤ ‖γε s - γ s‖ * ‖v (γε s) - v (γ s)‖ := real_inner_le_norm _ _
        _ ≤ ‖γε s - γ s‖ * (K * ‖γε s - γ s‖) :=
            mul_le_mul_of_nonneg_left hLip (norm_nonneg _)
        _ = K * ‖γε s - γ s‖ ^ 2 := by ring
    have hcs2 : 2 * inner ℝ (γε s - γ s) (ε • oneVec) ≤ ‖γε s - γ s‖ ^ 2 + c := by
      have h1 : inner ℝ (γε s - γ s) (ε • oneVec) ≤ ‖γε s - γ s‖ * ‖ε • oneVec‖ :=
        real_inner_le_norm _ _
      nlinarith [sq_nonneg (‖γε s - γ s‖ - ‖ε • oneVec‖)]
    rw [hsplit, inner_add_right]
    have ha_mul : a * (c / a) = c := mul_div_cancel₀ c ha.ne'
    calc 2 * (inner ℝ (γε s - γ s) (v (γε s) - v (γ s)) + inner ℝ (γε s - γ s) (ε • oneVec))
        ≤ 2 * (K * ‖γε s - γ s‖ ^ 2) + (‖γε s - γ s‖ ^ 2 + c) := by linarith
      _ = a * ‖γε s - γ s‖ ^ 2 + c := by simp [a]; ring
      _ = a * f s := by simp only [f, mul_add, ha_mul]
  have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hf_cont continuousOn_const
    intervalIntegrable_const hf' hineq
  have hf0 : f 0 = ‖ε • oneVec‖ ^ 2 + c / a := by
    simp [f, γε, γ, ODE.globalSolution_zero]
  have hint : ∫ _ in (0 : ℝ)..t, a = a * t := by simp; ring
  rw [hf0, hint] at hgron
  have hle : ‖γε t - γ t‖ ^ 2 ≤ f t := le_add_of_nonneg_right (by positivity)
  exact hle.trans hgron

private lemma clamped_pert_pos {p : ModelParams} {mN mM R : ℝ}
    (hmN : 0 < mN) (hmM : 0 < mM) {K : ℝ≥0}
    (hv : LipschitzWith K (clampedField p mN mM R)) {x₀ : DengueState}
    (hx₀ : IsNonnegState x₀) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∀ t ∈ Icc 0 T, ∀ i : Fin 14,
      0 < ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • ofPi (fun _ ↦ 1))
        (hv.add (LipschitzWith.const _)) (x₀ + ε • ofPi (fun _ ↦ 1)) t i := by
  let oneVec : DengueState := ofPi (fun _ ↦ 1)
  let vε : DengueState → DengueState := fun z ↦ clampedField p mN mM R z + ε • oneVec
  let hvε : LipschitzWith (K + 0) vε := hv.add (LipschitzWith.const _)
  let γε := ODE.globalSolution vε hvε (x₀ + ε • oneVec)
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, i₁, hi₁⟩ := hnot
  let S : Set ℝ := {t ∈ Icc 0 T | ∃ i : Fin 14, γε t i ≤ 0}
  have hSne : S.Nonempty := ⟨t₁, ht₁, i₁, hi₁⟩
  have hSclosed : IsClosed S := by
    have hIcc : IsClosed (Icc (0 : ℝ) T) := isClosed_Icc
    have hUnion : IsClosed (⋃ i : Fin 14, {t : ℝ | γε t i ≤ 0}) := isClosed_iUnion_of_finite
      fun i ↦ isClosed_le
        ((lipschitzWith_coord i).continuous.comp (ODE.continuous_globalSolution_apply vε hvε _))
        continuous_const
    convert hIcc.inter hUnion
    ext t
    simp [S]
  have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := ht₀_mem.2
    have h0j : γε 0 j = x₀ j + ε := by
      simp [γε, ODE.globalSolution_zero, oneVec]
    rw [h0, h0j] at hj
    linarith [hx₀ j]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm ht₀_ne)
  have hpos_before : ∀ s ∈ Ico 0 t₀, ∀ j : Fin 14, 0 < γε s j := by
    intro s hs j
    by_contra hle
    push Not at hle
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, j, hle⟩
    exact (csInf_le hSbdd hsS).not_gt hs.2
  have hnonneg_t₀ : IsNonnegState (γε t₀) := by
    intro j
    have hcont : Continuous fun s ↦ γε s j :=
      (lipschitzWith_coord j).continuous.comp (ODE.continuous_globalSolution_apply vε hvε _)
    have htend : Tendsto (fun s ↦ γε s j) (𝓝[<] t₀) (𝓝 (γε t₀ j)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] t₀, 0 ≤ γε s j := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      exact (hpos_before s ⟨hs.1.le, hs.2⟩ j).le
    exact ge_of_tendsto htend hev
  obtain ⟨i, hi_le⟩ := ht₀_mem.2
  have hi_eq : γε t₀ i = 0 := le_antisymm hi_le (hnonneg_t₀ i)
  have hderiv : HasDerivAt (fun s ↦ γε s i) (vε (γε t₀) i) t₀ := by
    dsimp only [γε]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀
      (ODE.hasDerivAt_globalSolution vε hvε (x₀ + ε • oneVec) t₀)
  have hderiv_pos : 0 < vε (γε t₀) i := by
    have hcl := clampedField_nonneg_at_zero (p := p) (R := R) hmN hmM hnonneg_t₀ hi_eq
    have hvεi : vε (γε t₀) i = clampedField p mN mM R (γε t₀) i + ε := by
      simp [vε, oneVec]
    linarith
  have hslope : Tendsto (slope (fun s ↦ γε s i) t₀) (𝓝[<] t₀) (𝓝 (vε (γε t₀) i)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsLT_le_nhdsNE t₀)
  have hev_pos : ∀ᶠ s in 𝓝[<] t₀, 0 < slope (fun s ↦ γε s i) t₀ s :=
    hslope.eventually (Ioi_mem_nhds hderiv_pos)
  obtain ⟨s, hs_pos, hs_Ioo⟩ := (hev_pos.and (Ioo_mem_nhdsLT ht₀_pos)).exists
  have hs_lt : s < t₀ := hs_Ioo.2
  have hs_mem : s ∈ Ico 0 t₀ := ⟨hs_Ioo.1.le, hs_lt⟩
  have hgs_pos : 0 < γε s i := hpos_before s hs_mem i
  have hslope_neg : slope (fun s ↦ γε s i) t₀ s < 0 := by
    rw [slope_def_field, hi_eq, sub_zero]
    exact div_neg_of_pos_of_neg hgs_pos (sub_neg.2 hs_lt)
  exact hslope_neg.not_gt hs_pos

private lemma clamped_sol_nonneg {p : ModelParams} {mN mM R : ℝ}
    (hmN : 0 < mN) (hmM : 0 < mM) {K : ℝ≥0}
    (hv : LipschitzWith K (clampedField p mN mM R)) {x₀ : DengueState}
    (hx₀ : IsNonnegState x₀) (t : ℝ) (ht : 0 ≤ t) :
    IsNonnegState (ODE.globalSolution (clampedField p mN mM R) hv x₀ t) := by
  intro i
  let oneVec : DengueState := ofPi (fun _ ↦ 1)
  let γ := ODE.globalSolution (clampedField p mN mM R) hv x₀
  by_contra hneg
  push Not at hneg
  let δ : ℝ := -(γ t i)
  have hδ : 0 < δ := neg_pos.2 hneg
  let C : ℝ := (‖oneVec‖ ^ 2 + ‖oneVec‖ ^ 2 / (2 * (K : ℝ) + 1)) *
    Real.exp ((2 * (K : ℝ) + 1) * t)
  have hC : 0 ≤ C := by positivity
  obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 * C < δ ^ 2 := by
    refine ⟨min 1 (δ / (2 * Real.sqrt (C + 1))), by positivity, ?_⟩
    have hle : min 1 (δ / (2 * Real.sqrt (C + 1))) ≤ δ / (2 * Real.sqrt (C + 1)) := min_le_right _ _
    have hsq : (min 1 (δ / (2 * Real.sqrt (C + 1)))) ^ 2 ≤
        δ ^ 2 / (4 * (C + 1)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hle 2
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    calc (min 1 (δ / (2 * Real.sqrt (C + 1)))) ^ 2 * C
        ≤ (δ ^ 2 / (4 * (C + 1))) * C := mul_le_mul_of_nonneg_right hsq hC
      _ < δ ^ 2 := by
          have hpos4 : 0 < 4 * (C + 1) := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos4]
          nlinarith [sq_pos_of_pos hδ]
  have hpert := clamped_pert_pos hmN hmM hv hx₀ hε_pos t t (right_mem_Icc.2 ht) i
  have hdist := norm_sub_le_of_ode_pert hv ε oneVec x₀ t ht
  have hnorm_smul : ‖ε • oneVec‖ ^ 2 = ε ^ 2 * ‖oneVec‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow]
  have hbound : ‖ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • oneVec)
      (hv.add (LipschitzWith.const _)) (x₀ + ε • oneVec) t - γ t‖ ^ 2 ≤ ε ^ 2 * C := by
    refine hdist.trans_eq ?_
    simp only [C, hnorm_smul]
    ring
  have hcoord := abs_coord_le_norm
    (ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • oneVec)
      (hv.add (LipschitzWith.const _)) (x₀ + ε • oneVec) t - γ t) i
  have hcoord_sq : (ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • oneVec)
      (hv.add (LipschitzWith.const _)) (x₀ + ε • oneVec) t i - γ t i) ^ 2 ≤ ε ^ 2 * C := by
    have hsq1 : |ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • oneVec)
        (hv.add (LipschitzWith.const _)) (x₀ + ε • oneVec) t i - γ t i| ^ 2 ≤
        ‖ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • oneVec)
          (hv.add (LipschitzWith.const _)) (x₀ + ε • oneVec) t - γ t‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [PiLp.sub_apply] using hcoord) 2
    rw [sq_abs] at hsq1
    exact hsq1.trans hbound
  have hdiff : δ < ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • oneVec)
      (hv.add (LipschitzWith.const _)) (x₀ + ε • oneVec) t i - γ t i := by
    simp only [δ]; linarith
  have hdiff_sq : δ ^ 2 < (ODE.globalSolution (fun z ↦ clampedField p mN mM R z + ε • oneVec)
      (hv.add (LipschitzWith.const _)) (x₀ + ε • oneVec) t i - γ t i) ^ 2 :=
    sq_lt_sq' (by linarith) hdiff
  linarith

/-- **Existence and positivity of global solutions (`Sec:Prelim`)**:
For every initial state `x₀` with non-negative compartments and `0 < humanPop x₀`,
`0 < vectorPop x₀`, there exists a solution `γ : ℝ → DengueState` on `[0, ∞)` with `γ 0 = x₀`,
`HasDerivAt γ (vectorField p (γ t)) t` for all `t ≥ 0`, and `IsAdmissibleState (γ t)` for all
`t ≥ 0`. -/
theorem exists_nonneg_global_solution (p : ModelParams) {x₀ : DengueState}
    (hx₀ : IsAdmissibleState x₀) :
    ∃ γ : ℝ → DengueState, γ 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt γ (vectorField p (γ t)) t) ∧
      (∀ t ≥ 0, IsAdmissibleState (γ t)) := by
  let mN : ℝ := min (humanPop x₀) (p.ΛN / (p.μ + p.δ))
  let mM : ℝ := min (vectorPop x₀) (p.ΛM / p.κ)
  let R : ℝ := max (max (humanPop x₀) (p.ΛN / p.μ)) (max (vectorPop x₀) (p.ΛM / p.κ)) + 1
  have hmN : 0 < mN :=
    lt_min hx₀.2.1 (div_pos p.ΛN_pos (add_pos_of_pos_of_nonneg p.μ_pos p.δ_nonneg))
  have hmM : 0 < mM := lt_min hx₀.2.2 (div_pos p.ΛM_pos p.κ_pos)
  have hR : 0 ≤ R := by
    have h0 : 0 ≤ max (humanPop x₀) (p.ΛN / p.μ) := le_max_of_le_left hx₀.2.1.le
    linarith [le_max_left (max (humanPop x₀) (p.ΛN / p.μ)) (max (vectorPop x₀) (p.ΛM / p.κ))]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedField p hmN hmM hR
  let γ := ODE.globalSolution (clampedField p mN mM R) hK x₀
  have hnn : ∀ t ≥ 0, IsNonnegState (γ t) := fun t ht ↦
    clamped_sol_nonneg hmN hmM hK hx₀.1 t ht
  have hM_eq : ∀ t ≥ 0,
      vectorPop (γ t) = p.ΛM / p.κ + (vectorPop x₀ - p.ΛM / p.κ) * Real.exp (-p.κ * t) := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ (vectorPop (γ s) - p.ΛM / p.κ) * Real.exp (p.κ * s)
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      have hc : Continuous (fun s ↦ vectorPop (γ s)) :=
        contDiff_vectorPop.continuous.comp (ODE.continuous_globalSolution_apply _ hK x₀)
      exact ((hc.sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s _ ↦ by
      have hds := ODE.hasDerivAt_globalSolution (clampedField p mN mM R) hK x₀ s
      have hc : ∀ j : Fin 14, HasDerivAt (fun r ↦ γ r j) (clampedField p mN mM R (γ s) j) s :=
        fun j ↦ by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hds
      have hM : HasDerivAt (fun r ↦ vectorPop (γ r)) (p.ΛM - p.κ * vectorPop (γ s)) s := by
        have hsum : HasDerivAt (fun r ↦ vectorPop (γ r))
            (vectorPop (clampedField p mN mM R (γ s))) s := by
          simp only [vectorPop_def]
          exact (((hc 10).add (hc 11)).add (hc 12)).add (hc 13)
        simpa only [vectorPop_clampedField] using hsum
      have hexp : HasDerivAt (fun r ↦ Real.exp (p.κ * r)) (p.κ * Real.exp (p.κ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.κ).exp
      convert (hM.sub_const (p.ΛM / p.κ)).mul hexp using 1
      have hκ := p.κ_pos.ne'
      field_simp
      ring
    have hg_eq := eq_of_hasDerivAt_zero_on_Icc ht hg_cont hg_deriv
    simp only [g, γ, ODE.globalSolution_zero, mul_zero, Real.exp_zero, mul_one] at hg_eq
    calc vectorPop (γ t)
        = p.ΛM / p.κ + ((vectorPop (γ t) - p.ΛM / p.κ) * Real.exp (p.κ * t)) *
            Real.exp (-p.κ * t) := by
            rw [mul_assoc, ← Real.exp_add]; simp
      _ = p.ΛM / p.κ + (vectorPop x₀ - p.ΛM / p.κ) * Real.exp (-p.κ * t) := by rw [hg_eq]
  have hM_bounds : ∀ t ≥ 0, mM ≤ vectorPop (γ t) ∧ vectorPop (γ t) ≤ R := by
    intro t ht
    rw [hM_eq t ht]
    have hexp_pos : 0 ≤ Real.exp (-p.κ * t) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-p.κ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [p.κ_pos]
    constructor
    · have ha : mM ≤ vectorPop x₀ := min_le_left _ _
      have hb : mM ≤ p.ΛM / p.κ := min_le_right _ _
      rcases le_total (vectorPop x₀) (p.ΛM / p.κ) with h | h
      · have hneg : vectorPop x₀ - p.ΛM / p.κ ≤ 0 := sub_nonpos.2 h
        have h1 : (vectorPop x₀ - p.ΛM / p.κ) * 1 ≤
            (vectorPop x₀ - p.ΛM / p.κ) * Real.exp (-p.κ * t) :=
          mul_le_mul_of_nonpos_left hexp_le hneg
        linarith
      · have hpos : 0 ≤ vectorPop x₀ - p.ΛM / p.κ := sub_nonneg.2 h
        have h1 : 0 ≤ (vectorPop x₀ - p.ΛM / p.κ) * Real.exp (-p.κ * t) :=
          mul_nonneg hpos hexp_pos
        linarith
    · have ha : vectorPop x₀ ≤ R - 1 := by
        dsimp only [R]
        linarith [le_max_left (vectorPop x₀) (p.ΛM / p.κ),
          le_max_right (max (humanPop x₀) (p.ΛN / p.μ)) (max (vectorPop x₀) (p.ΛM / p.κ))]
      have hb : p.ΛM / p.κ ≤ R - 1 := by
        dsimp only [R]
        linarith [le_max_right (vectorPop x₀) (p.ΛM / p.κ),
          le_max_right (max (humanPop x₀) (p.ΛN / p.μ)) (max (vectorPop x₀) (p.ΛM / p.κ))]
      rcases le_total (vectorPop x₀) (p.ΛM / p.κ) with h | h
      · have hneg : vectorPop x₀ - p.ΛM / p.κ ≤ 0 := sub_nonpos.2 h
        have h1 : (vectorPop x₀ - p.ΛM / p.κ) * Real.exp (-p.κ * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hexp_pos
        linarith
      · have hpos : 0 ≤ vectorPop x₀ - p.ΛM / p.κ := sub_nonneg.2 h
        have h1 : (vectorPop x₀ - p.ΛM / p.κ) * Real.exp (-p.κ * t) ≤
            (vectorPop x₀ - p.ΛM / p.κ) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le hpos
        linarith
  have hM_ge : ∀ t ≥ 0, mM ≤ vectorPop (γ t) := fun t ht ↦ (hM_bounds t ht).1
  have hM_le : ∀ t ≥ 0, vectorPop (γ t) ≤ R := fun t ht ↦ (hM_bounds t ht).2
  have hM_ge' : ∀ t ≥ 0, mM ≤ vectorPop (γ t) := hM_ge
  have hN_bounds : ∀ t ≥ 0, mN ≤ humanPop (γ t) ∧ humanPop (γ t) ≤ R := by
    intro t ht
    have hN_deriv : ∀ s ∈ Icc 0 t, HasDerivAt (fun r ↦ humanPop (γ r))
        (p.ΛN - p.μ * humanPop (γ s) - p.δ * (γ s 7 + γ s 8)) s := fun s _ ↦ by
      have hds := ODE.hasDerivAt_globalSolution (clampedField p mN mM R) hK x₀ s
      have hc : ∀ j : Fin 14, HasDerivAt (fun r ↦ γ r j) (clampedField p mN mM R (γ s) j) s :=
        fun j ↦ by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hds
      have hsum : HasDerivAt (fun r ↦ humanPop (γ r))
          (humanPop (clampedField p mN mM R (γ s))) s := by
        simp only [humanPop_def]
        exact (((((((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)).add (hc 5)).add
          (hc 6)).add (hc 7)).add (hc 8)).add (hc 9)
      simpa only [humanPop_clampedField] using hsum
    have hN_le : humanPop (γ t) ≤
        p.ΛN / p.μ + (humanPop x₀ - p.ΛN / p.μ) * Real.exp (-p.μ * t) := by
      let f : ℝ → ℝ := fun s ↦ humanPop (γ s) - p.ΛN / p.μ
      have hf_cont : ContinuousOn f (Icc 0 t) := fun s hs ↦
        ((hN_deriv s hs).sub_const _).continuousAt.continuousWithinAt
      have hf' : ∀ s ∈ Ioo 0 t, HasDerivAt f
          (p.ΛN - p.μ * humanPop (γ s) - p.δ * (γ s 7 + γ s 8)) s := fun s hs ↦
        (hN_deriv s (Ioo_subset_Icc_self hs)).sub_const _
      have hineq : ∀ s ∈ Ioo 0 t,
          p.ΛN - p.μ * humanPop (γ s) - p.δ * (γ s 7 + γ s 8) ≤ (-p.μ) * f s := fun s hs ↦ by
        have h78 : 0 ≤ γ s 7 + γ s 8 :=
          add_nonneg (hnn s hs.1.le 7) (hnn s hs.1.le 8)
        have hμ := p.μ_pos.ne'
        have hsub : (-p.μ) * f s = p.ΛN - p.μ * humanPop (γ s) := by
          simp only [f]; field_simp; ring
        rw [hsub]
        nlinarith [p.δ_nonneg]
      have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hf_cont continuousOn_const
        intervalIntegrable_const hf' hineq
      have hint : ∫ _ in (0 : ℝ)..t, (-p.μ) = -p.μ * t := by simp; ring
      rw [hint] at hgron
      simp only [f, γ, ODE.globalSolution_zero] at hgron
      linarith
    have hN_ge : p.ΛN / (p.μ + p.δ) +
        (humanPop x₀ - p.ΛN / (p.μ + p.δ)) * Real.exp (-(p.μ + p.δ) * t) ≤ humanPop (γ t) := by
      let f : ℝ → ℝ := fun s ↦ humanPop (γ s) - p.ΛN / (p.μ + p.δ)
      have hf_cont : ContinuousOn f (Icc 0 t) := fun s hs ↦
        ((hN_deriv s hs).sub_const _).continuousAt.continuousWithinAt
      have hf' : ∀ s ∈ Ioo 0 t, HasDerivAt f
          (p.ΛN - p.μ * humanPop (γ s) - p.δ * (γ s 7 + γ s 8)) s := fun s hs ↦
        (hN_deriv s (Ioo_subset_Icc_self hs)).sub_const _
      have hineq : ∀ s ∈ Ioo 0 t,
          0 ≤ (p.ΛN - p.μ * humanPop (γ s) - p.δ * (γ s 7 + γ s 8)) + (p.μ + p.δ) * f s :=
        fun s hs ↦ by
          have hs_nn := hnn s hs.1.le
          have h78_le : γ s 7 + γ s 8 ≤ humanPop (γ s) := by
            simp only [humanPop_def]
            have h0 := hs_nn 0; have h1 := hs_nn 1; have h2 := hs_nn 2; have h3 := hs_nn 3
            have h4 := hs_nn 4; have h5 := hs_nn 5; have h6 := hs_nn 6; have h9 := hs_nn 9
            linarith
          have hμδ : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.μ_pos p.δ_nonneg
          have hsub : (p.μ + p.δ) * f s = (p.μ + p.δ) * humanPop (γ s) - p.ΛN := by
            simp only [f]; field_simp [hμδ.ne']
          rw [hsub]
          nlinarith [p.δ_nonneg]
      have hgron := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hf_cont
        continuousOn_const intervalIntegrable_const hf' hineq
      have hint : -(∫ _ in (0 : ℝ)..t, (p.μ + p.δ)) = -(p.μ + p.δ) * t := by simp; ring
      rw [hint] at hgron
      simp only [f, γ, ODE.globalSolution_zero] at hgron
      linarith
    have hexp1_pos : 0 ≤ Real.exp (-p.μ * t) := (Real.exp_pos _).le
    have hexp1_le' : Real.exp (-p.μ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [p.μ_pos]
    have hexp2_pos : 0 ≤ Real.exp (-(p.μ + p.δ) * t) := (Real.exp_pos _).le
    have hexp2_le : Real.exp (-(p.μ + p.δ) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [p.μ_pos, p.δ_nonneg]
    constructor
    · have ha : mN ≤ humanPop x₀ := min_le_left _ _
      have hb : mN ≤ p.ΛN / (p.μ + p.δ) := min_le_right _ _
      rcases le_total (humanPop x₀) (p.ΛN / (p.μ + p.δ)) with h | h
      · have hneg : humanPop x₀ - p.ΛN / (p.μ + p.δ) ≤ 0 := sub_nonpos.2 h
        have h1 : (humanPop x₀ - p.ΛN / (p.μ + p.δ)) * 1 ≤
            (humanPop x₀ - p.ΛN / (p.μ + p.δ)) * Real.exp (-(p.μ + p.δ) * t) :=
          mul_le_mul_of_nonpos_left hexp2_le hneg
        linarith
      · have hpos : 0 ≤ humanPop x₀ - p.ΛN / (p.μ + p.δ) := sub_nonneg.2 h
        have h1 : 0 ≤ (humanPop x₀ - p.ΛN / (p.μ + p.δ)) * Real.exp (-(p.μ + p.δ) * t) :=
          mul_nonneg hpos hexp2_pos
        linarith
    · have ha : humanPop x₀ ≤ R - 1 := by
        dsimp only [R]
        linarith [le_max_left (humanPop x₀) (p.ΛN / p.μ),
          le_max_left (max (humanPop x₀) (p.ΛN / p.μ)) (max (vectorPop x₀) (p.ΛM / p.κ))]
      have hb : p.ΛN / p.μ ≤ R - 1 := by
        dsimp only [R]
        linarith [le_max_right (humanPop x₀) (p.ΛN / p.μ),
          le_max_left (max (humanPop x₀) (p.ΛN / p.μ)) (max (vectorPop x₀) (p.ΛM / p.κ))]
      rcases le_total (humanPop x₀) (p.ΛN / p.μ) with h | h
      · have hneg : humanPop x₀ - p.ΛN / p.μ ≤ 0 := sub_nonpos.2 h
        have h1 : (humanPop x₀ - p.ΛN / p.μ) * Real.exp (-p.μ * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hexp1_pos
        linarith
      · have hpos : 0 ≤ humanPop x₀ - p.ΛN / p.μ := sub_nonneg.2 h
        have h1 : (humanPop x₀ - p.ΛN / p.μ) * Real.exp (-p.μ * t) ≤
            (humanPop x₀ - p.ΛN / p.μ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1_le' hpos
        linarith
  have hcoord_le : ∀ t ≥ 0, ∀ i : Fin 14, γ t i ≤ R := by
    intro t ht i
    have ht_nn := hnn t ht
    have hN := (hN_bounds t ht).2
    have hM := hM_le t ht
    rw [humanPop_def] at hN
    rw [vectorPop_def] at hM
    fin_cases i <;> dsimp at * <;>
      linarith [ht_nn 0, ht_nn 1, ht_nn 2, ht_nn 3, ht_nn 4, ht_nn 5, ht_nn 6, ht_nn 7,
        ht_nn 8, ht_nn 9, ht_nn 10, ht_nn 11, ht_nn 12, ht_nn 13]
  have heq_field : ∀ t ≥ 0, clampedField p mN mM R (γ t) = vectorField p (γ t) := fun t ht ↦
    clampedField_eq_vectorField (hnn t ht) (hcoord_le t ht) (hN_bounds t ht).1 (hM_ge' t ht)
  refine ⟨γ, ODE.globalSolution_zero _ hK x₀, fun t ht ↦ ?_, fun t ht ↦
    ⟨hnn t ht, lt_of_lt_of_le hmN (hN_bounds t ht).1, lt_of_lt_of_le hmM (hM_ge' t ht)⟩⟩
  rw [← heq_field t ht]
  exact ODE.hasDerivAt_globalSolution (clampedField p mN mM R) hK x₀ t

/-- Canonical `ODE.IsGlobalForwardODESol` existence on `admissibleSet` for every initial state
`x₀ ∈ admissibleSet`. -/
theorem exists_globalForwardODESol (p : ModelParams) {x₀ : DengueState}
    (hx₀ : x₀ ∈ admissibleSet) :
    ∃ γ : ℝ → DengueState, ODE.IsGlobalForwardODESol (vectorField p) admissibleSet x₀ γ := by
  obtain ⟨γ, h0, hderiv, hadm⟩ := exists_nonneg_global_solution p hx₀
  exact ⟨γ, h0, fun t ht ↦ hadm t ht, fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩

/-- **Uniqueness of non-negative solutions on `[0, T]`**: any two non-negative trajectories
solving `vectorField p` on `[0, T]` with the same initial condition and positive total populations
agree everywhere on `[0, T]`. -/
theorem eq_on_nonneg_of_hasDerivAt (p : ModelParams) {T : ℝ} (hT : 0 ≤ T)
    {γ₁ γ₂ : ℝ → DengueState} (h0 : γ₁ 0 = γ₂ 0)
    (hγ₁ : ∀ t ∈ Icc 0 T, HasDerivAt γ₁ (vectorField p (γ₁ t)) t)
    (hγ₂ : ∀ t ∈ Icc 0 T, HasDerivAt γ₂ (vectorField p (γ₂ t)) t)
    (hnn₁ : ∀ t ∈ Icc 0 T, IsAdmissibleState (γ₁ t))
    (hnn₂ : ∀ t ∈ Icc 0 T, IsAdmissibleState (γ₂ t)) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  have hmN₁ : ContinuousOn (fun t ↦ humanPop (γ₁ t)) (Icc 0 T) := fun t ht ↦
    (hasDerivAt_humanPop (hγ₁ t ht)).continuousAt.continuousWithinAt
  have hmM₁ : ContinuousOn (fun t ↦ vectorPop (γ₁ t)) (Icc 0 T) := fun t ht ↦
    (hasDerivAt_vectorPop (hγ₁ t ht)).continuousAt.continuousWithinAt
  have hmN₂ : ContinuousOn (fun t ↦ humanPop (γ₂ t)) (Icc 0 T) := fun t ht ↦
    (hasDerivAt_humanPop (hγ₂ t ht)).continuousAt.continuousWithinAt
  have hmM₂ : ContinuousOn (fun t ↦ vectorPop (γ₂ t)) (Icc 0 T) := fun t ht ↦
    (hasDerivAt_vectorPop (hγ₂ t ht)).continuousAt.continuousWithinAt
  obtain ⟨tN1, htN1, hminN1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hmN₁
  obtain ⟨tM1, htM1, hminM1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hmM₁
  obtain ⟨tN2, htN2, hminN2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hmN₂
  obtain ⟨tM2, htM2, hminM2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hmM₂
  obtain ⟨TN1, hTN1, hmaxN1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hmN₁
  obtain ⟨TM1, hTM1, hmaxM1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hmM₁
  obtain ⟨TN2, hTN2, hmaxN2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hmN₂
  obtain ⟨TM2, hTM2, hmaxM2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hmM₂
  let mN := min (humanPop (γ₁ tN1)) (humanPop (γ₂ tN2))
  let mM := min (vectorPop (γ₁ tM1)) (vectorPop (γ₂ tM2))
  let R := max (max (humanPop (γ₁ TN1)) (humanPop (γ₂ TN2)))
    (max (vectorPop (γ₁ TM1)) (vectorPop (γ₂ TM2)))
  have hmN_pos : 0 < mN := lt_min (hnn₁ tN1 htN1).2.1 (hnn₂ tN2 htN2).2.1
  have hmM_pos : 0 < mM := lt_min (hnn₁ tM1 htM1).2.2 (hnn₂ tM2 htM2).2.2
  have hR_nonneg : 0 ≤ R :=
    (hnn₁ TN1 hTN1).2.1.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedField p hmN_pos hmM_pos hR_nonneg
  have hleR : ∀ (γ : ℝ → DengueState) (hnn : ∀ t ∈ Icc 0 T, IsAdmissibleState (γ t))
      (hN : ∀ t ∈ Icc 0 T, humanPop (γ t) ≤ R) (hM : ∀ t ∈ Icc 0 T, vectorPop (γ t) ≤ R)
      (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 14), γ t i ≤ R := by
    intro γ hnn hN hM t ht i
    have hnn_t := (hnn t ht).1
    have hNt := hN t ht
    have hMt := hM t ht
    rw [humanPop_def] at hNt
    rw [vectorPop_def] at hMt
    fin_cases i <;> dsimp at * <;>
      linarith [hnn_t 0, hnn_t 1, hnn_t 2, hnn_t 3, hnn_t 4, hnn_t 5, hnn_t 6, hnn_t 7,
        hnn_t 8, hnn_t 9, hnn_t 10, hnn_t 11, hnn_t 12, hnn_t 13]
  have heq1 : ∀ t ∈ Icc 0 T, clampedField p mN mM R (γ₁ t) = vectorField p (γ₁ t) := fun t ht ↦
    clampedField_eq_vectorField (hnn₁ t ht).1
      (hleR γ₁ hnn₁ (fun s hs ↦ (hmaxN1 hs).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (fun s hs ↦ (hmaxM1 hs).trans ((le_max_left _ _).trans (le_max_right _ _))) t ht)
      ((min_le_left _ _).trans (hminN1 ht)) ((min_le_left _ _).trans (hminM1 ht))
  have heq2 : ∀ t ∈ Icc 0 T, clampedField p mN mM R (γ₂ t) = vectorField p (γ₂ t) := fun t ht ↦
    clampedField_eq_vectorField (hnn₂ t ht).1
      (hleR γ₂ hnn₂ (fun s hs ↦ (hmaxN2 hs).trans ((le_max_right _ _).trans (le_max_left _ _)))
        (fun s hs ↦ (hmaxM2 hs).trans ((le_max_right _ _).trans (le_max_right _ _))) t ht)
      ((min_le_right _ _).trans (hminN2 ht)) ((min_le_right _ _).trans (hminM2 ht))
  have hc1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₁ (clampedField p mN mM R (γ₁ t)) (Ici t) t :=
    fun t ht ↦ by
      rw [heq1 t (Ico_subset_Icc_self ht)]
      exact (hγ₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hc2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₂ (clampedField p mN mM R (γ₂ t)) (Ici t) t :=
    fun t ht ↦ by
      rw [heq2 t (Ico_subset_Icc_self ht)]
      exact (hγ₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hcont1 : ContinuousOn γ₁ (Icc 0 T) := fun t ht ↦
    (hγ₁ t ht).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn γ₂ (Icc 0 T) := fun t ht ↦
    (hγ₂ t ht).continuousAt.continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ clampedField p mN mM R z)
    (s := fun _ ↦ univ) (fun _ _ ↦ hK.lipschitzOnWith)
    hcont1 hc1 (fun _ _ ↦ trivial) hcont2 hc2 (fun _ _ ↦ trivial) h0

end Papers.arxiv_2601_07403
