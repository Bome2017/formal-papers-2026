module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144 (v1),
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.RobustDualCore
public import Papers.arxiv_2610_30144.ReferenceInvariance
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact

/-!
# Infimum Strong Duality, Sensitivity, and Fixed-Reference Robust Dual

Proves general `sInf` scalar strong duality (`thm:dual`), joint convexity in
$(\theta, \lambda)$, the envelope gradient and subgradient formulas (`thm:dual`,
`appendix.tex:184`), and the fixed-reference-$R$ scalar DRO dual reduction (`appendix.tex:186`)
for `arXiv:2610.30144v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_30144.strongDuality_sInf`: general `sInf` scalar strong duality for all
  $\rho > 0$ (`thm:dual`).
* `Papers.arxiv_2610_30144.convexOn_droDualObjective`: joint convexity of the scalar dual in
  $(\theta, \lambda)$ (`thm:dual`, `appendix.tex:184`).
* `Papers.arxiv_2610_30144.hasFDerivAt_droPrimalRisk`,
  `Papers.arxiv_2610_30144.hasFDerivAt_droPrimalRisk_of_isMinOn`, and
  `Papers.arxiv_2610_30144.subgradient_droPrimalRisk`: Danskin envelope Fréchet derivative
  under unique worst-case marginal attainment (with interior dual-minimizer corollary) and convex
  subgradient formulas (`thm:dual`, `appendix.tex:184`).
* `Papers.arxiv_2610_30144.fixedRefTcAmbiguitySet`,
  `Papers.arxiv_2610_30144.fixedRefDroPrimalRisk`,
  `Papers.arxiv_2610_30144.fixedRefDroDualObjective`, and
  `Papers.arxiv_2610_30144.fixedRefDroWorstPlan`: fixed-reference-$R$ DRO primal, dual, and
  worst-case coupling (`appendix.tex:186`).
* `Papers.arxiv_2610_30144.fixedRef_strongDuality_of_isMinOn`,
  `Papers.arxiv_2610_30144.fixedRef_strongDuality_sInf`,
  `Papers.arxiv_2610_30144.fixedRef_droWorstPlan_unique`,
  `Papers.arxiv_2610_30144.fixedRef_droWorstMarginal_unique`,
  `Papers.arxiv_2610_30144.hasFDerivAt_fixedRefDroPrimalRisk`, and
  `Papers.arxiv_2610_30144.hasFDerivAt_fixedRefDroPrimalRisk_of_isMinOn`: fixed-reference strong
  duality, uniqueness of the worst-case coupling and marginal, and envelope Fréchet derivative
  (`appendix.tex:186`).

## Source correspondence

* `main.tex`.
* `appendix.tex` (`\label{app:dual-proof}`, lines 142–187).

## Formalization notes

None.
-/

public section

open Filter Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section StrongDualityInf

variable {m : ℕ}

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_eotObjective (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    Continuous (eotObjective C γ) := by
  rw [show eotObjective C γ = fun P : Fin m → Fin m → ℝ ↦
      ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) from
    funext (eotObjective_def C γ)]
  refine continuous_finset_sum' Finset.univ fun j _ ↦
    continuous_finset_sum' Finset.univ fun i _ ↦ ?_
  have hentry : Continuous fun P : Fin m → Fin m → ℝ ↦ P j i :=
    (continuous_apply i).comp (continuous_apply j)
  exact (continuous_const.mul hentry).add
    (continuous_const.mul ((Real.continuous_mul_log.comp hentry).sub hentry))

private lemma droWorstPlan_sum_eq_one {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (L : Fin m → ℝ) (lam : ℝ) :
    ∑ j, ∑ i, droWorstPlan Cbar γ p L lam j i = 1 := by
  have : NeZero m := neZero_of_mem_simplex hp
  rw [Finset.sum_comm (f := fun j i ↦ droWorstPlan Cbar γ p L lam j i)]
  simp_rw [droWorstPlan_colSum]
  exact (mem_simplex_iff.1 hp).2

private lemma tendsto_droDualObjective_nhdsGT_zero [NeZero m] {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) (L : Fin m → ℝ) :
    Tendsto (droDualObjective Cbar γ p ρ L) (𝓝[>] 0)
      (nhds (Finset.univ.sup' Finset.univ_nonempty L)) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set Lmax := Finset.univ.sup' hne L
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne L
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hcol (i : Fin m) :
      Tendsto (fun lam : ℝ ↦ lam * (γ * (p i *
        Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)))))
        (𝓝[>] 0) (nhds (p i * Lmax)) := by
    set U : ℝ := ∑ j, Real.exp (-Cbar j i / γ)
    have hU : 0 < U := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
    have hdecomp {lam : ℝ} (hlam : 0 < lam) :
        lam * (γ * (p i * Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)))) =
          p i * Lmax + lam * (γ * p i * Real.log (p i)⁻¹) +
            lam * (γ * p i) *
              Real.log (∑ j, Real.exp ((L j - Lmax) / (lam * γ) - Cbar j i / γ)) := by
      set S := ∑ j, Real.exp ((L j - Lmax) / (lam * γ) - Cbar j i / γ)
      have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
      have hsum_eq :
          (p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ) =
            Real.exp (Lmax / (lam * γ)) * ((p i)⁻¹ * S) := by
        calc (p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)
          _ = (p i)⁻¹ * ∑ j, Real.exp (Lmax / (lam * γ)) *
                Real.exp ((L j - Lmax) / (lam * γ) - Cbar j i / γ) := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Real.exp_add]
              congr 1
              field_simp [hlam.ne', hγ.ne']
              ring
          _ = Real.exp (Lmax / (lam * γ)) * ((p i)⁻¹ * S) := by
              rw [← Finset.mul_sum]
              ring
      rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' (mul_pos (inv_pos.mpr (hp0 i)) hS_pos).ne',
        Real.log_exp, Real.log_mul (inv_pos.mpr (hp0 i)).ne' hS_pos.ne']
      field_simp [hlam.ne', hγ.ne']
      ring
    have hlin (c : ℝ) :
        Tendsto (fun lam : ℝ ↦ p i * Lmax + lam * c) (𝓝[>] 0) (nhds (p i * Lmax)) := by
      have h0 : Tendsto (fun lam : ℝ ↦ p i * Lmax + lam * c) (𝓝 (0 : ℝ))
          (nhds (p i * Lmax + 0 * c)) :=
        tendsto_const_nhds.add (tendsto_id.mul_const c)
      simpa using h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hlin (γ * p i * (Real.log (p i)⁻¹ + -Cbar j₀ i / γ)))
      (hlin (γ * p i * (Real.log (p i)⁻¹ + Real.log U))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      rw [hdecomp hlam]
      have hS_ge : Real.exp (-Cbar j₀ i / γ) ≤
          ∑ j, Real.exp ((L j - Lmax) / (lam * γ) - Cbar j i / γ) := by
        have hle := Finset.single_le_sum (f := fun j ↦ Real.exp ((L j - Lmax) / (lam * γ) -
          Cbar j i / γ)) (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
        have h0 : (L j₀ - Lmax) / (lam * γ) - Cbar j₀ i / γ = -Cbar j₀ i / γ := by
          dsimp only [Lmax]
          rw [hj₀]
          ring
        rwa [h0] at hle
      have hlogS : -Cbar j₀ i / γ ≤
          Real.log (∑ j, Real.exp ((L j - Lmax) / (lam * γ) - Cbar j i / γ)) := by
        rw [← Real.log_exp (-Cbar j₀ i / γ)]
        exact Real.log_le_log (Real.exp_pos _) hS_ge
      have hmul := mul_le_mul_of_nonneg_left hlogS (mul_pos hlam (mul_pos hγ (hp0 i))).le
      linarith
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      rw [hdecomp hlam]
      have hS_le : ∑ j, Real.exp ((L j - Lmax) / (lam * γ) - Cbar j i / γ) ≤ U := by
        refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_
        have hL_le : (L j - Lmax) / (lam * γ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Finset.le_sup' L (Finset.mem_univ j)))
            (mul_pos hlam hγ).le
        have h0 : (L j - Lmax) / (lam * γ) - Cbar j i / γ =
            (L j - Lmax) / (lam * γ) + -Cbar j i / γ := by ring
        linarith
      have hlogS :
          Real.log (∑ j, Real.exp ((L j - Lmax) / (lam * γ) - Cbar j i / γ)) ≤ Real.log U :=
        Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne) hS_le
      have hmul := mul_le_mul_of_nonneg_left hlogS (mul_pos hlam (mul_pos hγ (hp0 i))).le
      linarith
  have hsum_tendsto :
      Tendsto (fun lam : ℝ ↦ ∑ i, lam * (γ * (p i *
        Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)))))
        (𝓝[>] 0) (nhds (∑ i, p i * Lmax)) :=
    tendsto_finset_sum_filter Finset.univ fun i _ ↦ hcol i
  have hsum_Lmax : ∑ i, p i * Lmax = Lmax := by
    rw [← Finset.sum_mul, hp1, one_mul]
  rw [hsum_Lmax] at hsum_tendsto
  have hlin0 : Tendsto (fun lam : ℝ ↦ lam * (ρ + γ)) (𝓝[>] 0) (nhds (0 * (ρ + γ))) :=
    (tendsto_id.mul_const (ρ + γ)).mono_left nhdsWithin_le_nhds
  rw [zero_mul] at hlin0
  have htot := hlin0.add hsum_tendsto
  rw [zero_add] at htot
  refine htot.congr fun lam ↦ ?_
  simp only [droDualObjective_def, mul_add, Finset.mul_sum]

private lemma tendsto_droWorstPlan_nhdsGT_zero [NeZero m] {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (L : Fin m → ℝ) :
    ∃ P₀ : Matrix (Fin m) (Fin m) ℝ,
      (∀ j i, 0 ≤ P₀ j i) ∧
      (∀ i, ∑ j, P₀ j i = p i) ∧
      (∑ j, ∑ i, P₀ j i * L j = Finset.univ.sup' Finset.univ_nonempty L) ∧
      Tendsto (droWorstPlan Cbar γ p L) (𝓝[>] 0) (nhds P₀) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set Lmax := Finset.univ.sup' hne L
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne L
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  let w : Fin m → Fin m → ℝ := fun j i ↦
    (if L j = Lmax then (1 : ℝ) else 0) * Real.exp (-Cbar j i / γ)
  have hw_nonneg (j i : Fin m) : 0 ≤ w j i := by
    dsimp only [w]
    split_ifs <;> positivity
  have hW_pos (i : Fin m) : 0 < ∑ k, w k i := by
    refine Finset.sum_pos' (fun k _ ↦ hw_nonneg k i) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    simp only [w, Lmax, hj₀, ↓reduceIte, one_mul, Real.exp_pos]
  let P₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ p i * (w j i / ∑ k, w k i)
  have hP₀_col (i : Fin m) : ∑ j, P₀ j i = p i := by
    have hcell (j : Fin m) : P₀ j i = p i * (w j i / ∑ k, w k i) := rfl
    simp_rw [hcell, ← Finset.mul_sum, ← Finset.sum_div]
    rw [div_self (hW_pos i).ne', mul_one]
  refine ⟨P₀, fun j i ↦ mul_nonneg (hp0 i).le (div_nonneg (hw_nonneg j i) (hW_pos i).le),
    hP₀_col, ?_, ?_⟩
  · have hrow (j i : Fin m) : P₀ j i * L j = P₀ j i * Lmax := by
      have hcell : P₀ j i = p i * (w j i / ∑ k, w k i) := rfl
      rw [hcell]
      dsimp only [w]
      split_ifs with hL
      · rw [hL]
      · simp
    simp only [hrow, ← Finset.sum_mul]
    have hsumP : ∑ j, ∑ i, P₀ j i = 1 := by
      rw [Finset.sum_comm (f := fun j i ↦ P₀ j i)]
      simp_rw [hP₀_col]
      exact hp1
    rw [hsumP, one_mul]
  · change Tendsto (fun lam j i ↦ droWorstPlan Cbar γ p L lam j i) (𝓝[>] 0) (nhds fun j i ↦ P₀ j i)
    rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro i
    have hterm (k : Fin m) :
        Tendsto (fun lam : ℝ ↦ Real.exp ((L k - Lmax) / (lam * γ)) * Real.exp (-Cbar k i / γ))
          (𝓝[>] 0) (nhds (w k i)) := by
      by_cases hL : L k = Lmax
      · simp only [w, hL, ↓reduceIte, sub_self, zero_div, Real.exp_zero, one_mul]
        exact tendsto_const_nhds
      · simp only [w, hL, ↓reduceIte, zero_mul]
        have hneg : L k - Lmax < 0 := sub_lt_zero.mpr
          (lt_of_le_of_ne (Finset.le_sup' L (Finset.mem_univ k)) hL)
        have hprod0 : Tendsto (fun lam : ℝ ↦ lam * γ) (𝓝[>] 0) (𝓝[>] 0) := by
          have h0 : Tendsto (fun lam : ℝ ↦ lam * γ) (𝓝 (0 : ℝ)) (nhds (0 * γ)) :=
            tendsto_id.mul_const γ
          refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
          exact mul_pos hlam hγ
        have hinv : Tendsto (fun lam : ℝ ↦ (lam * γ)⁻¹) (𝓝[>] 0) atTop :=
          tendsto_inv_nhdsGT_zero.comp hprod0
        have hdiv : Tendsto (fun lam : ℝ ↦ (L k - Lmax) / (lam * γ)) (𝓝[>] 0) atBot := by
          simpa [div_eq_mul_inv] using hinv.const_mul_atTop_of_neg hneg
        simpa using (Real.tendsto_exp_atBot.comp hdiv).mul_const (Real.exp (-Cbar k i / γ))
    have hden : Tendsto (fun lam : ℝ ↦ ∑ k, Real.exp ((L k - Lmax) / (lam * γ)) *
        Real.exp (-Cbar k i / γ)) (𝓝[>] 0) (nhds (∑ k, w k i)) :=
      tendsto_finset_sum_filter Finset.univ fun k _ ↦ hterm k
    refine (((hterm j).div hden (hW_pos i).ne').const_mul (p i)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    simp only [Pi.div_apply, droWorstPlan_apply]
    congr 1
    have hfac (k : Fin m) :
        Real.exp ((L k - lam * Cbar k i) / (lam * γ)) =
          Real.exp (Lmax / (lam * γ)) *
            (Real.exp ((L k - Lmax) / (lam * γ)) * Real.exp (-Cbar k i / γ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hlam.ne', hγ.ne']
      ring
    simp_rw [hfac, ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

private lemma tendsto_droDualObjective_atTop {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (L : Fin m → ℝ) :
    Tendsto (droDualObjective (centeredCost C γ p) γ p ρ L) atTop atTop := by
  have hp' := interiorSimplex_subset_simplex m hp
  have : NeZero m := neZero_of_mem_simplex hp'
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set Cbar := centeredCost C γ p
  have hplan_lim : Tendsto (droWorstPlan Cbar γ p L) atTop (nhds (optimalPlan C γ p p)) := by
    change Tendsto (fun lam j i ↦ droWorstPlan Cbar γ p L lam j i) atTop
      (nhds fun j i ↦ optimalPlan C γ p p j i)
    rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro i
    have hterm (k : Fin m) :
        Tendsto (fun lam : ℝ ↦ Real.exp ((L k - lam * Cbar k i) / (lam * γ)))
          atTop (nhds (Real.exp (-Cbar k i / γ))) := by
      have harg : Tendsto (fun lam : ℝ ↦ (L k / γ) * lam⁻¹ - Cbar k i / γ)
          atTop (nhds (-Cbar k i / γ)) := by
        simpa [neg_div] using (tendsto_inv_atTop_zero.const_mul (L k / γ)).sub_const (Cbar k i / γ)
      refine (Real.continuous_exp.continuousAt.tendsto.comp harg).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      dsimp only [Function.comp_apply]
      congr 1
      field_simp [hlam.ne', hγ.ne']
    have hden_pos : 0 < ∑ k, Real.exp (-Cbar k i / γ) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
    have hden := tendsto_finset_sum_filter Finset.univ fun k _ ↦ hterm k
    set c := eotValue C γ p p - vecDot (semiDualPotential C γ p p) p
    have hexp (k : Fin m) :
        Real.exp (-Cbar k i / γ) =
          Real.exp (c / γ) * Real.exp ((semiDualPotential C γ p p k - C k i) / γ) := by
      rw [← Real.exp_add]
      congr 1
      simp only [Cbar, centeredCost_apply, normSelfPotential_apply, c]
      field_simp [hγ.ne']
      ring
    have hlim_eq :
        p i * (Real.exp (-Cbar j i / γ) / ∑ k, Real.exp (-Cbar k i / γ)) =
          optimalPlan C γ p p j i := by
      rw [optimalPlan_eq_mul_condSoftmax hp hp C hγ j i, condSoftmax_def]
      congr 1
      simp_rw [hexp, ← Finset.mul_sum]
      rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rw [← hlim_eq]
    exact (((hterm j).div hden hden_pos.ne').const_mul (p i)).congr fun lam ↦ by
      simp [droWorstPlan_apply]
  have heot_lim : Tendsto (fun lam ↦ eotObjective Cbar γ (droWorstPlan Cbar γ p L lam))
      atTop (nhds 0) := by
    rw [← eotObjective_centeredCost_optimalPlan_self hp' C γ]
    exact (continuous_eotObjective Cbar γ).continuousAt.tendsto.comp hplan_lim
  set Lmin := Finset.univ.inf' hne L
  have hev_eot : ∀ᶠ lam : ℝ in atTop,
      eotObjective Cbar γ (droWorstPlan Cbar γ p L lam) ≤ ρ / 2 :=
    ((tendsto_order.1 heot_lim).2 (ρ / 2) (half_pos hρ)).mono fun _ h ↦ h.le
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_left atTop Lmin (Tendsto.const_mul_atTop (half_pos hρ) tendsto_id))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_eot] with lam hlam heot
  simp only [id_eq]
  rw [droDualObjective_eq_sub_eotObjective hp Cbar hγ hlam ρ L]
  have hL_ge : Lmin ≤ ∑ j, ∑ i, droWorstPlan Cbar γ p L lam j i * L j := by
    rw [← one_mul Lmin, ← droWorstPlan_sum_eq_one hp' Cbar γ L lam, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le L (Finset.mem_univ j))
        (droWorstPlan_nonneg hp' Cbar γ L lam j i)
  nlinarith

/-- General scalar strong duality (`thm:dual`): for every $\rho > 0$ and $\gamma
> 0$, $\Phi_{\rho, \gamma}^{\mathrm{TC}}(\ell) = \inf_{\lambda > 0} \Psi(\ell, \lambda)$. -/
theorem strongDuality_sInf {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (L : Fin m → ℝ) :
    droPrimalRisk C γ (normSelfPotential C γ p) p ρ L =
      sInf (droDualObjective (centeredCost C γ p) γ p ρ L '' Set.Ioi 0) := by
  have hp' := interiorSimplex_subset_simplex m hp
  have : NeZero m := neZero_of_mem_simplex hp'
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set Cbar := centeredCost C γ p
  set Lmax := Finset.univ.sup' hne L
  have hbdd_dual : BddBelow (droDualObjective Cbar γ p ρ L '' Set.Ioi 0) :=
    ⟨droPrimalRisk C γ (normSelfPotential C γ p) p ρ L, fun _ ⟨lam, hlam, h⟩ ↦
      h ▸ droPrimalRisk_le_droDualObjective hp C hγ hρ.le hlam L⟩
  have hle : droPrimalRisk C γ (normSelfPotential C γ p) p ρ L ≤
      sInf (droDualObjective Cbar γ p ρ L '' Set.Ioi 0) :=
    le_csInf ⟨droDualObjective Cbar γ p ρ L 1, 1, zero_lt_one, rfl⟩ fun _ ⟨lam, hlam, h⟩ ↦
      h ▸ droPrimalRisk_le_droDualObjective hp C hγ hρ.le hlam L
  let psiExt : ℝ → ℝ := fun lam ↦
    if 0 < lam then droDualObjective (centeredCost C γ p) γ p ρ L lam else Lmax
  have hcont_on : ContinuousOn psiExt (Set.Ici (0 : ℝ)) := by
    intro lam hlam
    rcases eq_or_lt_of_le (show 0 ≤ lam from hlam) with rfl | hpos
    · rw [ContinuousWithinAt, show psiExt 0 = Lmax by simp [psiExt]]
      have hsub : nhdsWithin (0 : ℝ) (Set.Ici (0 : ℝ)) =
          nhdsWithin (0 : ℝ) ({(0 : ℝ)} ∪ Set.Ioi (0 : ℝ)) :=
        congrArg (nhdsWithin (0 : ℝ)) (Set.ext fun x ↦ by simp [le_iff_eq_or_lt])
      rw [hsub, nhdsWithin_union, tendsto_sup]
      refine ⟨?_, ?_⟩
      · rw [nhdsWithin_singleton]
        convert tendsto_pure_nhds psiExt (0 : ℝ) using 2
        simp [psiExt]
      · exact (tendsto_droDualObjective_nhdsGT_zero hp Cbar hγ ρ L).congr'
          (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
              simp [psiExt, hx, Cbar])
    · have hev : droDualObjective (centeredCost C γ p) γ p ρ L =ᶠ[nhds lam] psiExt := by
        filter_upwards [Ioi_mem_nhds hpos] with x (hx : 0 < x)
        simp [psiExt, hx]
      exact ((hasDerivAt_droDualObjective_eq_sub hp Cbar hγ hpos ρ L).continuousAt
        |>.congr_of_eventuallyEq hev.symm).continuousWithinAt
  have htop : Tendsto psiExt atTop atTop :=
    (tendsto_droDualObjective_atTop hp C hγ hρ L).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [psiExt, hx])
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 (htop.eventually_gt_atTop Lmax)
  set R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  obtain ⟨lam_star, hlam_mem, hmin_Icc⟩ :=
    (isCompact_Icc (a := 0) (b := R)).exists_isMinOn
      ⟨0, Set.left_mem_Icc.2 hR_pos.le⟩ (hcont_on.mono Set.Icc_subset_Ici_self)
  have hmin_Ici : IsMinOn psiExt (Set.Ici 0) lam_star := by
    refine isMinOn_iff.2 fun x hx ↦ ?_
    by_cases hxR : x ≤ R
    · exact isMinOn_iff.1 hmin_Icc x ⟨hx, hxR⟩
    · push Not at hxR
      have hgt := hR₀ x (le_trans (le_max_right 1 R₀) hxR.le)
      have h0 := isMinOn_iff.1 hmin_Icc 0 (Set.left_mem_Icc.2 hR_pos.le)
      have hpsi0 : psiExt 0 = Lmax := by simp [psiExt]
      linarith
  rcases eq_or_lt_of_le (show 0 ≤ lam_star from hlam_mem.1) with h0_eq | hpos
  · have hlam0 : lam_star = 0 := h0_eq.symm
    obtain ⟨P₀, hP₀0, hP₀c, hP₀L, hP₀_lim⟩ := tendsto_droWorstPlan_nhdsGT_zero hp Cbar hγ L
    have heot_lim : Tendsto (fun lam ↦ eotObjective Cbar γ (droWorstPlan Cbar γ p L lam))
        (𝓝[>] 0) (nhds (eotObjective Cbar γ P₀)) :=
      (continuous_eotObjective Cbar γ).continuousAt.tendsto.comp hP₀_lim
    have heot_le_ev : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        eotObjective Cbar γ (droWorstPlan Cbar γ p L lam) ≤ ρ := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      have hge := isMinOn_iff.1 hmin_Ici lam (le_of_lt hlam)
      rw [hlam0] at hge
      simp only [psiExt, lt_irrefl, ↓reduceIte, hlam] at hge
      rw [droDualObjective_eq_sub_eotObjective hp Cbar hγ hlam ρ L] at hge
      have hL_le : ∑ j, ∑ i, droWorstPlan Cbar γ p L lam j i * L j ≤ Lmax := by
        rw [← one_mul Lmax, ← droWorstPlan_sum_eq_one hp' Cbar γ L lam, Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' L (Finset.mem_univ j))
            (droWorstPlan_nonneg hp' Cbar γ L lam j i)
      have hmul_nn : 0 ≤ lam * (ρ - eotObjective Cbar γ (droWorstPlan Cbar γ p L lam)) := by
        linarith
      have hsub_nn : 0 ≤ ρ - eotObjective Cbar γ (droWorstPlan Cbar γ p L lam) :=
        nonneg_of_mul_nonneg_right hmul_nn hlam
      linarith
    have hbud₀ : eotObjective Cbar γ P₀ ≤ ρ := le_of_tendsto heot_lim heot_le_ev
    set q₀ : Fin m → ℝ := fun j ↦ ∑ i, P₀ j i
    have hq₀_simp : q₀ ∈ simplex m := by
      refine mem_simplex_iff.2 ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ hP₀0 j i, ?_⟩
      dsimp only [q₀]
      rw [Finset.sum_comm (f := fun j i ↦ P₀ j i)]
      simp_rw [hP₀c]
      exact (mem_simplex_iff.1 hp').2
    have hP₀_mem : P₀ ∈ Matrix.transportPolytope q₀ p :=
      Matrix.mem_transportPolytope.2 ⟨hP₀0, (Matrix.hasMarginals_def _ _ _).2 ⟨fun _ ↦ rfl, hP₀c⟩⟩
    have hq₀_amb : q₀ ∈ tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ :=
      mem_tcAmbiguitySet_iff.2 ⟨hq₀_simp,
        (tcDivergence_le_iff_exists_coupling hq₀_simp hp' C γ ρ).2 ⟨P₀, hP₀_mem, hbud₀⟩⟩
    have hq₀L : vecDot q₀ L = Lmax := by
      rw [vecDot_def]
      dsimp only [q₀]
      simp_rw [Finset.sum_mul]
      exact hP₀L
    have hprimal_ge : Lmax ≤ droPrimalRisk C γ (normSelfPotential C γ p) p ρ L := by
      rw [← hq₀L, droPrimalRisk_def]
      exact le_csSup (bddAbove_tcAmbiguitySet hp C hγ L) ⟨q₀, hq₀_amb, rfl⟩
    have hdual_le : sInf (droDualObjective Cbar γ p ρ L '' Set.Ioi 0) ≤ Lmax := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev_lt : ∀ᶠ lam : ℝ in 𝓝[>] 0, droDualObjective Cbar γ p ρ L lam < Lmax + ε :=
        (tendsto_order.1 (tendsto_droDualObjective_nhdsGT_zero hp Cbar hγ ρ L)).2
          (Lmax + ε) (by linarith)
      obtain ⟨lam, hlam_lt, hlam_pos⟩ :=
        (Filter.eventually_and.2 ⟨hev_lt, self_mem_nhdsWithin⟩).exists
      exact csInf_le_of_le hbdd_dual (Set.mem_image_of_mem _ hlam_pos) hlam_lt.le
    linarith
  · have hmin_Ioi : IsMinOn (droDualObjective Cbar γ p ρ L) (Set.Ioi 0) lam_star := by
      refine isMinOn_iff.2 fun x hx ↦ ?_
      have hx_pos : 0 < x := hx
      have h1 := isMinOn_iff.1 hmin_Ici x hx_pos.le
      simp only [psiExt, hpos, hx_pos, ↓reduceIte] at h1
      exact h1
    have hstrong := (strongDuality_of_isMinOn hp C hγ hρ hpos L hmin_Ioi).2.2.1
    have hdual_le : sInf (droDualObjective Cbar γ p ρ L '' Set.Ioi 0) ≤
        droDualObjective Cbar γ p ρ L lam_star :=
      csInf_le hbdd_dual ⟨lam_star, hpos, rfl⟩
    linarith

end StrongDualityInf

section ConvexityAndEnvelope

variable {m : ℕ}

private lemma persp_exp_convex_step {u₁ u₂ t₁ t₂ a b : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * t₁ + b * t₂) * Real.exp ((a * u₁ + b * u₂) / (a * t₁ + b * t₂)) ≤
      a * (t₁ * Real.exp (u₁ / t₁)) + b * (t₂ * Real.exp (u₂ / t₂)) := by
  have ht : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha0
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 ht₁) (mul_nonneg hb ht₂.le)
  set y : ℝ := Real.exp ((a * u₁ + b * u₂) / (a * t₁ + b * t₂))
  have hy : 0 < y := Real.exp_pos _
  have h1 := scalar_fenchel_exp_le (a := u₁) (t := t₁) (x := y) ht₁ hy.le
  have h2 := scalar_fenchel_exp_le (a := u₂) (t := t₂) (x := y) ht₂ hy.le
  have heq : (a * t₁ + b * t₂) * y =
      (a * u₁ + b * u₂) * y - (a * t₁ + b * t₂) * (y * Real.log y - y) := by
    have hlogy : Real.log y = (a * u₁ + b * u₂) / (a * t₁ + b * t₂) := Real.log_exp _
    rw [hlogy]
    field_simp [ht.ne']
    ring
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  linarith

/-- Joint convexity of the scalar dual objective $(\theta, \lambda) \mapsto \Psi(\theta, \lambda)$
on $s \times (0, \infty)$ when each loss $\theta \mapsto L_j(\theta)$ is convex on $s$
(`thm:dual`, `main.tex:221`, `appendix.tex:184`). -/
theorem convexOn_droDualObjective {Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
    {s : Set Θ} {L : Fin m → Θ → ℝ} (hL : ∀ j, ConvexOn ℝ s (L j))
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) :
    ConvexOn ℝ (s ×ˢ Set.Ioi (0 : ℝ))
      (fun x : Θ × ℝ ↦ droDualObjective Cbar γ p ρ (fun j ↦ L j x.1) x.2) := by
  have hp' := interiorSimplex_subset_simplex m hp
  have : NeZero m := neZero_of_mem_simplex hp'
  refine ⟨(hL (Classical.arbitrary (Fin m))).1.prod (convex_Ioi 0), ?_⟩
  rintro ⟨θ₁, lam₁⟩ ⟨hθ₁, hlam₁⟩ ⟨θ₂, lam₂⟩ ⟨hθ₂, hlam₂⟩ a b ha hb hab
  dsimp only [Prod.fst, Prod.snd] at hθ₁ hlam₁ hθ₂ hlam₂ ⊢
  have hlam : 0 < a * lam₁ + b * lam₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha0
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hlam₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 hlam₁) (mul_nonneg hb hlam₂.le)
  let beta₁ : Fin m → ℝ := optBeta Cbar γ p (fun j ↦ L j θ₁) lam₁
  let beta₂ : Fin m → ℝ := optBeta Cbar γ p (fun j ↦ L j θ₂) lam₂
  let beta : Fin m → ℝ := fun i ↦ a * beta₁ i + b * beta₂ i
  have hcell (j i : Fin m) :
      (a * lam₁ + b * lam₂) * γ *
        Real.exp ((L j (a • θ₁ + b • θ₂) - beta i - (a * lam₁ + b * lam₂) * Cbar j i) /
          ((a * lam₁ + b * lam₂) * γ)) ≤
      a * (lam₁ * γ * Real.exp ((L j θ₁ - beta₁ i - lam₁ * Cbar j i) / (lam₁ * γ))) +
        b * (lam₂ * γ * Real.exp ((L j θ₂ - beta₂ i - lam₂ * Cbar j i) / (lam₂ * γ))) := by
    have hLj : L j (a • θ₁ + b • θ₂) ≤ a * L j θ₁ + b * L j θ₂ :=
      (hL j).2 hθ₁ hθ₂ ha hb hab
    have hfac : (a * lam₁ + b * lam₂) * γ = a * (lam₁ * γ) + b * (lam₂ * γ) := by ring
    have hfac_pos : 0 < a * (lam₁ * γ) + b * (lam₂ * γ) := by
      rw [← hfac]
      exact mul_pos hlam hγ
    have hmono :
        (a * lam₁ + b * lam₂) * γ *
          Real.exp ((L j (a • θ₁ + b • θ₂) - beta i - (a * lam₁ + b * lam₂) * Cbar j i) /
            ((a * lam₁ + b * lam₂) * γ)) ≤
        (a * (lam₁ * γ) + b * (lam₂ * γ)) *
          Real.exp ((a * (L j θ₁ - beta₁ i - lam₁ * Cbar j i) +
            b * (L j θ₂ - beta₂ i - lam₂ * Cbar j i)) / (a * (lam₁ * γ) + b * (lam₂ * γ))) := by
      rw [hfac]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfac_pos.le
      refine div_le_div_of_nonneg_right ?_ hfac_pos.le
      dsimp only [beta]
      linarith
    exact hmono.trans (persp_exp_convex_step (mul_pos hlam₁ hγ) (mul_pos hlam₂ hγ) ha hb hab)
  have hdrop := droDualObjective_le_droDualBetaObjective hp Cbar hγ hlam ρ
    (fun j ↦ L j (a • θ₁ + b • θ₂)) beta
  have hsum_cells := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell j i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_cells
  have hbeta_dot : vecDot p beta = a * vecDot p beta₁ + b * vecDot p beta₂ := by
    simp only [vecDot_def, beta, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by ring)
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hbeta₁_eq := droDualBetaObjective_optBeta hp Cbar hγ hlam₁ ρ (fun j ↦ L j θ₁)
  have hbeta₂_eq := droDualBetaObjective_optBeta hp Cbar hγ hlam₂ ρ (fun j ↦ L j θ₂)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hdrop ⊢
  calc droDualObjective Cbar γ p ρ (fun j ↦ L j (a • θ₁ + b • θ₂)) (a * lam₁ + b * lam₂)
    _ ≤ droDualBetaObjective Cbar γ p ρ (fun j ↦ L j (a • θ₁ + b • θ₂))
          (a * lam₁ + b * lam₂) beta := hdrop
    _ ≤ a * droDualBetaObjective Cbar γ p ρ (fun j ↦ L j θ₁) lam₁ beta₁ +
          b * droDualBetaObjective Cbar γ p ρ (fun j ↦ L j θ₂) lam₂ beta₂ := by
        simp only [droDualBetaObjective_def]
        linarith
    _ = a * droDualObjective Cbar γ p ρ (fun j ↦ L j θ₁) lam₁ +
          b * droDualObjective Cbar γ p ρ (fun j ↦ L j θ₂) lam₂ := by
        rw [show beta₁ = optBeta Cbar γ p (fun j ↦ L j θ₁) lam₁ from rfl,
          show beta₂ = optBeta Cbar γ p (fun j ↦ L j θ₂) lam₂ from rfl,
          hbeta₁_eq, hbeta₂_eq]

/-- Danskin envelope gradient formula (`thm:dual`, `main.tex:221-222`, `appendix.tex:184`): when
each loss $L_j$ is Fréchet differentiable at $\theta_0$ and $q^*$ is the unique maximizer of
$\theta_0$-risk over $\mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$, $\Phi_{\rho,
\gamma}^{\mathrm{TC}}$ is Fréchet differentiable at $\theta_0$ with derivative $\sum_j q_j^*
L'_j$. -/
theorem hasFDerivAt_droPrimalRisk {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    {L : Fin m → Θ → ℝ} {L' : Fin m → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hL : ∀ j, HasFDerivAt (L j) (L' j) θ₀)
    {q_star : Fin m → ℝ}
    (hq_mem : q_star ∈ tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ)
    (hq_unique : ∀ q ∈ tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ,
      q ≠ q_star →
        vecDot q (fun j ↦ L j θ₀) < vecDot q_star (fun j ↦ L j θ₀)) :
    HasFDerivAt
      (fun θ ↦ droPrimalRisk C γ (normSelfPotential C γ p) p ρ (fun j ↦ L j θ))
      (∑ j, q_star j • L' j)
      θ₀ := by
  have hp' := interiorSimplex_subset_simplex m hp
  set U : Set (Fin m → ℝ) := tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ
  set D : Θ →L[ℝ] ℝ := ∑ j, q_star j • L' j
  set Φ : Θ → ℝ :=
    fun θ ↦ droPrimalRisk C γ (normSelfPotential C γ p) p ρ (fun j ↦ L j θ)
  have hU_eq : U = tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ := by
    ext q
    simp only [U, mem_tcAmbiguitySet_iff]
    exact ⟨fun ⟨hq, hle⟩ ↦ ⟨hq, (tcDivergence_normSelfPotential hq hp' C γ) ▸ hle⟩,
      fun ⟨hq, hle⟩ ↦ ⟨hq, (tcDivergence_normSelfPotential hq hp' C γ).symm ▸ hle⟩⟩
  have hU_compact : IsCompact U :=
    hU_eq ▸ (tcAmbiguitySet_nonempty_compact_convex hp C hγ hρ).2.1
  have hΦ₀ : Φ θ₀ = vecDot q_star (fun j ↦ L j θ₀) := by
    refine le_antisymm ?_ ?_
    · dsimp only [Φ]
      rw [droPrimalRisk_def]
      refine csSup_le ⟨vecDot q_star (fun j ↦ L j θ₀), q_star, hq_mem, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      by_cases hq_eq : q = q_star
      · rw [hq_eq]
      · exact (hq_unique q hq hq_eq).le
    · dsimp only [Φ]
      rw [droPrimalRisk_def]
      exact le_csSup (bddAbove_tcAmbiguitySet hp C hγ (fun j ↦ L j θ₀)) ⟨q_star, hq_mem, rfl⟩
  have hdot_close (q : Fin m → ℝ) (hq : q ∈ simplex m) {a b : Fin m → ℝ} {ε : ℝ}
      (hab : ∀ j, |a j - b j| ≤ ε) :
      |vecDot q a - vecDot q b| ≤ ε := by
    obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
    calc |vecDot q a - vecDot q b|
      _ = |∑ j, q j * (a j - b j)| := by
          simp only [vecDot_def, ← Finset.sum_sub_distrib, ← mul_sub]
      _ ≤ ∑ j, |q j * (a j - b j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, q j * |a j - b j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hq0 j)]
      _ ≤ ∑ j, q j * ε :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hab j) (hq0 j)
      _ = ε := by rw [← Finset.sum_mul, hq1, one_mul]
  have hlow_deriv : HasFDerivAt (fun θ ↦ ∑ j, q_star j * L j θ) D θ₀ :=
    HasFDerivAt.fun_sum fun j _ ↦ (hL j).const_mul (q_star j)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hlow_deriv ⊢
  intro c hc
  let G : (Fin m → ℝ) → (Θ →L[ℝ] ℝ) := fun q ↦ ∑ j, q j • L' j
  have hG_cont : Continuous G :=
    continuous_finset_sum' Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const
  let V : Set (Fin m → ℝ) := {q | ‖G q - D‖ < c / 2}
  have hV_open : IsOpen V :=
    isOpen_lt (hG_cont.sub continuous_const).norm continuous_const
  have hq_V : q_star ∈ V := by
    change ‖G q_star - D‖ < c / 2
    have hGD : G q_star = D := rfl
    rw [hGD, sub_self, norm_zero]
    exact half_pos hc
  let K : Set (Fin m → ℝ) := U \ V
  have hK_compact : IsCompact K := hU_compact.diff hV_open
  have hK_ev : ∀ᶠ h in 𝓝 (0 : Θ),
      ∀ q ∈ K, vecDot q (fun j ↦ L j (θ₀ + h)) ≤ vecDot q_star (fun j ↦ L j (θ₀ + h)) := by
    by_cases hK_ne : K.Nonempty
    · have hf₀_cont : Continuous (fun q : Fin m → ℝ ↦ vecDot q (fun j ↦ L j θ₀)) := by
        simp only [vecDot_def]
        exact continuous_finset_sum' Finset.univ fun j _ ↦
          (continuous_apply j).mul continuous_const
      obtain ⟨q_K, hqK_mem, hqK_max⟩ := hK_compact.exists_isMaxOn hK_ne hf₀_cont.continuousOn
      have hqK_ne : q_K ≠ q_star := fun heq ↦ hqK_mem.2 (heq ▸ hq_V)
      have hgap : vecDot q_K (fun j ↦ L j θ₀) < vecDot q_star (fun j ↦ L j θ₀) :=
        hq_unique q_K hqK_mem.1 hqK_ne
      set ε : ℝ := (vecDot q_star (fun j ↦ L j θ₀) - vecDot q_K (fun j ↦ L j θ₀)) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
      have hε_eq :
          vecDot q_K (fun j ↦ L j θ₀) + ε = vecDot q_star (fun j ↦ L j θ₀) - ε := by
        dsimp only [ε]
        ring
      have hL_ev : ∀ᶠ h in 𝓝 (0 : Θ), ∀ j : Fin m, |L j (θ₀ + h) - L j θ₀| ≤ ε := by
        refine Filter.eventually_all.2 fun j ↦ ?_
        have htend : Tendsto (fun h : Θ ↦ L j (θ₀ + h)) (𝓝 0) (𝓝 (L j θ₀)) := by
          have h0 : Tendsto (fun h : Θ ↦ θ₀ + h) (𝓝 0) (𝓝 (θ₀ + 0)) :=
            (continuous_const.add continuous_id).continuousAt.tendsto
          rw [add_zero] at h0
          exact (hL j).continuousAt.tendsto.comp h0
        exact ((Metric.tendsto_nhds.1 htend) ε hε).mono fun h hh ↦ by
          rw [Real.dist_eq] at hh
          exact hh.le
      refine hL_ev.mono fun h hh q hqK ↦ ?_
      have hq_simp : q ∈ simplex m := (mem_tcAmbiguitySet_iff.1 hqK.1).1
      have hq_star_simp : q_star ∈ simplex m := (mem_tcAmbiguitySet_iff.1 hq_mem).1
      have hq_close := hdot_close q hq_simp hh
      have hq_star_close := hdot_close q_star hq_star_simp hh
      have hq_le_K : vecDot q (fun j ↦ L j θ₀) ≤ vecDot q_K (fun j ↦ L j θ₀) :=
        isMaxOn_iff.1 hqK_max q hqK
      rw [abs_le] at hq_close hq_star_close
      linarith
    · exact Filter.Eventually.of_forall fun _ q hqK ↦ (hK_ne ⟨q, hqK⟩).elim
  have hlin_ev : ∀ᶠ h in 𝓝 (0 : Θ),
      ∀ j : Fin m, |L j (θ₀ + h) - L j θ₀ - L' j h| ≤ (c / 2) * ‖h‖ := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have hj := Asymptotics.isLittleO_iff.1
      (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hL j)) (half_pos hc)
    exact hj.mono fun h hh ↦ by rwa [Real.norm_eq_abs] at hh
  filter_upwards [hlow_deriv hc, hK_ev, hlin_ev] with h hlow hK hlin
  rw [Real.norm_eq_abs, abs_le] at hlow ⊢
  have hge_low : ∑ j, q_star j * L j (θ₀ + h) ≤ Φ (θ₀ + h) := by
    dsimp only [Φ]
    rw [droPrimalRisk_def, ← vecDot_def]
    exact le_csSup (bddAbove_tcAmbiguitySet hp C hγ (fun j ↦ L j (θ₀ + h)))
      ⟨q_star, hq_mem, rfl⟩
  have hV_bound : ∀ q ∈ U ∩ V,
      vecDot q (fun j ↦ L j (θ₀ + h)) ≤ Φ θ₀ + D h + c * ‖h‖ := by
    intro q ⟨hqU, hqV⟩
    have hq_simp : q ∈ simplex m := (mem_tcAmbiguitySet_iff.1 hqU).1
    have hclose := hdot_close q hq_simp (a := fun j ↦ L j (θ₀ + h) - L j θ₀)
      (b := fun j ↦ L' j h) hlin
    have hsub_eq :
        vecDot q (fun j ↦ L j (θ₀ + h) - L j θ₀) =
          vecDot q (fun j ↦ L j (θ₀ + h)) - vecDot q (fun j ↦ L j θ₀) :=
      vecDot_sub_right q (fun j ↦ L j (θ₀ + h)) (fun j ↦ L j θ₀)
    have hG_eq : vecDot q (fun j ↦ L' j h) = G q h := by
      simp only [vecDot_def, G, sum_apply, smul_apply, smul_eq_mul]
    rw [hsub_eq, hG_eq, abs_le] at hclose
    have hq_le₀ : vecDot q (fun j ↦ L j θ₀) ≤ Φ θ₀ := by
      dsimp only [Φ]
      rw [droPrimalRisk_def]
      exact le_csSup (bddAbove_tcAmbiguitySet hp C hγ (fun j ↦ L j θ₀)) ⟨q, hqU, rfl⟩
    have hop : G q h - D h ≤ (c / 2) * ‖h‖ := by
      calc G q h - D h = (G q - D) h := rfl
        _ ≤ |(G q - D) h| := le_abs_self _
        _ = ‖(G q - D) h‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖G q - D‖ * ‖h‖ := (G q - D).le_opNorm h
        _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_right (le_of_lt hqV) (norm_nonneg h)
    linarith
  have hΦ_le : Φ (θ₀ + h) ≤ Φ θ₀ + D h + c * ‖h‖ := by
    dsimp only [Φ]
    rw [droPrimalRisk_def]
    refine csSup_le ⟨vecDot q_star (fun j ↦ L j (θ₀ + h)), q_star, hq_mem, rfl⟩ ?_
    rintro _ ⟨q, hqU, rfl⟩
    by_cases hqV : q ∈ V
    · exact hV_bound q ⟨hqU, hqV⟩
    · exact (hK q ⟨hqU, hqV⟩).trans (hV_bound q_star ⟨hq_mem, hq_V⟩)
  have hΦ₀' : ∑ j, q_star j * L j θ₀ = Φ θ₀ := by
    rw [← vecDot_def, hΦ₀]
  exact ⟨by linarith [hlow.1, hΦ₀'], by linarith⟩

/-- Envelope gradient formula when the scalar dual attains its infimum at $\lambda^* > 0$
(`thm:dual`, `main.tex:221-222`). -/
theorem hasFDerivAt_droPrimalRisk_of_isMinOn {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star)
    {L : Fin m → Θ → ℝ} {L' : Fin m → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hL : ∀ j, HasFDerivAt (L j) (L' j) θ₀)
    (hmin : IsMinOn (droDualObjective (centeredCost C γ p) γ p ρ (fun j ↦ L j θ₀))
      (Set.Ioi 0) lam_star) :
    HasFDerivAt
      (fun θ ↦ droPrimalRisk C γ (normSelfPotential C γ p) p ρ (fun j ↦ L j θ))
      (∑ j, (∑ i, droWorstPlan (centeredCost C γ p) γ p (fun k ↦ L k θ₀) lam_star j i) • L' j)
      θ₀ := by
  have hsd := strongDuality_of_isMinOn hp C hγ hρ hlam (fun j ↦ L j θ₀) hmin
  refine hasFDerivAt_droPrimalRisk hp C hγ hρ.le hL hsd.2.1 fun q hq hq_ne ↦ ?_
  exact lt_of_not_ge fun hge ↦ hq_ne
    (droWorstMarginal_unique hp C hγ hρ hlam (fun j ↦ L j θ₀) hmin hq
      (hsd.2.2.2.le.trans hge))

/-- Convex subgradient inequality (`appendix.tex:184`): under convex losses, any primal-maximizing
distribution $q^* \in \mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$ yields a subgradient $\sum_j
q_j^* g_j$ of $\Phi_{\rho, \gamma}^{\mathrm{TC}}$ at $\theta_0$. -/
theorem subgradient_droPrimalRisk {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ : ℝ} (hγ : 0 < γ)
    {L : Fin m → Θ → ℝ} {g : Fin m → Θ →ₗ[ℝ] ℝ} {θ₀ : Θ}
    (hsub : ∀ j θ, L j θ₀ + g j (θ - θ₀) ≤ L j θ)
    {q_star : Fin m → ℝ} (hq : q_star ∈ tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ)
    (hmax : droPrimalRisk C γ (normSelfPotential C γ p) p ρ (fun j ↦ L j θ₀) ≤
      vecDot q_star (fun j ↦ L j θ₀)) (θ : Θ) :
    droPrimalRisk C γ (normSelfPotential C γ p) p ρ (fun j ↦ L j θ₀) +
      ∑ j, q_star j * g j (θ - θ₀) ≤
      droPrimalRisk C γ (normSelfPotential C γ p) p ρ (fun j ↦ L j θ) := by
  have hprimal_ge : vecDot q_star (fun j ↦ L j θ) ≤
      droPrimalRisk C γ (normSelfPotential C γ p) p ρ (fun j ↦ L j θ) :=
    droPrimalRisk_def _ _ _ _ _ _ ▸
      le_csSup (bddAbove_tcAmbiguitySet hp C hγ (fun j ↦ L j θ)) ⟨q_star, hq, rfl⟩
  have hsum_le : vecDot q_star (fun j ↦ L j θ₀) + ∑ j, q_star j * g j (θ - θ₀) ≤
      vecDot q_star (fun j ↦ L j θ) := by
    rw [vecDot_def, vecDot_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      have := mul_le_mul_of_nonneg_left (hsub j θ)
        ((mem_simplex_iff.1 (mem_tcAmbiguitySet_iff.1 hq).1).1 j)
      linarith
  linarith

end ConvexityAndEnvelope

section FixedRefRobustDual

variable {m : ℕ}

/-- Fixed-reference ambiguity set $\mathcal{U}_{\rho, \gamma, R}^{\mathrm{TC}}(p)$
(`appendix.tex:126-140, 186`). -/
def fixedRefTcAmbiguitySet (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν p : Fin m → ℝ) (ρ : ℝ) : Set (Fin m → ℝ) :=
  {q ∈ simplex m | fixedRefTcDivergence C R γ ν q p ≤ ρ}

@[simp] lemma mem_fixedRefTcAmbiguitySet_iff {C R : Matrix (Fin m) (Fin m) ℝ} {γ : ℝ}
    {ν p q : Fin m → ℝ} {ρ : ℝ} :
    q ∈ fixedRefTcAmbiguitySet C R γ ν p ρ ↔
      q ∈ simplex m ∧ fixedRefTcDivergence C R γ ν q p ≤ ρ :=
  Iff.rfl

/-- Fixed-reference primal DRO risk $\Phi_{\rho, \gamma, R}^{\mathrm{TC}}(\ell)$
(`appendix.tex:186`). -/
noncomputable def fixedRefDroPrimalRisk (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) : ℝ :=
  sSup ((fun q ↦ vecDot q L) '' fixedRefTcAmbiguitySet C R γ ν p ρ)

lemma fixedRefDroPrimalRisk_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) :
    fixedRefDroPrimalRisk C R γ ν p ρ L =
      sSup ((fun q ↦ vecDot q L) '' fixedRefTcAmbiguitySet C R γ ν p ρ) :=
  (rfl)

/-- Normalized self-potential $\bar{\nu}_{\gamma, R, p}$ (`appendix.tex:186`). -/
noncomputable def fixedRefNormSelfPotential (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) : Fin m → ℝ :=
  normSelfPotential (fixedRefShiftedCost C R γ) γ p

lemma fixedRefNormSelfPotential_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p : Fin m → ℝ) :
    fixedRefNormSelfPotential C R γ p = normSelfPotential (fixedRefShiftedCost C R γ) γ p :=
  (rfl)

/-- Fixed-reference scalar log-sum-exp DRO dual objective (`appendix.tex:186`). -/
noncomputable def fixedRefDroDualObjective (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) (lam : ℝ) : ℝ :=
  lam * (ρ + γ + γ * ∑ i, p i * Real.log ((p i)⁻¹ *
    ∑ j, R j i *
      Real.exp ((L j / lam - (C j i - fixedRefNormSelfPotential C R γ p j)) / γ)))

lemma fixedRefDroDualObjective_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) (lam : ℝ) :
    fixedRefDroDualObjective C R γ p ρ L lam =
      lam * (ρ + γ + γ * ∑ i, p i * Real.log ((p i)⁻¹ *
        ∑ j, R j i *
          Real.exp ((L j / lam - (C j i - fixedRefNormSelfPotential C R γ p j)) / γ))) :=
  (rfl)

/-- Fixed-reference worst-case coupling $P^*_{R, ji}(\lambda)$ (`appendix.tex:186`). -/
noncomputable def fixedRefDroWorstPlan (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (L : Fin m → ℝ) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i ↦ p i *
    (R j i * Real.exp ((L j - lam * (C j i - fixedRefNormSelfPotential C R γ p j)) /
      (lam * γ)) /
    ∑ k, R k i * Real.exp ((L k - lam * (C k i - fixedRefNormSelfPotential C R γ p k)) /
      (lam * γ)))

lemma fixedRefDroWorstPlan_apply (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (L : Fin m → ℝ) (lam : ℝ) (j i : Fin m) :
    fixedRefDroWorstPlan C R γ p L lam j i = p i *
      (R j i * Real.exp ((L j - lam * (C j i - fixedRefNormSelfPotential C R γ p j)) /
        (lam * γ)) /
      ∑ k, R k i * Real.exp ((L k - lam * (C k i - fixedRefNormSelfPotential C R γ p k)) /
        (lam * γ))) :=
  (rfl)

/-- For $R > 0$, `fixedRefTcAmbiguitySet` equals `tcAmbiguitySet` at `fixedRefShiftedCost C R γ`. -/
theorem fixedRefTcAmbiguitySet_eq_tcAmbiguitySet {C R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) (γ : ℝ) (ν p : Fin m → ℝ) (ρ : ℝ) :
    fixedRefTcAmbiguitySet C R γ ν p ρ =
      tcAmbiguitySet (fixedRefShiftedCost C R γ) γ ν p ρ := by
  ext q
  simp only [mem_fixedRefTcAmbiguitySet_iff, mem_tcAmbiguitySet_iff]
  refine and_congr_right fun hq ↦ ?_
  by_cases hp : p ∈ simplex m
  · rw [fixedRefTcDivergence_eq_tcDivergence hq hp C R hR γ ν]
  · have heot (x y : Fin m → ℝ) :
        fixedRefEotValue C R γ x y = eotValue (fixedRefShiftedCost C R γ) γ x y := by
      rw [fixedRefEotValue_def, eotValue_def]
      congr 1
      exact Set.image_congr fun P hP ↦
        fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hP).1
    rw [fixedRefTcDivergence_def, tcDivergence_def, bregmanRemainder_def, heot q p, heot p p]

/-- Fixed-reference primal risk reduction (`appendix.tex:186`). -/
theorem fixedRefDroPrimalRisk_eq_droPrimalRisk {C R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) (γ : ℝ) (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) :
    fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ L =
      droPrimalRisk (fixedRefShiftedCost C R γ) γ
        (normSelfPotential (fixedRefShiftedCost C R γ) γ p) p ρ L := by
  rw [fixedRefDroPrimalRisk_def, droPrimalRisk_def, fixedRefNormSelfPotential_def,
    fixedRefTcAmbiguitySet_eq_tcAmbiguitySet hR]

/-- Fixed-reference scalar dual reduction (`appendix.tex:186`). -/
theorem fixedRefDroDualObjective_eq_droDualObjective {C R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ : ℝ} (hγ : 0 < γ)
    (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) (lam : ℝ) :
    fixedRefDroDualObjective C R γ p ρ L lam =
      droDualObjective (centeredCost (fixedRefShiftedCost C R γ) γ p) γ p ρ L lam := by
  rw [fixedRefDroDualObjective_def, droDualObjective_def]
  have hterm (j i : Fin m) :
      R j i * Real.exp ((L j / lam - (C j i - fixedRefNormSelfPotential C R γ p j)) / γ) =
        Real.exp ((L j / lam - centeredCost (fixedRefShiftedCost C R γ) γ p j i) / γ) := by
    rw [← Real.exp_log (hR j i), ← Real.exp_add]
    congr 1
    rw [centeredCost_apply, fixedRefShiftedCost_apply, fixedRefNormSelfPotential_def]
    field_simp [hγ.ne']; ring
  simp_rw [hterm]

/-- Fixed-reference worst-case coupling reduction (`appendix.tex:186`). -/
theorem fixedRefDroWorstPlan_eq_droWorstPlan {C R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ≠ 0) (p L : Fin m → ℝ) :
    fixedRefDroWorstPlan C R γ p L lam =
      droWorstPlan (centeredCost (fixedRefShiftedCost C R γ) γ p) γ p L lam := by
  ext j i
  rw [fixedRefDroWorstPlan_apply, droWorstPlan_apply]
  have hterm (k : Fin m) :
      R k i * Real.exp ((L k - lam * (C k i - fixedRefNormSelfPotential C R γ p k)) /
        (lam * γ)) =
        Real.exp ((L k - lam * centeredCost (fixedRefShiftedCost C R γ) γ p k i) / (lam * γ)) := by
    rw [← Real.exp_log (hR k i), ← Real.exp_add]
    congr 1
    rw [centeredCost_apply, fixedRefShiftedCost_apply, fixedRefNormSelfPotential_def]
    field_simp [hlam, hγ.ne']; ring
  simp_rw [hterm]

private lemma isMinOn_centeredCost_of_fixedRef {C R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ ρ lam_star : ℝ} (hγ : 0 < γ) (p L : Fin m → ℝ)
    (hmin : IsMinOn (fixedRefDroDualObjective C R γ p ρ L) (Set.Ioi 0) lam_star) :
    IsMinOn (droDualObjective (centeredCost (fixedRefShiftedCost C R γ) γ p) γ p ρ L)
      (Set.Ioi 0) lam_star := by
  refine isMinOn_iff.2 fun x hx ↦ ?_
  simp_rw [← fixedRefDroDualObjective_eq_droDualObjective hR hγ]
  exact isMinOn_iff.1 hmin x hx

/-- Fixed-reference weak duality (`appendix.tex:186`). -/
theorem fixedRef_droPrimalRisk_le_fixedRefDroDualObjective {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : ∀ j i, 0 < R j i) {γ ρ lam : ℝ}
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hlam : 0 < lam) (L : Fin m → ℝ) :
    fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ L ≤
      fixedRefDroDualObjective C R γ p ρ L lam := by
  rw [fixedRefDroPrimalRisk_eq_droPrimalRisk hR, fixedRefDroDualObjective_eq_droDualObjective hR hγ]
  exact droPrimalRisk_le_droDualObjective hp (fixedRefShiftedCost C R γ) hγ hρ hlam L

/-- Fixed-reference scalar strong duality when attained at $\lambda^* > 0$ (`appendix.tex:186`,
`thm:dual`). -/
theorem fixedRef_strongDuality_of_isMinOn {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star) (L : Fin m → ℝ)
    (hmin : IsMinOn (fixedRefDroDualObjective C R γ p ρ L) (Set.Ioi 0) lam_star) :
    (∀ i, ∑ j, fixedRefDroWorstPlan C R γ p L lam_star j i = p i) ∧
    (fun j ↦ ∑ i, fixedRefDroWorstPlan C R γ p L lam_star j i) ∈
      fixedRefTcAmbiguitySet C R γ (fixedRefNormSelfPotential C R γ p) p ρ ∧
    fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ L =
      fixedRefDroDualObjective C R γ p ρ L lam_star ∧
    fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ L =
      vecDot (fun j ↦ ∑ i, fixedRefDroWorstPlan C R γ p L lam_star j i) L := by
  rw [fixedRefDroWorstPlan_eq_droWorstPlan hR hγ hlam.ne',
    fixedRefTcAmbiguitySet_eq_tcAmbiguitySet hR, fixedRefDroPrimalRisk_eq_droPrimalRisk hR,
    fixedRefNormSelfPotential_def, fixedRefDroDualObjective_eq_droDualObjective hR hγ]
  exact strongDuality_of_isMinOn hp (fixedRefShiftedCost C R γ) hγ hρ hlam L
    (isMinOn_centeredCost_of_fixedRef hR hγ p L hmin)

/-- General fixed-reference scalar strong duality for all $\rho > 0$ (`appendix.tex:186`,
`thm:dual`). -/
theorem fixedRef_strongDuality_sInf {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (L : Fin m → ℝ) :
    fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ L =
      sInf (fixedRefDroDualObjective C R γ p ρ L '' Set.Ioi 0) := by
  rw [fixedRefDroPrimalRisk_eq_droPrimalRisk hR,
    strongDuality_sInf hp (fixedRefShiftedCost C R γ) hγ hρ L]
  congr 1
  exact Set.image_congr fun lam _ ↦
    (fixedRefDroDualObjective_eq_droDualObjective hR hγ p ρ L lam).symm

/-- Uniqueness of the fixed-reference worst-case coupling at $\lambda^* > 0$
(`appendix.tex:186`). -/
theorem fixedRef_droWorstPlan_unique {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star) (L : Fin m → ℝ)
    (hmin : IsMinOn (fixedRefDroDualObjective C R γ p ρ L) (Set.Ioi 0) lam_star)
    {P : Matrix (Fin m) (Fin m) ℝ}
    (hP0 : ∀ j i, 0 ≤ P j i) (hPc : ∀ i, ∑ j, P j i = p i)
    (hbud : fixedRefEotObjective
      (Matrix.of fun j i ↦ C j i - fixedRefNormSelfPotential C R γ p j) R γ P ≤ ρ)
    (hmax : fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ L ≤
      ∑ j, ∑ i, P j i * L j) :
    P = fixedRefDroWorstPlan C R γ p L lam_star := by
  have hcost :
      fixedRefShiftedCost
        (Matrix.of fun j i ↦ C j i - fixedRefNormSelfPotential C R γ p j) R γ =
        centeredCost (fixedRefShiftedCost C R γ) γ p := by
    ext j i
    rw [fixedRefShiftedCost_apply, Matrix.of_apply, centeredCost_apply,
      fixedRefShiftedCost_apply, fixedRefNormSelfPotential_def]
    ring
  have hbud' : eotObjective (centeredCost (fixedRefShiftedCost C R γ) γ p) γ P ≤ ρ := by
    rwa [← hcost, ← fixedRefEotObjective_eq_eotObjective _ R hR γ hP0]
  have hmax' :
      droPrimalRisk (fixedRefShiftedCost C R γ) γ
          (normSelfPotential (fixedRefShiftedCost C R γ) γ p) p ρ L ≤
        ∑ j, ∑ i, P j i * L j := by
    rwa [← fixedRefDroPrimalRisk_eq_droPrimalRisk hR]
  rw [fixedRefDroWorstPlan_eq_droWorstPlan hR hγ hlam.ne']
  exact droWorstPlan_unique hp (fixedRefShiftedCost C R γ) hγ hρ hlam L
    (isMinOn_centeredCost_of_fixedRef hR hγ p L hmin) hP0 hPc hbud' hmax'

/-- Uniqueness of the fixed-reference worst-case marginal at $\lambda^* > 0$
(`appendix.tex:186`). -/
theorem fixedRef_droWorstMarginal_unique {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star) (L : Fin m → ℝ)
    (hmin : IsMinOn (fixedRefDroDualObjective C R γ p ρ L) (Set.Ioi 0) lam_star)
    {q : Fin m → ℝ}
    (hq : q ∈ fixedRefTcAmbiguitySet C R γ (fixedRefNormSelfPotential C R γ p) p ρ)
    (hmax : fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ L ≤
      vecDot q L) :
    q = fun j ↦ ∑ i, fixedRefDroWorstPlan C R γ p L lam_star j i := by
  have hq' : q ∈ tcAmbiguitySet (fixedRefShiftedCost C R γ) γ
      (normSelfPotential (fixedRefShiftedCost C R γ) γ p) p ρ := by
    rwa [← fixedRefNormSelfPotential_def, ← fixedRefTcAmbiguitySet_eq_tcAmbiguitySet hR]
  have hmax' :
      droPrimalRisk (fixedRefShiftedCost C R γ) γ
          (normSelfPotential (fixedRefShiftedCost C R γ) γ p) p ρ L ≤
        vecDot q L := by
    rwa [← fixedRefDroPrimalRisk_eq_droPrimalRisk hR]
  simp_rw [fixedRefDroWorstPlan_eq_droWorstPlan hR hγ hlam.ne']
  exact droWorstMarginal_unique hp (fixedRefShiftedCost C R γ) hγ hρ hlam L
    (isMinOn_centeredCost_of_fixedRef hR hγ p L hmin) hq' hmax'

/-- Joint convexity of the fixed-reference scalar dual objective (`appendix.tex:186`,
`thm:dual`). -/
theorem convexOn_fixedRefDroDualObjective {Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
    {s : Set Θ} {L : Fin m → Θ → ℝ} (hL : ∀ j, ConvexOn ℝ s (L j))
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) :
    ConvexOn ℝ (s ×ˢ Set.Ioi (0 : ℝ))
      (fun x : Θ × ℝ ↦ fixedRefDroDualObjective C R γ p ρ (fun j ↦ L j x.1) x.2) := by
  have hconv :=
    convexOn_droDualObjective hL hp (centeredCost (fixedRefShiftedCost C R γ) γ p) hγ ρ
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp_rw [fixedRefDroDualObjective_eq_droDualObjective hR hγ]
  exact hconv.2 hx hy ha hb hab

/-- Danskin envelope gradient formula for the fixed-reference primal DRO risk
(`appendix.tex:186`, `thm:dual`). -/
theorem hasFDerivAt_fixedRefDroPrimalRisk {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    {L : Fin m → Θ → ℝ} {L' : Fin m → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hL : ∀ j, HasFDerivAt (L j) (L' j) θ₀)
    {q_star : Fin m → ℝ}
    (hq_mem : q_star ∈ fixedRefTcAmbiguitySet C R γ (fixedRefNormSelfPotential C R γ p) p ρ)
    (hq_unique :
      ∀ q ∈ fixedRefTcAmbiguitySet C R γ (fixedRefNormSelfPotential C R γ p) p ρ,
        q ≠ q_star →
          vecDot q (fun j ↦ L j θ₀) < vecDot q_star (fun j ↦ L j θ₀)) :
    HasFDerivAt
      (fun θ ↦ fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ
        (fun j ↦ L j θ))
      (∑ j, q_star j • L' j)
      θ₀ := by
  have hq_mem' : q_star ∈ tcAmbiguitySet (fixedRefShiftedCost C R γ) γ
      (normSelfPotential (fixedRefShiftedCost C R γ) γ p) p ρ := by
    rwa [← fixedRefNormSelfPotential_def, ← fixedRefTcAmbiguitySet_eq_tcAmbiguitySet hR]
  have hq_unique' :
      ∀ q ∈ tcAmbiguitySet (fixedRefShiftedCost C R γ) γ
        (normSelfPotential (fixedRefShiftedCost C R γ) γ p) p ρ,
        q ≠ q_star → vecDot q (fun j ↦ L j θ₀) < vecDot q_star (fun j ↦ L j θ₀) := by
    intro q hq hq_ne
    rw [← fixedRefNormSelfPotential_def, ← fixedRefTcAmbiguitySet_eq_tcAmbiguitySet hR] at hq
    exact hq_unique q hq hq_ne
  refine (hasFDerivAt_droPrimalRisk hp (fixedRefShiftedCost C R γ) hγ hρ hL hq_mem'
    hq_unique').congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
  exact fixedRefDroPrimalRisk_eq_droPrimalRisk hR γ p ρ (fun j ↦ L j θ)

/-- Envelope gradient formula for the fixed-reference primal DRO risk when the scalar dual attains
its infimum at $\lambda^* > 0$ (`appendix.tex:186`, `thm:dual`). -/
theorem hasFDerivAt_fixedRefDroPrimalRisk_of_isMinOn {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ j i, 0 < R j i) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star)
    {L : Fin m → Θ → ℝ} {L' : Fin m → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hL : ∀ j, HasFDerivAt (L j) (L' j) θ₀)
    (hmin : IsMinOn (fixedRefDroDualObjective C R γ p ρ (fun j ↦ L j θ₀))
      (Set.Ioi 0) lam_star) :
    HasFDerivAt
      (fun θ ↦ fixedRefDroPrimalRisk C R γ (fixedRefNormSelfPotential C R γ p) p ρ
        (fun j ↦ L j θ))
      (∑ j, (∑ i, fixedRefDroWorstPlan C R γ p (fun k ↦ L k θ₀) lam_star j i) • L' j)
      θ₀ := by
  have hsd := fixedRef_strongDuality_of_isMinOn hp C hR hγ hρ hlam (fun j ↦ L j θ₀) hmin
  refine hasFDerivAt_fixedRefDroPrimalRisk hp C hR hγ hρ.le hL hsd.2.1 fun q hq hq_ne ↦ ?_
  exact lt_of_not_ge fun hge ↦ hq_ne
    (fixedRef_droWorstMarginal_unique hp C hR hγ hρ hlam (fun j ↦ L j θ₀) hmin hq
      (hsd.2.2.2.le.trans hge))

end FixedRefRobustDual

end Papers.arxiv_2610_30144

end
