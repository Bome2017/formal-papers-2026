module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.DensityMeasurability
public import Papers.arxiv_2610_23591.LocalTheory
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Lower Bound at Lebesgue Density Points and Non-Smoothness

Formalizes Section 5.1 of Niko Nikov and Leonardo Tolomeo,
*"Gaussian measures under the Navier--Stokes and heat flows are mutually singular"*,
`arXiv:2610.23591`, under standard Lean axioms:
* Good Gaussian times `goodTimes` and their Borel measurability.
* Deterministic $X_J^s$ shell-sum bound (`shellBoundConst_xNorm_sq_le`) and twice-integrated
  shell-energy formula (`double_integral_shellEnergy_eq`).
* Proposition 5.1 (`prop_lowerBound`, `\eqref{eqn:lower bound}`):
  quantitative lower bound at Lebesgue density points of `goodTimes`.
* Corollary 5.2 (`not_isLebesguePoint_goodTimes`, `cor_solnNotTooSmooth`): `goodTimes` contains
  no Lebesgue point and has zero
  Lebesgue measure.
* Parameter admissibility witness (`exists_sing_exponents`,
  `\eqref{eqn:param1}`–`\eqref{eqn:param2}`).

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 5.1 (`\label{subsec:lower bound}`, `\label{eqn:param1}`–`\label{eqn:param2}`,
  Proposition `\label{prop:lower bound}`, Corollary
  `\label{lem:soln not too smooth}`, lines 1054–1201).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Good Gaussian Times Along a Mild Solution (`eqn:good times`) -/

/-- Set of good Gaussian times $\mathscr{T}_{M_0, M_1, k_0} \subseteq [T_0, T]$ along a solution
(`eqn:good times`). -/
def goodTimes (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ η₂ T₀ T : ℝ) (M₀ M₁ k₀ : ℕ) (u : ℝ → Hdot d σ) : Set ℝ :=
  {t ∈ Set.Icc T₀ T | u t ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀}

theorem goodTimes_def (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (lam η₀ η₁ η₂ T₀ T : ℝ) (M₀ M₁ k₀ : ℕ) (u : ℝ → Hdot d σ) :
    goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u =
      {t ∈ Set.Icc T₀ T | u t ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t M₀ M₁ k₀} := by
  rfl

theorem measurableSet_goodTimes {d : ℕ} (hd : 2 ≤ d) {σ s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ T₀ T : ℝ) (M₀ M₁ k₀ : ℕ) {u : ℝ → Hdot d σ}
    (hu : ContinuousOn u (Set.Icc T₀ T)) :
    MeasurableSet (goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u) := by
  let uExt : ℝ → Hdot d σ := fun t ↦ u (max T₀ (min t T))
  rcases lt_or_ge T T₀ with hT | hT
  · rw [show goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u = ∅ by
      ext t; simp [goodTimes, Set.Icc_eq_empty_of_lt hT]]
    exact MeasurableSet.empty
  · have hcont : Continuous uExt := hu.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    have heq : goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u =
        Set.Icc T₀ T ∩ ((fun t ↦ (t, uExt t)) ⁻¹'
          {p : ℝ × Hdot d σ |
            p.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (0 + p.1) M₀ M₁ k₀}) := by
      ext t; refine ⟨fun ⟨ht, hmem⟩ ↦ ?_, fun ⟨ht, hmem⟩ ↦ ?_⟩
      · refine ⟨ht, ?_⟩
        simpa [uExt, min_eq_left ht.2, max_eq_right ht.1, zero_add] using hmem
      · refine ⟨ht, ?_⟩
        simpa [uExt, min_eq_left ht.2, max_eq_right ht.1, zero_add] using hmem
    rw [heq]
    exact measurableSet_Icc.inter
      ((measurableSet_goodSetMk0Joint d hd σ s hs hsσ lam η₀ η₁ η₂ 0 M₀ M₁ k₀).preimage
        (measurable_id.prodMk hcont.measurable))

/-! ### 2. Decay Helpers and Deterministic $X_J^s$ Bound (`eqn:deterministic bd`) -/

private theorem tendsto_rpow_mul_exp_neg {p c : ℝ} (hc : 0 < c) {seq : ℕ → ℕ}
    (hseq : Tendsto seq atTop atTop) :
    Tendsto (fun k ↦ (seq k : ℝ) ^ p * Real.exp (-c * (seq k : ℝ))) atTop (𝓝 0) := by
  obtain ⟨Cr, _, hr⟩ := rpow_mul_exp_neg_le p (c := c / 2) (half_pos hc)
  have h1 : ∀ᶠ k in atTop, 1 ≤ seq k := hseq (eventually_ge_atTop 1)
  have ht : Tendsto (fun k ↦ Cr * Real.exp (-(c / 2) * (seq k : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ -((c / 2) * (seq k : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.comp hseq).const_mul_atTop (half_pos hc))
    have hbot : Tendsto (fun k ↦ -(c / 2) * (seq k : ℝ)) atTop atBot :=
      hneg.congr fun k ↦ by ring
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [h1] with k hk
  have hrk := hr (seq k : ℝ) (Nat.one_le_cast.mpr hk)
  have hexp : Real.exp (-c * (seq k : ℝ)) =
      Real.exp (-(c / 2) * (seq k : ℝ)) * Real.exp (-(c / 2) * (seq k : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hrk (Real.exp_pos _).le

private theorem tendsto_card_freqShell_mul_exp_neg (d : ℕ) {c : ℝ} (hc : 0 < c) {seq : ℕ → ℕ}
    (hseq : Tendsto seq atTop atTop) :
    Tendsto (fun k ↦ ((freqShell d (seq k)).card : ℝ) * Real.exp (-c * (seq k : ℝ)))
      atTop (𝓝 0) := by
  have h1 : ∀ᶠ k in atTop, 1 ≤ seq k := hseq (eventually_ge_atTop 1)
  have ht := (tendsto_rpow_mul_exp_neg (p := (d : ℝ)) hc hseq).const_mul ((3 : ℝ) ^ d)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [h1] with k hk
  have hcard : ((freqShell d (seq k)).card : ℝ) ≤ (3 : ℝ) ^ d * (seq k : ℝ) ^ (d : ℝ) := by
    have hle : ((freqShell d (seq k)).card : ℝ) ≤ (2 * (seq k : ℝ) + 1) ^ d := by
      exact_mod_cast card_freqShell_le d (seq k)
    have h23 : 2 * (seq k : ℝ) + 1 ≤ 3 * (seq k : ℝ) := by
      have : (1 : ℝ) ≤ seq k := Nat.one_le_cast.mpr hk; linarith
    refine hle.trans ((pow_le_pow_left₀ (by positivity) h23 d).trans_eq ?_)
    rw [mul_pow, Real.rpow_natCast]
  calc ((freqShell d (seq k)).card : ℝ) * Real.exp (-c * (seq k : ℝ))
      ≤ ((3 : ℝ) ^ d * (seq k : ℝ) ^ (d : ℝ)) * Real.exp (-c * (seq k : ℝ)) := by gcongr
    _ = (3 : ℝ) ^ d * ((seq k : ℝ) ^ (d : ℝ) * Real.exp (-c * (seq k : ℝ))) := by ring

private theorem summable_card_freqShell_mul_exp (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ ↦ ((freqShell d j).card : ℝ) * Real.exp (-c * (j : ℝ)) := by
  obtain ⟨Cr, _, hr⟩ := rpow_mul_exp_neg_le (d : ℝ) (c := c / 2) (half_pos hc)
  let K : ℝ := (3 : ℝ) ^ d * max Cr 1
  have hgeom : Summable fun j : ℕ ↦ K * Real.exp (-(c / 2) * (j : ℝ)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (half_pos hc)))).congr fun j ↦ by
        rw [← Real.exp_nat_mul]; congr 1; ring).mul_left K
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hgeom
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [freqShell_zero, Finset.card_singleton, Nat.cast_one, one_mul]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h3 (le_max_right _ _)
  · have hle : ((freqShell d j).card : ℝ) ≤ (2 * (j : ℝ) + 1) ^ d := by
      exact_mod_cast card_freqShell_le d j
    have h23 : 2 * (j : ℝ) + 1 ≤ 3 * (j : ℝ) := by
      have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj; linarith
    have hcard : ((freqShell d j).card : ℝ) ≤ (3 : ℝ) ^ d * (j : ℝ) ^ (d : ℝ) :=
      hle.trans ((pow_le_pow_left₀ (by positivity) h23 d).trans_eq (by
        rw [mul_pow, Real.rpow_natCast]))
    have hrj : (j : ℝ) ^ (d : ℝ) * Real.exp (-(c / 2) * (j : ℝ)) ≤ max Cr 1 :=
      (hr (j : ℝ) (Nat.one_le_cast.mpr hj)).trans (le_max_left _ _)
    have hexp : Real.exp (-c * (j : ℝ)) =
        Real.exp (-(c / 2) * (j : ℝ)) * Real.exp (-(c / 2) * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    calc ((freqShell d j).card : ℝ) *
          (Real.exp (-(c / 2) * (j : ℝ)) * Real.exp (-(c / 2) * (j : ℝ)))
        ≤ ((3 : ℝ) ^ d * (j : ℝ) ^ (d : ℝ)) *
            (Real.exp (-(c / 2) * (j : ℝ)) * Real.exp (-(c / 2) * (j : ℝ))) := by gcongr
      _ = (3 : ℝ) ^ d * ((j : ℝ) ^ (d : ℝ) * Real.exp (-(c / 2) * (j : ℝ))) *
            Real.exp (-(c / 2) * (j : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ d * max Cr 1 * Real.exp (-(c / 2) * (j : ℝ)) := by gcongr

private theorem shellBoundConst_xNorm_sq_le {d : ℕ} {hd : 2 ≤ d} {σ s : ℝ} {hs : (d : ℝ) / 2 < s}
    {hsσ : s + 1 ≤ σ} {lam η₀ η₁ η₂ t₀ t' : ℝ} (hlam : 0 ≤ lam) (ht₀ : 0 < t₀)
    (ht' : t' ∈ Set.Icc (t₀ / 2) t₀) (hη : lam - 2 + η₀ < 0) {M₀ M₁ k₀ : ℕ} {u : Hdot d σ}
    (hu : u ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ t' M₀ M₁ k₀) (J : ℕ) :
    let C₁ : ℝ := max 1 (∑' j : ℕ, ((freqShell d j).card : ℝ) *
      Real.exp ((lam - 2 + η₀) * (t₀ / 2) * (j : ℝ)))
    xNorm d s lam t' J (Hdot.embed (by linarith : s ≤ σ) u) ^ 2 ≤ C₁ * (M₀ : ℝ) ^ 2 := by
  intro C₁
  set f := Hdot.embed (by linarith : s ≤ σ) u
  have ht'0 : 0 ≤ t' := (half_pos ht₀).le.trans ht'.1
  have hsum_exp : Summable fun j : ℕ ↦ ((freqShell d j).card : ℝ) *
      Real.exp ((lam - 2 + η₀) * (t₀ / 2) * (j : ℝ)) := by
    refine (summable_card_freqShell_mul_exp d (c := -(lam - 2 + η₀) * (t₀ / 2))
      (mul_pos (neg_pos.mpr hη) (half_pos ht₀))).congr fun j ↦ ?_
    congr 2; ring
  have hN_le (N : ℕ) : ∑ j ∈ Finset.range (N + 1),
      Real.exp (lam * t' * (j : ℝ)) * ‖projShell j f‖ ^ 2 ≤ C₁ * (M₀ : ℝ) ^ 2 := by
    have hterm (j : ℕ) : Real.exp (lam * t' * (j : ℝ)) * ‖projShell j f‖ ^ 2 ≤
        (M₀ : ℝ) ^ 2 * (((freqShell d j).card : ℝ) *
          Real.exp ((lam - 2 + η₀) * (t₀ / 2) * (j : ℝ))) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [projShell_zero_eq_zero, norm_zero, sq, mul_zero]; positivity
      · have hg1 := ((mem_goodSetMk0_iff.mp hu).1 j hj)
        rw [mem_goodSet1_iff] at hg1
        have hexp : Real.exp ((lam - 2 + η₀) * t' * (j : ℝ)) ≤
            Real.exp ((lam - 2 + η₀) * (t₀ / 2) * (j : ℝ)) := by
          rw [mul_assoc, mul_assoc]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right ht'.1 (Nat.cast_nonneg _))
              hη.le)
        calc Real.exp (lam * t' * (j : ℝ)) * ‖projShell j f‖ ^ 2
            ≤ (M₀ : ℝ) ^ 2 * (freqShell d j).card *
                Real.exp ((lam - 2 + η₀) * t' * (j : ℝ)) := hg1.1
          _ ≤ (M₀ : ℝ) ^ 2 * (freqShell d j).card *
                Real.exp ((lam - 2 + η₀) * (t₀ / 2) * (j : ℝ)) := by gcongr
          _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hsum_exp.sum_le_tsum (Finset.range (N + 1))
      fun _ _ ↦ by positivity) (sq_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)).trans
      (le_of_eq (mul_comm _ _))
  set A : ℝ := ∑ j ∈ Finset.range (J + 1), Real.exp (lam * t' * (j : ℝ)) * ‖projShell j f‖ ^ 2
  set E : ℝ := Real.exp (lam * t' * (J : ℝ))
  have hE : 0 < E := Real.exp_pos _
  have hS_le (S : Finset (Fin d → ℤ)) :
      ∑ n ∈ S, (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff (projGt J f) n‖ ^ 2 ≤
        (C₁ * (M₀ : ℝ) ^ 2 - A) / E := by
    classical
    let N : ℕ := max J (S.sup freqSq)
    have hJN : J ≤ N := le_max_left _ _
    have hE_mul : E * ∑ n ∈ S, (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff (projGt J f) n‖ ^ 2 ≤
        ∑ j ∈ Finset.Ico (J + 1) (N + 1),
          Real.exp (lam * t' * (j : ℝ)) * ‖projShell j f‖ ^ 2 := by
      let S' := S.filter fun n ↦ J < freqSq n
      let U : Finset (Fin d → ℤ) := (Finset.Ico (J + 1) (N + 1)).biUnion (freqShell d)
      have hS_filt : E * ∑ n ∈ S, (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff (projGt J f) n‖ ^ 2 =
          ∑ n ∈ S', E * ((freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff f n‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [fourierCoeff_projGt]; split_ifs <;> simp
      have hsub_SU : S' ⊆ U := fun n hn ↦ by
        rw [Finset.mem_filter] at hn
        exact Finset.mem_biUnion.mpr ⟨freqSq n, Finset.mem_Ico.mpr
          ⟨by omega, Nat.lt_succ_of_le ((Finset.le_sup hn.1).trans (le_max_right _ _))⟩,
          mem_freqShell_iff.mpr rfl⟩
      have hU_eq : ∑ n ∈ U, Real.exp (lam * t' * (freqSq n : ℝ)) *
          ((freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff f n‖ ^ 2) =
          ∑ j ∈ Finset.Ico (J + 1) (N + 1),
            Real.exp (lam * t' * (j : ℝ)) * ‖projShell j f‖ ^ 2 := by
        rw [Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ disjoint_freqShell hne]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := by rw [Finset.mem_Ico] at hj; omega
        rw [norm_projShell_sq_eq_sum hj1 f, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [mem_freqShell_iff.mp hn]
      rw [hS_filt, ← hU_eq]
      refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_SU fun _ _ _ ↦ by positivity)
      have hnJ : J < freqSq n := (Finset.mem_filter.mp hn).2
      have hexp_n : E ≤ Real.exp (lam * t' * (freqSq n : ℝ)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnJ.le) (mul_nonneg hlam ht'0))
      gcongr
    have hsum_N := hN_le N
    have hpart : Finset.range (N + 1) = Finset.range (J + 1) ∪ Finset.Ico (J + 1) (N + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega)] at hsum_N
    exact (le_div_iff₀' hE).mpr (by linarith)
  rw [xNorm_sq_eq, Hdot.norm_sq_eq_tsum (projGt J f)]
  have htsum_le := Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hS_le
  have hmul := mul_le_mul_of_nonneg_left htsum_le hE.le
  rw [mul_div_cancel₀ _ hE.ne'] at hmul
  linarith

/-! ### 3. Twice-Integrated Shell Energy Identity and Sub-Interval Helpers -/

private theorem shellEnergyDeriv_eq_goodSet1 {d : ℕ} {σ s lam : ℝ}
    (hσ : (d : ℝ) / 2 + 6 < σ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (hs_hi : s ≤ σ - 6) (j : ℕ) (t : ℝ) (u : Hdot d σ) :
    |shellEnergyDeriv d σ s lam hσ hs_hi j t u| =
      Real.exp (lam * t * (j : ℝ)) *
        |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 -
          2 * ‖projShell j (Hdot.embed hsσ u)‖ ^ 2 +
          2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
            nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ| := by
  rw [shellEnergyDeriv_def]; dsimp only
  rw [abs_mul, abs_of_pos (Real.exp_pos _),
    embed_nseBOn (by linarith : s ≤ σ - 1) hs (by linarith) u]

private theorem integral_sub_left_eq_sq_div_two (t₀ h₀ : ℝ) :
    ∫ t in (t₀ - h₀)..t₀, (t₀ - t) = h₀ ^ 2 / 2 := by
  have hd : ∀ t ∈ Set.uIcc (t₀ - h₀) t₀,
      HasDerivAt (fun τ : ℝ ↦ -(t₀ - τ) ^ 2 / 2) (t₀ - t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ t₀ - τ) (-1) t := (hasDerivAt_id t).const_sub t₀
    convert ((h1.pow 2).neg).div_const (2 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_sub_left t₀).intervalIntegrable (t₀ - h₀) t₀)]
  ring

private theorem double_integral_shellEnergy_eq {d : ℕ} {σ s lam : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs_hi : s ≤ σ - 6) {T₀ T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ T₀ T u)
    (j : ℕ) {t₀ h₀ : ℝ} (hh₀ : 0 < h₀) (htl : T₀ ≤ t₀ - h₀) (htr : t₀ ≤ T) :
    let r : ℝ → ℝ := fun t ↦
      Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2
    r t₀ = r (t₀ - h₀) + h₀ * shellEnergyDeriv d σ s lam hσ hs_hi j (t₀ - h₀) (u (t₀ - h₀)) +
      ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * shellEnergySecondDeriv d σ s lam hσ hs_hi j t (u t) := by
  intro r
  let r1 : ℝ → ℝ := fun t ↦ shellEnergyDeriv d σ s lam hσ hs_hi j t (u t)
  let r2 : ℝ → ℝ := fun t ↦ shellEnergySecondDeriv d σ s lam hσ hs_hi j t (u t)
  have hle : t₀ - h₀ ≤ t₀ := sub_le_self t₀ hh₀.le
  have hsub : Set.Icc (t₀ - h₀) t₀ ⊆ Set.Icc T₀ T := Set.Icc_subset_Icc htl htr
  have hr_cont : ContinuousOn r (Set.Icc (t₀ - h₀) t₀) :=
    ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn).mul
      ((((projShell j).continuous.comp
          (Hdot.embed (by linarith : s ≤ σ)).continuous).comp_continuousOn
        (hu.continuousOn.mono hsub)).norm.pow 2)
  have hr1_cont : ContinuousOn r1 (Set.Icc (t₀ - h₀) t₀) :=
    (continuousOn_shellEnergyDeriv hσ hs_hi hu j).mono hsub
  have hr2_cont : ContinuousOn r2 (Set.Icc (t₀ - h₀) t₀) :=
    (continuousOn_shellEnergySecondDeriv hσ hs_hi hu j).mono hsub
  let F : ℝ → ℝ := fun t ↦ (t₀ - t) * r1 t + r t
  have hF_cont : ContinuousOn F (Set.Icc (t₀ - h₀) t₀) :=
    ((continuous_sub_left t₀).continuousOn.mul hr1_cont).add hr_cont
  have hF_int : IntervalIntegrable (fun t ↦ (t₀ - t) * r2 t) volume (t₀ - h₀) t₀ :=
    ((continuous_sub_left t₀).continuousOn.mul hr2_cont).intervalIntegrable_of_Icc hle
  have hF_deriv : ∀ t ∈ Set.Ioo (t₀ - h₀) t₀, HasDerivAt F ((t₀ - t) * r2 t) t := fun t ht ↦ by
    have hnhds : Set.Icc T₀ T ∈ 𝓝 t :=
      Icc_mem_nhds (htl.trans_lt ht.1) (ht.2.trans_le htr)
    have hd_r : HasDerivAt r (r1 t) t :=
      (hasDerivWithinAt_shellEnergy hσ hs_hi hu j ⟨htl.trans ht.1.le, ht.2.le.trans htr⟩).hasDerivAt
        hnhds
    have hd_r1 : HasDerivAt r1 (r2 t) t :=
      (hasDerivWithinAt_shellEnergyDeriv hσ hs_hi hu j
        ⟨htl.trans ht.1.le, ht.2.le.trans htr⟩).hasDerivAt hnhds
    have hd_sub : HasDerivAt (fun τ : ℝ ↦ t₀ - τ) (-1) t := (hasDerivAt_id t).const_sub t₀
    convert (hd_sub.mul hd_r1).add hd_r using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hF_cont hF_deriv hF_int
  have hF0 : F t₀ = r t₀ := by simp [F]
  have hFa : F (t₀ - h₀) = h₀ * r1 (t₀ - h₀) + r (t₀ - h₀) := by simp [F]
  linarith only [hftc, hF0, hFa]

private theorem xNorm_local_subinterval_bd {d : ℕ} {σ s lam τ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (_hs : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6) (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    {t₀ h₀ T_star c C₁ : ℝ} (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hh₀_pos : 0 < h₀)
    (hh₀_hi : h₀ ≤ T_star) (ht'_ge_half : t₀ / 2 ≤ t₀ - h₀) {T₀ T : ℝ} (ht'_ge_T₀ : T₀ ≤ t₀ - h₀)
    (ht₀_le_T : t₀ ≤ T) {M₀ j_k : ℕ} (hj_pos : 1 ≤ j_k) (hτ : 0 < τ)
    (hlog_lam : lam * (T_star * (j_k : ℝ)) ≤ Real.log 2)
    (hloc : ∀ {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) (_hsσ : s ≤ σ - 6)
      {lam t₀_1 T₀ T : ℝ}, lam ∈ Set.Icc 0 2 → t₀_1 ∈ Set.Icc (t₀ / 2) t₀ →
      ∀ {J : ℕ}, 1 ≤ J → ∀ {u : ℝ → Hdot d σ}, IsMildSolutionOn d σ hσ T₀ T u →
        let u₀ := Hdot.embed (by linarith : s ≤ σ) (u T₀)
        let M := xNorm d s lam t₀_1 J u₀
        ∀ t ∈ Set.Icc T₀ (T₀ + min (localXTime c lam t₀_1 J τ M) (T - T₀)),
          xNorm d s lam t₀_1 J (Hdot.embed (by linarith : s ≤ σ) (u t)) ≤ 2 * M)
    {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ T₀ T u)
    (hM_init : xNorm d s lam (t₀ - h₀) j_k (Hdot.embed (by linarith : s ≤ σ) (u (t₀ - h₀))) ≤
      Real.sqrt C₁ * (M₀ : ℝ))
    (hT_star_eq : T_star = localXTime c lam t₀ j_k τ (Real.sqrt (8 * C₁) * (M₀ : ℝ))) :
    ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ≤
        Real.sqrt (8 * C₁) * (M₀ : ℝ) := by
  intro t ht
  set C₀ : ℝ := Real.sqrt (8 * C₁)
  set M_init := xNorm d s lam (t₀ - h₀) j_k (Hdot.embed (by linarith : s ≤ σ) (u (t₀ - h₀)))
  have hM_le_C₀ : M_init ≤ C₀ * (M₀ : ℝ) := by
    refine hM_init.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact Real.sqrt_le_sqrt (by linarith only [hC₁])
  have hT_le_loc : T_star ≤ localXTime c lam (t₀ - h₀) j_k τ M_init := by
    rw [hT_star_eq, localXTime_def, localXTime_def]
    have hM_nn : 0 ≤ M_init := xNorm_nonneg _ _ _ _ _ _
    have hrpow : (1 + C₀ * (M₀ : ℝ)) ^ (-2 : ℝ) ≤ (1 + M_init) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hM_le_C₀]) (by norm_num)
    have hexp : Real.exp (-(lam / 4 + τ) * t₀ * (j_k : ℝ)) ≤
        Real.exp (-(lam / 4 + τ) * (t₀ - h₀) * (j_k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrate : 0 ≤ (lam / 4 + τ) * (j_k : ℝ) :=
        mul_nonneg (by linarith only [hlam.1, hτ]) (Nat.cast_nonneg _)
      calc -(lam / 4 + τ) * t₀ * (j_k : ℝ)
          = -((lam / 4 + τ) * (j_k : ℝ) * t₀) := by ring
        _ ≤ -((lam / 4 + τ) * (j_k : ℝ) * (t₀ - h₀)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hh₀_pos]) hrate)
        _ = -(lam / 4 + τ) * (t₀ - h₀) * (j_k : ℝ) := by ring
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow hc.le) hexp (Real.exp_pos _).le
      (by positivity)
  have ht_loc : t ∈ Set.Icc (t₀ - h₀)
      ((t₀ - h₀) + min (localXTime c lam (t₀ - h₀) j_k τ M_init) (T - (t₀ - h₀))) := by
    have hdiff_le : t - (t₀ - h₀) ≤
        min (localXTime c lam (t₀ - h₀) j_k τ M_init) (T - (t₀ - h₀)) :=
      le_min (by linarith only [ht.2, hh₀_hi, hT_le_loc]) (by linarith only [ht.2, ht₀_le_T])
    exact ⟨ht.1, by linarith only [hdiff_le]⟩
  have ht'_mem_half : t₀ - h₀ ∈ Set.Icc (t₀ / 2) t₀ := ⟨ht'_ge_half, by linarith only [hh₀_pos]⟩
  have hu_sub : IsMildSolutionOn d σ hσ (t₀ - h₀) T u :=
    hu.mono ht'_ge_T₀ (by linarith only [ht'_ge_half, ht₀_le_T, hh₀_pos]) le_rfl
  have hstep := hloc hσ hs_hi hlam ht'_mem_half hj_pos hu_sub t ht_loc
  have hshift := xNorm_mono_time_le (d := d) (s := s) (lam := lam) ht.1 j_k
    (Hdot.embed (by linarith : s ≤ σ) (u t))
  rw [max_eq_left hlam.1] at hshift
  have hexp_2 : Real.exp (lam * (t - (t₀ - h₀)) * (j_k : ℝ) / 2) ≤ Real.sqrt 2 := by
    have harg : lam * (t - (t₀ - h₀)) * (j_k : ℝ) ≤ Real.log 2 := by
      have ht_diff : t - (t₀ - h₀) ≤ T_star := by linarith only [ht.2, hh₀_hi]
      calc lam * (t - (t₀ - h₀)) * (j_k : ℝ)
          ≤ lam * T_star * (j_k : ℝ) := by gcongr; exact hlam.1
        _ = lam * (T_star * (j_k : ℝ)) := by ring
        _ ≤ Real.log 2 := hlog_lam
    calc Real.exp (lam * (t - (t₀ - h₀)) * (j_k : ℝ) / 2)
        ≤ Real.exp (Real.log 2 / 2) := Real.exp_le_exp.mpr (by linarith only [harg])
      _ = Real.sqrt (Real.exp (Real.log 2)) := by
          rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
      _ = Real.sqrt 2 := by rw [Real.exp_log two_pos]
  have hcomb := hshift.trans (mul_le_mul hexp_2 (hstep.trans (mul_le_mul_of_nonneg_left hM_init
    two_pos.le)) (xNorm_nonneg _ _ _ _ _ _) (Real.sqrt_nonneg _))
  refine hcomb.trans_eq ?_
  have heq : 2 * (Real.sqrt 2 * Real.sqrt C₁) = Real.sqrt (8 * C₁) := by
    calc 2 * (Real.sqrt 2 * Real.sqrt C₁)
        = Real.sqrt (2 ^ 2) * (Real.sqrt 2 * Real.sqrt C₁) := by rw [Real.sqrt_sq two_pos.le]
      _ = Real.sqrt (2 ^ 2 * 2) * Real.sqrt C₁ := by
          rw [← mul_assoc, ← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (8 * C₁) := by
          rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
  calc Real.sqrt 2 * (2 * (Real.sqrt C₁ * (M₀ : ℝ)))
      = 2 * (Real.sqrt 2 * Real.sqrt C₁) * (M₀ : ℝ) := by ring
    _ = C₀ * (M₀ : ℝ) := by rw [heq]

private theorem intervalIntegral_sub_left_indicator_ge {t₀ h₀ c : ℝ} (hh₀ : 0 < h₀) (hc : 0 ≤ c)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS_sub : S ⊆ Set.Icc (t₀ - h₀) t₀)
    (hS_vol : ENNReal.ofReal (h₀ / 4) ≤ volume S)
    {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Icc (t₀ - h₀) t₀))
    (hf_pt : ∀ t ∈ Set.Icc (t₀ - h₀) t₀, S.indicator (fun _ ↦ c) t ≤ f t) :
    (h₀ / 4) * c ≤ ∫ t in (t₀ - h₀)..t₀, f t := by
  have hle : t₀ - h₀ ≤ t₀ := sub_le_self t₀ hh₀.le
  let S' := S ∩ Set.Ioc (t₀ - h₀) t₀
  have hS'm : MeasurableSet S' := hSm.inter measurableSet_Ioc
  have hS_split : S ⊆ S' ∪ ({t₀ - h₀} : Set ℝ) := fun x hx ↦ by
    have hcc := hS_sub hx
    rcases eq_or_lt_of_le hcc.1 with rfl | hgt
    · exact Or.inr rfl
    · exact Or.inl ⟨hx, hgt, hcc.2⟩
  have hvol_S' : ENNReal.ofReal (h₀ / 4) ≤ volume S' := by
    refine hS_vol.trans ((measure_mono hS_split).trans ?_)
    have hsing : volume ({t₀ - h₀} : Set ℝ) = 0 := by simp
    exact (measure_union_le _ _).trans_eq (by rw [hsing, add_zero])
  have hS'_ne_top : volume S' ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have htoReal : h₀ / 4 ≤ (volume S').toReal := by
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ h₀ / 4)]
    exact ENNReal.toReal_mono hS'_ne_top hvol_S'
  have hind_eq : ∫ t in Set.Ioc (t₀ - h₀) t₀, S'.indicator (fun _ ↦ c) t =
      (volume S').toReal * c := by
    rw [MeasureTheory.setIntegral_indicator hS'm, Set.inter_eq_right.mpr Set.inter_subset_right,
      MeasureTheory.setIntegral_const, smul_eq_mul]; rfl
  have hind_int : IntegrableOn (S'.indicator fun _ ↦ c) (Set.Ioc (t₀ - h₀) t₀) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator hS'm
  have hf_int : IntegrableOn f (Set.Ioc (t₀ - h₀) t₀) volume :=
    (hfc.intervalIntegrable_of_Icc hle).1
  have hpt_ioc : ∀ t ∈ Set.Ioc (t₀ - h₀) t₀, S'.indicator (fun _ ↦ c) t ≤ f t := fun t ht ↦ by
    refine le_trans ?_ (hf_pt t ⟨ht.1.le, ht.2⟩)
    by_cases htS : t ∈ S
    · simp [S', htS, ht]
    · simp [S', htS]
  rw [intervalIntegral.integral_of_le hle]
  calc (h₀ / 4) * c ≤ (volume S').toReal * c := mul_le_mul_of_nonneg_right htoReal hc
    _ = ∫ t in Set.Ioc (t₀ - h₀) t₀, S'.indicator (fun _ ↦ c) t := hind_eq.symm
    _ ≤ ∫ t in Set.Ioc (t₀ - h₀) t₀, f t :=
        setIntegral_mono_on hind_int hf_int measurableSet_Ioc hpt_ioc

/-! ### 4. Proposition 5.1 (`prop:lower bound`) and Corollary 5.2 (`lem:soln not too smooth`) -/

private theorem lowerBound_gPX_int {d : ℕ} {σ s : ℝ}
    (hs_hi : s ≤ σ - 6) (lam η₁ t₀ h₀ T_star C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (M₀ j_k : ℕ) (hM₀ : 1 ≤ M₀) (hj_pos : 1 ≤ j_k) (hle_h₀ : t₀ - h₀ ≤ t₀)
    (hT_pos : 0 < T_star) (hT_one : T_star ≤ 1)
    (hint_wt_le : ∫ t in (t₀ - h₀)..t₀, (t₀ - t) ≤ T_star ^ 2)
    (hjk2_exp : 2 * (j_k : ℝ) ^ (2 : ℝ) *
      Real.exp (-((lam - 3 / 2 + 2 * η₁) * t₀) * (j_k : ℝ)) ≤ 1)
    {u : ℝ → Hdot d σ}
    (hP_int : IntervalIntegrable (fun t ↦ (t₀ - t) * ((j_k : ℝ) ^ 2 *
      (Real.exp (lam * t * (j_k : ℝ)) *
        ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2))) volume (t₀ - h₀) t₀)
    (hX_int : IntervalIntegrable (fun t ↦ (t₀ - t) *
      (xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ^ A_localTheory))
      volume (t₀ - h₀) t₀)
    (hX_local : ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ≤ C₀ * (M₀ : ℝ)) :
    (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * ((j_k : ℝ) ^ 2 *
      (Real.exp (lam * t * (j_k : ℝ)) *
        ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2))) +
    (∫ t in (t₀ - h₀)..t₀, (t₀ - t) *
      (xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ^ A_localTheory)) ≤
      C₀ ^ (A_localTheory + 2) * T_star * (M₀ : ℝ) ^ (A_localTheory + 2) *
        Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by
  have _ := hs_hi
  set gP : ℝ → ℝ := fun t ↦ (j_k : ℝ) ^ 2 *
    (Real.exp (lam * t * (j_k : ℝ)) *
      ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2)
  set gX : ℝ → ℝ := fun t ↦
    xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ^ A_localTheory
  set c_bnd : ℝ := 2 * (j_k : ℝ) ^ (2 : ℝ) * (C₀ * (M₀ : ℝ)) ^ (A_localTheory + 2)
  have hpt : ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      (t₀ - t) * gP t + (t₀ - t) * gX t ≤ (t₀ - t) * c_bnd := fun t ht ↦ by
    have hxt := hX_local t ht
    have h1CM : 1 ≤ C₀ * (M₀ : ℝ) := one_le_mul_of_one_le_of_one_le hC₀ (by exact_mod_cast hM₀)
    have hr_le : Real.exp (lam * t * (j_k : ℝ)) *
        ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2 ≤ (C₀ * (M₀ : ℝ)) ^ 2 := by
      have hsh := exp_half_mul_norm_projShell_le_xNorm (lam := lam) (t₀ := t)
        (j := j_k) (J := j_k) le_rfl (Hdot.embed (by linarith : s ≤ σ) (u t))
      have hsh2 := pow_le_pow_left₀ (by positivity) (hsh.trans hxt) 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsh2
      simpa [show (2 : ℝ) * (lam * t * (j_k : ℝ) / 2) = lam * t * (j_k : ℝ) by ring] using hsh2
    have hp1 : (C₀ * (M₀ : ℝ)) ^ (2 : ℝ) ≤ (C₀ * (M₀ : ℝ)) ^ (A_localTheory + 2) :=
      Real.rpow_le_rpow_of_exponent_le h1CM (by rw [A_localTheory_def]; norm_num)
    have hp2 : (C₀ * (M₀ : ℝ)) ^ A_localTheory ≤ (C₀ * (M₀ : ℝ)) ^ (A_localTheory + 2) :=
      Real.rpow_le_rpow_of_exponent_le h1CM (by rw [A_localTheory_def]; norm_num)
    have hgP_le : gP t ≤ (j_k : ℝ) ^ (2 : ℝ) * (C₀ * (M₀ : ℝ)) ^ (A_localTheory + 2) := by
      have h1 : Real.exp (lam * t * (j_k : ℝ)) *
          ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2 ≤
          (C₀ * (M₀ : ℝ)) ^ (A_localTheory + 2) := hr_le.trans (by simpa using hp1)
      dsimp [gP]; exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by simp)
    have hgX_le : gX t ≤ (j_k : ℝ) ^ (2 : ℝ) * (C₀ * (M₀ : ℝ)) ^ (A_localTheory + 2) := by
      have h1 : gX t ≤ (C₀ * (M₀ : ℝ)) ^ A_localTheory :=
        Real.rpow_le_rpow (xNorm_nonneg _ _ _ _ _ _) hxt (by rw [A_localTheory_def]; norm_num)
      have h1j : (1 : ℝ) ≤ (j_k : ℝ) ^ (2 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hj_pos) (by norm_num)
      exact (h1.trans hp2).trans (le_mul_of_one_le_left (by positivity) h1j)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add hgP_le hgX_le).trans_eq (by dsimp [c_bnd]; ring)) (sub_nonneg.mpr ht.2)
  rw [← intervalIntegral.integral_add hP_int hX_int]
  have hcb_int : IntervalIntegrable (fun t ↦ (t₀ - t) * c_bnd) volume (t₀ - h₀) t₀ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmon := intervalIntegral.integral_mono_on hle_h₀ (hP_int.add hX_int) hcb_int hpt
  rw [intervalIntegral.integral_mul_const] at hmon
  refine hmon.trans ?_
  have hpow_mul : (C₀ * (M₀ : ℝ)) ^ (A_localTheory + 2) =
      C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2) :=
    Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
  have h2j : 2 * (j_k : ℝ) ^ (2 : ℝ) ≤ Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by
    calc 2 * (j_k : ℝ) ^ (2 : ℝ)
        = Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) *
            (2 * (j_k : ℝ) ^ (2 : ℝ) * Real.exp (-((lam - 3 / 2 + 2 * η₁) * t₀) * (j_k : ℝ))) := by
          rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
          rw [show (lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ) +
            -((lam - 3 / 2 + 2 * η₁) * t₀) * (j_k : ℝ) = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) * 1 := by gcongr
      _ = _ := mul_one _
  have hT2 : T_star ^ 2 ≤ T_star := by nlinarith only [hT_pos, hT_one]
  calc (∫ t in (t₀ - h₀)..t₀, (t₀ - t)) * c_bnd
      ≤ T_star ^ 2 * (Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) *
          (C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2))) := by
        dsimp [c_bnd]; rw [hpow_mul]; gcongr
    _ ≤ T_star * (Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) *
          (C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2))) := by gcongr
    _ = _ := by ring

private theorem lowerBound_gZ_int {d : ℕ} {σ s : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6) {T₀ T : ℝ}
    (lam δ η₂ t₀ h₀ T_star K C₀ C_B : ℝ) (hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 2)
    (hδ0 : 0 < δ) (hCB : 0 < C_B) (hle_h₀ : t₀ - h₀ ≤ t₀)
    (hh₀_hi : h₀ ≤ T_star) (ht'_ge_half : t₀ / 2 ≤ t₀ - h₀) (ht'_ge_T₀ : T₀ ≤ t₀ - h₀)
    (ht₀_le_T : t₀ ≤ T) (hK_nn : 0 ≤ K) (hC₀_nn : 0 ≤ C₀)
    (M₀ j_k : ℕ) (hj_pos : 1 ≤ j_k) (hlog_delta : δ * (T_star * (j_k : ℝ)) ≤ Real.log 2)
    (hB_exp : 2 * C_B * ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3) *
      Real.exp (-((lam - 1 - η₂ - (lam / 2 - 99 / 100 * δ)) * t₀) * (j_k : ℝ)) ≤ 1 / 256)
    (hint_wt_le : ∫ t in (t₀ - h₀)..t₀, (t₀ - t) ≤ T_star ^ 2)
    {u : ℝ → Hdot d σ} (huK : ∀ t ∈ Set.Icc T₀ T, ‖u t‖ ≤ K)
    (hBbd : ∀ (lam_1 t K_1 : ℝ), lam_1 ∈ Set.Icc 0 2 → t ∈ Set.Icc (t₀ / 2) t₀ →
      0 ≤ K_1 → ∀ (J : ℕ), 1 ≤ J → ∀ (v : Hdot d σ),
        ‖Hdot.embed (by linarith : s + 2 ≤ σ) v‖ ≤ K_1 →
        xNorm d s lam_1 t J (nseB hs (Hdot.embed (by linarith : s ≤ σ) v)
          (Hdot.embed (by linarith : s + 1 ≤ σ) v)) ^ 2 ≤
          C_B * Real.exp ((lam_1 / 2 + δ / 100) * t * (J : ℝ)) *
            (xNorm d s lam_1 t J (Hdot.embed (by linarith : s ≤ σ) v) ^ 4 +
              K_1 * xNorm d s lam_1 t J (Hdot.embed (by linarith : s ≤ σ) v) ^ 3))
    (hX_local : ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ≤ C₀ * (M₀ : ℝ))
    (hgZ_int : IntervalIntegrable (fun t ↦ (t₀ - t) * (Real.exp (-δ * t * (j_k : ℝ)) *
      xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ - 1)
        (nseBOn (by linarith) (u t))) ^ 2)) volume (t₀ - h₀) t₀) :
    ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * (Real.exp (-δ * t * (j_k : ℝ)) *
      xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ - 1)
        (nseBOn (by linarith) (u t))) ^ 2) ≤
      (1 / 256 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) := by
  set cZ : ℝ := (1 / 256 : ℝ) * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ))
  have hpt : ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      (t₀ - t) * (Real.exp (-δ * t * (j_k : ℝ)) *
        xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ - 1)
          (nseBOn (by linarith) (u t))) ^ 2) ≤ (t₀ - t) * cZ := by
    intro t ht
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have ht_half : t ∈ Set.Icc (t₀ / 2) t₀ := ⟨ht'_ge_half.trans ht.1, ht.2⟩
    have hK_emb : ‖Hdot.embed (by linarith : s + 2 ≤ σ) (u t)‖ ≤ K :=
      (Hdot.norm_embed_le _ _).trans (huK t ⟨ht'_ge_T₀.trans ht.1, ht.2.trans ht₀_le_T⟩)
    have hB_t := hBbd lam t K hlam_Icc ht_half hK_nn j_k hj_pos (u t) hK_emb
    have hB_eq : xNorm d s lam t j_k
        (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u t))) ^ 2 ≤
        C_B * Real.exp ((lam / 2 + δ / 100) * t * (j_k : ℝ)) *
          ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3) := by
      rw [embed_nseBOn (by linarith : s ≤ σ - 1) hs (by linarith) (u t)]
      have hxt := hX_local t ht
      have h1 : xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ^ 4 ≤
          (C₀ * (M₀ : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (xNorm_nonneg _ _ _ _ _ _) hxt 4
      have h2 : xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ^ 3 ≤
          (C₀ * (M₀ : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (xNorm_nonneg _ _ _ _ _ _) hxt 3
      refine hB_t.trans (mul_le_mul_of_nonneg_left (add_le_add h1
        (mul_le_mul_of_nonneg_left h2 hK_nn)) (by positivity))
    have hexp1 : Real.exp (-δ * t * (j_k : ℝ)) ≤
        Real.exp (-δ * (t₀ - h₀) * (j_k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrate : 0 ≤ δ * (j_k : ℝ) := mul_nonneg hδ0.le (Nat.cast_nonneg _)
      calc -δ * t * (j_k : ℝ) = -(δ * (j_k : ℝ) * t) := by ring
        _ ≤ -(δ * (j_k : ℝ) * (t₀ - h₀)) := neg_le_neg (mul_le_mul_of_nonneg_left ht.1 hrate)
        _ = -δ * (t₀ - h₀) * (j_k : ℝ) := by ring
    have hexp2 : Real.exp ((lam / 2 + δ / 100) * t * (j_k : ℝ)) ≤
        Real.exp ((lam / 2 + δ / 100) * t₀ * (j_k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrate : 0 ≤ (lam / 2 + δ / 100) * (j_k : ℝ) :=
        mul_nonneg (by linarith [hlam_Icc.1, hδ0]) (Nat.cast_nonneg _)
      calc (lam / 2 + δ / 100) * t * (j_k : ℝ) = (lam / 2 + δ / 100) * (j_k : ℝ) * t := by ring
        _ ≤ (lam / 2 + δ / 100) * (j_k : ℝ) * t₀ := mul_le_mul_of_nonneg_left ht.2 hrate
        _ = (lam / 2 + δ / 100) * t₀ * (j_k : ℝ) := by ring
    have hexp_del : Real.exp (δ * h₀ * (j_k : ℝ)) ≤ 2 := by
      calc Real.exp (δ * h₀ * (j_k : ℝ))
          ≤ Real.exp (δ * (T_star * (j_k : ℝ))) := Real.exp_le_exp.mpr (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hh₀_hi (Nat.cast_nonneg _)) hδ0.le)
        _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog_delta
        _ = 2 := Real.exp_log two_pos
    have hprod_exp : Real.exp (-δ * t * (j_k : ℝ)) *
        Real.exp ((lam / 2 + δ / 100) * t * (j_k : ℝ)) ≤
        2 * Real.exp ((lam / 2 - 99 / 100 * δ) * t₀ * (j_k : ℝ)) := by
      calc Real.exp (-δ * t * (j_k : ℝ)) * Real.exp ((lam / 2 + δ / 100) * t * (j_k : ℝ))
          ≤ Real.exp (-δ * (t₀ - h₀) * (j_k : ℝ)) *
              Real.exp ((lam / 2 + δ / 100) * t₀ * (j_k : ℝ)) := by gcongr
        _ = Real.exp (δ * h₀ * (j_k : ℝ)) *
              Real.exp ((lam / 2 - 99 / 100 * δ) * t₀ * (j_k : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.exp ((lam / 2 - 99 / 100 * δ) * t₀ * (j_k : ℝ)) := by gcongr
    have hexp_gap : Real.exp ((lam / 2 - 99 / 100 * δ) * t₀ * (j_k : ℝ)) =
        Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) *
          Real.exp (-((lam - 1 - η₂ - (lam / 2 - 99 / 100 * δ)) * t₀) * (j_k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-δ * t * (j_k : ℝ)) * xNorm d s lam t j_k
            (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u t))) ^ 2
        ≤ Real.exp (-δ * t * (j_k : ℝ)) * (C_B * Real.exp ((lam / 2 + δ / 100) * t * (j_k : ℝ)) *
            ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3)) := by gcongr
      _ = (Real.exp (-δ * t * (j_k : ℝ)) * Real.exp ((lam / 2 + δ / 100) * t * (j_k : ℝ))) *
            (C_B * ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3)) := by ring
      _ ≤ (2 * Real.exp ((lam / 2 - 99 / 100 * δ) * t₀ * (j_k : ℝ))) *
            (C_B * ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3)) := by gcongr
      _ = Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) *
            (2 * C_B * ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3) *
              Real.exp (-((lam - 1 - η₂ - (lam / 2 - 99 / 100 * δ)) * t₀) * (j_k : ℝ))) := by
          rw [hexp_gap]; ring
      _ ≤ Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) * (1 / 256 : ℝ) := by gcongr
      _ = cZ := by dsimp [cZ]; ring
  have hcZ_int : IntervalIntegrable (fun t ↦ (t₀ - t) * cZ) volume (t₀ - h₀) t₀ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmon := intervalIntegral.integral_mono_on hle_h₀ hgZ_int hcZ_int hpt
  rw [intervalIntegral.integral_mul_const] at hmon
  exact hmon.trans ((mul_le_mul_of_nonneg_right hint_wt_le (by positivity)).trans_eq
    (by dsimp [cZ]; ring))

private theorem lowerBound_gB_int {d : ℕ} (hd : 2 ≤ d) {σ s : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (hs_hi : s ≤ σ - 6)
    (lam η₀ η₁ η₂ T₀ T t₀ h₀ T_star : ℝ) (M₀ M₁ k₀ k : ℕ) (u : ℝ → Hdot d σ)
    (hlam_pos : 0 < lam) (hη₂ : 0 < η₂) (h_gap_lam_eta : 0 < lam - 1 - η₂)
    (hh₀_pos : 0 < h₀) (hh₀_lo : T_star / 2 ≤ h₀) (hh₀_hi : h₀ ≤ T_star)
    (hT_pos : 0 < T_star) (hk₀_k : k₀ ≤ k)
    (hlog_lam : lam * (T_star * (goodShellSeq d hd k : ℝ)) ≤ Real.log 2)
    (hgt_meas : MeasurableSet (goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u))
    (hleb_h₀ : ENNReal.ofReal (h₀ / 4) ≤ volume
      (goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u ∩ Set.Icc (t₀ - h₀) (t₀ - h₀ / 2)))
    (hgB_cont : ContinuousOn (fun t ↦ Real.exp (lam * t * (goodShellSeq d hd k : ℝ)) *
      ‖projShell (goodShellSeq d hd k) (Hdot.embed (by linarith : s ≤ σ - 1)
        (nseBOn (by linarith) (u t)))‖ ^ 2) (Set.Icc (t₀ - h₀) t₀)) :
    (1 / 64 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (goodShellSeq d hd k : ℝ)) ≤
      ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * (Real.exp (lam * t * (goodShellSeq d hd k : ℝ)) *
        ‖projShell (goodShellSeq d hd k) (Hdot.embed (by linarith : s ≤ σ - 1)
          (nseBOn (by linarith) (u t)))‖ ^ 2) := by
  have _ := hσ
  have _ := hs_hi
  set j_k := goodShellSeq d hd k
  set S_sub := goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u ∩
    Set.Icc (t₀ - h₀) (t₀ - h₀ / 2)
  have hS_meas : MeasurableSet S_sub := hgt_meas.inter measurableSet_Icc
  have hS_sub_Icc : S_sub ⊆ Set.Icc (t₀ - h₀) t₀ := fun t ht ↦
    ⟨ht.2.1, ht.2.2.trans (by linarith only [hh₀_pos])⟩
  set c_low : ℝ := (h₀ / 2) * Real.exp ((lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ))
  have hc_low_pt : ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      S_sub.indicator (fun _ ↦ c_low) t ≤
        (t₀ - t) * (Real.exp (lam * t * (j_k : ℝ)) *
          ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ - 1)
            (nseBOn (by linarith) (u t)))‖ ^ 2) := fun t ht ↦ by
    by_cases htS : t ∈ S_sub
    · rw [Set.indicator_of_mem htS]
      have hg2 := ((mem_goodSetMk0_iff.mp htS.1.2).2 k hk₀_k)
      rw [mem_goodSet2_iff] at hg2
      have hcard1 : (1 : ℝ) ≤ (freqShell d j_k).card := by
        exact_mod_cast one_le_card_goodShellSeq hd k
      have hexp_t : Real.exp ((lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ)) ≤
          Real.exp ((lam - 1 - η₂) * t * (j_k : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hrate : 0 ≤ (lam - 1 - η₂) * (j_k : ℝ) :=
          mul_nonneg h_gap_lam_eta.le (Nat.cast_nonneg _)
        calc (lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ)
            = (lam - 1 - η₂) * (j_k : ℝ) * (t₀ - h₀) := by ring
          _ ≤ (lam - 1 - η₂) * (j_k : ℝ) * t := mul_le_mul_of_nonneg_left htS.2.1 hrate
          _ = (lam - 1 - η₂) * t * (j_k : ℝ) := by ring
      have h_emb : projShell j_k (Hdot.embed (by linarith : s ≤ σ - 1)
            (nseBOn (by linarith) (u t))) =
          projShell j_k (nseB hs (Hdot.embed (by linarith : s ≤ σ) (u t))
            (Hdot.embed hsσ (u t))) := by
        rw [embed_nseBOn (by linarith : s ≤ σ - 1) hs (by linarith)]
      have hgB_lb : Real.exp ((lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ)) ≤
          Real.exp (lam * t * (j_k : ℝ)) *
            ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ - 1)
              (nseBOn (by linarith) (u t)))‖ ^ 2 := by
        rw [h_emb]
        calc Real.exp ((lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ))
            ≤ 1 * Real.exp ((lam - 1 - η₂) * t * (j_k : ℝ)) := by rwa [one_mul]
          _ ≤ ((freqShell d j_k).card : ℝ) * Real.exp ((lam - 1 - η₂) * t * (j_k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard1 (Real.exp_pos _).le
          _ ≤ _ := hg2
      have hdt : h₀ / 2 ≤ t₀ - t := by linarith only [htS.2.2]
      exact mul_le_mul hdt hgB_lb (Real.exp_pos _).le (by linarith only [hh₀_pos, htS.2.2])
    · rw [Set.indicator_of_notMem htS]
      exact mul_nonneg (sub_nonneg.mpr ht.2) (by positivity)
  have hint_ge := intervalIntegral_sub_left_indicator_ge hh₀_pos (by dsimp [c_low]; positivity)
    hS_meas hS_sub_Icc hleb_h₀ ((continuous_sub_left t₀).continuousOn.mul hgB_cont) hc_low_pt
  have hexp_shift : (1 / 2 : ℝ) * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) ≤
      Real.exp ((lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ)) := by
    have harg : (lam - 1 - η₂) * h₀ * (j_k : ℝ) ≤ Real.log 2 := by
      calc (lam - 1 - η₂) * h₀ * (j_k : ℝ)
          ≤ lam * T_star * (j_k : ℝ) := mul_le_mul (mul_le_mul (by linarith only [hη₂])
              hh₀_hi hh₀_pos.le hlam_pos.le) le_rfl (Nat.cast_nonneg _)
              (mul_nonneg hlam_pos.le hT_pos.le)
        _ = lam * (T_star * (j_k : ℝ)) := by ring
        _ ≤ Real.log 2 := hlog_lam
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-((lam - 1 - η₂) * h₀ * (j_k : ℝ))) := by
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
        _ ≤ Real.exp (-((lam - 1 - η₂) * h₀ * (j_k : ℝ))) :=
            Real.exp_le_exp.mpr (neg_le_neg harg)
    calc (1 / 2 : ℝ) * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ))
        ≤ Real.exp (-((lam - 1 - η₂) * h₀ * (j_k : ℝ))) *
            Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) := by gcongr
      _ = Real.exp ((lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hquad_h : (1 / 32 : ℝ) * T_star ^ 2 ≤ (h₀ / 4) * (h₀ / 2) := by
    have h1 : (T_star / 2) ^ 2 ≤ h₀ ^ 2 := pow_le_pow_left₀ (by positivity) hh₀_lo 2
    linarith only [h1]
  calc (1 / 64 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ))
      = ((1 / 32 : ℝ) * T_star ^ 2) *
          ((1 / 2 : ℝ) * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ))) := by ring
    _ ≤ ((h₀ / 4) * (h₀ / 2)) * Real.exp ((lam - 1 - η₂) * (t₀ - h₀) * (j_k : ℝ)) := by gcongr
    _ = (h₀ / 4) * c_low := by dsimp [c_low]; ring
    _ ≤ _ := hint_ge

/-- Proposition 5.1 (`\label{prop:lower bound}`, `\eqref{eqn:lower bound}`): quantitative lower
bound at a Lebesgue density point $t_0$ of $\mathscr{T}_{M_0, M_1, k_0}$. -/
theorem prop_lowerBound {d : ℕ} (hd : 2 ≤ d) {σ s : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
    {lam δ τ η₀ η₁ η₂ : ℝ} (hlam_gt : lam₀_localTheory < lam) (hlam_lt : lam < 2)
    (hδ0 : 0 < δ) (hδ_lt : δ < δ₀_localTheory) (_h2lamδ : 2 - lam < δ)
    (hτ : 0 < τ) (_hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₂_lt : η₂ < η_localTheory)
    (hsmall : 2 * τ + η₀ + 2 * η₁ + 2 * η₂ < (2 - lam) / 4)
    {K : ℝ} (hK : 1 ≤ K) {M₀ M₁ k₀ : ℕ} (hM₀ : 1 ≤ M₀) (_hk₀ : 1 ≤ k₀)
    {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (_hT₀T : T₀ < T) {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ T₀ T u) (huK : ∀ t ∈ Set.Icc T₀ T, ‖u t‖ ≤ K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo T₀ T)
    (ht₀_leb : IsLebesguePoint (goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
      lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u) t₀) :
    ∃ c > 0, ∃ C₀ ≥ 1, ∃ c' > 0, ∃ C ≥ 1, ∃ k₁ : ℕ, ∀ k ≥ k₁,
      let j_k := goodShellSeq d hd k
      let T_star := localXTime c lam t₀ j_k τ (C₀ * (M₀ : ℝ))
      Real.exp (lam * t₀ * (j_k : ℝ)) *
          ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ) (u t₀))‖ ^ 2 ≥
        c' * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) -
          C * T_star * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
            Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by
  have ht₀_pos : 0 < t₀ := hT₀.trans_lt ht₀.1
  have hsσ : s + 1 ≤ σ := by linarith
  have hlam_ge32 : (3 / 2 : ℝ) ≤ lam := by rw [lam₀_localTheory_def] at hlam_gt; linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_Ioo : lam ∈ Set.Ioo lam₀_localTheory 2 := ⟨hlam_gt, hlam_lt⟩
  have hδ_Ioo : δ ∈ Set.Ioo 0 δ₀_localTheory := ⟨hδ0, hδ_lt⟩
  have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 2 := ⟨hlam_pos.le, hlam_lt.le⟩
  have hη_neg : lam - 2 + η₀ < 0 := by linarith
  have h_gap_lam_eta : 0 < lam - 1 - η₂ := by rw [η_localTheory_def] at hη₂_lt; linarith
  have h_gap_delta : 0 < (lam - 1 - η₂) - (lam / 2 - 99 / 100 * δ) := by linarith
  have h_gap_eta : 0 < η_localTheory - η₂ := sub_pos.mpr hη₂_lt
  have h_gap_deriv : 0 < lam - 3 / 2 + 2 * η₁ := by linarith
  obtain ⟨h_star, hh_star, hleb⟩ := lebesguePoint_sub_interval_measure_ge ht₀_leb
  let C₁ : ℝ := max 1 (∑' j : ℕ, ((freqShell d j).card : ℝ) *
    Real.exp ((lam - 2 + η₀) * (t₀ / 2) * (j : ℝ)))
  have hC₁ : 1 ≤ C₁ := le_max_left _ _
  let C₀ : ℝ := Real.sqrt (8 * C₁)
  have hC₀ : 1 ≤ C₀ := by
    have h8 : (1 : ℝ) ≤ 8 * C₁ := by linarith
    simpa [C₀] using Real.sqrt_le_sqrt h8
  obtain ⟨c, hc, _, _, hloc⟩ := prop_localTheory_exist hs (half_pos ht₀_pos)
    (by linarith : t₀ / 2 ≤ t₀) hτ
  let t₁ : ℝ := (t₀ + T₀) / 2
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₁_T : t₁ < T := by dsimp [t₁]; linarith [ht₀.2]
  have hT₀t₁ : T₀ ≤ t₁ := by dsimp [t₁]; linarith [ht₀.1]
  obtain ⟨C_conv, hC_conv, hconv⟩ := localTheory_convexity hlam_Ioo hδ_Ioo hσ hs hs_hi ht₁_pos ht₁_T
  obtain ⟨C_B, hCB, hBbd⟩ := xNorm_nseB_sq_le_of_le hs (by linarith : s + 2 ≤ σ)
    (τ := δ / 100) (by positivity) (half_pos ht₀_pos) (by linarith : t₀ / 2 ≤ t₀)
  let C_out : ℝ := max (C₀ ^ (A_localTheory + 2)) 1
  have hC_out : 1 ≤ C_out := le_max_right _ _
  have hseq_tend : Tendsto (goodShellSeq d hd) atTop atTop :=
    (strictMono_goodShellSeq hd).tendsto_atTop
  let c_star : ℝ := c * (1 + C₀ * (M₀ : ℝ)) ^ (-2 : ℝ)
  have hc_star : 0 < c_star := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  have hT_tend : Tendsto (fun k ↦ localXTime c lam t₀ (goodShellSeq d hd k) τ (C₀ * (M₀ : ℝ)))
      atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg (p := 0) (c := (lam / 4 + τ) * t₀)
      (mul_pos (by linarith) ht₀_pos) hseq_tend).const_mul c_star
    rw [mul_zero] at h0
    refine h0.congr fun k ↦ ?_
    rw [localXTime_def]; simp only [Real.rpow_zero, one_mul, c_star]; ring_nf
  have hTj_tend : Tendsto (fun k ↦
      localXTime c lam t₀ (goodShellSeq d hd k) τ (C₀ * (M₀ : ℝ)) * (goodShellSeq d hd k : ℝ))
      atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg (p := 1) (c := (lam / 4 + τ) * t₀)
      (mul_pos (by linarith) ht₀_pos) hseq_tend).const_mul c_star
    rw [mul_zero] at h0
    refine h0.congr fun k ↦ ?_
    rw [localXTime_def]; simp only [Real.rpow_one, c_star]; ring_nf
  have h_all : ∀ᶠ k in atTop,
      k₀ ≤ k ∧
      localXTime c lam t₀ (goodShellSeq d hd k) τ (C₀ * (M₀ : ℝ)) ≤
        min h_star ((t₀ - T₀) / 2) ∧
      localXTime c lam t₀ (goodShellSeq d hd k) τ (C₀ * (M₀ : ℝ)) ≤ 1 ∧
      lam * (localXTime c lam t₀ (goodShellSeq d hd k) τ (C₀ * (M₀ : ℝ)) *
        (goodShellSeq d hd k : ℝ)) ≤ Real.log 2 ∧
      δ * (localXTime c lam t₀ (goodShellSeq d hd k) τ (C₀ * (M₀ : ℝ)) *
        (goodShellSeq d hd k : ℝ)) ≤ Real.log 2 ∧
      ((freqShell d (goodShellSeq d hd k)).card : ℝ) *
        Real.exp (-(η₁ * t₀) * (goodShellSeq d hd k : ℝ)) ≤ 1 ∧
      2 * (goodShellSeq d hd k : ℝ) ^ (2 : ℝ) *
        Real.exp (-((lam - 3 / 2 + 2 * η₁) * t₀) * (goodShellSeq d hd k : ℝ)) ≤ 1 ∧
      C_conv * K ^ 4 *
        Real.exp (-((η_localTheory - η₂) * t₀) * (goodShellSeq d hd k : ℝ)) ≤ 1 / 256 ∧
      2 * C_B * ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3) *
        Real.exp (-(((lam - 1 - η₂) - (lam / 2 - 99 / 100 * δ)) * t₀) *
          (goodShellSeq d hd k : ℝ)) ≤ 1 / 256 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ha1 := eventually_ge_atTop k₀
    have ha2 := hT_tend.eventually (ge_mem_nhds (lt_min hh_star (half_pos (sub_pos.mpr ht₀.1))))
    have ha3 := hT_tend.eventually (ge_mem_nhds one_pos)
    have hcm {f : ℕ → ℝ} (a : ℝ) (hf : Tendsto f atTop (𝓝 0)) :
        Tendsto (fun k ↦ a * f k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hf.const_mul a
    have ha4 := (hcm lam hTj_tend).eventually (ge_mem_nhds hlog2)
    have ha5 := (hcm δ hTj_tend).eventually (ge_mem_nhds hlog2)
    have ha6 := (tendsto_card_freqShell_mul_exp_neg d (mul_pos hη₁ ht₀_pos)
      hseq_tend).eventually (ge_mem_nhds one_pos)
    have ha7 := (hcm 2 (tendsto_rpow_mul_exp_neg (p := 2) (mul_pos h_gap_deriv ht₀_pos)
      hseq_tend)).eventually (ge_mem_nhds one_pos)
    have ha8 := (hcm (C_conv * K ^ 4) (tendsto_rpow_mul_exp_neg (p := 0)
      (mul_pos h_gap_eta ht₀_pos) hseq_tend)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))
    have ha9 := (hcm (2 * C_B * ((C₀ * (M₀ : ℝ)) ^ 4 + K * (C₀ * (M₀ : ℝ)) ^ 3))
      (tendsto_rpow_mul_exp_neg (p := 0) (mul_pos h_gap_delta ht₀_pos) hseq_tend)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))
    filter_upwards [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9] with
      k h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
    · simpa [mul_assoc] using h7
    · simpa using h8
    · simpa using h9
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp h_all
  refine ⟨c, hc, C₀, hC₀, 1 / 128, by norm_num, C_out, hC_out, k₁, fun k hk ↦ ?_⟩
  dsimp only
  set j_k := goodShellSeq d hd k
  set T_star := localXTime c lam t₀ j_k τ (C₀ * (M₀ : ℝ))
  obtain ⟨hk₀_k, hT_min, hT_one, hlog_lam, hlog_delta, hcard_exp, hjk2_exp, hconv_exp, hB_exp⟩ :=
    hk₁ k hk
  have hj_pos : 1 ≤ j_k := one_le_goodShellSeq hd k
  have hT_pos : 0 < T_star := localXTime_pos hc j_k (by positivity)
  have hT_le_hstar : T_star ≤ h_star := hT_min.trans (min_le_left _ _)
  have hT_le_gap : T_star ≤ (t₀ - T₀) / 2 := hT_min.trans (min_le_right _ _)
  set gtSet := goodTimes d hd σ s hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u
  have hgt_meas : MeasurableSet gtSet :=
    measurableSet_goodTimes hd hs hsσ lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ hu.continuousOn
  have hleb_T := hleb T_star hT_pos hT_le_hstar
  have hne_empty : (gtSet ∩ Set.Icc (t₀ - T_star) (t₀ - T_star / 2)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hleb_T
    exact (ENNReal.ofReal_pos.mpr (by positivity)).not_ge hleb_T
  obtain ⟨t', ht'_gt, ht'_Icc⟩ := hne_empty
  set h₀ : ℝ := t₀ - t'
  have hh₀_lo : T_star / 2 ≤ h₀ := by dsimp [h₀]; linarith only [ht'_Icc.2]
  have hh₀_hi : h₀ ≤ T_star := by dsimp [h₀]; linarith only [ht'_Icc.1]
  have hh₀_pos : 0 < h₀ := (half_pos hT_pos).trans_le hh₀_lo
  have hle_h₀ : t₀ - h₀ ≤ t₀ := sub_le_self t₀ hh₀_pos.le
  have ht'_eq : t₀ - h₀ = t' := by dsimp [h₀]; ring
  have ht'_ge_t1 : t₁ ≤ t₀ - h₀ := by rw [ht'_eq]; dsimp [t₁]; linarith only [ht'_Icc.1, hT_le_gap]
  have ht'_ge_half : t₀ / 2 ≤ t₀ - h₀ := by
    dsimp only [t₁] at ht'_ge_t1; linarith only [ht'_ge_t1, hT₀]
  have ht'_ge_T₀ : T₀ ≤ t₀ - h₀ := hT₀t₁.trans ht'_ge_t1
  have ht'_mem_half : t₀ - h₀ ∈ Set.Icc (t₀ / 2) t₀ := ⟨ht'_ge_half, hle_h₀⟩
  have ht'_good : u (t₀ - h₀) ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (t₀ - h₀) M₀ M₁ k₀ := by
    rw [ht'_eq]; exact ht'_gt.2
  have hM_init : xNorm d s lam (t₀ - h₀) j_k (Hdot.embed (by linarith : s ≤ σ) (u (t₀ - h₀))) ≤
      Real.sqrt C₁ * (M₀ : ℝ) := by
    have hsq := shellBoundConst_xNorm_sq_le hlam_pos.le ht₀_pos ht'_mem_half hη_neg ht'_good j_k
    refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hX_local : ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ≤ C₀ * (M₀ : ℝ) :=
    xNorm_local_subinterval_bd hσ hs hs_hi hlam_Icc hc (by positivity) hh₀_pos hh₀_hi
      ht'_ge_half ht'_ge_T₀ ht₀.2.le hj_pos hτ hlog_lam
      (fun {σ'} hσ' hs' {lam' t₀' T₀' T'} hlam' ht₀' {J'} hJ' {u'} hu' t' ht' ↦
        (hloc hσ' hs' hlam' ht₀' hJ' hu' t' ht').1)
      hu hM_init rfl
  let r : ℝ → ℝ := fun t ↦
    Real.exp (lam * t * (j_k : ℝ)) *
      ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2
  let r1 : ℝ → ℝ := fun t ↦ shellEnergyDeriv d σ s lam hσ hs_hi j_k t (u t)
  let r2 : ℝ → ℝ := fun t ↦ shellEnergySecondDeriv d σ s lam hσ hs_hi j_k t (u t)
  let gB : ℝ → ℝ := fun t ↦ Real.exp (lam * t * (j_k : ℝ)) *
    ‖projShell j_k (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u t)))‖ ^ 2
  let gP : ℝ → ℝ := fun t ↦ (j_k : ℝ) ^ 2 * r t
  let gX : ℝ → ℝ := fun t ↦ xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ) (u t)) ^
    A_localTheory
  let gZ : ℝ → ℝ := fun t ↦ Real.exp (-δ * t * (j_k : ℝ)) *
    xNorm d s lam t j_k (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u t))) ^ 2
  let gC : ℝ → ℝ := fun t ↦ C_conv * K ^ 4 * Real.exp ((lam - 1 - η_localTheory) * (j_k : ℝ) * t)
  have hu_sub : ContinuousOn u (Set.Icc (t₀ - h₀) t₀) :=
    hu.continuousOn.mono (Set.Icc_subset_Icc ht'_ge_T₀ ht₀.2.le)
  have hb_sub : ContinuousOn (fun t ↦ Hdot.embed (by linarith : s ≤ σ - 1)
      (nseBOn (by linarith) (u t))) (Set.Icc (t₀ - h₀) t₀) :=
    ((Hdot.embed _).continuous.comp (continuous_nseBOn _)).comp_continuousOn hu_sub
  have hgB_c : ContinuousOn gB (Set.Icc (t₀ - h₀) t₀) :=
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul
      continuous_const)).continuousOn).mul
      (((projShell j_k).continuous.comp_continuousOn hb_sub).norm.pow 2)
  have hgP_c : ContinuousOn gP (Set.Icc (t₀ - h₀) t₀) := continuousOn_const.mul
    (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul
      continuous_const)).continuousOn).mul (((projShell j_k).continuous.comp
        (Hdot.embed (by linarith : s ≤ σ)).continuous).comp_continuousOn hu_sub |>.norm.pow 2))
  have hxNorm_pair_c {s' : ℝ} {f : ℝ → Hdot d s'} (hf : ContinuousOn f (Set.Icc (t₀ - h₀) t₀)) :
      ContinuousOn (fun t ↦ xNorm d s' lam t j_k (f t)) (Set.Icc (t₀ - h₀) t₀) := by
    rw [show (fun τ ↦ xNorm d s' lam τ j_k (f τ)) = fun τ ↦ Real.sqrt ((∑ j ∈ Finset.range
        (j_k + 1), Real.exp (lam * τ * (j : ℝ)) * ‖projShell j (f τ)‖ ^ 2) +
        Real.exp (lam * τ * (j_k : ℝ)) * ‖projGt j_k (f τ)‖ ^ 2) from
      funext fun τ ↦ xNorm_def ..]
    have hsum_c : ContinuousOn (fun τ ↦ ∑ j ∈ Finset.range (j_k + 1),
        Real.exp (lam * τ * (j : ℝ)) * ‖projShell j (f τ)‖ ^ 2) (Set.Icc (t₀ - h₀) t₀) := by
      suffices ∀ m : ℕ, ContinuousOn (fun τ ↦ ∑ j ∈ Finset.range m,
          Real.exp (lam * τ * (j : ℝ)) * ‖projShell j (f τ)‖ ^ 2) (Set.Icc (t₀ - h₀) t₀) from
        this (j_k + 1)
      intro m; induction m with
      | zero => simp [continuousOn_const]
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul
          continuous_const)).continuousOn).mul
          (((projShell m).continuous.comp_continuousOn hf).norm.pow 2))
    refine ContinuousOn.sqrt (hsum_c.add ?_)
    exact ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul
      continuous_const)).continuousOn).mul
      (((projGt j_k).continuous.comp_continuousOn hf).norm.pow 2)
  have hgX_c : ContinuousOn gX (Set.Icc (t₀ - h₀) t₀) := by
    have hx := hxNorm_pair_c
      ((Hdot.embed (by linarith : s ≤ σ)).continuous.comp_continuousOn hu_sub)
    refine fun t ht ↦ ((hx t ht).rpow continuousWithinAt_const (Or.inr ?_))
    rw [A_localTheory_def]; norm_num
  have hgZ_c : ContinuousOn gZ (Set.Icc (t₀ - h₀) t₀) :=
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul
      continuous_const)).continuousOn).mul ((hxNorm_pair_c hb_sub).pow 2)
  have hgC_c : ContinuousOn gC (Set.Icc (t₀ - h₀) t₀) :=
    continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn
  have hwt : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (t₀ - h₀) t₀) →
      IntervalIntegrable (fun t ↦ (t₀ - t) * f t) volume (t₀ - h₀) t₀ := fun f hf ↦
    ((continuous_sub_left t₀).continuousOn.mul hf).intervalIntegrable_of_Icc hle_h₀
  have hr2_int := hwt r2 ((continuousOn_shellEnergySecondDeriv hσ hs_hi hu j_k).mono
    (Set.Icc_subset_Icc ht'_ge_T₀ ht₀.2.le))
  have hconv_pt : ∀ t ∈ Set.Icc (t₀ - h₀) t₀,
      (t₀ - t) * (gB t - gP t - gZ t - gX t - gC t) ≤ (t₀ - t) * r2 t := fun t ht ↦ by
    have hcv := mul_le_mul_of_nonneg_left (hconv hT₀ hT₀t₁ hK hj_pos le_rfl u hu huK t
      ⟨ht'_ge_t1.trans ht.1, ht.2.trans ht₀.2.le⟩) (sub_nonneg.mpr ht.2)
    convert hcv using 2
    dsimp only [gB, gP, gZ, gX, gC, r]; ring
  have hdouble :=
    double_integral_shellEnergy_eq (lam := lam) hσ hs_hi hu j_k hh₀_pos ht'_ge_T₀ ht₀.2.le
  have hr_int_le :
      (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gB t) -
      (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gP t) -
      (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gZ t) -
      (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gX t) -
      (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gC t) ≤
      ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * r2 t := by
    have h1 := hwt gB hgB_c; have h2 := hwt gP hgP_c; have h3 := hwt gZ hgZ_c
    have h4 := hwt gX hgX_c; have h5 := hwt gC hgC_c
    have heq_int : ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * (gB t - gP t - gZ t - gX t - gC t) =
        (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gB t) - (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gP t) -
        (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gZ t) - (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gX t) -
        (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gC t) := by
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub (((h1.sub h2).sub h3).sub h4) h5,
        intervalIntegral.integral_sub ((h1.sub h2).sub h3) h4,
        intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2]
    rw [← heq_int]
    exact intervalIntegral.integral_mono_on hle_h₀
      (hwt _ ((((hgB_c.sub hgP_c).sub hgZ_c).sub hgX_c).sub hgC_c)) hr2_int hconv_pt
  have hr_init_nn : 0 ≤ r (t₀ - h₀) := by dsimp [r]; positivity
  have hr1_lb : -((M₁ : ℝ) ^ 2 * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) * T_star) ≤
      h₀ * r1 (t₀ - h₀) := by
    have hg1 := ((mem_goodSetMk0_iff.mp ht'_good).1 j_k hj_pos)
    rw [mem_goodSet1_iff, ← shellEnergyDeriv_eq_goodSet1 hσ hs hsσ hs_hi j_k (t₀ - h₀)
      (u (t₀ - h₀))] at hg1
    have hcard_le : ((freqShell d j_k).card : ℝ) ≤ Real.exp (η₁ * t₀ * (j_k : ℝ)) := by
      calc ((freqShell d j_k).card : ℝ)
          = Real.exp (η₁ * t₀ * (j_k : ℝ)) *
              (((freqShell d j_k).card : ℝ) * Real.exp (-(η₁ * t₀) * (j_k : ℝ))) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
              show η₁ * t₀ * (j_k : ℝ) + -(η₁ * t₀) * (j_k : ℝ) = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ Real.exp (η₁ * t₀ * (j_k : ℝ)) * 1 := by gcongr
        _ = _ := mul_one _
    have hexp_t : Real.exp ((lam - 3 / 2 + η₁) * (t₀ - h₀) * (j_k : ℝ)) ≤
        Real.exp ((lam - 3 / 2 + η₁) * t₀ * (j_k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrate : 0 ≤ (lam - 3 / 2 + η₁) * (j_k : ℝ) :=
        mul_nonneg (by linarith only [hlam_ge32, hη₁]) (Nat.cast_nonneg _)
      calc (lam - 3 / 2 + η₁) * (t₀ - h₀) * (j_k : ℝ)
          = (lam - 3 / 2 + η₁) * (j_k : ℝ) * (t₀ - h₀) := by ring
        _ ≤ (lam - 3 / 2 + η₁) * (j_k : ℝ) * t₀ := mul_le_mul_of_nonneg_left hle_h₀ hrate
        _ = (lam - 3 / 2 + η₁) * t₀ * (j_k : ℝ) := by ring
    have hr1_neg : -((M₁ : ℝ) ^ 2 * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ))) ≤
        r1 (t₀ - h₀) := by
      have h1 : |r1 (t₀ - h₀)| ≤
          (M₁ : ℝ) ^ 2 * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by
        calc |r1 (t₀ - h₀)|
            ≤ (M₁ : ℝ) ^ 2 * (freqShell d j_k).card *
                Real.exp ((lam - 3 / 2 + η₁) * (t₀ - h₀) * (j_k : ℝ)) := hg1.2
          _ ≤ (M₁ : ℝ) ^ 2 * Real.exp (η₁ * t₀ * (j_k : ℝ)) *
                Real.exp ((lam - 3 / 2 + η₁) * t₀ * (j_k : ℝ)) := by gcongr
          _ = (M₁ : ℝ) ^ 2 * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith only [(abs_le.mp h1).1]
    calc -((M₁ : ℝ) ^ 2 * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) * T_star)
        ≤ -((M₁ : ℝ) ^ 2 * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) * h₀) := by
          gcongr
      _ = h₀ * -((M₁ : ℝ) ^ 2 * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ))) := by ring
      _ ≤ h₀ * r1 (t₀ - h₀) := mul_le_mul_of_nonneg_left hr1_neg hh₀_pos.le
  have hint_wt_le : ∫ t in (t₀ - h₀)..t₀, (t₀ - t) ≤ T_star ^ 2 := by
    rw [integral_sub_left_eq_sq_div_two]
    have hsq : h₀ ^ 2 ≤ T_star ^ 2 := pow_le_pow_left₀ hh₀_pos.le hh₀_hi 2
    linarith only [hsq, sq_nonneg h₀]
  have hgP_X_int : (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gP t) +
      (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gX t) ≤
      C₀ ^ (A_localTheory + 2) * T_star * (M₀ : ℝ) ^ (A_localTheory + 2) *
        Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) :=
    lowerBound_gPX_int hs_hi lam η₁ t₀ h₀ T_star C₀ hC₀ M₀ j_k hM₀ hj_pos hle_h₀
      hT_pos hT_one hint_wt_le hjk2_exp (hwt gP hgP_c) (hwt gX hgX_c) hX_local
  have hgC_int : ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gC t ≤
      (1 / 256 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) := by
    set cC : ℝ := (1 / 256 : ℝ) * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ))
    have hpt : ∀ t ∈ Set.Icc (t₀ - h₀) t₀, (t₀ - t) * gC t ≤ (t₀ - t) * cC := by
      intro t ht
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
      have hexp_t : Real.exp ((lam - 1 - η_localTheory) * (j_k : ℝ) * t) ≤
          Real.exp ((lam - 1 - η_localTheory) * t₀ * (j_k : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hrate : 0 ≤ (lam - 1 - η_localTheory) * (j_k : ℝ) :=
          mul_nonneg (by rw [η_localTheory_def]; linarith only [hlam_ge32]) (Nat.cast_nonneg _)
        calc (lam - 1 - η_localTheory) * (j_k : ℝ) * t
            ≤ (lam - 1 - η_localTheory) * (j_k : ℝ) * t₀ := mul_le_mul_of_nonneg_left ht.2 hrate
          _ = (lam - 1 - η_localTheory) * t₀ * (j_k : ℝ) := by ring
      have hexp_split : Real.exp ((lam - 1 - η_localTheory) * t₀ * (j_k : ℝ)) =
          Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) *
            Real.exp (-((η_localTheory - η₂) * t₀) * (j_k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc C_conv * K ^ 4 * Real.exp ((lam - 1 - η_localTheory) * (j_k : ℝ) * t)
          ≤ C_conv * K ^ 4 * Real.exp ((lam - 1 - η_localTheory) * t₀ * (j_k : ℝ)) := by gcongr
        _ = Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) *
              (C_conv * K ^ 4 * Real.exp (-((η_localTheory - η₂) * t₀) * (j_k : ℝ))) := by
            rw [hexp_split]; ring
        _ ≤ Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) * (1 / 256 : ℝ) := by gcongr
        _ = cC := by dsimp [cC]; ring
    have hmon := intervalIntegral.integral_mono_on hle_h₀ (hwt gC hgC_c)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
    rw [intervalIntegral.integral_mul_const] at hmon
    exact hmon.trans ((mul_le_mul_of_nonneg_right hint_wt_le (by positivity)).trans_eq
      (by dsimp [cC]; ring))
  have hgZ_int : ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gZ t ≤
      (1 / 256 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) :=
    lowerBound_gZ_int hσ hs hs_hi lam δ η₂ t₀ h₀ T_star K C₀ C_B hlam_Icc hδ0 hCB hle_h₀
      hh₀_hi ht'_ge_half ht'_ge_T₀ ht₀.2.le (by positivity) (by positivity) M₀ j_k
      hj_pos hlog_delta hB_exp hint_wt_le huK hBbd hX_local (hwt gZ hgZ_c)
  have hgB_int : (1 / 64 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) ≤
      ∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gB t :=
    lowerBound_gB_int hd hσ hs hsσ hs_hi lam η₀ η₁ η₂ T₀ T t₀ h₀ T_star M₀ M₁ k₀ k u
      hlam_pos hη₂ h_gap_lam_eta hh₀_pos hh₀_lo hh₀_hi hT_pos hk₀_k hlog_lam hgt_meas
      (hleb h₀ hh₀_pos (hh₀_hi.trans hT_le_hstar)) hgB_c
  have hcomb : (1 / 128 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) -
      (C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) * T_star *
        Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) ≤ r t₀ := by
    have hmain : (1 / 128 : ℝ) * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) ≤
        (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gB t) -
        (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gZ t) -
        (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gC t) := by linarith only [hgB_int, hgZ_int, hgC_int]
    have herr : -((C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
          T_star * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ))) ≤
        h₀ * r1 (t₀ - h₀) - (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gP t) -
          (∫ t in (t₀ - h₀)..t₀, (t₀ - t) * gX t) := by linarith only [hr1_lb, hgP_X_int]
    linarith only [hdouble, hmain, herr, hr_init_nn, hr_int_le]
  have hCout_le : C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2 ≤
      C_out * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) := by
    have h1 : C₀ ^ (A_localTheory + 2) ≤ C_out := le_max_left _ _
    have h2 : (1 : ℝ) ≤ C_out := hC_out
    calc C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2
        ≤ C_out * (M₀ : ℝ) ^ (A_localTheory + 2) + C_out * (M₁ : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
            (le_mul_of_one_le_left (by positivity) h2)
      _ = C_out * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) := by ring
  have herr_mono : (C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
        T_star * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) ≤
      C_out * T_star * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
        Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by
    calc (C₀ ^ (A_localTheory + 2) * (M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
          T_star * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ))
        ≤ C_out * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
            T_star * Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by gcongr
      _ = _ := by ring
  exact le_trans (by linarith only [herr_mono]) hcomb

/-- First part of Corollary 5.2: $\mathscr{T}_{M_0, M_1, k_0}$
contains none of its Lebesgue density points. -/
theorem not_isLebesguePoint_goodTimes {d : ℕ} (hd : 2 ≤ d) {σ s : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
    {lam δ τ η₀ η₁ η₂ : ℝ} (hlam_gt : lam₀_localTheory < lam) (hlam_lt : lam < 2)
    (hδ0 : 0 < δ) (hδ_lt : δ < δ₀_localTheory) (h2lamδ : 2 - lam < δ)
    (hτ : 0 < τ) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₂_lt : η₂ < η_localTheory)
    (hsmall : 2 * τ + η₀ + 2 * η₁ + 2 * η₂ < (2 - lam) / 4)
    {M₀ M₁ k₀ : ℕ} (hM₀ : 1 ≤ M₀) (hk₀ : 1 ≤ k₀)
    {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT₀T : T₀ < T) {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ T₀ T u) (t₀ : ℝ) :
    ¬ IsLebesguePoint (goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
        lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u) t₀ := by
  intro ht₀_leb
  have ht₀_Icc : t₀ ∈ Set.Icc T₀ T := ht₀_leb.mem.1
  have ht₀_Ioo : t₀ ∈ Set.Ioo T₀ T := by
    have hratio_gt : ∀ x : ℝ, (x = T₀ ∨ x = T) → ¬ IsLebesguePoint
        (goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u) x := by
      intro x hx hleb
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (3 / 4 : ℝ) <
          volume (goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
            lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u ∩ Metric.closedBall x r) /
          volume (Metric.closedBall x r) :=
        hleb.tendsto (Ioi_mem_nhds (((ENNReal.ofReal_lt_ofReal_iff one_pos).mpr
          (by norm_num)).trans_eq ENNReal.ofReal_one))
      obtain ⟨r, hr_gt, hr_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      have hvol_le : volume (goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
          lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u ∩ Metric.closedBall x r) ≤ ENNReal.ofReal r := by
        rcases hx with hx0 | hxT
        · have hsub : goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
              lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u ∩ Metric.closedBall x r ⊆
              Set.Icc T₀ (T₀ + r) := fun y ⟨hyS, hyB⟩ ↦ by
            rw [hx0, Real.closedBall_eq_Icc, Set.mem_Icc] at hyB
            exact ⟨hyS.1.1, hyB.2⟩
          exact (measure_mono hsub).trans (by
            rw [Real.volume_Icc, show T₀ + r - T₀ = r by ring])
        · have hsub : goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
              lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u ∩ Metric.closedBall x r ⊆
              Set.Icc (T - r) T := fun y ⟨hyS, hyB⟩ ↦ by
            rw [hxT, Real.closedBall_eq_Icc, Set.mem_Icc] at hyB
            exact ⟨hyB.1, hyS.1.2⟩
          exact (measure_mono hsub).trans (by
            rw [Real.volume_Icc, show T - (T - r) = r by ring])
      have hvol_cb : volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
        rw [Real.closedBall_eq_Icc, Real.volume_Icc]; congr 1; ring
      have hdiv_le : volume (goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
          lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u ∩ Metric.closedBall x r) /
          volume (Metric.closedBall x r) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
        refine (ENNReal.div_le_div_right hvol_le _).trans ?_
        rw [hvol_cb, ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr
          (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith only)
      have hcontr : ENNReal.ofReal (3 / 4 : ℝ) < ENNReal.ofReal (1 / 2 : ℝ) :=
        hr_gt.trans_le hdiv_le
      exact absurd ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hcontr) (by norm_num)
    refine ⟨lt_of_le_of_ne ht₀_Icc.1 (fun h ↦ hratio_gt t₀ (Or.inl h.symm) ht₀_leb),
      lt_of_le_of_ne ht₀_Icc.2 (fun h ↦ hratio_gt t₀ (Or.inr h) ht₀_leb)⟩
  obtain ⟨K₀, hK₀⟩ :=
    (isCompact_Icc (a := T₀) (b := T)).exists_bound_of_continuousOn hu.continuousOn
  set K : ℝ := max K₀ 1
  have hK : 1 ≤ K := le_max_right _ _
  have huK : ∀ t ∈ Set.Icc T₀ T, ‖u t‖ ≤ K := fun t ht ↦ (hK₀ t ht).trans (le_max_left _ _)
  obtain ⟨c, hc, C₀, hC₀, c', hc', C, hC, k₁, hk₁⟩ := prop_lowerBound hd hσ hs hs_hi hlam_gt hlam_lt
    hδ0 hδ_lt h2lamδ hτ hη₀ hη₁ hη₂ hη₂_lt hsmall hK hM₀ hk₀ hT₀ hT₀T hu huK ht₀_Ioo ht₀_leb
  have ht₀_pos : 0 < t₀ := hT₀.trans_lt ht₀_Ioo.1
  set c_star : ℝ := c * (1 + C₀ * (M₀ : ℝ)) ^ (-2 : ℝ)
  have hc_star : 0 < c_star := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  set a₀ : ℝ := lam / 2 - 1 - η₂ - 2 * τ
  set g₁ : ℝ := (a₀ - (lam - 2 + η₀)) * t₀
  set g₂ : ℝ := (a₀ - (3 / 4 * lam - 3 / 2 + 2 * η₁ - τ)) * t₀
  have hg₁ : 0 < g₁ := mul_pos
    (by dsimp [g₁, a₀]; linarith only [hsmall, hlam_lt, hτ, hη₀, hη₁, hη₂]) ht₀_pos
  have hg₂ : 0 < g₂ := mul_pos
    (by dsimp [g₂, a₀]; linarith only [hsmall, hlam_lt, hτ, hη₀, hη₁, hη₂]) ht₀_pos
  set B₁ : ℝ := C * c_star * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2)
  have hseq_tend : Tendsto (goodShellSeq d hd) atTop atTop :=
    (strictMono_goodShellSeq hd).tendsto_atTop
  have hlim_rhs : Tendsto (fun k ↦
      (M₀ : ℝ) ^ 2 * ((freqShell d (goodShellSeq d hd k)).card : ℝ) *
        Real.exp (-g₁ * (goodShellSeq d hd k : ℝ)) +
      B₁ * Real.exp (-g₂ * (goodShellSeq d hd k : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_card_freqShell_mul_exp_neg d hg₁ hseq_tend).const_mul ((M₀ : ℝ) ^ 2))
    have h2 := ((tendsto_rpow_mul_exp_neg (p := 0) hg₂ hseq_tend).const_mul B₁)
    simpa [mul_assoc, mul_zero, add_zero] using h1.add h2
  have hbd_k : ∀ k ≥ k₁, c' * c_star ^ 2 ≤
      (M₀ : ℝ) ^ 2 * ((freqShell d (goodShellSeq d hd k)).card : ℝ) *
        Real.exp (-g₁ * (goodShellSeq d hd k : ℝ)) +
      B₁ * Real.exp (-g₂ * (goodShellSeq d hd k : ℝ)) := fun k hk ↦ by
    set j_k := goodShellSeq d hd k
    set T_star := localXTime c lam t₀ j_k τ (C₀ * (M₀ : ℝ))
    have hT_eq : T_star = c_star * Real.exp (-(lam / 4 + τ) * t₀ * (j_k : ℝ)) := by
      dsimp only [T_star]; rw [localXTime_def]
    have hlow := hk₁ k hk
    have hj_pos : 1 ≤ j_k := one_le_goodShellSeq hd k
    have hg1 := ((mem_goodSetMk0_iff.mp ht₀_leb.mem.2).1 j_k hj_pos)
    rw [mem_goodSet1_iff] at hg1
    have hcomb : c' * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) ≤
        (M₀ : ℝ) ^ 2 * (freqShell d j_k).card * Real.exp ((lam - 2 + η₀) * t₀ * (j_k : ℝ)) +
        C * T_star * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
          Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) := by
      linarith only [hlow, hg1.1]
    have hexp_pos : 0 < Real.exp (-a₀ * t₀ * (j_k : ℝ)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hcomb hexp_pos.le
    have hlhs_eq : c' * T_star ^ 2 * Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) *
        Real.exp (-a₀ * t₀ * (j_k : ℝ)) = c' * c_star ^ 2 := by
      rw [hT_eq, mul_pow, ← Real.exp_nat_mul]
      calc c' * (c_star ^ 2 * Real.exp ((2 : ℕ) * (-(lam / 4 + τ) * t₀ * (j_k : ℝ)))) *
            Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) * Real.exp (-a₀ * t₀ * (j_k : ℝ))
          = c' * c_star ^ 2 * (Real.exp ((2 : ℕ) * (-(lam / 4 + τ) * t₀ * (j_k : ℝ))) *
              Real.exp ((lam - 1 - η₂) * t₀ * (j_k : ℝ)) * Real.exp (-a₀ * t₀ * (j_k : ℝ))) := by
            ring
        _ = c' * c_star ^ 2 * Real.exp 0 := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; dsimp [a₀]; ring
        _ = c' * c_star ^ 2 := by rw [Real.exp_zero, mul_one]
    have hrhs1_eq : (M₀ : ℝ) ^ 2 * (freqShell d j_k).card *
        Real.exp ((lam - 2 + η₀) * t₀ * (j_k : ℝ)) * Real.exp (-a₀ * t₀ * (j_k : ℝ)) =
        (M₀ : ℝ) ^ 2 * (freqShell d j_k).card * Real.exp (-g₁ * (j_k : ℝ)) := by
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]; congr 2; dsimp [g₁]; ring
    have hrhs2_eq : C * T_star * ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
        Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) * Real.exp (-a₀ * t₀ * (j_k : ℝ)) =
        B₁ * Real.exp (-g₂ * (j_k : ℝ)) := by
      rw [hT_eq]
      calc C * (c_star * Real.exp (-(lam / 4 + τ) * t₀ * (j_k : ℝ))) *
            ((M₀ : ℝ) ^ (A_localTheory + 2) + (M₁ : ℝ) ^ 2) *
            Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) * Real.exp (-a₀ * t₀ * (j_k : ℝ))
          = B₁ * (Real.exp (-(lam / 4 + τ) * t₀ * (j_k : ℝ)) *
              Real.exp ((lam - 3 / 2 + 2 * η₁) * t₀ * (j_k : ℝ)) *
              Real.exp (-a₀ * t₀ * (j_k : ℝ))) := by dsimp [B₁]; ring
        _ = B₁ * Real.exp (-g₂ * (j_k : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [g₂]; ring
    rw [hlhs_eq, add_mul, hrhs1_eq, hrhs2_eq] at hmul
    exact hmul
  have hle0 : c' * c_star ^ 2 ≤ 0 :=
    ge_of_tendsto hlim_rhs (eventually_atTop.mpr ⟨k₁, hbd_k⟩)
  linarith only [hle0, mul_pos hc' (sq_pos_of_pos hc_star)]

/-- Corollary 5.2: for any mild solution $u$ on $[T_0, T]$,
the set of good Gaussian times $\mathscr{T}_{M_0, M_1, k_0}$ has Lebesgue measure zero. -/
theorem cor_solnNotTooSmooth {d : ℕ} (hd : 2 ≤ d) {σ s : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
    {lam δ τ η₀ η₁ η₂ : ℝ} (hlam_gt : lam₀_localTheory < lam) (hlam_lt : lam < 2)
    (hδ0 : 0 < δ) (hδ_lt : δ < δ₀_localTheory) (h2lamδ : 2 - lam < δ)
    (hτ : 0 < τ) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₂_lt : η₂ < η_localTheory)
    (hsmall : 2 * τ + η₀ + 2 * η₁ + 2 * η₂ < (2 - lam) / 4)
    {M₀ M₁ k₀ : ℕ} (hM₀ : 1 ≤ M₀) (hk₀ : 1 ≤ k₀)
    {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT₀T : T₀ < T) {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ T₀ T u) :
    volume (goodTimes d hd σ s hs (by linarith : s + 1 ≤ σ)
      lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀ u) = 0 := by
  by_contra hne
  obtain ⟨t₀, ht₀⟩ := exists_isLebesguePoint
    (measurableSet_goodTimes hd hs (by linarith : s + 1 ≤ σ) lam η₀ η₁ η₂ T₀ T M₀ M₁ k₀
      hu.continuousOn) hne
  exact not_isLebesguePoint_goodTimes hd hσ hs hs_hi hlam_gt hlam_lt hδ0 hδ_lt h2lamδ
    hτ hη₀ hη₁ hη₂ hη₂_lt hsmall hM₀ hk₀ hT₀ hT₀T hu t₀ ht₀

/-- Existence of concrete admissible exponents $(\lambda, \delta, \tau, \eta_0, \eta_1, \eta_2)$
satisfying all requirements of `\eqref{eqn:param1}`–`\eqref{eqn:param2}` and Proposition 3.1. -/
theorem exists_sing_exponents :
    ∃ lam δ τ η₀ η₁ η₂ : ℝ,
      1 < lam ∧ lam₀_localTheory < lam ∧ lam < 2 ∧
      0 < δ ∧ δ < δ₀_localTheory ∧ 2 - lam < δ ∧
      0 < τ ∧ 0 < η₀ ∧ 0 < η₁ ∧ 0 < η₂ ∧ η₂ < η_localTheory ∧
      2 * τ + η₀ + 2 * η₁ + 2 * η₂ < (2 - lam) / 4 := by
  refine ⟨399 / 200, 1 / 40, 1 / 8000, 1 / 8000, 1 / 8000, 1 / 8000, ?_⟩
  rw [lam₀_localTheory_def, δ₀_localTheory_def, η_localTheory_def]
  norm_num

end Papers.arxiv_2610_23591
