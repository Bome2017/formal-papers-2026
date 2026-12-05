module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojević, Benny Sudakov, "Perfect
   matchings in hypergraphs and Feige's inequality", arXiv:2610.10380,
   https://arxiv.org/abs/2610.10380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10380.Defs
public import Papers.arxiv_2610_10380.TwoValueReduction
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2610_10380.SafeMoves
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity

/-!
# Feige's Inequality and Extremal Sharpness (`arxiv-2610.10380`)

Formalization of the main proof of Feige's inequality (Theorem 2, `thm:feige`), its tight general
$\delta > 0$ extension (`eq:tight_feige`), and both extremal sharpness constructions in Aleksa
Milojević and Benny Sudakov, *Perfect matchings in hypergraphs and Feige's inequality*
(`arXiv:2610.10380`), proved under standard Lean axioms:

1. **Analytic endpoint minimum (`one_sub_div_rpow_ge_min_endpoints`)**: for $\delta > 0$ and
   $1 \le b \le n$, $(1 - 1 / (b + \delta))^b \ge \min\{\delta / (1 + \delta),
   (1 - 1 / (n + \delta))^n\}$.
2. **Inductive safe-move product lower bound (`feige_twoPoint_prod_bound`)**: iterating
   `lemma_safe_move` and `lemma_lower_bound` on $n$ independent two-point unit-mean variables.
3. **Feige's inequality (`thm_feige`, `thm_feige_general`)**: Theorem 2 for $\delta \ge 1$ via
   Bernoulli's inequalities, and the tight general $\delta > 0$ bound (`eq:tight_feige`).
4. **Sharpness (`feige_sharpness_iid`, `feige_sharpness_single`)**: explicit product probability
   spaces (`feigeSharpIidMeasure`, `feigeSharpSingleMeasure`) attaining both branches.

## Main declarations

- `Papers.arxiv_2610_10380.one_sub_div_rpow_ge_min_endpoints`, `feige_twoPoint_prod_bound`.
- `Papers.arxiv_2610_10380.thm_feige`, `thm_feige_general`.
- `Papers.arxiv_2610_10380.feigeSharpIidMeasure`, `feigeSharpSingleMeasure`,
  `feige_sharpness_iid`, `feige_sharpness_single`.

## Source correspondence

- `Feige-short-with-applications.tex` (`arXiv:2610.10380`):
  - Introduction, Theorem 2 (`thm:feige`, L50–56) and Section 2 proof (L98–138):
    `feige_twoPoint_prod_bound`, `thm_feige`.
  - Section 2, Further remarks (`eq:tight_feige`, L200–206): `one_sub_div_rpow_ge_min_endpoints`,
    `thm_feige_general`, `feige_sharpness_iid`, `feige_sharpness_single`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2610_10380

/-! ### Analytic endpoint bound for $(1 - 1 / (b + \delta))^b$ when $\delta > 0$ -/

section EndpointBound

private noncomputable def feigeLogAux (δ t : ℝ) : ℝ :=
  t * (Real.log (t + δ - 1) - Real.log (t + δ))

private noncomputable def feigeLogDeriv (δ t : ℝ) : ℝ :=
  Real.log (t + δ - 1) - Real.log (t + δ) + (1 - δ) / (t + δ - 1) + δ / (t + δ)

private noncomputable def feigeLogDeriv2 (δ t : ℝ) : ℝ :=
  (t * (2 * δ - 1) + 2 * δ * (δ - 1)) / ((t + δ - 1) ^ 2 * (t + δ) ^ 2)

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hf' x (interior_subset hx))

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hf' x (interior_subset hx))

private lemma exp_feigeLogAux {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) :
    Real.exp (feigeLogAux δ t) = (1 - 1 / (t + δ)) ^ t := by
  have h1 : 0 < t + δ - 1 := by linarith
  have h2 : 0 < t + δ := by linarith
  have hbase_eq : 1 - 1 / (t + δ) = (t + δ - 1) / (t + δ) := by field_simp [h2.ne']
  have hbase_pos : 0 < 1 - 1 / (t + δ) := by rw [hbase_eq]; positivity
  rw [Real.rpow_def_of_pos hbase_pos, hbase_eq, Real.log_div h1.ne' h2.ne', feigeLogAux]; ring_nf

private lemma hasDerivAt_log_diff {δ t : ℝ} (h1 : 0 < t + δ - 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (s + δ - 1) - Real.log (s + δ))
      (1 / (t + δ - 1) - 1 / (t + δ)) t := by
  have h2 : 0 < t + δ := by linarith
  exact ((((hasDerivAt_id' t).add_const δ).sub_const 1).log h1.ne').fun_sub
    (((hasDerivAt_id' t).add_const δ).log h2.ne')

private lemma hasDerivAt_feigeLogAux {δ t : ℝ} (h1 : 0 < t + δ - 1) :
    HasDerivAt (feigeLogAux δ) (feigeLogDeriv δ t) t := by
  have h2 : 0 < t + δ := by linarith
  have hd := (hasDerivAt_id' t).fun_mul (hasDerivAt_log_diff h1)
  have heq : 1 * (Real.log (t + δ - 1) - Real.log (t + δ)) +
      t * (1 / (t + δ - 1) - 1 / (t + δ)) = feigeLogDeriv δ t := by
    dsimp only [feigeLogDeriv]; field_simp [h1.ne', h2.ne']; ring
  change HasDerivAt (feigeLogAux δ) _ t at hd; rwa [heq] at hd

private lemma hasDerivAt_feigeLogDeriv {δ t : ℝ} (h1 : 0 < t + δ - 1) :
    HasDerivAt (feigeLogDeriv δ) (feigeLogDeriv2 δ t) t := by
  have h2 : 0 < t + δ := by linarith
  have hd_inv1 : HasDerivAt (fun s : ℝ ↦ (1 - δ) / (s + δ - 1))
      ((1 - δ) * (-1 / (t + δ - 1) ^ 2)) t := by
    simpa only [div_eq_mul_inv] using
      ((((hasDerivAt_id' t).add_const δ).sub_const 1).fun_inv h1.ne').const_mul (1 - δ)
  have hd_inv2 : HasDerivAt (fun s : ℝ ↦ δ / (s + δ)) (δ * (-1 / (t + δ) ^ 2)) t := by
    simpa only [div_eq_mul_inv] using
      (((hasDerivAt_id' t).add_const δ).fun_inv h2.ne').const_mul δ
  have hd := ((hasDerivAt_log_diff h1).fun_add hd_inv1).fun_add hd_inv2
  have heq : 1 / (t + δ - 1) - 1 / (t + δ) + (1 - δ) * (-1 / (t + δ - 1) ^ 2) +
      δ * (-1 / (t + δ) ^ 2) = feigeLogDeriv2 δ t := by
    dsimp only [feigeLogDeriv2]; field_simp [h1.ne', h2.ne']; ring
  change HasDerivAt (feigeLogDeriv δ) _ t at hd; rwa [heq] at hd

private lemma feigeLogDeriv_upper_bound {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 1 ≤ s) :
    feigeLogDeriv δ s ≤ (1 - δ) / (s + δ - 1) := by
  have h1 : 0 < s + δ - 1 := by linarith
  have h2 : 0 < s + δ := by linarith
  have hlog : Real.log (s + δ - 1) - Real.log (s + δ) ≤ -1 / (s + δ) := by
    rw [← Real.log_div h1.ne' h2.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos h1 h2),
      show (s + δ - 1) / (s + δ) - 1 = -1 / (s + δ) by field_simp [h2.ne']; ring]
  dsimp only [feigeLogDeriv]
  linarith [div_nonneg (by linarith : 0 ≤ 1 - δ) h2.le,
    show -1 / (s + δ) + (1 - δ) / (s + δ - 1) + δ / (s + δ) =
      (1 - δ) / (s + δ - 1) - (1 - δ) / (s + δ) by field_simp [h1.ne', h2.ne']; ring]

private lemma feigeLogDeriv_nonpos_mono {δ t₁ t₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) (h_np : feigeLogDeriv δ t₁ ≤ 0) :
    feigeLogDeriv δ t₂ ≤ 0 := by
  by_cases hhalf : δ ≤ 1 / 2
  · have h_anti : AntitoneOn (feigeLogDeriv δ) (Set.Ici 1) := by
      refine antitoneOn_of_hasDerivAt_nonpos (convex_Ici 1)
        (fun t ht ↦ hasDerivAt_feigeLogDeriv (by have : 1 ≤ t := ht; linarith)) fun t ht ↦ ?_
      have : 1 ≤ t := ht
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    exact (h_anti ht₁ (ht₁.trans hle) hle).trans h_np
  · push Not at hhalf
    let b_star : ℝ := 2 * δ * (1 - δ) / (2 * δ - 1)
    let M : ℝ := max 1 b_star
    have h2δ : 0 < 2 * δ - 1 := by linarith
    have hb_eq : b_star * (2 * δ - 1) = 2 * δ * (1 - δ) := div_mul_cancel₀ _ h2δ.ne'
    have h_mono_M : MonotoneOn (feigeLogDeriv δ) (Set.Ici M) := by
      refine monotoneOn_of_hasDerivAt_nonneg (convex_Ici M)
        (fun t ht ↦ hasDerivAt_feigeLogDeriv
          (by have : 1 ≤ t := (le_max_left 1 b_star).trans ht; linarith)) fun t ht ↦ ?_
      have hmul := mul_le_mul_of_nonneg_right ((le_max_right 1 b_star).trans ht) h2δ.le
      exact div_nonneg (by linarith) (by positivity)
    have h_nonpos_M : ∀ t, M ≤ t → feigeLogDeriv δ t ≤ 0 := fun t ht ↦ by
      by_contra hpos; push Not at hpos
      let s : ℝ := max t (2 * (1 - δ) / feigeLogDeriv δ t + 1)
      have hts : t ≤ s := le_max_left _ _
      have hs_ub := feigeLogDeriv_upper_bound hδ0 hδ1 (((le_max_left 1 b_star).trans ht).trans hts)
      have hs_big : 2 * (1 - δ) / feigeLogDeriv δ t < s + δ - 1 := by
        have : 2 * (1 - δ) / feigeLogDeriv δ t + 1 ≤ s := le_max_right _ _; linarith
      have h1δ_pos : 0 < 1 - δ := by linarith
      have h1 := div_lt_div_of_pos_left h1δ_pos (by positivity) hs_big
      have h2 : (1 - δ) / (2 * (1 - δ) / feigeLogDeriv δ t) = feigeLogDeriv δ t / 2 := by
        field_simp [h1δ_pos.ne', hpos.ne']
      linarith [h_mono_M ht (ht.trans hts) hts]
    by_cases ht₂M : M ≤ t₂
    · exact h_nonpos_M t₂ ht₂M
    · push Not at ht₂M; change t₂ < max 1 b_star at ht₂M
      have ht₂b : t₂ < b_star := (lt_max_iff.mp ht₂M).resolve_left (not_lt.mpr (ht₁.trans hle))
      have h_anti_Icc : AntitoneOn (feigeLogDeriv δ) (Set.Icc 1 b_star) := by
        refine antitoneOn_of_hasDerivAt_nonpos (convex_Icc 1 b_star)
          (fun t ht ↦ hasDerivAt_feigeLogDeriv (by linarith [ht.1])) fun t ht ↦ ?_
        have hmul := mul_le_mul_of_nonneg_right ht.2 h2δ.le
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact (h_anti_Icc ⟨ht₁, hle.trans ht₂b.le⟩ ⟨ht₁.trans hle, ht₂b.le⟩ hle).trans h_np

/-- **Endpoint minimum of `(1 - 1 / (b + δ)) ^ b` for `δ > 0`**: for all `0 < δ`, `0 < n`, and
`1 ≤ b ≤ n`, `(1 - 1 / (b + δ)) ^ b` is bounded below by the minimum of its values at `b = 1`
and `b = n`. -/
theorem one_sub_div_rpow_ge_min_endpoints {δ b : ℝ} {n : ℕ} (hδ : 0 < δ)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn : 0 < n) :
    min (δ / (1 + δ)) ((1 - 1 / ((n : ℝ) + δ)) ^ n) ≤ (1 - 1 / (b + δ)) ^ b := by
  by_cases hδ1 : 1 ≤ δ
  · have h_end := one_sub_div_rpow_ge_end hδ1 (by linarith) hbn hn
    rw [Real.rpow_natCast] at h_end; exact (min_le_right _ _).trans h_end
  · push Not at hδ1
    have hn1 : (1 : ℝ) ≤ n := hb1.trans hbn
    by_cases hb_sign : feigeLogDeriv δ b ≤ 0
    · have h_anti : AntitoneOn (feigeLogAux δ) (Set.Icc b (n : ℝ)) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Icc b (n : ℝ))
          (fun t ht ↦ hasDerivAt_feigeLogAux (by linarith [ht.1]))
          (fun t ht ↦ feigeLogDeriv_nonpos_mono hδ hδ1 hb1 ht.1 hb_sign)
      have hexp := Real.exp_le_exp.mpr (h_anti ⟨le_rfl, hbn⟩ ⟨hbn, le_rfl⟩ hbn)
      rw [exp_feigeLogAux hδ hn1, exp_feigeLogAux hδ hb1, Real.rpow_natCast] at hexp
      exact (min_le_right _ _).trans hexp
    · push Not at hb_sign
      have h_mono : MonotoneOn (feigeLogAux δ) (Set.Icc 1 b) := by
        refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 1 b)
          (fun t ht ↦ hasDerivAt_feigeLogAux (by linarith [ht.1])) fun t ht ↦ ?_
        by_contra hneg; push Not at hneg
        linarith [feigeLogDeriv_nonpos_mono hδ hδ1 ht.1 ht.2 hneg.le]
      have hexp := Real.exp_le_exp.mpr (h_mono ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩ hb1)
      rw [exp_feigeLogAux hδ le_rfl, exp_feigeLogAux hδ hb1, Real.rpow_one] at hexp
      have h1_eq : 1 - 1 / (1 + δ) = δ / (1 + δ) := by
        field_simp [(by linarith : (1 : ℝ) + δ ≠ 0)]; ring
      rw [h1_eq] at hexp; exact (min_le_left _ _).trans hexp

end EndpointBound

/-! ### Shared coordinate properties on products of two-point unit-mean measures -/

section ProductProps

private lemma pi_isTwoPointUnitMeasure_props {n : ℕ} {ν : Fin n → Measure ℝ}
    (hν : ∀ i, IsTwoPointUnitMeasure (ν i)) :
    let π := Measure.pi ν
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
    iIndepFun X π ∧ (∀ i, Integrable (X i) π) ∧ (∀ i, 0 ≤ᵐ[π] X i) ∧
      (∀ i, ∫ x, X i x ∂π = 1) := by
  have hν_iff : ∀ i, IsProbabilityMeasure (ν i) ∧
      ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 1 ≤ v ∧ ν i ({u, v}ᶜ) = 0 ∧ (∫ x : ℝ, x ∂(ν i)) = 1 :=
    fun i ↦ (isTwoPointUnitMeasure_iff (ν i)).mp (hν i)
  have hprob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ (hν_iff i).1
  let π : Measure (Fin n → ℝ) := Measure.pi ν
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
  choose u v hu0 _ hv1 hsupp hmean using fun i ↦ (hν_iff i).2
  have hmp : ∀ i, MeasurePreserving (X i) π (ν i) := fun i ↦ measurePreserving_eval ν i
  have htwo : ∀ i, ∀ᵐ x ∂π, X i x = u i ∨ X i x = v i := fun i ↦
    (hmp i).quasiMeasurePreserving.ae (mem_ae_iff.mpr (hsupp i))
  refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun i ↦ (memLp_two_of_ae_two_values (measurable_pi_apply i).aemeasurable
      (htwo i)).integrable one_le_two, fun i ↦ ?_, fun i ↦ ?_⟩
  · filter_upwards [htwo i] with x hx
    dsimp only [Pi.zero_apply, X]
    rcases hx with h | h <;> linarith [hu0 i, hv1 i]
  · have h1 := integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id (μ := π)
    rw [(hmp i).map_eq] at h1; exact h1.symm.trans (hmean i)

end ProductProps

/-! ### Inductive safe-move product bound on two-point unit-mean variables -/

section SafeMoveInduction

private lemma feige_active_ind {n : ℕ} :
    ∀ (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {Z : Fin n → Ω → ℝ} {A : Finset (Fin n)} {u v : Fin n → ℝ} {lam r₀ : ℝ},
      A.card = m → iIndepFun Z μ → (∀ j, AEMeasurable (Z j) μ) →
      (∀ j ∈ A, 0 ≤ u j ∧ u j < v j ∧ (∀ᵐ ω ∂μ, Z j ω = u j ∨ Z j ω = v j) ∧
        0 < μ.real {ω | Z j ω = u j} ∧ ∫ ω, Z j ω ∂μ ≤ 1) →
      (∀ j ∉ A, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ Z j =ᵐ[μ] fun _ ↦ c) →
      (n : ℝ) < lam → 0 < r₀ → r₀ ≤ slackRadius μ (fun ω ↦ ∑ j, Z j ω) lam →
      condGap μ (fun ω ↦ ∑ j, Z j ω) lam < r₀ →
      ∃ Δ : Fin m → ℝ, (∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1) ∧
        ∑ t, Δ t = condGap μ (fun ω ↦ ∑ j, Z j ω) lam ∧
        ∏ t, (1 - Δ t / r₀) ≤ μ.real {ω | ∑ j, Z j ω < lam}
  | 0, Ω, _, μ, _, Z, A, _, _, lam, r₀, hcard, _, _, _, h_const, hlam, _, _, _ => by
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp hcard
      choose c _ hc1 hc_ae using fun j : Fin n ↦ h_const j (by simp [hA_empty])
      let S : Ω → ℝ := fun ω ↦ ∑ j, Z j ω
      let C : ℝ := ∑ j : Fin n, c j
      have hS_ae : S =ᵐ[μ] fun _ ↦ C := by
        filter_upwards [Filter.eventually_all.mpr hc_ae] with ω hω
        exact Finset.sum_congr rfl fun j _ ↦ hω j
      have hC_lt : C < lam :=
        ((Finset.sum_le_sum fun j _ ↦ hc1 j).trans_eq (by simp)).trans_lt hlam
      have h_compl_zero : μ {ω | S ω < lam}ᶜ = 0 :=
        ae_iff.mp (hS_ae.mono fun _ hω ↦ hω.trans_lt hC_lt)
      have h_ae_univ : ({ω | S ω < lam} : Set Ω) =ᵐ[μ] Set.univ := by
        rw [ae_eq_set]
        have hdiff : Set.univ \ {ω | S ω < lam} = {ω | S ω < lam}ᶜ := by ext ω; simp
        exact ⟨by simp, hdiff ▸ h_compl_zero⟩
      have h_prob_eq_one : μ.real {ω | S ω < lam} = 1 := by
        rw [measureReal_congr h_ae_univ, probReal_univ]
      have h_pos : μ {ω | S ω < lam} ≠ 0 := fun h0 ↦ by
        have : μ.real {ω | S ω < lam} = 0 := by simp [Measure.real_def, h0]
        linarith
      have : IsProbabilityMeasure μ[|{ω | S ω < lam}] :=
        ProbabilityTheory.cond_isProbabilityMeasure h_pos
      have h_gap_zero : condGap μ S lam = 0 := by
        rw [condGap_def, condExpBelow_def, integral_congr_ae hS_ae,
          integral_congr_ae (ProbabilityTheory.cond_absolutelyContinuous hS_ae)]
        simp [probReal_univ]
      exact ⟨Fin.elim0, fun t ↦ t.elim0, by simp [S, h_gap_zero], by simp [S, h_prob_eq_one]⟩
  | m + 1, Ω, _, μ, _, Z, A, u, v, lam, r₀, hcard, h_indep, h_meas, h_two, h_const, hlam,
      hr₀_pos, hr₀_le, hgap_lt => by
      classical
      let S : Ω → ℝ := fun ω ↦ ∑ j, Z j ω
      have hZ_int : ∀ j, Integrable (Z j) μ := fun j ↦ by
        by_cases hj : j ∈ A
        · exact (memLp_two_of_ae_two_values (h_meas j) (h_two j hj).2.2.1).integrable one_le_two
        · obtain ⟨c, _, _, hc⟩ := h_const j hj; exact (integrable_const c).congr hc.symm
      have hZ_mean : ∀ j, ∫ ω, Z j ω ∂μ ≤ 1 := fun j ↦ by
        by_cases hj : j ∈ A
        · exact (h_two j hj).2.2.2.2
        · obtain ⟨c, _, hc1, hc⟩ := h_const j hj
          simpa [integral_congr_ae hc, probReal_univ] using hc1
      have hS_int : Integrable S μ := integrable_finsetSum Finset.univ fun j _ ↦ hZ_int j
      have hS_mean : ∫ ω, S ω ∂μ ≤ (n : ℝ) := by
        calc ∫ ω, S ω ∂μ = ∑ j : Fin n, ∫ ω, Z j ω ∂μ :=
              integral_finsetSum Finset.univ fun j _ ↦ hZ_int j
          _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hZ_mean j
          _ = (n : ℝ) := by simp
      have h_pos : μ {ω | S ω < lam} ≠ 0 :=
        measure_lt_ne_zero_of_integral_lt hS_int (hS_mean.trans_lt hlam)
      obtain ⟨i, hi, hsafe⟩ := lemma_safe_move h_indep h_meas
        (fun j hj ↦ ⟨(h_two j hj).2.1, (h_two j hj).2.2.1, (h_two j hj).2.2.2.1⟩)
        (fun j hj ↦ let ⟨c, _, _, hc⟩ := h_const j hj; ⟨c, hc⟩)
        h_pos (Finset.card_pos.mp (by omega))
      let φ : Fin n → ℝ → ℝ := fun j ↦ if j = i then (fun _ ↦ u i) else id
      have hφ_meas : ∀ j, Measurable (φ j) := fun j ↦ by
        by_cases hj : j = i <;> simp [φ, hj, measurable_const, measurable_id]
      let Z' : Fin n → Ω → ℝ := fun j ω ↦ φ j (Z j ω)
      let S_rest : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase i, Z j ω
      let S' : Ω → ℝ := fun ω ↦ ∑ j, Z' j ω
      have hS_eq : S = fun ω ↦ S_rest ω + Z i ω := by
        ext ω; dsimp only [S, S_rest]
        rw [add_comm, Finset.add_sum_erase Finset.univ (fun j ↦ Z j ω) (Finset.mem_univ i)]
      have hS'_eq : S' = fun ω ↦ S_rest ω + u i := by
        ext ω; dsimp only [S', S_rest, Z', φ]
        rw [add_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      have hE_eq : {ω | S_rest ω + Z i ω < lam} = {ω | S ω < lam} := by simp only [hS_eq]
      have hE'_eq : {ω | S_rest ω + u i < lam} = {ω | S' ω < lam} := by simp only [hS'_eq]
      have h_sum_indep : IndepFun S_rest (Z i) μ := by
        have h1 := h_indep.indepFun_finsetSum_of_notMem₀ h_meas (Finset.notMem_erase i Finset.univ)
        rwa [show (∑ j ∈ Finset.univ.erase i, Z j) = S_rest from
          funext fun ω ↦ Finset.sum_apply ω _ Z] at h1
      have hS_rest_int : Integrable S_rest μ :=
        integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hZ_int j
      have hu_le : ∀ᵐ ω ∂μ, u i ≤ Z i ω := by
        filter_upwards [(h_two i hi).2.2.1] with ω hω
        rcases hω with h | h <;> [exact h.symm.le; exact h ▸ (h_two i hi).2.1.le]
      have hu_mean : u i ≤ ∫ ω, Z i ω ∂μ := by
        simpa [probReal_univ] using integral_mono_ae (integrable_const (u i)) (hZ_int i) hu_le
      have h_pos_split : μ {ω | S_rest ω + Z i ω < lam} ≠ 0 := by rwa [hE_eq]
      have h_lb := lemma_lower_bound h_sum_indep hS_rest_int (hZ_int i) hu_le h_pos_split
      have h_gap_nn :=
        lemma_lower_bound_gap_nonneg h_sum_indep hS_rest_int (hZ_int i) hu_le h_pos_split
      have hsafe_split : slackRadius μ (fun ω ↦ S_rest ω + Z i ω) lam ≤
          slackRadius μ (fun ω ↦ S_rest ω + u i) lam := by rwa [← hS_eq]
      have h_gap_le1 := lemma_lower_bound_gap_le_one hS_rest_int (hZ_int i)
        (h_two i hi).1 (hZ_mean i) hsafe_split
      rw [← hS_eq, ← hS'_eq, hE_eq, hE'_eq] at h_lb
      rw [← hS_eq, ← hS'_eq] at h_gap_nn h_gap_le1 hsafe_split
      let δ_step : ℝ := condGap μ S lam - condGap μ S' lam
      have hA'_card : (A.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hcard]; rfl
      have h_two' : ∀ j ∈ A.erase i,
          0 ≤ u j ∧ u j < v j ∧ (∀ᵐ ω ∂μ, Z' j ω = u j ∨ Z' j ω = v j) ∧
            0 < μ.real {ω | Z' j ω = u j} ∧ ∫ ω, Z' j ω ∂μ ≤ 1 := by
        intro j hj
        have hZj : Z' j = Z j := funext fun _ ↦ by simp [Z', φ, Finset.ne_of_mem_erase hj]
        rw [hZj]; exact h_two j (Finset.mem_of_mem_erase hj)
      have h_const' : ∀ j ∉ A.erase i, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ Z' j =ᵐ[μ] fun _ ↦ c := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          exact ⟨u j, (h_two j hi).1, hu_mean.trans (hZ_mean j), .of_forall fun _ ↦ by simp [Z', φ]⟩
        · have hZj : Z' j = Z j := funext fun _ ↦ by simp [Z', φ, hji]
          rw [hZj]; exact h_const j fun h ↦ hj (Finset.mem_erase.mpr ⟨hji, h⟩)
      obtain ⟨Δ_tail, hΔ_bounds, hΔ_sum, hΔ_prod⟩ :=
        feige_active_ind m (Z := Z') hA'_card (h_indep.comp φ hφ_meas)
          (fun j ↦ (hφ_meas j).aemeasurable.comp_aemeasurable (h_meas j))
          h_two' h_const' hlam hr₀_pos (hr₀_le.trans hsafe_split) (by linarith)
      have hS'_int : Integrable S' μ := hS'_eq ▸ hS_rest_int.add (integrable_const (u i))
      have hS'_mean : ∫ ω, S' ω ∂μ ≤ (n : ℝ) := by
        rw [hS'_eq, integral_add hS_rest_int (integrable_const (u i)), integral_const,
          probReal_univ, one_smul]
        linarith [show ∫ ω, S ω ∂μ = ∫ ω, S_rest ω ∂μ + ∫ ω, Z i ω ∂μ from
          hS_eq ▸ integral_add hS_rest_int (hZ_int i)]
      have hgap'_nn : 0 ≤ condGap μ S' lam :=
        condGap_nonneg hS'_int (hS'_mean.trans hlam.le)
          (measure_lt_ne_zero_of_integral_lt hS'_int (hS'_mean.trans_lt hlam))
      have h1_sub_nn : 0 ≤ 1 - δ_step / r₀ := by
        have : δ_step / r₀ ≤ 1 := (div_le_one hr₀_pos).mpr (by dsimp only [δ_step]; linarith)
        linarith
      have h_step_mono : 1 - δ_step / r₀ ≤ 1 - δ_step / slackRadius μ S lam := by
        linarith [div_le_div_of_nonneg_left h_gap_nn hr₀_pos hr₀_le]
      refine ⟨Fin.cons δ_step Δ_tail, fun t ↦ Fin.cases ⟨h_gap_nn, h_gap_le1⟩ hΔ_bounds t,
        ?_, ?_⟩
      · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
        rw [hΔ_sum]; dsimp only [δ_step]; ring
      · rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
        calc (1 - δ_step / r₀) * ∏ k : Fin m, (1 - Δ_tail k / r₀)
            ≤ (1 - δ_step / r₀) * μ.real {ω | S' ω < lam} :=
              mul_le_mul_of_nonneg_left hΔ_prod h1_sub_nn
          _ ≤ (1 - δ_step / slackRadius μ S lam) * μ.real {ω | S' ω < lam} :=
              mul_le_mul_of_nonneg_right h_step_mono measureReal_nonneg
          _ = μ.real {ω | S' ω < lam} * (1 - δ_step / slackRadius μ S lam) := mul_comm _ _
          _ ≤ μ.real {ω | S ω < lam} := h_lb

/-- **Safe-move product lower bound for independent two-point unit-mean measures**: on
`π := Measure.pi ν` where each `ν i` is a two-point unit-mean measure and `0 < δ`, the conditional
deficit `b := condGap π (∑ x_i) (n + δ)` satisfies `0 ≤ b ≤ n`, `slackRadius = δ + b`, and there
exist `m` and `Δ : Fin m → [0, 1]` with `∑ Δ_t = b` and
`∏ (1 - Δ_t / (δ + b)) ≤ π.real {∑ x_i < n + δ}`. -/
theorem feige_twoPoint_prod_bound {n : ℕ} {ν : Fin n → Measure ℝ}
    (hν : ∀ i, IsTwoPointUnitMeasure (ν i)) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n : ℝ) + δ) ∧
      condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n : ℝ) + δ) ≤ n ∧
      slackRadius (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n : ℝ) + δ) =
        δ + condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n : ℝ) + δ) ∧
      ∃ (m : ℕ) (Δ : Fin m → ℝ),
        (∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1) ∧
        ∑ t, Δ t = condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n : ℝ) + δ) ∧
        ∏ t, (1 - Δ t / (δ + condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n : ℝ) + δ))) ≤
          (Measure.pi ν).real {x | ∑ i, x i < (n : ℝ) + δ} := by
  classical
  have hν_iff := fun i ↦ (isTwoPointUnitMeasure_iff (ν i)).mp (hν i)
  have hprob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ (hν_iff i).1
  obtain ⟨hZ_indep, hZ_int, hZ_nn, hZ_mean⟩ := pi_isTwoPointUnitMeasure_props hν
  let π : Measure (Fin n → ℝ) := Measure.pi ν
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
  let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i, x i
  let lam : ℝ := (n : ℝ) + δ
  let b : ℝ := condGap π S lam
  choose u v hu0 hu1 hv1 hsupp _ using fun i ↦ (hν_iff i).2
  have hZ_meas : ∀ i, AEMeasurable (Z i) π := fun i ↦ (measurable_pi_apply i).aemeasurable
  have hZ_two_ae : ∀ i, ∀ᵐ x ∂π, Z i x = u i ∨ Z i x = v i := fun i ↦
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae (mem_ae_iff.mpr (hsupp i))
  have hS_int : Integrable S π := integrable_finsetSum Finset.univ fun i _ ↦ hZ_int i
  have hS_mean : ∫ x, S x ∂π = (n : ℝ) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hZ_int i,
      Finset.sum_congr rfl fun i _ ↦ hZ_mean i]; simp
  have hS_nn : 0 ≤ᵐ[π] S :=
    (Filter.eventually_all.mpr hZ_nn).mono fun _ hx ↦ Finset.sum_nonneg fun i _ ↦ hx i
  have hlam_gt : (n : ℝ) < lam := by dsimp only [lam]; linarith
  have h_pos : π {x | S x < lam} ≠ 0 :=
    measure_lt_ne_zero_of_integral_lt hS_int (hS_mean ▸ hlam_gt)
  have hb_nn : 0 ≤ b := condGap_nonneg hS_int (hS_mean ▸ hlam_gt.le) h_pos
  have hb_le : b ≤ (n : ℝ) := hS_mean ▸ condGap_le_integral hS_nn h_pos
  have hslack_eq : slackRadius π S lam = δ + b := by
    rw [slackRadius_eq_add_condGap, hS_mean]; dsimp only [lam, b]; ring
  let A : Finset (Fin n) := Finset.univ.filter fun j ↦ u j < v j ∧ 0 < π.real {x | Z j x = u j}
  have h_two_A : ∀ j ∈ A, 0 ≤ u j ∧ u j < v j ∧ (∀ᵐ x ∂π, Z j x = u j ∨ Z j x = v j) ∧
      0 < π.real {x | Z j x = u j} ∧ ∫ x, Z j x ∂π ≤ 1 := fun j hj ↦ by
    have hj_filt := (Finset.mem_filter.mp hj).2
    exact ⟨hu0 j, hj_filt.1, hZ_two_ae j, hj_filt.2, (hZ_mean j).le⟩
  have h_const_A : ∀ j ∉ A, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ Z j =ᵐ[π] fun _ ↦ c := by
    intro j hj; refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have hj_not : ¬ (u j < v j ∧ 0 < π.real {x | Z j x = u j}) := fun h ↦
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    by_cases hlt : u j < v j
    · have hn_pos : ¬ 0 < π.real {x | Z j x = u j} := fun h ↦ hj_not ⟨hlt, h⟩
      have hmeas_zero : π {x | Z j x = u j} = 0 :=
        (measureReal_eq_zero_iff (μ := π)).mp (le_antisymm (not_lt.mp hn_pos) measureReal_nonneg)
      have hae_v : Z j =ᵐ[π] fun _ ↦ v j := by
        filter_upwards [hZ_two_ae j, compl_mem_ae_iff.mpr hmeas_zero] with x hx hne
        exact hx.resolve_left hne
      have hv_eq_one : v j = 1 := by
        have h1 := integral_congr_ae hae_v
        rw [hZ_mean j, integral_const, probReal_univ, one_smul] at h1; exact h1.symm
      exact hv_eq_one ▸ hae_v
    · filter_upwards [hZ_two_ae j] with x hx
      rcases hx with h | h <;> linarith [hu1 j, hv1 j]
  obtain ⟨Δ, hΔ_bounds, hΔ_sum, hΔ_prod⟩ :=
    feige_active_ind A.card rfl hZ_indep hZ_meas h_two_A h_const_A hlam_gt
      (by linarith) hslack_eq.symm.le (by linarith)
  exact ⟨hb_nn, hb_le, hslack_eq, A.card, Δ, hΔ_bounds, hΔ_sum, hΔ_prod⟩

end SafeMoveInduction

/-! ### Main Feige inequalities (`thm_feige` and `thm_feige_general`) -/

section MainTheorems

private lemma prod_one_sub_div_ge_rpow {m : ℕ} {Δ : Fin m → ℝ} {δ b : ℝ}
    (hΔ : ∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1) (hsum : ∑ t, Δ t = b) (h1 : 1 ≤ δ + b) :
    (1 - 1 / (b + δ)) ^ b ≤ ∏ t, (1 - Δ t / (δ + b)) := by
  have hdb_pos : 0 < δ + b := by linarith
  have hy_le : 1 / (δ + b) ≤ 1 := div_le_one_of_le₀ h1 hdb_pos.le
  have hbase_nn : 0 ≤ 1 - 1 / (δ + b) := by linarith
  calc (1 - 1 / (b + δ)) ^ b
      = (1 - 1 / (δ + b)) ^ (∑ t, Δ t) := by rw [add_comm b δ, hsum]
    _ = ∏ t : Fin m, (1 - 1 / (δ + b)) ^ (Δ t) :=
        Real.rpow_sum_of_nonneg hbase_nn fun t _ ↦ (hΔ t).1
    _ ≤ ∏ t : Fin m, (1 - Δ t / (δ + b)) := by
        gcongr with t _
        rw [div_eq_mul_one_div (Δ t)]
        exact one_sub_mul_ge_one_sub_rpow (hΔ t).1 (hΔ t).2 hy_le

/-- **Feige's inequality**: for mutually independent nonnegative integrable random variables
`X_0, ..., X_{n-1}` with `𝔼[X_i] ≤ 1` and any threshold excess `δ ≥ 1`,
`(1 - 1 / (n + δ)) ^ n ≤ ℙ[∑ X_i < n + δ]`. -/
theorem thm_feige {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {δ : ℝ}
    (h_indep : iIndepFun X μ) (h_int : ∀ i, Integrable (X i) μ)
    (h_nn : ∀ i, 0 ≤ᵐ[μ] X i) (h_mean : ∀ i, ∫ ω, X i ω ∂μ ≤ 1) (hδ : 1 ≤ δ) :
    (1 - 1 / ((n : ℝ) + δ)) ^ n ≤ μ.real {ω | ∑ i, X i ω < (n : ℝ) + δ} := by
  have hδ_pos : 0 < δ := by linarith
  cases n with
  | zero =>
    have huniv : ({ω : Ω | ∑ i : Fin 0, X i ω < ((0 : ℕ) : ℝ) + δ} : Set Ω) = Set.univ := by
      ext ω; simp [hδ_pos]
    rw [pow_zero, huniv, probReal_univ]
  | succ k =>
    let n' := k + 1
    obtain ⟨ν, hν, hπ_le⟩ :=
      exists_pi_twoPointUnitMeasure_le μ n' X h_indep h_int h_nn h_mean ((n' : ℝ) + δ)
    obtain ⟨hb0, hbn, _, m, Δ, hΔ_bounds, hΔ_sum, hΔ_prod⟩ :=
      feige_twoPoint_prod_bound hν hδ_pos
    let b := condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n' : ℝ) + δ)
    have h_end : (1 - 1 / ((n' : ℝ) + δ)) ^ n' ≤ (1 - 1 / (b + δ)) ^ b := by
      rw [← Real.rpow_natCast]; exact one_sub_div_rpow_ge_end hδ hb0 hbn (Nat.succ_pos k)
    have h_rpow := prod_one_sub_div_ge_rpow (δ := δ) hΔ_bounds hΔ_sum (by linarith)
    exact h_end.trans (h_rpow.trans (hΔ_prod.trans hπ_le))

/-- **Tight Feige inequality for all `δ > 0`**: for mutually independent nonnegative integrable
random variables `X_0, ..., X_{n-1}` with `𝔼[X_i] ≤ 1` and any `δ > 0`,
`min (δ / (1 + δ)) ((1 - 1 / (n + δ)) ^ n) ≤ ℙ[∑ X_i < n + δ]`. -/
theorem thm_feige_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {δ : ℝ}
    (h_indep : iIndepFun X μ) (h_int : ∀ i, Integrable (X i) μ)
    (h_nn : ∀ i, 0 ≤ᵐ[μ] X i) (h_mean : ∀ i, ∫ ω, X i ω ∂μ ≤ 1) (hδ : 0 < δ) :
    min (δ / (1 + δ)) ((1 - 1 / ((n : ℝ) + δ)) ^ n) ≤
      μ.real {ω | ∑ i, X i ω < (n : ℝ) + δ} := by
  cases n with
  | zero =>
    have huniv : ({ω : Ω | ∑ i : Fin 0, X i ω < ((0 : ℕ) : ℝ) + δ} : Set Ω) = Set.univ := by
      ext ω; simp [hδ]
    rw [pow_zero, huniv, probReal_univ]; exact min_le_right _ _
  | succ k =>
    let n' := k + 1
    obtain ⟨ν, hν, hπ_le⟩ :=
      exists_pi_twoPointUnitMeasure_le μ n' X h_indep h_int h_nn h_mean ((n' : ℝ) + δ)
    obtain ⟨hb0, hbn, _, m, Δ, hΔ_bounds, hΔ_sum, hΔ_prod⟩ := feige_twoPoint_prod_bound hν hδ
    let b := condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n' : ℝ) + δ)
    by_cases hb1 : b ≤ 1
    · have hdb_pos : 0 < δ + b := by linarith
      have ha_bounds : ∀ t ∈ (Finset.univ : Finset (Fin m)),
          0 ≤ Δ t / (δ + b) ∧ Δ t / (δ + b) ≤ 1 := fun t _ ↦ by
        refine ⟨div_nonneg (hΔ_bounds t).1 hdb_pos.le, (div_le_one hdb_pos).mpr ?_⟩
        have hle_sum : Δ t ≤ b := by
          change Δ t ≤ condGap (Measure.pi ν) (fun x ↦ ∑ i, x i) ((n' : ℝ) + δ)
          rw [← hΔ_sum]
          exact Finset.single_le_sum (fun s _ ↦ (hΔ_bounds s).1) (Finset.mem_univ t)
        linarith
      have hweier := prod_one_sub_ge_one_sub_sum Finset.univ (fun t ↦ Δ t / (δ + b)) ha_bounds
      rw [← Finset.sum_div, hΔ_sum] at hweier
      have h1_sub : 1 - b / (δ + b) = δ / (δ + b) := by field_simp [hdb_pos.ne']; ring
      rw [h1_sub] at hweier
      have hδ_div : δ / (1 + δ) ≤ δ / (δ + b) :=
        div_le_div_of_nonneg_left hδ.le hdb_pos (by linarith)
      exact ((min_le_left _ _).trans (hδ_div.trans hweier)).trans (hΔ_prod.trans hπ_le)
    · push Not at hb1
      have h_min := one_sub_div_rpow_ge_min_endpoints hδ hb1.le hbn (Nat.succ_pos k)
      have h_rpow := prod_one_sub_div_ge_rpow (δ := δ) hΔ_bounds hΔ_sum (by linarith)
      exact h_min.trans (h_rpow.trans (hΔ_prod.trans hπ_le))

end MainTheorems

/-! ### Extremal sharpness constructions (`feige_sharpness_iid` and `feige_sharpness_single`) -/

section Sharpness

/-- Product measure on `Fin n → ℝ` for the i.i.d. extremal example in Feige's inequality (`1 ≤ n`,
`0 < δ`), with coordinate law `(1 - 1 / (n + δ)) δ_0 + (1 / (n + δ)) δ_{n + δ}`. -/
noncomputable def feigeSharpIidMeasure (n : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ twoPointMeasure 0 ((n : ℝ) + δ) (1 / ((n : ℝ) + δ))
    (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; positivity)
    (div_le_one_of_le₀ (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
      (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; positivity))

/-- Definitional unfolding of `feigeSharpIidMeasure`. -/
lemma feigeSharpIidMeasure_def (n : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) :
    feigeSharpIidMeasure n δ hn hδ =
      Measure.pi fun _ : Fin n ↦ twoPointMeasure 0 ((n : ℝ) + δ) (1 / ((n : ℝ) + δ))
        (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; positivity)
        (div_le_one_of_le₀ (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
          (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; positivity)) := by rfl

/-- `feigeSharpIidMeasure n δ hn hδ` is a probability measure on `Fin n → ℝ`. -/
instance isProbabilityMeasure_feigeSharpIidMeasure (n : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) :
    IsProbabilityMeasure (feigeSharpIidMeasure n δ hn hδ) := by
  rw [feigeSharpIidMeasure_def]; infer_instance

/-- Product measure on `Fin n → ℝ` for the single-random-coordinate extremal example (`1 ≤ n`,
`0 < δ`), with `δ_1` on `i < n - 1` and `(δ / (1 + δ)) δ_0 + (1 / (1 + δ)) δ_{1 + δ}` at `n - 1`. -/
noncomputable def feigeSharpSingleMeasure (n : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦ if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then
    twoPointMeasure 0 (1 + δ) (1 / (1 + δ))
      (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  else Measure.dirac 1

/-- Definitional unfolding of `feigeSharpSingleMeasure`. -/
lemma feigeSharpSingleMeasure_def (n : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) :
    feigeSharpSingleMeasure n δ hn hδ =
      Measure.pi fun i : Fin n ↦ if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then
        twoPointMeasure 0 (1 + δ) (1 / (1 + δ))
          (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
      else Measure.dirac 1 := by rfl

/-- `feigeSharpSingleMeasure n δ hn hδ` is a probability measure on `Fin n → ℝ`. -/
instance isProbabilityMeasure_feigeSharpSingleMeasure (n : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) :
    IsProbabilityMeasure (feigeSharpSingleMeasure n δ hn hδ) := by
  rw [feigeSharpSingleMeasure_def]
  have : ∀ i : Fin n, IsProbabilityMeasure (if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then
      twoPointMeasure 0 (1 + δ) (1 / (1 + δ))
        (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    else Measure.dirac 1) := fun _ ↦ by split_ifs <;> infer_instance
  infer_instance

private lemma twoPointMeasure_apply_zero {v p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 < v) :
    twoPointMeasure 0 v p hp0 hp1 ({0} : Set ℝ) = ENNReal.ofReal (1 - p) := by
  have hmeas : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' 0 hmeas, Measure.dirac_apply' v hmeas,
    Set.indicator_of_mem (Set.mem_singleton 0), Set.indicator_of_notMem hv.ne']
  simp

private lemma isTwoPointUnitMeasure_dirac_one : IsTwoPointUnitMeasure (Measure.dirac 1) := by
  rw [isTwoPointUnitMeasure_iff]
  refine ⟨inferInstance, 1, 1, zero_le_one, le_rfl, le_rfl, ?_, by simp⟩
  rw [Set.pair_eq_singleton, Measure.dirac_apply' 1 (measurableSet_singleton 1).compl]; simp

/-- **First sharpness example (i.i.d. two-point variables)**: for `1 ≤ n` and `0 < δ`, the
coordinate projections on `(Fin n → ℝ, feigeSharpIidMeasure n δ hn hδ)` are mutually independent,
integrable, a.s. nonnegative, of mean `1`, and satisfy
`ℙ[∑ x_i < n + δ] = (1 - 1 / (n + δ)) ^ n`. -/
theorem feige_sharpness_iid {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) :
    let π := feigeSharpIidMeasure n δ hn hδ
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
    iIndepFun X π ∧ (∀ i, Integrable (X i) π) ∧ (∀ i, 0 ≤ᵐ[π] X i) ∧
      (∀ i, ∫ x, X i x ∂π = 1) ∧
      π.real {x | ∑ i, X i x < (n : ℝ) + δ} = (1 - 1 / ((n : ℝ) + δ)) ^ n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let lam : ℝ := (n : ℝ) + δ
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  let ν₀ : Measure ℝ := twoPointMeasure 0 lam (1 / lam)
    (by positivity) (div_le_one_of_le₀ (by dsimp only [lam]; linarith) hlam_pos.le)
  let ν : Fin n → Measure ℝ := fun _ ↦ ν₀
  have hν_unit : ∀ i : Fin n, IsTwoPointUnitMeasure (ν i) := fun _ ↦
    isTwoPointUnitMeasure_twoPointMeasure le_rfl zero_le_one (by dsimp only [lam]; linarith) _ _
      (by simp [inv_mul_cancel₀ hlam_pos.ne'])
  obtain ⟨h_indep, h_int, h_nn, h_mean⟩ := pi_isTwoPointUnitMeasure_props hν_unit
  have h_two_ae : ∀ i : Fin n, ∀ᵐ x ∂(Measure.pi ν), x i = 0 ∨ x i = lam := fun i ↦
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae
      (mem_ae_iff.mpr twoPointMeasure_compl_pair_eq_zero)
  have h_event_ae :
      ({x : Fin n → ℝ | ∑ i, x i < lam} : Set (Fin n → ℝ)) =ᵐ[Measure.pi ν] {0} := by
    filter_upwards [Filter.eventually_all.mpr h_two_ae] with x hx
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · ext i; rcases hx i with hi | hi
      · exact hi
      · exfalso
        have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x j := fun j _ ↦ by
          rcases hx j with hj | hj <;> [exact hj.symm.le; exact hj ▸ hlam_pos.le]
        linarith [Finset.single_le_sum hnn (Finset.mem_univ i)]
    · rintro ⟨rfl⟩; simpa using hlam_pos
  have h_prob : (Measure.pi ν).real {x | ∑ i, x i < lam} = (1 - 1 / lam) ^ n := by
    have hbase_nn : 0 ≤ 1 - 1 / lam := by
      have : 1 / lam ≤ 1 := div_le_one_of_le₀ (by dsimp only [lam]; linarith) hlam_pos.le
      linarith
    have hν0 : ν₀ ({0} : Set ℝ) = ENNReal.ofReal (1 - 1 / lam) :=
      twoPointMeasure_apply_zero _ _ hlam_pos
    rw [measureReal_congr h_event_ae, Measure.real_def, Measure.pi_singleton ν 0]
    simp only [Pi.zero_apply, ν, hν0, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hbase_nn]
  dsimp only; rw [feigeSharpIidMeasure_def]
  exact ⟨h_indep, h_int, h_nn, h_mean, h_prob⟩

/-- **Second sharpness example (n - 1 deterministic 1s and one two-point variable)**: for `1 ≤ n`
and `0 < δ`, the coordinate projections on `(Fin n → ℝ, feigeSharpSingleMeasure n δ hn hδ)` are
mutually independent, integrable, a.s. nonnegative, of mean `1`, and satisfy
`ℙ[∑ x_i < n + δ] = δ / (1 + δ)`. -/
theorem feige_sharpness_single {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) :
    let π := feigeSharpSingleMeasure n δ hn hδ
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
    iIndepFun X π ∧ (∀ i, Integrable (X i) π) ∧ (∀ i, 0 ≤ᵐ[π] X i) ∧
      (∀ i, ∫ x, X i x ∂π = 1) ∧
      π.real {x | ∑ i, X i x < (n : ℝ) + δ} = δ / (1 + δ) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let lam : ℝ := (n : ℝ) + δ
  have h1δ_pos : 0 < 1 + δ := by linarith
  let ν : Fin n → Measure ℝ := fun i ↦
    if i = i_last then
      twoPointMeasure 0 (1 + δ) (1 / (1 + δ))
        (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    else Measure.dirac 1
  have hprob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by
    dsimp only [ν]; split_ifs <;> infer_instance
  have hν_unit : ∀ i : Fin n, IsTwoPointUnitMeasure (ν i) := fun i ↦ by
    dsimp only [ν]; split_ifs
    · exact isTwoPointUnitMeasure_twoPointMeasure le_rfl zero_le_one (by linarith) _ _
        (by simp [inv_mul_cancel₀ h1δ_pos.ne'])
    · exact isTwoPointUnitMeasure_dirac_one
  obtain ⟨h_indep, h_int, h_nn, h_mean⟩ := pi_isTwoPointUnitMeasure_props hν_unit
  have h_last_ae : ∀ᵐ x ∂(Measure.pi ν), x i_last = 0 ∨ x i_last = 1 + δ := by
    have hae_ν : ∀ᵐ t ∂(ν i_last), t = 0 ∨ t = 1 + δ := by
      dsimp only [ν]; simp only [↓reduceIte]
      exact mem_ae_iff.mpr twoPointMeasure_compl_pair_eq_zero
    exact (measurePreserving_eval ν i_last).quasiMeasurePreserving.ae hae_ν
  have h_other_ae : ∀ i : Fin n, i ≠ i_last → ∀ᵐ x ∂(Measure.pi ν), x i = 1 := fun i hi ↦ by
    have hae_ν : ∀ᵐ t ∂(ν i), t ∈ ({1} : Set ℝ) := by
      refine mem_ae_iff.mpr ?_; dsimp only [ν]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      change Measure.dirac (1 : ℝ) ({1}ᶜ : Set ℝ) = 0
      rw [Measure.dirac_apply' 1 (measurableSet_singleton 1).compl]; simp
    exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae hae_ν
  let x₀ : Fin n → ℝ := fun i ↦ if i = i_last then 0 else 1
  have hsum_ones : ∀ y : Fin n → ℝ, (∀ j ≠ i_last, y j = 1) →
      ∑ i : Fin n, y i = y i_last + ((n : ℝ) - 1) := fun y hy ↦ by
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i_last)]; congr 1
    calc ∑ j ∈ Finset.univ.erase i_last, y j
        = ∑ _j ∈ Finset.univ.erase i_last, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ hy j (Finset.ne_of_mem_erase hj)
      _ = ((n - 1 : ℕ) : ℝ) := by simp [Finset.card_erase_of_mem]
      _ = (n : ℝ) - 1 := by push_cast [hn]; rfl
  have hall_other : ∀ᵐ x ∂(Measure.pi ν), ∀ i : Fin n, i ≠ i_last → x i = 1 :=
    Filter.eventually_all.mpr fun i ↦ by
      by_cases hi : i = i_last
      · exact .of_forall fun _ h ↦ absurd hi h
      · exact (h_other_ae i hi).mono fun _ hx _ ↦ hx
  have h_event_ae :
      ({x : Fin n → ℝ | ∑ i, x i < lam} : Set (Fin n → ℝ)) =ᵐ[Measure.pi ν] {x₀} := by
    filter_upwards [h_last_ae, hall_other] with x hx_last hx_other
    refine ⟨fun hlt ↦ ?_, fun hx₀ ↦ ?_⟩
    · change ∑ i, x i < lam at hlt; rw [hsum_ones x hx_other] at hlt
      rcases hx_last with h0 | h1δ
      · refine Set.mem_singleton_iff.mpr (funext fun i ↦ ?_)
        by_cases hi : i = i_last
        · subst hi; simpa [x₀] using h0
        · simpa [x₀, hi] using hx_other i hi
      · exfalso; dsimp only [lam] at hlt; linarith
    · rw [Set.mem_singleton_iff.mp hx₀, hsum_ones x₀ (fun j hj ↦ by simp [x₀, hj])]
      simp only [x₀, ↓reduceIte, zero_add, lam]; linarith
  have h_prob : (Measure.pi ν).real {x | ∑ i, x i < lam} = δ / (1 + δ) := by
    have h1_sub : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp [h1δ_pos.ne']; ring
    have hν_x₀ : ∏ i : Fin n, ν i {x₀ i} = ENNReal.ofReal (δ / (1 + δ)) := by
      rw [Finset.prod_eq_single i_last]
      · dsimp only [ν, x₀]; simp only [↓reduceIte]
        rw [twoPointMeasure_apply_zero _ _ h1δ_pos, h1_sub]
      · intro i _ hi; dsimp only [ν, x₀]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi]; simp
      · intro h; exact absurd (Finset.mem_univ i_last) h
    rw [measureReal_congr h_event_ae, Measure.real_def, Measure.pi_singleton ν x₀, hν_x₀,
      ENNReal.toReal_ofReal (by positivity)]
  dsimp only; rw [feigeSharpSingleMeasure_def]
  exact ⟨h_indep, h_int, h_nn, h_mean, h_prob⟩

end Sharpness

end Papers.arxiv_2610_10380
