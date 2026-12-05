module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Long Lattice Paths with No
   Three Collinear Vertices", arXiv:2608.07906, https://arxiv.org/abs/2608.07906. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2608_07906.Words
public import Papers.arxiv_2608_07906.ProbabilityBounds

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Auxiliary Bounds and Split-Word Infrastructure for Amplification

This module provides finite counting estimates, convergent series bounds, block-replacement
word definitions, and $\sigma$-rank indexing lemmas used in the proof of
`Papers.arxiv_2608_07906.amplification` (`\label{sec:amplification}` of Samuel Korsky's
*Long Lattice Paths with No Three Collinear Vertices*, `arXiv:2608.07906`).

## Main declarations

- `weightedUniformSums_finset_bound`: finite counting form of `weightedUniformSums_bound`.
- `seriesThreeHalves`, `seriesTwo`, `doubleSum_AB_bound`: convergent series bounds for `p ≥ 3`.
- `blockCounts`, `blockLetter`, `card_filter_blockLetter`, `card_Ico_blockLetter`:
  block-level replacement of `σ` by `p + 1` letters with exact prescribed counts.
- `sigmaRank`, `splitLetter`, `projSplitLetter`, `infIntervalCount_splitLetter_inl`:
  indexing of `σ`-occurrences in `(X#)^∞` and the split word.

## Source correspondence

- Section 4 (`Lattice.tex`, lines 436–547): supporting probability, series, and block-splitting
  infrastructure for `prop:amplification`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_07906

/-! ### 1. Finite counting bound from `weightedUniformSums_bound` -/

/-- Finite counting form of `weightedUniformSums_bound` on discrete uniform product spaces over
`uniformSymmFinset h`. -/
theorem weightedUniformSums_finset_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {h a b : ℕ},
        1 ≤ h → 1 ≤ a → 1 ≤ b →
        1 ≤ Fintype.card α → 1 ≤ Fintype.card β → ∀ z : ℤ,
        ((Finset.univ.filter
          (fun f : (α → uniformSymmFinset h) × (β → uniformSymmFinset h) =>
            (b : ℤ) * (∑ x, (f.1 x).1) - (a : ℤ) * (∑ y, (f.2 y).1) = z)).card : ℝ) ≤
          (Fintype.card ((α → uniformSymmFinset h) × (β → uniformSymmFinset h)) : ℝ) *
            (C * (1 / ((h : ℝ) ^ 2 *
                Real.sqrt ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))) +
              ((Nat.gcd a b : ℕ) : ℝ) /
                ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (Fintype.card β : ℝ) +
                  (b : ℝ) ^ 2 * (Fintype.card α : ℝ))))) := by
  obtain ⟨C, hC_pos, hbound⟩ := weightedUniformSums_bound
  refine ⟨C, hC_pos, ?_⟩
  intro α β _ _ _ _ h a b hh ha hb hα hβ z
  let q : ℕ := Fintype.card α
  let r : ℕ := Fintype.card β
  let e₁ : α ≃ Fin q := Fintype.equivFin α
  let e₂ : β ≃ Fin r := Fintype.equivFin β
  let Ω_fin := (Fin q → uniformSymmFinset h) × (Fin r → uniformSymmFinset h)
  let eqv : ((α → uniformSymmFinset h) × (β → uniformSymmFinset h)) ≃ Ω_fin :=
    Equiv.prodCongr (Equiv.arrowCongr e₁ (Equiv.refl _)) (Equiv.arrowCongr e₂ (Equiv.refl _))
  let F : Finset Ω_fin := Finset.univ.filter
    (fun g : Ω_fin => (b : ℤ) * (∑ j, (g.1 j).1) - (a : ℤ) * (∑ k, (g.2 k).1) = z)
  have hcard_eq :
      (Finset.univ.filter
        (fun f : (α → uniformSymmFinset h) × (β → uniformSymmFinset h) =>
          (b : ℤ) * (∑ x, (f.1 x).1) - (a : ℤ) * (∑ y, (f.2 y).1) = z)).card = F.card := by
    refine Finset.card_bij (fun f _ => eqv f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hf ⊢
      have h1 : ∑ j : Fin q, ((eqv f).1 j).1 = ∑ x : α, (f.1 x).1 :=
        e₁.symm.sum_comp (fun x : α => (f.1 x).1)
      have h2 : ∑ k : Fin r, ((eqv f).2 k).1 = ∑ y : β, (f.2 y).1 :=
        e₂.symm.sum_comp (fun y : β => (f.2 y).1)
      rw [h1, h2]
      exact hf
    · intro f₁ _ f₂ _ hfeq
      exact eqv.injective hfeq
    · intro g hg
      refine ⟨eqv.symm g, ?_, eqv.apply_symm_apply g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hg ⊢
      have h1 : ∑ x : α, ((eqv.symm g).1 x).1 = ∑ j : Fin q, (g.1 j).1 :=
        e₁.sum_comp (fun j : Fin q => (g.1 j).1)
      have h2 : ∑ y : β, ((eqv.symm g).2 y).1 = ∑ k : Fin r, (g.2 k).1 :=
        e₂.sum_comp (fun k : Fin r => (g.2 k).1)
      rw [h1, h2]
      exact hg
  have htot_eq :
      Fintype.card ((α → uniformSymmFinset h) × (β → uniformSymmFinset h)) =
        Fintype.card Ω_fin :=
    Fintype.card_congr eqv
  rw [hcard_eq, htot_eq]
  let Ω₀ := Fin q ⊕ Fin r → ℤ
  let μ₀ : Measure Ω₀ := Measure.pi fun _ : Fin q ⊕ Fin r => uniformSymmMeasure h
  let U : Fin q → Ω₀ → ℤ := fun j f => f (Sum.inl j)
  let V : Fin r → Ω₀ → ℤ := fun k f => f (Sum.inr k)
  have hUV_meas : (∀ j, Measurable (U j)) ∧ (∀ k, Measurable (V k)) :=
    ⟨fun j => measurable_pi_apply (Sum.inl j), fun k => measurable_pi_apply (Sum.inr k)⟩
  have hUV_indep : ProbabilityTheory.iIndepFun (Sum.elim U V) μ₀ := by
    have hsum_eq : Sum.elim U V = fun (x : Fin q ⊕ Fin r) (f : Ω₀) => id (f x) := by
      ext x f; cases x <;> rfl
    rw [hsum_eq]
    exact iIndepFun_pi (μ := fun _ : Fin q ⊕ Fin r => uniformSymmMeasure h)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hU_law : ∀ j, μ₀.map (U j) = uniformSymmMeasure h := fun j =>
    (measurePreserving_eval (fun _ : Fin q ⊕ Fin r => uniformSymmMeasure h) (Sum.inl j)).map_eq
  have hV_law : ∀ k, μ₀.map (V k) = uniformSymmMeasure h := fun k =>
    (measurePreserving_eval (fun _ : Fin q ⊕ Fin r => uniformSymmMeasure h) (Sum.inr k)).map_eq
  have hprob := hbound hh hα hβ ha hb hUV_meas hUV_indep hU_law hV_law z
  let ι : Ω_fin → Ω₀ := fun g x =>
    match x with
    | Sum.inl j => (g.1 j).1
    | Sum.inr k => (g.2 k).1
  have hι_inj : Function.Injective ι := by
    intro g₁ g₂ hι
    exact Prod.ext
      (funext fun x => Subtype.ext (congrFun hι (Sum.inl x)))
      (funext fun x => Subtype.ext (congrFun hι (Sum.inr x)))
  let E : Set Ω₀ := {f : Ω₀ | (b : ℤ) * (∑ j, U j f) - (a : ℤ) * (∑ k, V k f) = z}
  have hsub : (⋃ g ∈ F, ({ι g} : Set Ω₀)) ⊆ E := by
    intro f hf
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hf
    rcases hf with ⟨g, hg, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hg
    simpa [E, U, V, ι] using hg
  have hdisj : (F : Set Ω_fin).PairwiseDisjoint (fun g => ({ι g} : Set Ω₀)) := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Set.disjoint_singleton]
    exact fun h_eq => hne (hι_inj h_eq)
  have hmeas_sing : ∀ g : Ω_fin, MeasurableSet ({ι g} : Set Ω₀) := fun g =>
    measurableSet_singleton (ι g)
  have hunion : μ₀.real (⋃ g ∈ F, ({ι g} : Set Ω₀)) = ∑ g ∈ F, μ₀.real ({ι g} : Set Ω₀) :=
    measureReal_biUnion_finset hdisj (fun g _ => hmeas_sing g)
  have hcard_Ωfin : Fintype.card Ω_fin = (2 * h + 1) ^ (q + r) := by
    simp [Ω_fin, Fintype.card_pi, Fintype.card_coe, card_uniformSymmFinset, pow_add]
  have hsing_val : ∀ g : Ω_fin, μ₀.real ({ι g} : Set Ω₀) = (Fintype.card Ω_fin : ℝ)⁻¹ := by
    intro g
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    have hfac : ∀ x : Fin q ⊕ Fin r,
        ((uniformSymmMeasure h) {ι g x}).toReal = (2 * (h : ℝ) + 1)⁻¹ := by
      intro x
      have hx_mem : ι g x ∈ uniformSymmFinset h := by
        cases x with
        | inl j => exact (g.1 j).2
        | inr k => exact (g.2 k).2
      rw [← measureReal_def, uniformSymmMeasure_real_singleton]
      split_ifs
      rfl
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    rw [hcard_Ωfin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      inv_pow]
  have hsum_eq : ∑ g ∈ F, μ₀.real ({ι g} : Set Ω₀) =
      (F.card : ℝ) / (Fintype.card Ω_fin : ℝ) := by
    simp_rw [hsing_val, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hmono := measureReal_mono hsub (measure_ne_top μ₀ E)
  rw [hunion, hsum_eq] at hmono
  have hcard_pos : (0 : ℝ) < Fintype.card Ω_fin := by
    rw [hcard_Ωfin]
    positivity
  have hfin := hmono.trans hprob
  rwa [div_le_iff₀ hcard_pos, mul_comm] at hfin

/-! ### 2. Convergent series bounds for `p ≥ 3` -/

/-- The convergent $p$-series $\sum_{n=0}^\infty n^{-3/2}$. -/
def seriesThreeHalves : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)

/-- Definitional expansion of `seriesThreeHalves`. -/
theorem seriesThreeHalves_def :
    seriesThreeHalves = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) :=
  rfl

/-- The convergent $p$-series $\sum_{n=0}^\infty n^{-2}$. -/
def seriesTwo : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2

/-- Definitional expansion of `seriesTwo`. -/
theorem seriesTwo_def : seriesTwo = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
  rfl

/-- Positivity of `seriesThreeHalves`. -/
theorem seriesThreeHalves_pos : 0 < seriesThreeHalves := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ seriesThreeHalves :=
    hsumm.le_tsum 1 (fun n _ => by positivity)
  norm_num at h1
  linarith

/-- Positivity of `seriesTwo`. -/
theorem seriesTwo_pos : 0 < seriesTwo := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 ≤ seriesTwo :=
    hsumm.le_tsum 1 (fun n _ => by positivity)
  norm_num at h1
  linarith

private lemma sum_inv_mul_sqrt_le (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, (1 : ℝ) / ((a : ℝ) * Real.sqrt (a : ℝ)) ≤ seriesThreeHalves := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hcongr : ∑ a ∈ Finset.Icc 1 L, (1 : ℝ) / ((a : ℝ) * Real.sqrt (a : ℝ)) =
      ∑ a ∈ Finset.Icc 1 L, (1 : ℝ) / (a : ℝ) ^ (3 / 2 : ℝ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    have hrpow : (a : ℝ) ^ (3 / 2 : ℝ) = (a : ℝ) * Real.sqrt (a : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hrpow]
  rw [hcongr]
  exact hsumm.sum_le_tsum (Finset.Icc 1 L) (fun n _ => by positivity)

private lemma sum_inv_sq_le (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, (1 : ℝ) / (a : ℝ) ^ 2 ≤ seriesTwo := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact hsumm.sum_le_tsum (Finset.Icc 1 L) (fun n _ => by positivity)

private lemma termA_pow_le {p a b : ℕ} (hp : 3 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p ≤
      (1 / ((a : ℝ) * Real.sqrt (a : ℝ))) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsqrt1 : 1 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpow : Real.sqrt ((a : ℝ) * (b : ℝ)) ^ 3 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) ^ p :=
    pow_le_pow_right₀ hsqrt1 hp
  have h3 : Real.sqrt ((a : ℝ) * (b : ℝ)) ^ 3 =
      ((a : ℝ) * Real.sqrt (a : ℝ)) * ((b : ℝ) * Real.sqrt (b : ℝ)) := by
    rw [pow_succ, pow_two, Real.mul_self_sqrt (by positivity), Real.sqrt_mul (by positivity)]
    ring
  rw [h3] at hpow
  rw [one_div, inv_pow, ← one_div, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) hpow

private lemma termB_pow_le {p a b : ℕ} (hp : 3 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Nat.gcd a b : ℕ) : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p ≤
      (1 / (((Nat.gcd a b : ℕ) : ℝ) * Real.sqrt ((Nat.gcd a b : ℕ) : ℝ))) *
        ((1 / ((a / Nat.gcd a b : ℕ) : ℝ) ^ 2) * (1 / ((b / Nat.gcd a b : ℕ) : ℝ) ^ 2)) := by
  let D := Nat.gcd a b
  let u := a / D
  let v := b / D
  have hD : 1 ≤ D := Nat.gcd_pos_of_pos_left b (by omega)
  have ha_eq : a = D * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = D * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hu : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) hD
  have hv : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)) hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hprod : (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) =
      (D : ℝ) ^ 2 * ((D : ℝ) * ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ)))) := by
    rw [ha_eq, hb_eq]; push_cast; ring
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  have hfrac : ((D : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) =
      1 / (Real.sqrt (D : ℝ) * Real.sqrt ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ)))) := by
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity)]
    field_simp
  rw [hfrac, one_div, inv_pow, ← one_div]
  have hsqrtD1 : 1 ≤ Real.sqrt (D : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD1
  have huv1 : 1 ≤ (u : ℝ) * (v : ℝ) := by nlinarith
  have huv2 : 2 ≤ (u : ℝ) + (v : ℝ) := by linarith
  have huv_ge1 : 1 ≤ (u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ)) := by nlinarith
  have hsqrtuv1 : 1 ≤ Real.sqrt ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ))) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt huv_ge1
  have hpowD : Real.sqrt (D : ℝ) ^ 3 ≤ Real.sqrt (D : ℝ) ^ p := pow_le_pow_right₀ hsqrtD1 hp
  have hD3 : Real.sqrt (D : ℝ) ^ 3 = (D : ℝ) * Real.sqrt (D : ℝ) := by
    rw [pow_succ, pow_two, Real.mul_self_sqrt (by positivity)]
  rw [hD3] at hpowD
  have hpowuv : Real.sqrt ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ))) ^ 3 ≤
      Real.sqrt ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ))) ^ p :=
    pow_le_pow_right₀ hsqrtuv1 hp
  have huv_cubed : ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) ^ 2 ≤
      ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ))) ^ 3 := by
    have h_amgm : 4 * ((u : ℝ) * (v : ℝ)) ≤ ((u : ℝ) + (v : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((u : ℝ) - (v : ℝ))]
    have h_cube : (u : ℝ) * (v : ℝ) ≤ ((u : ℝ) + (v : ℝ)) ^ 3 := by
      have : 8 * ((u : ℝ) * (v : ℝ)) ≤ ((u : ℝ) + (v : ℝ)) ^ 3 := by nlinarith
      nlinarith
    calc ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) ^ 2
        = ((u : ℝ) * (v : ℝ)) ^ 3 * ((u : ℝ) * (v : ℝ)) := by ring
      _ ≤ ((u : ℝ) * (v : ℝ)) ^ 3 * ((u : ℝ) + (v : ℝ)) ^ 3 := by gcongr
      _ = ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ))) ^ 3 := by ring
  have hsqrt_pow3 : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x ^ 3) = Real.sqrt x ^ 3 := fun x hx => by
    rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul,
      Real.sqrt_mul (mul_nonneg hx hx), Real.sqrt_mul hx]
    ring
  have huv_sqrt : (u : ℝ) ^ 2 * (v : ℝ) ^ 2 ≤
      Real.sqrt ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ))) ^ 3 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (u : ℝ) ^ 2 * (v : ℝ) ^ 2),
      ← hsqrt_pow3 _ (by positivity)]
    exact Real.sqrt_le_sqrt huv_cubed
  have hden : ((D : ℝ) * Real.sqrt (D : ℝ)) * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) ≤
      (Real.sqrt (D : ℝ) * Real.sqrt ((u : ℝ) * (v : ℝ) * ((u : ℝ) + (v : ℝ)))) ^ p := by
    rw [mul_pow]
    exact mul_le_mul hpowD (huv_sqrt.trans hpowuv) (by positivity) (by positivity)
  have hrhs_eq :
      (1 / ((D : ℝ) * Real.sqrt (D : ℝ))) * ((1 / (u : ℝ) ^ 2) * (1 / (v : ℝ) ^ 2)) =
        1 / (((D : ℝ) * Real.sqrt (D : ℝ)) * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2)) := by
    ring
  rw [hrhs_eq]
  exact one_div_le_one_div_of_le (by positivity) hden

/-- Uniform finite double-sum upper bound for the two `p`-th power candidate terms when `p ≥ 3`. -/
theorem doubleSum_AB_bound {p : ℕ} (hp : 3 ≤ p) (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
        ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p +
          (((Nat.gcd a b : ℕ) : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p) ≤
      seriesThreeHalves ^ 2 + seriesThreeHalves * seriesTwo ^ 2 := by
  have hsumA :
      ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L, (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p ≤
        seriesThreeHalves ^ 2 := by
    calc ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L, (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p
        ≤ ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
            (1 / ((a : ℝ) * Real.sqrt (a : ℝ))) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact termA_pow_le hp (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _ = (∑ a ∈ Finset.Icc 1 L, (1 / ((a : ℝ) * Real.sqrt (a : ℝ)))) *
            (∑ b ∈ Finset.Icc 1 L, (1 / ((b : ℝ) * Real.sqrt (b : ℝ)))) := by
          rw [Finset.sum_mul_sum]
      _ ≤ seriesThreeHalves * seriesThreeHalves :=
          mul_le_mul (sum_inv_mul_sqrt_le L) (sum_inv_mul_sqrt_le L)
            (Finset.sum_nonneg fun _ _ => by positivity) seriesThreeHalves_pos.le
      _ = seriesThreeHalves ^ 2 := (sq _).symm
  have hsumB :
      ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
          (((Nat.gcd a b : ℕ) : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p ≤
        seriesThreeHalves * seriesTwo ^ 2 := by
    let S := Finset.Icc 1 L ×ˢ Finset.Icc 1 L
    let φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
      (Nat.gcd x.1 x.2, x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2)
    let g : ℕ × ℕ × ℕ → ℝ := fun y =>
      (1 / ((y.1 : ℝ) * Real.sqrt (y.1 : ℝ))) *
        ((1 / (y.2.1 : ℝ) ^ 2) * (1 / (y.2.2 : ℝ) ^ 2))
    have hinj : Set.InjOn φ S := by
      intro x₁ _ x₂ _ hφ
      have h1 : (φ x₁).1 * (φ x₁).2.1 = x₁.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₁.1 x₁.2)
      have h2 : (φ x₁).1 * (φ x₁).2.2 = x₁.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right x₁.1 x₁.2)
      have h3 : (φ x₂).1 * (φ x₂).2.1 = x₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₂.1 x₂.2)
      have h4 : (φ x₂).1 * (φ x₂).2.2 = x₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right x₂.1 x₂.2)
      rw [hφ] at h1 h2
      exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
    have himg : S.image φ ⊆ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rcases Finset.mem_Icc.mp ha with ⟨ha1, haL⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hbL⟩
      have hD1 : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
      have hDL : Nat.gcd a b ≤ L := (Nat.gcd_le_left b ha1).trans haL
      have hu1 : 1 ≤ a / Nat.gcd a b :=
        Nat.div_pos (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left a b)) hD1
      have huL : a / Nat.gcd a b ≤ L := (Nat.div_le_self a _).trans haL
      have hv1 : 1 ≤ b / Nat.gcd a b :=
        Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_right a b)) hD1
      have hvL : b / Nat.gcd a b ≤ L := (Nat.div_le_self b _).trans hbL
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hD1, hDL⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huL⟩, Finset.mem_Icc.mpr ⟨hv1, hvL⟩⟩⟩
    have hprod_sum :
        ∑ y ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L), g y =
          (∑ D ∈ Finset.Icc 1 L, (1 : ℝ) / ((D : ℝ) * Real.sqrt (D : ℝ))) *
            ((∑ u ∈ Finset.Icc 1 L, (1 : ℝ) / (u : ℝ) ^ 2) *
              (∑ v ∈ Finset.Icc 1 L, (1 : ℝ) / (v : ℝ) ^ 2)) := by
      rw [Finset.sum_product' (f := fun D uv => g (D, uv))]
      have hinner : ∀ D : ℕ,
          ∑ uv ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L, g (D, uv) =
            ((1 : ℝ) / ((D : ℝ) * Real.sqrt (D : ℝ))) *
              ((∑ u ∈ Finset.Icc 1 L, (1 : ℝ) / (u : ℝ) ^ 2) *
                (∑ v ∈ Finset.Icc 1 L, (1 : ℝ) / (v : ℝ) ^ 2)) := fun D => by
        rw [Finset.sum_product' (f := fun u v => g (D, u, v))]
        simp_rw [g, ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hinner, ← Finset.sum_mul]
    have hmul_uv :
        (∑ u ∈ Finset.Icc 1 L, (1 : ℝ) / (u : ℝ) ^ 2) *
          (∑ v ∈ Finset.Icc 1 L, (1 : ℝ) / (v : ℝ) ^ 2) ≤ seriesTwo * seriesTwo :=
      mul_le_mul (sum_inv_sq_le L) (sum_inv_sq_le L)
        (Finset.sum_nonneg fun _ _ => by positivity) seriesTwo_pos.le
    calc ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
            (((Nat.gcd a b : ℕ) : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p
        = ∑ x ∈ S, (((Nat.gcd x.1 x.2 : ℕ) : ℝ) /
            Real.sqrt ((x.1 : ℝ) * (x.2 : ℝ) * ((x.1 : ℝ) + (x.2 : ℝ)))) ^ p := by
          rw [← Finset.sum_product' (s := Finset.Icc 1 L) (t := Finset.Icc 1 L)]
      _ ≤ ∑ x ∈ S, g (φ x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rcases Finset.mem_product.mp hx with ⟨ha, hb⟩
          exact termB_pow_le hp (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _ = ∑ y ∈ S.image φ, g y := (Finset.sum_image (fun x hx y hy => hinj hx hy)).symm
      _ ≤ ∑ y ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L), g y :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by dsimp [g]; positivity)
      _ = (∑ D ∈ Finset.Icc 1 L, (1 : ℝ) / ((D : ℝ) * Real.sqrt (D : ℝ))) *
            ((∑ u ∈ Finset.Icc 1 L, (1 : ℝ) / (u : ℝ) ^ 2) *
              (∑ v ∈ Finset.Icc 1 L, (1 : ℝ) / (v : ℝ) ^ 2)) := hprod_sum
      _ ≤ seriesThreeHalves * (seriesTwo * seriesTwo) :=
          mul_le_mul (sum_inv_mul_sqrt_le L) hmul_uv (by positivity) seriesThreeHalves_pos.le
      _ = seriesThreeHalves * seriesTwo ^ 2 := by ring
  calc ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
          ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p +
            (((Nat.gcd a b : ℕ) : ℝ) / Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p)
      = (∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L, (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p) +
          ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
            (((Nat.gcd a b : ℕ) : ℝ) /
              Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ seriesThreeHalves ^ 2 + seriesThreeHalves * seriesTwo ^ 2 := add_le_add hsumA hsumB

/-! ### 3. Block replacement words and $\sigma$-rank indexing -/

/-- The prescribed multiplicities of `σ₁, ..., σ_{p+1}` in a single `σ`-block of size `g`. -/
def blockCounts (p g u h : ℕ) (v : Fin p → uniformSymmFinset h) : Fin (p + 1) → ℕ :=
  Fin.snoc (fun i : Fin p => ((u : ℤ) + (v i).1).toNat)
    (((g : ℤ) - (p : ℤ) * (u : ℤ) - ∑ i : Fin p, (v i).1).toNat)

/-- Definitional expansion of `blockCounts`. -/
theorem blockCounts_def (p g u h : ℕ) (v : Fin p → uniformSymmFinset h) :
    blockCounts p g u h v =
      Fin.snoc (fun i : Fin p => ((u : ℤ) + (v i).1).toNat)
        (((g : ℤ) - (p : ℤ) * (u : ℤ) - ∑ i : Fin p, (v i).1).toNat) :=
  rfl

/-- The integer count of the `i`-th replacement letter (`0 ≤ i < p`) in a `σ`-block equals
`u + v i`. -/
theorem blockCounts_castSucc {p g u h : ℕ} (hp : 1 ≤ p) (hpu : p * h ≤ u)
    (v : Fin p → uniformSymmFinset h) (i : Fin p) :
    ((blockCounts p g u h v i.castSucc : ℕ) : ℤ) = (u : ℤ) + (v i).1 := by
  simp only [blockCounts, Fin.snoc_castSucc]
  have hvi := (mem_uniformSymmFinset.mp (v i).2).1
  have hhu : h ≤ u := by
    calc h = 1 * h := (one_mul h).symm
      _ ≤ p * h := Nat.mul_le_mul_right h hp
      _ ≤ u := hpu
  exact Int.toNat_of_nonneg (by linarith)

/-- The integer count of the final replacement letter in a `σ`-block equals
`g - p * u - ∑ i, v i`. -/
theorem blockCounts_last {p g u h : ℕ} (hug : (p + 1) * u ≤ g) (hpu : p * h ≤ u)
    (v : Fin p → uniformSymmFinset h) :
    ((blockCounts p g u h v (Fin.last p) : ℕ) : ℤ) =
      (g : ℤ) - (p : ℤ) * (u : ℤ) - ∑ i : Fin p, (v i).1 := by
  simp only [blockCounts, Fin.snoc_last]
  have hsum_ub : ∑ i : Fin p, (v i).1 ≤ (p : ℤ) * (h : ℤ) := by
    calc ∑ i : Fin p, (v i).1 ≤ ∑ _i : Fin p, (h : ℤ) :=
          Finset.sum_le_sum fun i _ => (mem_uniformSymmFinset.mp (v i).2).2
      _ = (p : ℤ) * (h : ℤ) := by simp
  have hug_z : ((p : ℤ) + 1) * (u : ℤ) ≤ (g : ℤ) := by exact_mod_cast hug
  have hpu_z : (p : ℤ) * (h : ℤ) ≤ (u : ℤ) := by exact_mod_cast hpu
  exact Int.toNat_of_nonneg (by linarith)

/-- The replacement counts across all `p + 1` letters in a `σ`-block sum to `g`. -/
theorem sum_blockCounts {p g u h : ℕ} (hp : 1 ≤ p) (hug : (p + 1) * u ≤ g)
    (hpu : p * h ≤ u) (v : Fin p → uniformSymmFinset h) :
    ∑ j : Fin (p + 1), blockCounts p g u h v j = g := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Fin.sum_univ_castSucc]
  simp_rw [blockCounts_castSucc hp hpu v, blockCounts_last hug hpu v]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- The block word realizing multiplicities `cnt : Fin (p + 1) → ℕ`. -/
def blockList (p : ℕ) (cnt : Fin (p + 1) → ℕ) : List (Fin (p + 1)) :=
  (List.finRange (p + 1)).flatMap (fun j => List.replicate (cnt j) j)

/-- Definitional expansion of `blockList`. -/
theorem blockList_def (p : ℕ) (cnt : Fin (p + 1) → ℕ) :
    blockList p cnt = (List.finRange (p + 1)).flatMap (fun j => List.replicate (cnt j) j) :=
  rfl

/-- The length of `blockList p cnt` equals the sum of the prescribed multiplicities. -/
theorem length_blockList (p : ℕ) (cnt : Fin (p + 1) → ℕ) :
    (blockList p cnt).length = ∑ j : Fin (p + 1), cnt j := by
  rw [blockList, List.length_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => List.length_replicate

/-- Each letter `j` appears `cnt j` times in `blockList p cnt`. -/
theorem count_blockList (p : ℕ) (cnt : Fin (p + 1) → ℕ) (j : Fin (p + 1)) :
    (blockList p cnt).count j = cnt j := by
  rw [blockList, List.count_flatMap]
  have hcongr :
      List.map (List.count j ∘ fun k => List.replicate (cnt k) k) (List.finRange (p + 1)) =
        List.map (fun k : Fin (p + 1) => if k = j then cnt k else 0) (List.finRange (p + 1)) :=
    List.map_congr_left fun k _ => by
      simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
  rw [hcongr, ← Fin.sum_univ_def]
  simp

/-- The letter assigned at within-block offset `pos` in a `σ`-block with perturbation `v`. -/
def blockLetter (p g u h : ℕ) (v : Fin p → uniformSymmFinset h) (pos : ℕ) :
    Fin (p + 1) :=
  let L := blockList p (blockCounts p g u h v)
  if hpos : pos < L.length then L[pos] else 0

/-- Definitional expansion of `blockLetter`. -/
theorem blockLetter_def (p g u h : ℕ) (v : Fin p → uniformSymmFinset h) (pos : ℕ) :
    blockLetter p g u h v pos =
      let L := blockList p (blockCounts p g u h v)
      if hpos : pos < L.length then L[pos] else 0 :=
  rfl

/-- Within a single `σ`-block `[0, g)`, `blockLetter` assigns `j` exactly `blockCounts ... j`
times. -/
theorem card_filter_blockLetter {p g u h : ℕ} (hp : 1 ≤ p) (hug : (p + 1) * u ≤ g)
    (hpu : p * h ≤ u) (v : Fin p → uniformSymmFinset h) (j : Fin (p + 1)) :
    ((Finset.range g).filter (fun pos => blockLetter p g u h v pos = j)).card =
      blockCounts p g u h v j := by
  let L := blockList p (blockCounts p g u h v)
  have hlen : L.length = g := by
    rw [length_blockList, sum_blockCounts hp hug hpu v]
  have hbij : ((Finset.range g).filter (fun pos => blockLetter p g u h v pos = j)).card =
      (Finset.univ.filter (fun pos : Fin L.length => L[pos.1] = j)).card := by
    refine Finset.card_bij (fun pos hpos => ⟨pos, by rw [hlen]; exact (Finset.mem_range.mp
      (Finset.mem_filter.mp hpos).1)⟩) ?_ ?_ ?_
    · intro pos hpos
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hpos ⊢
      have hposL : pos < L.length := by rw [hlen]; exact hpos.1
      simpa [blockLetter, L, hposL] using hpos.2
    · intro pos₁ _ pos₂ _ h12
      exact congrArg Fin.val h12
    · intro pos hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos
      have hposg : pos.1 < g := by rw [← hlen]; exact pos.2
      have hmem : pos.1 ∈ (Finset.range g).filter (fun p0 => blockLetter p g u h v p0 = j) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hposg, ?_⟩
        dsimp only [blockLetter]
        have hlt : pos.1 < (blockList p (blockCounts p g u h v)).length := pos.2
        split_ifs
        exact hpos
      exact ⟨pos.1, hmem, Fin.ext rfl⟩
  rw [hbij, ← List.count_ofFn (f := fun pos : Fin L.length => L[pos.1]) j, List.ofFn_getElem]
  exact count_blockList p (blockCounts p g u h v) j

/-- Across the entire `σ`-block `[B * g, (B + 1) * g)`, the letter `j` occurs `blockCounts ... j`
times. -/
theorem card_Ico_blockLetter {p g u h B_count : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g)
    (hug : (p + 1) * u ≤ g) (hpu : p * h ≤ u) (hB : 0 < B_count)
    (ω : Fin B_count → Fin p → uniformSymmFinset h) (B : Fin B_count) (j : Fin (p + 1)) :
    ((Finset.Ico (B.1 * g) ((B.1 + 1) * g)).filter
      (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) = j)).card =
      blockCounts p g u h (ω B) j := by
  have hB_lt : B.1 < B_count := B.2
  let off : ℕ := B.1 * g
  have hbij : ((Finset.Ico off ((B.1 + 1) * g)).filter
      (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) = j)).card =
      ((Finset.range g).filter (fun pos => blockLetter p g u h (ω B) pos = j)).card := by
    refine Finset.card_bij (fun k _ => k - off) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
      rcases hk with ⟨⟨hk1, hk2⟩, hbl⟩
      have hsucc_mul : (B.1 + 1) * g = off + g := by dsimp [off]; ring
      have hpos_lt : k - off < g := by omega
      have hk_eq : k = (k - off) + g * B.1 := by
        rw [Nat.mul_comm g B.1]; change k = (k - off) + off; omega
      have hdiv : k / g = B.1 := by
        rw [hk_eq, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hpos_lt, zero_add]
      have hmod : k % g = k - off := by
        conv_lhs => rw [hk_eq]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos_lt]
      have hidx_eq : (⟨(k / g) % B_count, Nat.mod_lt _ hB⟩ : Fin B_count) = B := by
        refine Fin.ext ?_
        dsimp
        rw [hdiv, Nat.mod_eq_of_lt hB_lt]
      rw [hidx_eq, hmod] at hbl
      exact ⟨hpos_lt, hbl⟩
    · intro k₁ hk₁ k₂ hk₂ h_eq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₁).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₂).1).1
      omega
    · intro pos hpos
      simp only [Finset.mem_filter, Finset.mem_range] at hpos
      refine ⟨pos + off, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hdiv : (pos + off) / g = B.1 := by
        rw [show pos + off = pos + g * B.1 by dsimp [off]; ring,
          Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hpos.1, zero_add]
      have hmod : (pos + off) % g = pos := by
        rw [show pos + off = pos + g * B.1 by dsimp [off]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos.1]
      have hidx_eq : (⟨((pos + off) / g) % B_count, Nat.mod_lt _ hB⟩ : Fin B_count) = B := by
        refine Fin.ext ?_
        dsimp
        rw [hdiv, Nat.mod_eq_of_lt hB_lt]
      have hsucc_mul : (B.1 + 1) * g = off + g := by dsimp [off]; ring
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hidx_eq, hmod]
      exact hpos.2
  rw [hbij]
  exact card_filter_blockLetter hp hug hpu (ω B) j

/-- Number of occurrences of `some σ` in `periodicWord X` strictly before position `m`. -/
def sigmaRank {α : Type*} [DecidableEq α] (X : List α) (σ : α) (m : ℕ) : ℕ :=
  infIntervalCount (periodicWord X) 0 m (some σ)

/-- Definitional expansion of `sigmaRank`. -/
theorem sigmaRank_def {α : Type*} [DecidableEq α] (X : List α) (σ : α) (m : ℕ) :
    sigmaRank X σ m = infIntervalCount (periodicWord X) 0 m (some σ) :=
  rfl

@[simp]
theorem sigmaRank_zero {α : Type*} [DecidableEq α] (X : List α) (σ : α) :
    sigmaRank X σ 0 = 0 := by
  simp [sigmaRank, infIntervalCount_def]

/-- One-step recurrence for `sigmaRank`. -/
theorem sigmaRank_succ {α : Type*} [DecidableEq α] (X : List α) (σ : α) (m : ℕ) :
    sigmaRank X σ (m + 1) =
      sigmaRank X σ m + (if periodicWord X m = some σ then 1 else 0) := by
  rw [sigmaRank, ← infIntervalCount_add (periodicWord X) (Nat.zero_le m) (Nat.le_succ m) (some σ),
    sigmaRank]
  congr 1
  simp only [infIntervalCount_def, Nat.Ico_succ_singleton]
  split_ifs with h
  · simp [Finset.filter_singleton, h]
  · simp [Finset.filter_singleton, h]

/-- Monotonicity of `sigmaRank`. -/
theorem sigmaRank_mono {α : Type*} [DecidableEq α] (X : List α) (σ : α) {a b : ℕ}
    (hab : a ≤ b) : sigmaRank X σ a ≤ sigmaRank X σ b := by
  have hadd := infIntervalCount_add (periodicWord X) (Nat.zero_le a) hab (some σ)
  change sigmaRank X σ a + infIntervalCount (periodicWord X) a b (some σ) = sigmaRank X σ b at hadd
  omega

/-- Interval count of `some σ` on `[a, b)` expressed as a difference of `sigmaRank`. -/
theorem sigmaRank_sub {α : Type*} [DecidableEq α] (X : List α) (σ : α) {a b : ℕ}
    (hab : a ≤ b) :
    sigmaRank X σ b - sigmaRank X σ a = infIntervalCount (periodicWord X) a b (some σ) := by
  have hadd := infIntervalCount_add (periodicWord X) (Nat.zero_le a) hab (some σ)
  change sigmaRank X σ a + infIntervalCount (periodicWord X) a b (some σ) = sigmaRank X σ b at hadd
  omega

/-- Shifting by `a` full periods increases `sigmaRank` by `a * X.count σ`. -/
theorem sigmaRank_add_mul {α : Type*} [DecidableEq α] (X : List α) (σ : α) (i a : ℕ) :
    sigmaRank X σ (i + a * (X.length + 1)) = sigmaRank X σ i + a * X.count σ := by
  have hsub := sigmaRank_sub X σ (Nat.le_add_right i (a * (X.length + 1)))
  rw [infIntervalCount_periodicWord_mul] at hsub
  have hmono := sigmaRank_mono X σ (Nat.le_add_right i (a * (X.length + 1)))
  omega

/-- Value of `sigmaRank` at an exact multiple `ℓ * (X.length + 1)` of the period. -/
theorem sigmaRank_mul {α : Type*} [DecidableEq α] (X : List α) (σ : α) (ℓ : ℕ) :
    sigmaRank X σ (ℓ * (X.length + 1)) = ℓ * X.count σ := by
  simpa [sigmaRank_zero] using sigmaRank_add_mul X σ 0 ℓ

private lemma card_filter_sigmaRank_eq {α : Type*} [DecidableEq α] (X : List α) (σ : α)
    {i j : ℕ} (hij : i ≤ j) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.Ico i j).filter (fun t => periodicWord X t = some σ ∧ Q (sigmaRank X σ t))).card =
      ((Finset.Ico (sigmaRank X σ i) (sigmaRank X σ j)).filter Q).card := by
  refine Finset.card_bij (fun t _ => sigmaRank X σ t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    rcases ht with ⟨⟨hit, htj⟩, hW, hQ⟩
    have h1 : sigmaRank X σ i ≤ sigmaRank X σ t := sigmaRank_mono X σ hit
    have hsucc : sigmaRank X σ (t + 1) = sigmaRank X σ t + 1 := by
      rw [sigmaRank_succ]
      split_ifs
      rfl
    have h2 : sigmaRank X σ t + 1 ≤ sigmaRank X σ j := by
      rw [← hsucc]
      exact sigmaRank_mono X σ htj
    exact ⟨⟨h1, by omega⟩, hQ⟩
  · intro t₁ ht₁ t₂ ht₂ h_eq
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · have hsucc : sigmaRank X σ (t₁ + 1) = sigmaRank X σ t₁ + 1 := by
        rw [sigmaRank_succ]
        split_ifs
        · rfl
        · exact absurd ht₁.2.1 ‹_›
      have hlt : sigmaRank X σ t₁ < sigmaRank X σ t₂ := by
        calc sigmaRank X σ t₁ < sigmaRank X σ t₁ + 1 := Nat.lt_succ_self _
          _ = sigmaRank X σ (t₁ + 1) := hsucc.symm
          _ ≤ sigmaRank X σ t₂ := sigmaRank_mono X σ h12
      omega
    · rfl
    · have hsucc : sigmaRank X σ (t₂ + 1) = sigmaRank X σ t₂ + 1 := by
        rw [sigmaRank_succ]
        split_ifs
        · rfl
        · exact absurd ht₂.2.1 ‹_›
      have hlt : sigmaRank X σ t₂ < sigmaRank X σ t₁ := by
        calc sigmaRank X σ t₂ < sigmaRank X σ t₂ + 1 := Nat.lt_succ_self _
          _ = sigmaRank X σ (t₂ + 1) := hsucc.symm
          _ ≤ sigmaRank X σ t₁ := sigmaRank_mono X σ h21
      omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    rcases hk with ⟨⟨hki, hkj⟩, hQ⟩
    let S := (Finset.Ico i j).filter (fun m => k < sigmaRank X σ (m + 1))
    have hS_ne : S.Nonempty := by
      have hij_lt : i < j := by
        by_contra hji
        have hjeq : i = j := le_antisymm hij (Nat.le_of_not_lt hji)
        subst hjeq
        omega
      refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      rwa [Nat.sub_add_cancel (by omega)]
    let t := S.min' hS_ne
    have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
    have ht_Ico : t ∈ Finset.Ico i j := (Finset.mem_filter.mp ht_mem).1
    have ht_gt : k < sigmaRank X σ (t + 1) := (Finset.mem_filter.mp ht_mem).2
    have ht_le : sigmaRank X σ t ≤ k := by
      by_cases hti : t = i
      · rwa [hti]
      · have hti_gt : i < t := lt_of_le_of_ne (Finset.mem_Ico.mp ht_Ico).1 (Ne.symm hti)
        have hprev_not : t - 1 ∉ S := fun h =>
          (Nat.sub_lt (by omega) zero_lt_one).not_ge (Finset.min'_le S (t - 1) h)
        have hprev_Ico : t - 1 ∈ Finset.Ico i j := by
          have := Finset.mem_Ico.mp ht_Ico
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        simp only [S, Finset.mem_filter, hprev_Ico, true_and, not_lt] at hprev_not
        rwa [Nat.sub_add_cancel (by omega)] at hprev_not
    have hsucc := sigmaRank_succ X σ t
    have hW : periodicWord X t = some σ := by
      by_contra hne
      split_ifs at hsucc
      omega
    have hrk : sigmaRank X σ t = k := by
      split_ifs at hsucc
      omega
    exact ⟨t, Finset.mem_filter.mpr ⟨ht_Ico, hW, by rwa [hrk]⟩, hrk⟩

/-- The infinite split word obtained from `(X#)^∞` by replacing each `σ`-block according to `ω`. -/
def splitLetter {α : Type*} [DecidableEq α] (X : List α) (σ : α) (p g u h B_count : ℕ)
    (hB : 0 < B_count) (ω : Fin B_count → Fin p → uniformSymmFinset h) (t : ℕ) :
    Option (Fin (p + 1) ⊕ ↥(X.toFinset.erase σ)) :=
  let r := t % (X.length + 1)
  if hr : r < X.length then
    let c := X[r]
    if hc : c = σ then
      let k := sigmaRank X σ t
      some (Sum.inl (blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g)))
    else
      some (Sum.inr ⟨c, Finset.mem_erase.mpr ⟨hc, List.mem_toFinset.mpr (List.getElem_mem hr)⟩⟩)
  else none

/-- Definitional expansion of `splitLetter`. -/
theorem splitLetter_def {α : Type*} [DecidableEq α] (X : List α) (σ : α) (p g u h B_count : ℕ)
    (hB : 0 < B_count) (ω : Fin B_count → Fin p → uniformSymmFinset h) (t : ℕ) :
    splitLetter X σ p g u h B_count hB ω t =
      let r := t % (X.length + 1)
      if hr : r < X.length then
        let c := X[r]
        if hc : c = σ then
          let k := sigmaRank X σ t
          some (Sum.inl (blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g)))
        else
          some (Sum.inr ⟨c, Finset.mem_erase.mpr ⟨hc, List.mem_toFinset.mpr (List.getElem_mem hr)⟩⟩)
      else none :=
  rfl

/-- Projection merging `σ₁, ..., σ_{p+1}` back to `σ` in `(X#)^∞`. -/
def projSplitLetter {α : Type*} [DecidableEq α] (X : List α) (σ : α) (p : ℕ)
    (c : Option (Fin (p + 1) ⊕ ↥(X.toFinset.erase σ))) : Option α :=
  match c with
  | none => none
  | some (Sum.inl _) => some σ
  | some (Sum.inr x) => some x.1

/-- Definitional expansion of `projSplitLetter`. -/
theorem projSplitLetter_def {α : Type*} [DecidableEq α] (X : List α) (σ : α) (p : ℕ)
    (c : Option (Fin (p + 1) ⊕ ↥(X.toFinset.erase σ))) :
    projSplitLetter X σ p c =
      match c with
      | none => none
      | some (Sum.inl _) => some σ
      | some (Sum.inr x) => some x.1 :=
  rfl

/-- `projSplitLetter` maps the separator `none` to `none`. -/
@[simp]
theorem projSplitLetter_none {α : Type*} [DecidableEq α] (X : List α) (σ : α) (p : ℕ) :
    projSplitLetter X σ p none = none :=
  rfl

/-- `projSplitLetter` merges every replacement letter `some (Sum.inl j)` back to `some σ`. -/
@[simp]
theorem projSplitLetter_inl {α : Type*} [DecidableEq α] (X : List α) (σ : α) (p : ℕ)
    (j : Fin (p + 1)) :
    projSplitLetter X σ p (some (Sum.inl j)) = some σ :=
  rfl

/-- `projSplitLetter` preserves every non-`σ` letter `some (Sum.inr x)`. -/
@[simp]
theorem projSplitLetter_inr {α : Type*} [DecidableEq α] (X : List α) (σ : α) (p : ℕ)
    (x : ↥(X.toFinset.erase σ)) :
    projSplitLetter X σ p (some (Sum.inr x)) = some x.1 :=
  rfl

@[simp]
theorem projSplitLetter_comp_splitLetter {α : Type*} [DecidableEq α] (X : List α) (σ : α)
    (p g u h B_count : ℕ) (hB : 0 < B_count)
    (ω : Fin B_count → Fin p → uniformSymmFinset h) :
    projSplitLetter X σ p ∘ splitLetter X σ p g u h B_count hB ω = periodicWord X := by
  ext t
  simp only [Function.comp_apply, splitLetter, periodicWord_def]
  by_cases hr : t % (X.length + 1) < X.length
  · by_cases hc : X[t % (X.length + 1)] = σ
    · simp [hr, hc]
    · simp [hr, hc]
  · simp [hr]

/-- Interval count of the replacement letter `some (Sum.inl idx)` in `splitLetter` on `[i, j)`
expressed as a filter over `σ`-ranks `[sigmaRank X σ i, sigmaRank X σ j)`. -/
theorem infIntervalCount_splitLetter_inl {α : Type*} [DecidableEq α] (X : List α) (σ : α)
    (p g u h B_count : ℕ) (hB : 0 < B_count)
    (ω : Fin B_count → Fin p → uniformSymmFinset h) {i j : ℕ} (hij : i ≤ j) (idx : Fin (p + 1)) :
    infIntervalCount (splitLetter X σ p g u h B_count hB ω) i j (some (Sum.inl idx)) =
      ((Finset.Ico (sigmaRank X σ i) (sigmaRank X σ j)).filter
        (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩)
          (k % g) = idx)).card := by
  rw [infIntervalCount_def, ← card_filter_sigmaRank_eq X σ hij
    (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) = idx)]
  congr 1
  ext t
  simp only [Finset.mem_filter, splitLetter, periodicWord_def]
  by_cases hr : t % (X.length + 1) < X.length
  · by_cases hc : X[t % (X.length + 1)] = σ
    · simp [hr, hc]
    · simp [hr, hc]
  · simp [hr]

/-- Occurrence count of `c` in the prefix `List.ofFn (fun t : Fin N => f t.1)` equals
`infIntervalCount f 0 N c`. -/
theorem count_ofFn_eq_infIntervalCount {α : Type*} [DecidableEq α] (N : ℕ) (f : ℕ → α)
    (c : α) :
    (List.ofFn (fun t : Fin N => f t.1)).count c = infIntervalCount f 0 N c := by
  rw [List.count_ofFn, infIntervalCount_def]
  refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨Nat.zero_le t.1, t.2⟩, ht⟩
  · intro t₁ _ t₂ _ h; exact Fin.ext h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    exact ⟨⟨t, ht.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩, rfl⟩

end Papers.arxiv_2608_07906
