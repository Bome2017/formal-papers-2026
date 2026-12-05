module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_itcs_2026_110.CompositionLemma
public import Papers.lipics_itcs_2026_110.PointerChasingStageOne
public import Papers.lipics_itcs_2026_110.Problems

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_110.InfoTheory
import Papers.lipics_itcs_2026_110.InjConcentration

/-!
# Three-Round Lower Bound for Bit Pointer Chasing `bPC(n, 7)` and Graph Problems

This module proves **Claim 14** (`claim14_bob_f3_high_entropy`) and **Claim 16 + Round-2 Error**
(`claim16_round2_error`), feeding into `Theorem1.lean` for `Theorem 13` (`bPC(n, 7)`) and
`Theorem 1` (`HamCycle(N)`, `Conn_N`).
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section BPC7LowerBound

/-- Simplifies `bpcFun n 7 v₀ fA fB` to the explicit 7-step parity composition. -/
lemma bpcFun_seven_eq {n : ℕ} (v₀ : Fin n)
    (fA : Fin 4 → Equiv.Perm (Fin n)) (fB : Fin 3 → Equiv.Perm (Fin n)) :
    bpcFun n 7 v₀ fA fB =
      vertexParity (fA 3 (fB 2 (fA 2 (fB 1 (fA 1 (fB 0 (fA 0 v₀))))))) := by
  simp [bpcFun_eq, pcFun_eq_chaseStep, chaseStep_succ]

private lemma sum_map_mul' {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map f) b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hsum_map : ∀ b : β, ((p.map f) b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
      split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  simp_rw [hsum_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a) (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

private lemma filter_filter_of_subset {α : Type*} [Finite α] (p : PMF α)
    {E F : α → Prop} (hsub : ∀ x, F x → E x)
    (hE : ∃ a ∈ {x | E x}, a ∈ p.support)
    (hF : ∃ a ∈ {x | F x}, a ∈ p.support)
    (hFE : ∃ a ∈ {x | F x}, a ∈ (p.filter {x | E x} hE).support) :
    p.filter {x | F x} hF = (p.filter {x | E x} hE).filter {x | F x} hFE := by
  classical
  let := Fintype.ofFinite α
  let pE := p.filter {x | E x} hE
  have hE_pos : 0 < (p.toOuterMeasure {x | E x}).toReal :=
    (toOuterMeasure_toReal_pos_iff p _).mpr hE
  have hden_eq : (p.toOuterMeasure {x | F x}).toReal =
      (p.toOuterMeasure {x | E x}).toReal * (pE.toOuterMeasure {x | F x}).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    conv_rhs => rhs; rw [toOuterMeasure_toReal_eq_sum_ite]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : F ω
    · simp only [Set.mem_ofPred_eq, hω, ↓reduceIte, mul_one, pE, filter_apply_toReal, hsub ω hω]
      field_simp [hE_pos.ne']
    · simp [hω]
  ext x
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [filter_apply_toReal, filter_apply_toReal]
  by_cases hx : F x
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, filter_apply_toReal, hsub x hx, hden_eq, pE]
    field_simp [hE_pos.ne']
  · simp [hx]

private lemma coloring_err_ge_half_sub_discrepancy {n : ℕ} (χ : Fin n → Bool) (D : PMF (Fin n))
    (π : Equiv.Perm (Fin n)) (g : Bool) :
    (1 / 2 : ℝ) - |permColorDiscrepancy χ D π| ≤
      ∑ y : Fin n, (D y).toReal * if g ≠ χ (π y) then (1 : ℝ) else 0 := by
  cases g
  · have hsum_eq : (∑ y : Fin n, (D y).toReal * if false ≠ χ (π y) then (1 : ℝ) else 0) =
        permColorDiscrepancy χ D π + 1 / 2 := by
      rw [permColorDiscrepancy_eq_centered]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      have hite : ∀ y : Fin n,
          (if (false ≠ χ (π y)) then (1 : ℝ) else 0) = if χ (π y) = true then 1 else 0 := by
        intro y; cases χ (π y) <;> simp
      simp_rw [hite]
      ring
    linarith only [hsum_eq, neg_abs_le (permColorDiscrepancy χ D π)]
  · have hsum_eq : (∑ y : Fin n, (D y).toReal * if true ≠ χ (π y) then (1 : ℝ) else 0) =
        1 / 2 - permColorDiscrepancy χ D π := by
      rw [permColorDiscrepancy_eq_centered]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      have hite : ∀ y : Fin n,
          (if (true ≠ χ (π y)) then (1 : ℝ) else 0) = 1 - if χ (π y) = true then 1 else 0 := by
        intro y; cases χ (π y) <;> simp
      simp_rw [hite, mul_sub, Finset.sum_sub_distrib, mul_one, sum_toReal]
      ring
    linarith only [hsum_eq, le_abs_self (permColorDiscrepancy χ D π)]

private lemma nextTwoProb_eq_map_toReal {kB n : ℕ} (hkB : 2 ≤ kB)
    (P : PMF (Fin kB → Equiv.Perm (Fin n))) (v₁ : Fin n) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    nextTwoProb hkB P v₁ σ b =
      ((P.map fun fB => fB ⟨1, hkB⟩ (σ (fB ⟨0, by omega⟩ v₁))) b).toReal := by
  classical
  rw [nextTwoProb_eq, toOuterMeasure_toReal_eq_sum_ite, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun fB _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun fB _ => ?_
  simp only [Set.mem_ofPred_eq]
  by_cases h : fB ⟨1, hkB⟩ (σ (fB ⟨0, by omega⟩ v₁)) = b
  · simp [h]
  · simp [h, Ne.symm h]

private lemma condBobAfterV4_apply_toReal {n : ℕ} (P : PMF (Fin 3 → Equiv.Perm (Fin n)))
    (V₄ : (Fin 3 → Equiv.Perm (Fin n)) → Fin n) (b : Fin n)
    (hb : b ∈ (P.map V₄).support) (fB : Fin 3 → Equiv.Perm (Fin n)) :
    ((P.filter {fB' | V₄ fB' = b} (by
      rw [PMF.mem_support_map_iff] at hb
      rcases hb with ⟨fB', hfB', hfb⟩
      exact ⟨fB', hfb, hfB'⟩)) fB).toReal =
      if V₄ fB = b then (P fB).toReal / ((P.map V₄) b).toReal else 0 := by
  rw [filter_apply_toReal]
  have hden : (P.toOuterMeasure {fB' | V₄ fB' = b}).toReal = ((P.map V₄) b).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun fB' _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun fB' _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases h : V₄ fB' = b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hden]
  by_cases h : V₄ fB = b
  · simp [h]
  · simp [h]

/-- **Claim 14**: For good `(m₁, fA₀, σ)` with `εB = 1 / 2 ^ 130`, there is a subset
`𝒜₄' ⊆ 𝒜₄` of cardinality at least `n / 5760` such that each `b ∈ 𝒜₄'` has probability at least
`1 / (20 n)` and conditional `fB₂`-entropy at least `(1 - 1 / 2 ^ 116) * n * log₂ n`. -/
theorem claim14_bob_f3_high_entropy {n : ℕ} (hn : 2 ^ 130 ≤ n)
    (P : PMF (Fin 3 → Equiv.Perm (Fin n))) (v₁ : Fin n) (σ : Equiv.Perm (Fin n))
    (𝒜₄ : Finset (Fin n)) (h𝒜₄ : (n : ℝ) / 6 ≤ (𝒜₄.card : ℝ))
    (hnext : ∀ b ∈ 𝒜₄, 1 / (20 * (n : ℝ)) ≤ nextTwoProb (by omega : 2 ≤ 3) P v₁ σ b)
    (hF3 : (1 - 8 * (1 / (2 : ℝ) ^ 130)) * (n : ℝ) * Real.logb 2 n ≤
      entropy (P.map (· ⟨2, by omega⟩))) :
    let V₄ : (Fin 3 → Equiv.Perm (Fin n)) → Fin n :=
      fun fB => fB ⟨1, by omega⟩ (σ (fB ⟨0, by omega⟩ v₁))
    ∃ 𝒜₄' : Finset (Fin n), 𝒜₄' ⊆ 𝒜₄ ∧ (n : ℝ) / 5760 ≤ (𝒜₄'.card : ℝ) ∧
      ∀ b ∈ 𝒜₄', 1 / (20 * (n : ℝ)) ≤ ((P.map V₄) b).toReal ∧
        ∃ hb : b ∈ (P.map V₄).support,
          (1 - 1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n ≤
            entropy ((P.filter {fB | V₄ fB = b} (by
              rw [PMF.mem_support_map_iff] at hb
              rcases hb with ⟨fB, hfB, rfl⟩
              exact ⟨fB, rfl, hfB⟩)).map (· ⟨2, by omega⟩)) := by
  classical
  dsimp only
  let εB : ℝ := 1 / (2 : ℝ) ^ 130
  let V₄ : (Fin 3 → Equiv.Perm (Fin n)) → Fin n :=
    fun fB => fB ⟨1, by omega⟩ (σ (fB ⟨0, by omega⟩ v₁))
  let μV := P.map V₄
  have : Nonempty (Fin n) := ⟨v₁⟩
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hμV_ge : ∀ b ∈ 𝒜₄, 1 / (20 * (n : ℝ)) ≤ (μV b).toReal := fun b hb => by
    rw [← nextTwoProb_eq_map_toReal (by omega : 2 ≤ 3) P v₁ σ b]
    exact hnext b hb
  have hcond_ge : (1 - 9 * εB) * (n : ℝ) * Real.logb 2 n ≤
      conditionalEntropy (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)) := by
    have hobs := conditionalEntropy_add_obs_ge P (fun _ => ()) V₄ (fun fB => fB ⟨2, by omega⟩)
    rw [conditionalEntropy_unit_obs, conditionalEntropy_unit_pair_obs] at hobs
    have hn_eps : 1 ≤ εB * (n : ℝ) := by
      have hcast : (2 : ℝ) ^ 130 ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (2 : ℝ) ^ 130 * εB = 1 := by norm_num [εB]
      nlinarith only [hcast, h1]
    have hcard : Real.logb 2 (Fintype.card (Fin n)) ≤ εB * (n : ℝ) * Real.logb 2 n := by
      rw [Fintype.card_fin]
      calc Real.logb 2 n = 1 * Real.logb 2 n := (one_mul _).symm
        _ ≤ (εB * (n : ℝ)) * Real.logb 2 n := mul_le_mul_of_nonneg_right hn_eps hlog_pos.le
        _ = εB * (n : ℝ) * Real.logb 2 n := by ring
    have hF3' : (1 - 8 * εB) * (n : ℝ) * Real.logb 2 n ≤ entropy (P.map (· ⟨2, by omega⟩)) :=
      hF3
    linarith only [hobs, hcard, hF3']
  have hmean : conditionalEntropy (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)) =
      ∑ b : Fin n, (μV b).toReal *
        entropy (conditionalSnd (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)) b) := by
    rw [conditionalEntropy_eq_sum]
    have hfst : (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)).map Prod.fst = μV := by
      simp [μV, PMF.map_comp, Function.comp_def]
    rw [hfst]
  let deficit : Fin n → ℝ := fun b =>
    (n : ℝ) * Real.logb 2 n -
      entropy (conditionalSnd (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)) b)
  have hdef_nn : ∀ b : Fin n, 0 ≤ deficit b := fun b => by
    have hb := entropy_perm_le (by omega : 0 < n)
      (conditionalSnd (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)) b)
    dsimp only [deficit]; linarith only [hb]
  have hdef_mean : ∑ b : Fin n, (μV b).toReal * deficit b ≤
      9 * εB * (n : ℝ) * Real.logb 2 n := by
    simp_rw [deficit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
    rw [← hmean]
    linarith only [hcond_ge]
  let T : Finset (Fin n) := 𝒜₄.filter fun b => (μV b).toReal ≤ 12 / (n : ℝ)
  have hT_card : (n : ℝ) / 12 ≤ (T.card : ℝ) := by
    let H := 𝒜₄ \ T
    have hH_mass : (H.card : ℝ) * (12 / (n : ℝ)) ≤ 1 := by
      calc (H.card : ℝ) * (12 / (n : ℝ))
          = ∑ _b ∈ H, (12 / (n : ℝ)) := by simp
        _ ≤ ∑ b ∈ H, (μV b).toReal := by
            refine Finset.sum_le_sum fun b hb => ?_
            rw [Finset.mem_sdiff, Finset.mem_filter] at hb
            exact le_of_lt (not_le.mp fun hle => hb.2 ⟨hb.1, hle⟩)
        _ ≤ ∑ b : Fin n, (μV b).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
              fun _ _ _ => ENNReal.toReal_nonneg
        _ = 1 := sum_toReal μV
    have hH_le : (H.card : ℝ) ≤ (n : ℝ) / 12 := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h12 : (H.card : ℝ) * (12 / (n : ℝ)) ≤ ((n : ℝ) / 12) * (12 / (n : ℝ)) := by
        calc (H.card : ℝ) * (12 / (n : ℝ)) ≤ 1 := hH_mass
          _ = ((n : ℝ) / 12) * (12 / (n : ℝ)) := by field_simp [hn_ne]
      exact le_of_mul_le_mul_right h12 (by positivity)
    have hsdiff : (H.card : ℝ) + (T.card : ℝ) = (𝒜₄.card : ℝ) := by
      have hsub : T ⊆ 𝒜₄ := Finset.filter_subset _ _
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    linarith only [h𝒜₄, hH_le, hsdiff]
  have hT_mass : (1 / 240 : ℝ) ≤ ∑ b ∈ T, (μV b).toReal := by
    calc (1 / 240 : ℝ) = ((n : ℝ) / 12) * (1 / (20 * (n : ℝ))) := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hn_ne]; ring
      _ ≤ (T.card : ℝ) * (1 / (20 * (n : ℝ))) := by gcongr
      _ = ∑ _b ∈ T, (1 / (20 * (n : ℝ))) := by simp
      _ ≤ ∑ b ∈ T, (μV b).toReal :=
          Finset.sum_le_sum fun b hb => hμV_ge b (Finset.mem_filter.mp hb).1
  let c₁ : ℝ := 4800
  have hbad_mass : (μV.toOuterMeasure {b : Fin n | c₁ * εB * (n : ℝ) * Real.logb 2 n ≤
      deficit b}).toReal ≤ 9 / c₁ := by
    have hc_pos : 0 < c₁ * εB * (n : ℝ) * Real.logb 2 n := by positivity
    have hmk := pmf_markov_le μV deficit (fun b _ => hdef_nn b) hc_pos hdef_mean
    refine hmk.trans_eq ?_
    have hne : εB * (n : ℝ) * Real.logb 2 n ≠ 0 := by positivity
    have hε_ne : εB ≠ 0 := by norm_num [εB]
    have hc1_ne : c₁ ≠ 0 := by norm_num [c₁]
    field_simp [hne, hc1_ne, hε_ne]
  let 𝒜₄' : Finset (Fin n) := T.filter fun b => deficit b < c₁ * εB * (n : ℝ) * Real.logb 2 n
  have hgood_mass : (1 / 480 : ℝ) ≤ ∑ b ∈ 𝒜₄', (μV b).toReal := by
    have hbad_sum : ∑ b ∈ T \ 𝒜₄', (μV b).toReal ≤ 9 / c₁ := by
      calc ∑ b ∈ T \ 𝒜₄', (μV b).toReal
          ≤ ∑ b : Fin n, (μV b).toReal *
              if c₁ * εB * (n : ℝ) * Real.logb 2 n ≤ deficit b then (1 : ℝ) else 0 := by
            simp_rw [mul_ite, mul_one, mul_zero]
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun _ _ _ =>
              ENNReal.toReal_nonneg)
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact not_lt.mp fun hlt => hb.2 (Finset.mem_filter.mpr ⟨hb.1, hlt⟩)
        _ = (μV.toOuterMeasure {b | c₁ * εB * (n : ℝ) * Real.logb 2 n ≤ deficit b}).toReal := by
            rw [toOuterMeasure_toReal_eq_sum_ite]
            refine Finset.sum_congr rfl fun b _ => rfl
        _ ≤ 9 / c₁ := hbad_mass
    have hsplit : ∑ b ∈ 𝒜₄', (μV b).toReal + ∑ b ∈ T \ 𝒜₄', (μV b).toReal =
        ∑ b ∈ T, (μV b).toReal := by
      have hsub : 𝒜₄' ⊆ T := Finset.filter_subset _ _
      rw [add_comm, Finset.sum_sdiff hsub]
    have hc1_num : (9 : ℝ) / c₁ ≤ 1 / 480 := by norm_num [c₁]
    linarith only [hT_mass, hbad_sum, hsplit, hc1_num]
  have h𝒜₄'_card : (n : ℝ) / 5760 ≤ (𝒜₄'.card : ℝ) := by
    have hup : ∑ b ∈ 𝒜₄', (μV b).toReal ≤ (𝒜₄'.card : ℝ) * (12 / (n : ℝ)) := by
      calc ∑ b ∈ 𝒜₄', (μV b).toReal
          ≤ ∑ _b ∈ 𝒜₄', (12 / (n : ℝ)) :=
            Finset.sum_le_sum fun b hb =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        _ = (𝒜₄'.card : ℝ) * (12 / (n : ℝ)) := by simp
    have h12 : ((n : ℝ) / 5760) * (12 / (n : ℝ)) ≤ (𝒜₄'.card : ℝ) * (12 / (n : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc ((n : ℝ) / 5760) * (12 / (n : ℝ)) = 1 / 480 := by field_simp [hn_ne]; ring
        _ ≤ ∑ b ∈ 𝒜₄', (μV b).toReal := hgood_mass
        _ ≤ (𝒜₄'.card : ℝ) * (12 / (n : ℝ)) := hup
    exact le_of_mul_le_mul_right h12 (by positivity)
  refine ⟨𝒜₄', (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), h𝒜₄'_card,
    fun b hb => ?_⟩
  have hbT := (Finset.mem_filter.mp hb).1
  have hb𝒜₄ := (Finset.mem_filter.mp hbT).1
  have hb_prob : 1 / (20 * (n : ℝ)) ≤ (μV b).toReal := hμV_ge b hb𝒜₄
  have hb_pos : 0 < (μV b).toReal := lt_of_lt_of_le (by positivity) hb_prob
  have hb_sup : b ∈ μV.support := by
    rw [PMF.mem_support_iff]
    intro h0
    rw [h0, ENNReal.toReal_zero] at hb_pos
    exact lt_irrefl 0 hb_pos
  refine ⟨hb_prob, hb_sup, ?_⟩
  have hcond_eq : (P.filter {fB | V₄ fB = b} (by
      rw [PMF.mem_support_map_iff] at hb_sup
      rcases hb_sup with ⟨fB, hfB, hfb⟩
      exact ⟨fB, hfb, hfB⟩)).map (· ⟨2, by omega⟩) =
      conditionalSnd (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)) b :=
    map_filter_eq_conditionalSnd P V₄ (fun fB => fB ⟨2, by omega⟩) b _
  rw [hcond_eq]
  have hdef_lt : deficit b < c₁ * εB * (n : ℝ) * Real.logb 2 n := (Finset.mem_filter.mp hb).2
  have hc1_le : c₁ * εB ≤ 1 / (2 : ℝ) ^ 116 := by norm_num [c₁, εB]
  have hprod_nn : 0 ≤ (n : ℝ) * Real.logb 2 n := mul_nonneg hn_pos.le hlog_pos.le
  have hc1_mul : c₁ * εB * (n : ℝ) * Real.logb 2 n ≤
      (1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n := by
    calc c₁ * εB * (n : ℝ) * Real.logb 2 n
        = (c₁ * εB) * ((n : ℝ) * Real.logb 2 n) := by ring
      _ ≤ (1 / (2 : ℝ) ^ 116) * ((n : ℝ) * Real.logb 2 n) :=
          mul_le_mul_of_nonneg_right hc1_le hprod_nn
      _ = (1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n := by ring
  dsimp only [deficit] at hdef_lt
  calc (1 - 1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n
      = (n : ℝ) * Real.logb 2 n - (1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n := by ring
    _ ≤ (n : ℝ) * Real.logb 2 n - c₁ * εB * (n : ℝ) * Real.logb 2 n :=
        sub_le_sub_left hc1_mul _
    _ ≤ entropy (conditionalSnd (P.map fun fB => (V₄ fB, fB ⟨2, by omega⟩)) b) := by
        linarith only [hdef_lt]

private lemma claim16_slice_err {n M₂ r' : ℕ} (hn_pos : 0 < (n : ℝ)) (hlog_pos : 0 < Real.logb 2 n)
    (bEmb : Fin r' ↪ Fin n)
    (P : PMF (Fin 3 → Equiv.Perm (Fin n))) (V₄ : (Fin 3 → Equiv.Perm (Fin n)) → Fin n)
    (J : Fin r' → Finset (Fin n)) (P_b : Fin r' → PMF (Fin 3 → Equiv.Perm (Fin n)))
    (F : Fin r' → PMF (Equiv.Perm (Fin n)))
    (hF_def : ∀ j : Fin r', F j = (P_b j).map (· ⟨2, by omega⟩))
    (hP_b_apply : ∀ (j : Fin r') (fB : Fin 3 → Equiv.Perm (Fin n)),
      ((P_b j) fB).toReal =
        if V₄ fB = bEmb j then (P fB).toReal / ((P.map V₄) (bEmb j)).toReal else 0)
    (hb_prob : ∀ j : Fin r', 1 / (20 * (n : ℝ)) ≤ ((P.map V₄) (bEmb j)).toReal)
    (fA₃ : Equiv.Perm (Fin n))
    (hfA3_good : ∀ (j : Fin r') (D : PMF (Fin n)),
      D.support ⊆ (J j : Set (Fin n)) →
      (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤ minEntropy D →
      ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
        |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D τ| ≤ 1 / 100)
    (P₂ : PMF (Equiv.Perm (Fin n)))
    (hH_P2 : (1 - 16 * (1 / (2 : ℝ) ^ 130)) * (n : ℝ) * Real.logb 2 n ≤ entropy P₂)
    (J_good : Finset (Fin r')) (hJ_good_card : (n : ℝ) / 5800 ≤ (J_good.card : ℝ))
    (hP2_supp : ∀ j ∈ J_good, (P₂.map fun fA₂ => fA₂ (bEmb j)).support ⊆ (J j : Set (Fin n)))
    (m₁ : Fin M₂) (out : (Fin 3 → Equiv.Perm (Fin n)) → Fin M₂ → Bool) :
    (1 / 500000 : ℝ) ≤
      ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
        ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
          if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0 := by
  classical
  have hn_nat_pos : 0 < n := by exact_mod_cast hn_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_nat_pos⟩⟩
  let εA : ℝ := 1 / (2 : ℝ) ^ 130
  have hsub := entropy_le_sum_entropy_map_eval (P := P₂.map (fun τ (i : Fin n) => τ i))
  have hinj_coe : Function.Injective (fun (τ : Equiv.Perm (Fin n)) (i : Fin n) => τ i) :=
    fun _ _ h => Equiv.ext (congrFun h)
  rw [entropy_map_of_injective _ hinj_coe] at hsub
  have hev_sum : (1 - 16 * εA) * Real.logb 2 n ≤
      ∑ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal *
        entropy (P₂.map fun fA₂ => fA₂ i) := by
    have hunif_val : ∀ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal = (n : ℝ)⁻¹ := by
      intro i; simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin]
    simp_rw [hunif_val, ← Finset.mul_sum]
    rw [← div_eq_inv_mul, le_div_iff₀ hn_pos]
    have hH_P2' : (1 - 16 * εA) * Real.logb 2 n * (n : ℝ) ≤ entropy P₂ := by
      calc (1 - 16 * εA) * Real.logb 2 n * (n : ℝ)
          = (1 - 16 * (1 / (2 : ℝ) ^ 130)) * (n : ℝ) * Real.logb 2 n := by dsimp only [εA]; ring
        _ ≤ entropy P₂ := hH_P2
    refine hH_P2'.trans (hsub.trans_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PMF.map_comp, Function.comp_def]
  let g₂ : Fin n → ℝ := fun i => entropy (P₂.map fun fA₂ => fA₂ i)
  have hM2 : ∀ i ∈ (PMF.uniformOfFintype (Fin n)).support, g₂ i ≤ Real.logb 2 n := by
    intro i _
    simpa [g₂, Fintype.card_fin] using entropy_le_log_card (P₂.map fun fA₂ => fA₂ i)
  let ηA : ℝ := 1 / (2 : ℝ) ^ 62
  have hdiv2 : (16 * εA * Real.logb 2 n) / (ηA * Real.logb 2 n) = 1 / (2 : ℝ) ^ 64 := by
    have hne : Real.logb 2 n ≠ 0 := hlog_pos.ne'
    dsimp only [εA, ηA]
    field_simp [hne]; norm_num
  have hmarkov2 := pmf_markov_above_ge (PMF.uniformOfFintype (Fin n)) g₂
    (M := Real.logb 2 n) (δ := 16 * εA * Real.logb 2 n) (c := ηA * Real.logb 2 n)
    hM2 (by positivity) (by
      have hmul_sub : Real.logb 2 n - 16 * εA * Real.logb 2 n = (1 - 16 * εA) * Real.logb 2 n := by
        ring
      dsimp only [g₂]; rw [hmul_sub]; exact hev_sum)
  let S_ent : Finset (Fin n) := Finset.univ.filter fun i =>
    (1 - ηA) * Real.logb 2 n ≤ entropy (P₂.map fun fA₂ => fA₂ i)
  have hS_ent_card : (1 - 1 / (2 : ℝ) ^ 64) * (n : ℝ) ≤ (S_ent.card : ℝ) := by
    have hm : 1 - 1 / (2 : ℝ) ^ 64 ≤ ((PMF.uniformOfFintype (Fin n)).toOuterMeasure
        {i : Fin n | (1 - ηA) * Real.logb 2 n ≤
          entropy (P₂.map fun fA₂ => fA₂ i)}).toReal := by
      have hsub_eq : (1 - ηA) * Real.logb 2 n = Real.logb 2 n - ηA * Real.logb 2 n := by ring
      have heq_s : {i : Fin n | (1 - ηA) * Real.logb 2 n ≤
            entropy (P₂.map fun fA₂ => fA₂ i)} =
          {i : Fin n | Real.logb 2 n - ηA * Real.logb 2 n ≤ g₂ i} := by
        ext i; simp only [Set.mem_ofPred_eq, g₂, hsub_eq]
      rw [heq_s]
      linarith only [hmarkov2, hdiv2]
    rw [toOuterMeasure_toReal_eq_sum_ite] at hm
    have hsum_s : (∑ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal *
          if i ∈ {i | (1 - ηA) * Real.logb 2 n ≤
            entropy (P₂.map fun fA₂ => fA₂ i)} then (1 : ℝ) else 0) =
        (S_ent.card : ℝ) / (n : ℝ) := by
      simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin,
        ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq]
      rw [← Finset.sum_filter]
      simp [S_ent, div_eq_mul_inv]
    rw [hsum_s, le_div_iff₀ hn_pos] at hm
    exact hm
  let S_star : Finset (Fin r') := J_good.filter fun j => bEmb j ∈ S_ent
  have hS_star_card : (n : ℝ) / 6000 ≤ (S_star.card : ℝ) := by
    let B_bad := Finset.univ \ S_ent
    have hbad_card : (B_bad.card : ℝ) ≤ (1 / (2 : ℝ) ^ 64) * (n : ℝ) := by
      have hs : (B_bad.card : ℝ) + (S_ent.card : ℝ) = (n : ℝ) := by
        have heq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_ent)
        rw [Finset.card_univ, Fintype.card_fin] at heq
        exact_mod_cast heq
      linarith only [hs, hS_ent_card]
    let J_bad := J_good.filter fun j => bEmb j ∉ S_ent
    have hJ_bad_le : (J_bad.card : ℝ) ≤ (B_bad.card : ℝ) := by
      have hinj : J_bad.card ≤ B_bad.card := by
        calc J_bad.card = (J_bad.image bEmb).card := (Finset.card_image_of_injective J_bad
              bEmb.injective).symm
          _ ≤ B_bad.card := Finset.card_le_card fun i hi => by
              rw [Finset.mem_image] at hi
              rcases hi with ⟨j, hj, rfl⟩
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      exact_mod_cast hinj
    have hsplit_J : (S_star.card : ℝ) + (J_bad.card : ℝ) = (J_good.card : ℝ) := by
      have hsub : S_star ⊆ J_good := Finset.filter_subset _ _
      have heq_sdiff : J_good \ S_star = J_bad := by
        ext j
        simp only [S_star, J_bad, Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h1, h⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.2⟩⟩
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      rw [heq_sdiff, add_comm] at hcard
      exact_mod_cast hcard
    have hdiff : (n : ℝ) / 6000 ≤ (n : ℝ) / 5800 - (1 / (2 : ℝ) ^ 64) * (n : ℝ) := by
      have hc : (1 / 6000 : ℝ) ≤ 1 / 5800 - 1 / (2 : ℝ) ^ 64 := by norm_num
      calc (n : ℝ) / 6000 = (1 / 6000 : ℝ) * (n : ℝ) := by ring
        _ ≤ (1 / 5800 - 1 / (2 : ℝ) ^ 64) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hc hn_pos.le
        _ = (n : ℝ) / 5800 - (1 / (2 : ℝ) ^ 64) * (n : ℝ) := by ring
    linarith only [hJ_good_card, hbad_card, hJ_bad_le, hsplit_J, hdiff]
  have hj_err : ∀ j ∈ S_star, (49 / 4000 : ℝ) * (n : ℝ)⁻¹ ≤
      ∑ fB : Fin 3 → Equiv.Perm (Fin n),
        if V₄ fB = bEmb j then
          (P fB).toReal * ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
            if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (bEmb j)))) then (1 : ℝ) else 0
        else 0 := by
    intro j hj
    have hj_J : j ∈ J_good := (Finset.mem_filter.mp hj).1
    have hj_ent : bEmb j ∈ S_ent := (Finset.mem_filter.mp hj).2
    let D' : PMF (Fin n) := P₂.map fun fA₂ => fA₂ (bEmb j)
    have hD'_supp : D'.support ⊆ (J j : Set (Fin n)) := hP2_supp j hj_J
    have hH_D' : Real.logb 2 (Fintype.card (Fin n)) - ηA * Real.logb 2 n ≤ entropy D' := by
      have h := (Finset.mem_filter.mp hj_ent).2
      rw [Fintype.card_fin]
      linarith only [h]
    obtain ⟨D, hD_pt, _, hD_min⟩ := lemma17_pointwise_of_entropy_ge D'
      (A := ηA * Real.logb 2 n) (δ := 1 / 2) (by positivity) (by norm_num) (by norm_num) hH_D'
    have hD_supp : D.support ⊆ (J j : Set (Fin n)) := by
      intro y hy
      have hy_pos : 0 < (D y).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff D y).mpr hy) (PMF.apply_ne_top D y)
      have hyD' : 0 < (D' y).toReal := lt_of_lt_of_le (by linarith only [hy_pos]) (hD_pt y)
      refine hD'_supp ((PMF.mem_support_iff D' y).mpr fun h0 => ?_)
      rw [h0, ENNReal.toReal_zero] at hyD'
      exact lt_irrefl 0 hyD'
    have hD_min_tgt : (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤
        minEntropy D := by
      have hlog_half : Real.logb 2 (1 - 1 / 2 : ℝ) = -1 := by
        rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          Real.logb_rpow two_pos (by norm_num)]
      rw [Fintype.card_fin, hlog_half] at hD_min
      have hcomp : (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤
          Real.logb 2 n - (ηA * Real.logb 2 n + 1) / (1 / 2) + -1 := by
        have hcoef : 2 * ηA ≤ 1 / (2 : ℝ) ^ 15 := by norm_num [ηA]
        have hm : 2 * ηA * Real.logb 2 n ≤ (1 / (2 : ℝ) ^ 15) * Real.logb 2 n :=
          mul_le_mul_of_nonneg_right hcoef hlog_pos.le
        linarith only [hm]
      exact hcomp.trans hD_min
    have hF_disc := hfA3_good j D hD_supp hD_min_tgt
    have hb_j := hb_prob j
    have hsplit_inner : ∀ fB : Fin 3 → Equiv.Perm (Fin n),
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) -
          |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)|) ≤
        ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
          if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (bEmb j)))) then (1 : ℝ) else 0 := by
      intro fB
      have hmap_sum : (∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
            if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (bEmb j)))) then (1 : ℝ) else 0) =
          ∑ y : Fin n, (D' y).toReal *
            if out fB m₁ ≠ vertexParity (fA₃ (fB 2 y)) then (1 : ℝ) else 0 := by
        symm
        exact sum_map_mul' P₂ (fun fA₂ => fA₂ (bEmb j))
          (fun y => if out fB m₁ ≠ vertexParity (fA₃ (fB 2 y)) then (1 : ℝ) else 0)
      rw [hmap_sum]
      have hpt : (1 / 2 : ℝ) * ∑ y : Fin n, (D y).toReal *
            (if out fB m₁ ≠ vertexParity (fA₃ (fB 2 y)) then (1 : ℝ) else 0) ≤
          ∑ y : Fin n, (D' y).toReal *
            (if out fB m₁ ≠ vertexParity (fA₃ (fB 2 y)) then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> positivity)
        linarith only [hD_pt y]
      have hcol := coloring_err_ge_half_sub_discrepancy (fun y => vertexParity (fA₃ y)) D
        (fB 2) (out fB m₁)
      have hcol' : ∑ y : Fin n, (D y).toReal *
            (if out fB m₁ ≠ vertexParity (fA₃ (fB 2 y)) then (1 : ℝ) else 0) ≥
          (1 / 2 : ℝ) - |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)| := hcol
      exact (mul_le_mul_of_nonneg_left hcol' (by norm_num)).trans hpt
    have hb_pos : 0 < ((P.map V₄) (bEmb j)).toReal :=
      lt_of_lt_of_le (by positivity) hb_j
    have hdisc_sum : ∑ fB : Fin 3 → Equiv.Perm (Fin n),
          (if V₄ fB = bEmb j then (P fB).toReal else 0) *
            ((1 / 2 : ℝ) - |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)|) =
        ((P.map V₄) (bEmb j)).toReal *
          ((1 / 2 : ℝ) - ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
            |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D τ|) := by
      have hmap_disc : ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
            |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D τ| =
          ∑ fB : Fin 3 → Equiv.Perm (Fin n), ((P_b j) fB).toReal *
            |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)| := by
        rw [hF_def j]
        exact sum_map_mul' (P_b j) (· ⟨2, by omega⟩)
          (fun τ => |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D τ|)
      calc ∑ fB : Fin 3 → Equiv.Perm (Fin n),
            (if V₄ fB = bEmb j then (P fB).toReal else 0) *
              ((1 / 2 : ℝ) - |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)|)
          = ∑ fB : Fin 3 → Equiv.Perm (Fin n),
              ((P.map V₄) (bEmb j)).toReal * (((P_b j) fB).toReal *
                ((1 / 2 : ℝ) -
                  |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)|)) := by
              refine Finset.sum_congr rfl fun fB _ => ?_
              rw [hP_b_apply j fB]
              by_cases hV : V₄ fB = bEmb j
              · rw [ite_eq_left hV, ite_eq_left hV]; field_simp [hb_pos.ne']
              · simp [hV]
        _ = ((P.map V₄) (bEmb j)).toReal *
              ∑ fB : Fin 3 → Equiv.Perm (Fin n), ((P_b j) fB).toReal *
                ((1 / 2 : ℝ) -
                  |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)|) :=
              (Finset.mul_sum _ _ _).symm
        _ = ((P.map V₄) (bEmb j)).toReal *
              ((1 / 2 : ℝ) - ∑ fB : Fin 3 → Equiv.Perm (Fin n), ((P_b j) fB).toReal *
                |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)|) := by
              congr 1
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
        _ = ((P.map V₄) (bEmb j)).toReal *
              ((1 / 2 : ℝ) - ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
                |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D τ|) := by
              rw [hmap_disc]
    calc (49 / 4000 : ℝ) * (n : ℝ)⁻¹
        = (1 / 2 : ℝ) * ((1 / (20 * (n : ℝ))) * (1 / 2 - 1 / 100 : ℝ)) := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hn_ne]; norm_num
      _ ≤ (1 / 2 : ℝ) * (((P.map V₄) (bEmb j)).toReal *
            ((1 / 2 : ℝ) - ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
              |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D τ|)) := by
          gcongr
      _ = ∑ fB : Fin 3 → Equiv.Perm (Fin n),
            (if V₄ fB = bEmb j then (P fB).toReal else 0) *
              ((1 / 2 : ℝ) * ((1 / 2 : ℝ) -
                |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D (fB 2)|)) := by
          rw [← hdisc_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun fB _ => by ring
      _ ≤ ∑ fB : Fin 3 → Equiv.Perm (Fin n),
            if V₄ fB = bEmb j then
              (P fB).toReal * ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
                if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (bEmb j)))) then (1 : ℝ) else 0
            else 0 := by
          refine Finset.sum_le_sum fun fB _ => ?_
          by_cases hV : V₄ fB = bEmb j
          · rw [ite_eq_left hV, ite_eq_left hV]
            exact mul_le_mul_of_nonneg_left (hsplit_inner fB) ENNReal.toReal_nonneg
          · simp [hV]
  calc (1 / 500000 : ℝ)
      ≤ ((n : ℝ) / 6000) * ((49 / 4000 : ℝ) * (n : ℝ)⁻¹) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have heq : ((n : ℝ) / 6000) * ((49 / 4000 : ℝ) * (n : ℝ)⁻¹) = 49 / 24000000 := by
          field_simp [hn_ne]; norm_num
        rw [heq]; norm_num
    _ ≤ (S_star.card : ℝ) * ((49 / 4000 : ℝ) * (n : ℝ)⁻¹) := by gcongr
    _ = ∑ _j ∈ S_star, (49 / 4000 : ℝ) * (n : ℝ)⁻¹ := by simp
    _ ≤ ∑ j ∈ S_star, ∑ fB : Fin 3 → Equiv.Perm (Fin n),
          if V₄ fB = bEmb j then
            (P fB).toReal * ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
              if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (bEmb j)))) then (1 : ℝ) else 0
          else 0 := Finset.sum_le_sum fun j hj => hj_err j hj
    _ = ∑ fB : Fin 3 → Equiv.Perm (Fin n), ∑ j ∈ S_star,
          if V₄ fB = bEmb j then
            (P fB).toReal * ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
              if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun fB _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hV : V₄ fB = bEmb j <;> simp [hV]
    _ ≤ ∑ fB : Fin 3 → Equiv.Perm (Fin n),
          (P fB).toReal * ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
            if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun fB _ => ?_
        by_cases hex : ∃ j ∈ S_star, V₄ fB = bEmb j
        · rcases hex with ⟨j₀, hj₀, hV₀⟩
          have hunique : ∀ j ∈ S_star, j ≠ j₀ → V₄ fB ≠ bEmb j := fun j _ hne heq =>
            hne (bEmb.injective (hV₀.symm.trans heq).symm)
          rw [Finset.sum_eq_single j₀ (fun j hj hne => ite_eq_right (hunique j hj hne))
            (fun h => absurd hj₀ h), ite_eq_left hV₀]
        · rw [Finset.sum_eq_zero fun j hj => ite_eq_right fun heq => hex ⟨j, hj, heq⟩]
          exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
    _ = ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
          ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
            if out fB m₁ ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun fA₂ _ => Finset.sum_congr rfl fun fB _ => by ring

/-- **Claim 16 + Round-2 Error** (`bPC(n, 7)`): inside any good `(m₁, fA₀, σ)` with high `fB₂`
entropy, Bob incurs error at least `1 / 2000000` over `(fA₂, fA₃, fB)` after receiving Alice's
message `m₂` of bitlength `≤ (1 / 2 ^ 130) * n * log₂ n`. -/
theorem claim16_round2_error {n M₂ : ℕ}
    (hn_l15 : ∀ r' ≤ n,
      ∀ F : Fin r' → PMF (Equiv.Perm (Fin n)),
      (∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n ≤ entropy (F j)) →
      ∃ J : Fin r' → Finset (Fin n),
        (∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 58) * (n : ℝ) ≤ ((J j).card : ℝ)) ∧
        (1 - 1 / (n : ℝ) ≤
          ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
            {π : Equiv.Perm (Fin n) |
              ∀ (j : Fin r') (D : PMF (Fin n)),
                D.support ⊆ (J j : Set (Fin n)) →
                (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤ minEntropy D →
                ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
                  |permColorDiscrepancy (fun y => vertexParity (π y)) D τ| ≤ 1 / 100}).toReal))
    (hlog : (2 : ℝ) ^ 132 ≤ Real.logb 2 n)
    (hn_exp : (n : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / (5760 * 2 ^ 117)) ≤ 1 / (2 : ℝ) ^ 130)
    (hM₂ : 0 < M₂)
    (P : PMF (Fin 3 → Equiv.Perm (Fin n))) (v₀ : Fin n)
    (fA₀ σ : Equiv.Perm (Fin n)) (𝒜₄ : Finset (Fin n)) (h𝒜₄ : (n : ℝ) / 6 ≤ (𝒜₄.card : ℝ))
    (hnext : ∀ b ∈ 𝒜₄, 1 / (20 * (n : ℝ)) ≤ nextTwoProb (by omega : 2 ≤ 3) P (fA₀ v₀) σ b)
    (hF3 : (1 - 8 * (1 / (2 : ℝ) ^ 130)) * (n : ℝ) * Real.logb 2 n ≤
      entropy (P.map (· ⟨2, by omega⟩)))
    (m₂ : (Fin 4 → Equiv.Perm (Fin n)) → Fin M₂)
    (hbits : Real.logb 2 M₂ ≤ (1 / (2 : ℝ) ^ 130) * (n : ℝ) * Real.logb 2 n)
    (out : (Fin 3 → Equiv.Perm (Fin n)) → Fin M₂ → Bool) :
    let Uperm := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    (1 / 2000000 : ℝ) ≤
      ∑ fA₃ : Equiv.Perm (Fin n), (Uperm fA₃).toReal *
        ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
          ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
            if out fB (m₂ (Fin.cons fA₀ (Fin.cons σ (Fin.cons fA₂ (fun _ => fA₃))))) ≠
                vertexParity (fA₃ (fB 2 (fA₂ (fB 1 (σ (fB 0 (fA₀ v₀))))))) then
              (1 : ℝ) else 0 := by
  classical
  dsimp only
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  have : Nonempty (Fin n) := ⟨v₀⟩
  let εA : ℝ := 1 / (2 : ℝ) ^ 130
  let Uperm := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  have hn130 : 2 ^ 130 ≤ n := by
    have hn_r : (2 : ℝ) ^ (130 : ℝ) ≤ (n : ℝ) := by
      calc (2 : ℝ) ^ (130 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 132) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (2 : ℝ) ^ Real.logb 2 n := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
        _ = (n : ℝ) := Real.rpow_logb two_pos (by norm_num) (by
            have h0 : (0 : ℝ) < n := by exact_mod_cast (Fin.pos v₀)
            exact h0)
    have hn_nat : ((2 ^ 130 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have heq : ((2 ^ 130 : ℕ) : ℝ) = (2 : ℝ) ^ (130 : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; norm_cast
      exact heq ▸ hn_r
    exact_mod_cast hn_nat
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn130
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 n := by
    have h0 : (0 : ℝ) < (2 : ℝ) ^ 132 := by positivity
    linarith only [h0, hlog]
  let V₄ : (Fin 3 → Equiv.Perm (Fin n)) → Fin n :=
    fun fB => fB ⟨1, by omega⟩ (σ (fB ⟨0, by omega⟩ (fA₀ v₀)))
  obtain ⟨𝒜₄', _, h𝒜₄'_card, h𝒜₄'_good⟩ :=
    claim14_bob_f3_high_entropy hn130 P (fA₀ v₀) σ 𝒜₄ h𝒜₄ hnext hF3
  let r' : ℕ := 𝒜₄'.card
  have hr'_le : r' ≤ n := (Finset.card_le_univ 𝒜₄').trans_eq (Fintype.card_fin n)
  have hr'_ge : (n : ℝ) / 5760 ≤ (r' : ℝ) := h𝒜₄'_card
  have hr'_pos : 0 < r' := by
    have h : (0 : ℝ) < r' := lt_of_lt_of_le (by positivity) hr'_ge
    exact_mod_cast h
  let bEmb : Fin r' ↪o Fin n := 𝒜₄'.orderEmbOfFin rfl
  have hbEmb_mem : ∀ j : Fin r', bEmb j ∈ 𝒜₄' := fun j => Finset.orderEmbOfFin_mem 𝒜₄' rfl j
  let P_b (j : Fin r') : PMF (Fin 3 → Equiv.Perm (Fin n)) :=
    let hb := (h𝒜₄'_good (bEmb j) (hbEmb_mem j)).2.choose
    P.filter {fB | V₄ fB = bEmb j} (by
      rw [PMF.mem_support_map_iff] at hb
      rcases hb with ⟨fB, hfB, hfb⟩
      exact ⟨fB, hfb, hfB⟩)
  let F : Fin r' → PMF (Equiv.Perm (Fin n)) := fun j => (P_b j).map (· ⟨2, by omega⟩)
  have hF_ent : ∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n ≤ entropy (F j) :=
    fun j => (h𝒜₄'_good (bEmb j) (hbEmb_mem j)).2.choose_spec
  obtain ⟨J, hJ_card, hchi_prob⟩ := hn_l15 r' hr'_le F hF_ent
  let goodFA3 : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun fA₃ =>
    ∀ (j : Fin r') (D : PMF (Fin n)),
      D.support ⊆ (J j : Set (Fin n)) →
      (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤ minEntropy D →
      ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
        |permColorDiscrepancy (fun y => vertexParity (fA₃ y)) D τ| ≤ 1 / 100
  have hgoodFA3_prob : (1 / 2 : ℝ) ≤ ∑ fA₃ ∈ goodFA3, (Uperm fA₃).toReal := by
    have hn_half : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      have hn_inv : 1 / (n : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
      linarith only [hn_inv]
    have hprob := hn_half.trans hchi_prob
    rw [toOuterMeasure_toReal_eq_sum_ite] at hprob
    refine hprob.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun fA₃ _ => ?_
    dsimp only [Uperm, goodFA3]
    simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  have hfA3_each : ∀ fA₃ ∈ goodFA3, (1 / 1000000 : ℝ) ≤
      ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
        ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
          if out fB (m₂ (Fin.cons fA₀ (Fin.cons σ (Fin.cons fA₂ (fun _ => fA₃))))) ≠
              vertexParity (fA₃ (fB 2 (fA₂ (fB 1 (σ (fB 0 (fA₀ v₀))))))) then
            (1 : ℝ) else 0 := by
    intro fA₃ hfA₃
    have hfA3_good := (Finset.mem_filter.mp hfA₃).2
    let msg₂ : Equiv.Perm (Fin n) → Fin M₂ := fun fA₂ =>
      m₂ (Fin.cons fA₀ (Fin.cons σ (Fin.cons fA₂ (fun _ => fA₃))))
    let Z : Equiv.Perm (Fin n) → (Fin r' → Bool) := fun fA₂ j => decide (fA₂ (bEmb j) ∈ J j)
    let obs : Equiv.Perm (Fin n) → Fin M₂ × (Fin r' → Bool) := fun fA₂ => (msg₂ fA₂, Z fA₂)
    let GoodZ : (Fin r' → Bool) → Prop := fun z =>
      (1 - 10 / (2 : ℝ) ^ 58) * (r' : ℝ) ≤ ∑ j : Fin r', if z j then (1 : ℝ) else 0
    have hconc_prob : (Uperm.toOuterMeasure {fA₂ : Equiv.Perm (Fin n) | ¬ GoodZ (Z fA₂)}).toReal ≤
        εA := by
      let g : Fin r' → Fin n → ℝ := fun j y => if y ∈ J j then (1 : ℝ) else 0
      let w : Fin r' → ℝ := fun _ => 1
      have hw : ∀ j, 0 ≤ w j := fun _ => by norm_num
      have hg : ∀ j x x', |g j x - g j x'| ≤ w j := fun j x x' => by
        dsimp only [g, w]; split_ifs <;> norm_num
      have hmean_ge : (1 - 1 / (2 : ℝ) ^ 58) * (r' : ℝ) ≤
          ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
            ∑ j : Fin r', g j (fA₂ (bEmb j)) := by
        calc (1 - 1 / (2 : ℝ) ^ 58) * (r' : ℝ)
            = ∑ _j : Fin r', (1 - 1 / (2 : ℝ) ^ 58 : ℝ) := by simp; ring
          _ ≤ ∑ j : Fin r', ((J j).card : ℝ) / (n : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [le_div_iff₀ hn_pos]
              exact hJ_card j
          _ = ∑ j : Fin r', ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
                g j (fA₂ (bEmb j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hmap := uniform_perm_eval_eq_uniform (by omega : 0 < n) (bEmb j)
              have hsum_eval : (∑ fA₂ : Equiv.Perm (Fin n),
                    (Uperm fA₂).toReal * g j (fA₂ (bEmb j))) =
                  ∑ y : Fin n, ((PMF.uniformOfFintype (Fin n)) y).toReal * g j y := by
                rw [← hmap, sum_map_mul']
              rw [hsum_eval]
              simp_rw [g, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin,
                ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
              simp [div_eq_mul_inv]
          _ = ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
                ∑ j : Fin r', g j (fA₂ (bEmb j)) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      let t : ℝ := (9 / (2 : ℝ) ^ 58) * (r' : ℝ)
      have ht : 0 ≤ t := by positivity
      have hmc := perm_sum_eval_inj_weighted_le_mean_sub (by omega : 0 < n) hr'_le bEmb
        bEmb.injective g hw hg ht
      have hsub : {fA₂ : Equiv.Perm (Fin n) | ¬ GoodZ (Z fA₂)} ⊆
          {fA₂ | (∑ j : Fin r', g j (fA₂ (bEmb j))) ≤
            (∑ fA₂', (Uperm fA₂').toReal * ∑ j : Fin r', g j (fA₂' (bEmb j))) - t} := by
        intro fA₂ hfA₂
        simp only [Set.mem_ofPred_eq, not_le, GoodZ, Z, g] at hfA₂ ⊢
        have heq_sum : (∑ j : Fin r', if fA₂ (bEmb j) ∈ J j then (1 : ℝ) else 0) =
            ∑ j : Fin r', if decide (fA₂ (bEmb j) ∈ J j) = true then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => by simp
        have hcalc : (1 - 1 / (2 : ℝ) ^ 58) * (r' : ℝ) - t =
            (1 - 10 / (2 : ℝ) ^ 58) * (r' : ℝ) := by
          dsimp only [t]; ring
        linarith only [hfA₂, heq_sum, hmean_ge, hcalc]
      have hmono := toOuterMeasure_toReal_mono Uperm hsub
      have hsum_w : (∑ _j : Fin r', w _j ^ 2) = (r' : ℝ) := by simp [w]
      have hn_sqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hexp_le : Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r', w j ^ 2)) ≤
          (n : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / (5760 * 2 ^ 117)) := by
        have h1 : Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r', w j ^ 2)) ≤
            Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / (5760 * 2 ^ 117)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hsum_w]
          have hr'_ne : (r' : ℝ) ≠ 0 := by exact_mod_cast hr'_pos.ne'
          have hsq : -(t ^ 2) / (2 * (r' : ℝ)) = -(81 : ℝ) / 2 ^ 117 * (r' : ℝ) := by
            dsimp only [t]; field_simp [hr'_ne]; norm_num
          rw [hsq]
          have hr1 : -(81 : ℝ) / 2 ^ 117 * (r' : ℝ) ≤
              -(1 : ℝ) / (5760 * 2 ^ 117) * (n : ℝ) := by nlinarith only [hr'_ge]
          have hr2 : -(1 : ℝ) / (5760 * 2 ^ 117) * (n : ℝ) ≤
              -(n : ℝ) ^ (1 / 2 : ℝ) / (5760 * 2 ^ 117) := by
            nlinarith only [hn_sqrt_le]
          exact hr1.trans hr2
        calc Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r', w j ^ 2))
            = 1 * Real.exp (-(t ^ 2) / (2 * ∑ j : Fin r', w j ^ 2)) := (one_mul _).symm
          _ ≤ (n : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ) / (5760 * 2 ^ 117)) := by
              refine mul_le_mul (by exact_mod_cast (by omega : 1 ≤ n)) h1 (Real.exp_pos _).le
                (by positivity)
      exact (hmono.trans (hmc.trans hexp_le)).trans hn_exp
    have hE_pos : (1 - εA : ℝ) ≤
        (Uperm.toOuterMeasure {fA₂ : Equiv.Perm (Fin n) | GoodZ (Z fA₂)}).toReal := by
      have hcompl := toOuterMeasure_toReal_add_compl Uperm
        {fA₂ : Equiv.Perm (Fin n) | ¬ GoodZ (Z fA₂)}
      have hce : {fA₂ : Equiv.Perm (Fin n) | ¬ GoodZ (Z fA₂)}ᶜ =
          {fA₂ : Equiv.Perm (Fin n) | GoodZ (Z fA₂)} := by
        ext fA₂; simp
      rw [hce] at hcompl
      linarith only [hcompl, hconc_prob]
    have hE_ne : ∃ fA₂ ∈ {fA₂ : Equiv.Perm (Fin n) | GoodZ (Z fA₂)}, fA₂ ∈ Uperm.support := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - εA := by norm_num [εA]
      have hpos : 0 < (Uperm.toOuterMeasure {fA₂ : Equiv.Perm (Fin n) | GoodZ (Z fA₂)}).toReal :=
        lt_of_lt_of_le (by norm_num) (h12.trans hE_pos)
      rw [toOuterMeasure_toReal_pos_iff] at hpos
      rcases hpos with ⟨fA₂, hf1, hf2⟩
      exact ⟨fA₂, hf1, hf2⟩
    have h2n_le : 2 * (n : ℝ) ≤ εA * (n : ℝ) * Real.logb 2 n := by
      have h2le : 2 ≤ εA * Real.logb 2 n := by
        have hpow : (2 : ℝ) * (2 : ℝ) ^ 130 ≤ Real.logb 2 n := by
          have h131 : (2 : ℝ) * (2 : ℝ) ^ 130 ≤ (2 : ℝ) ^ 132 := by norm_num
          exact h131.trans hlog
        have hmul : (2 : ℝ) ≤ εA * Real.logb 2 n := by
          calc (2 : ℝ) = εA * ((2 : ℝ) * (2 : ℝ) ^ 130) := by norm_num [εA]
            _ ≤ εA * Real.logb 2 n := mul_le_mul_of_nonneg_left hpow (by positivity)
        exact hmul
      nlinarith only [h2le, hn_pos]
    have hobs_ent : (1 - 3 * εA) * (n : ℝ) * Real.logb 2 n ≤
        conditionalEntropy (Uperm.map fun fA₂ => (obs fA₂, fA₂)) := by
      have hobs := conditionalEntropy_add_obs_ge Uperm (fun _ => ()) obs id
      rw [conditionalEntropy_unit_obs, conditionalEntropy_unit_pair_obs, PMF.map_id] at hobs
      have hU_ent := entropy_uniform_perm_ge_sub n (by omega)
      have hcard_obs : Real.logb 2 (Fintype.card (Fin M₂ × (Fin r' → Bool))) ≤
          2 * εA * (n : ℝ) * Real.logb 2 n := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        have hM2_pos : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
        have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r' := by positivity
        rw [Real.logb_mul hM2_pos.ne' h2r_pos.ne', Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        have hr'_n : (r' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr'_le
        have hr'_le_eps : (r' : ℝ) ≤ εA * (n : ℝ) * Real.logb 2 n := by
          linarith only [hr'_n, h2n_le]
        have hbits' : Real.logb 2 (M₂ : ℝ) ≤ εA * (n : ℝ) * Real.logb 2 n := hbits
        linarith only [hbits', hr'_le_eps]
      have hU_eq : Uperm = PMF.uniformOfFintype (Equiv.Perm (Fin n)) := rfl
      rw [← hU_eq] at hU_ent
      have h1 : (n : ℝ) * Real.logb 2 n - 2 * (n : ℝ) ≤ entropy Uperm := hU_ent
      calc (1 - 3 * εA) * (n : ℝ) * Real.logb 2 n
          = (n : ℝ) * Real.logb 2 n - 2 * εA * (n : ℝ) * Real.logb 2 n -
              εA * (n : ℝ) * Real.logb 2 n := by ring
        _ ≤ entropy Uperm + 2 * (n : ℝ) - 2 * εA * (n : ℝ) * Real.logb 2 n -
              εA * (n : ℝ) * Real.logb 2 n := by linarith only [h1]
        _ ≤ entropy Uperm - Real.logb 2 (Fintype.card (Fin M₂ × (Fin r' → Bool))) := by
              linarith only [hcard_obs, h2n_le]
        _ ≤ conditionalEntropy (Uperm.map fun fA₂ => (obs fA₂, fA₂)) := hobs
    let UpermE := Uperm.filter {fA₂ : Equiv.Perm (Fin n) | GoodZ (Z fA₂)} hE_ne
    have hfilt_ent : (1 - 4 * εA) * (n : ℝ) * Real.logb 2 n ≤
        conditionalEntropy (UpermE.map fun fA₂ => (obs fA₂, fA₂)) := by
      have hcfe := conditionalEntropy_filter_event_ge Uperm obs id (fun mz => GoodZ mz.2) hE_ne
      have hfac_le : Real.logb 2 (Fintype.card (Equiv.Perm (Fin n))) ≤ (n : ℝ) * Real.logb 2 n := by
        rw [Fintype.card_perm, Fintype.card_fin]
        have hnat : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
        have hfac_pos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
        have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hfac_pos hnat
        rwa [Real.logb_pow] at hl
      have hcompl_mul :
          (Uperm.toOuterMeasure {fA₂ | ¬ GoodZ (Z fA₂)}).toReal *
            Real.logb 2 (Fintype.card (Equiv.Perm (Fin n))) ≤
          εA * (n : ℝ) * Real.logb 2 n := by
        calc (Uperm.toOuterMeasure {fA₂ | ¬ GoodZ (Z fA₂)}).toReal *
              Real.logb 2 (Fintype.card (Equiv.Perm (Fin n)))
            ≤ εA * ((n : ℝ) * Real.logb 2 n) :=
              mul_le_mul hconc_prob hfac_le (Real.logb_nonneg (by norm_num) (by
                rw [Fintype.card_perm, Fintype.card_fin]
                exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n))) (by positivity)
          _ = εA * (n : ℝ) * Real.logb 2 n := by ring
      have hpr_le1 : (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal ≤ 1 := by
        calc (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal
            ≤ (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal +
              (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}ᶜ).toReal :=
              le_add_of_nonneg_right ENNReal.toReal_nonneg
          _ = 1 := toOuterMeasure_toReal_add_compl _ _
      have hcE_nn : 0 ≤ conditionalEntropy (UpermE.map fun fA₂ => (obs fA₂, fA₂)) :=
        conditionalEntropy_nonneg _
      have hmul_le1 :
          (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal *
            conditionalEntropy (UpermE.map fun fA₂ => (obs fA₂, fA₂)) ≤
          conditionalEntropy (UpermE.map fun fA₂ => (obs fA₂, fA₂)) :=
        mul_le_of_le_one_left hcE_nn hpr_le1
      have hsub1 : (1 - 4 * εA) * (n : ℝ) * Real.logb 2 n ≤
          conditionalEntropy (Uperm.map fun fA₂ => (obs fA₂, fA₂)) -
            (Uperm.toOuterMeasure {fA₂ | ¬ GoodZ (Z fA₂)}).toReal *
              Real.logb 2 (Fintype.card (Equiv.Perm (Fin n))) := by
        linarith only [hobs_ent, hcompl_mul]
      exact hsub1.trans (hcfe.trans hmul_le1)
    let jointE := UpermE.map fun fA₂ => (obs fA₂, fA₂)
    have hmeanE : conditionalEntropy jointE =
        ∑ mz : Fin M₂ × (Fin r' → Bool), ((UpermE.map obs) mz).toReal *
          entropy (conditionalSnd jointE mz) := by
      rw [conditionalEntropy_eq_sum]
      have hfst : jointE.map Prod.fst = UpermE.map obs := by
        simp [jointE, PMF.map_comp, Function.comp_def]
      rw [hfst]
    let g₁ : Fin M₂ × (Fin r' → Bool) → ℝ := fun mz => entropy (conditionalSnd jointE mz)
    have hM1 : ∀ mz ∈ (UpermE.map obs).support, g₁ mz ≤ (n : ℝ) * Real.logb 2 n :=
      fun _ _ => entropy_perm_le (by omega) _
    have hc1_pos : 0 < 16 * εA * (n : ℝ) * Real.logb 2 n := by positivity
    have hmarkov1 := pmf_markov_above_ge (UpermE.map obs) g₁
      (M := (n : ℝ) * Real.logb 2 n) (δ := 4 * εA * (n : ℝ) * Real.logb 2 n)
      (c := 16 * εA * (n : ℝ) * Real.logb 2 n)
      hM1 hc1_pos (by dsimp only [g₁]; rw [← hmeanE]; linarith only [hfilt_ent])
    let goodMZ : Finset (Fin M₂ × (Fin r' → Bool)) := Finset.univ.filter fun mz =>
      mz ∈ (UpermE.map obs).support ∧ GoodZ mz.2 ∧
      (1 - 16 * εA) * (n : ℝ) * Real.logb 2 n ≤ entropy (conditionalSnd jointE mz)
    have hgoodMZ_supp_all : ∀ mz ∈ (UpermE.map obs).support, GoodZ mz.2 := by
      intro mz hmz
      rw [PMF.mem_support_map_iff] at hmz
      rcases hmz with ⟨fA₂, hfA₂, rfl⟩
      rw [PMF.mem_support_iff] at hfA₂
      by_contra hneg
      apply hfA₂
      rw [PMF.filter_apply, Set.indicator_of_notMem hneg, zero_mul]
    have hgoodMZ_probE : (3 / 4 : ℝ) ≤ ∑ mz ∈ goodMZ, ((UpermE.map obs) mz).toReal := by
      have heq : {mz : Fin M₂ × (Fin r' → Bool) | mz ∈ (UpermE.map obs).support ∧ GoodZ mz.2 ∧
            (1 - 16 * εA) * (n : ℝ) * Real.logb 2 n ≤ entropy (conditionalSnd jointE mz)} =
          {mz : Fin M₂ × (Fin r' → Bool) | (n : ℝ) * Real.logb 2 n -
            16 * εA * (n : ℝ) * Real.logb 2 n ≤ g₁ mz} ∩ (UpermE.map obs).support := by
        ext mz; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, g₁]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨by linarith only [h3], h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, hgoodMZ_supp_all mz h2, by linarith only [h1]⟩
      have hprob : (3 / 4 : ℝ) ≤ ((UpermE.map obs).toOuterMeasure
          ({mz | (n : ℝ) * Real.logb 2 n - 16 * εA * (n : ℝ) * Real.logb 2 n ≤
            g₁ mz} ∩ (UpermE.map obs).support)).toReal := by
        rw [toOuterMeasure_inter_support]
        refine le_trans ?_ hmarkov1
        have hdiv : (4 * εA * (n : ℝ) * Real.logb 2 n) / (16 * εA * (n : ℝ) * Real.logb 2 n) =
            (1 / 4 : ℝ) := by
          have hne : εA * (n : ℝ) * Real.logb 2 n ≠ 0 := by positivity
          field_simp [hne]; norm_num
        linarith only [hdiv]
      rw [← heq, toOuterMeasure_toReal_eq_sum_ite] at hprob
      refine hprob.trans_eq ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun mz _ => ?_
      simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    have hmz_map_eq : ∀ mz ∈ goodMZ,
        ((Uperm.map obs) mz).toReal =
          (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal * ((UpermE.map obs) mz).toReal := by
      intro mz hmz
      have hGz : GoodZ mz.2 := (Finset.mem_filter.mp hmz).2.2.1
      have hE_pos_val : 0 < (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal :=
        (toOuterMeasure_toReal_pos_iff _ _).mpr hE_ne
      rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]),
        ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun fA₂ _ => ?_
      by_cases hf : mz = obs fA₂
      · rw [ite_eq_left hf, ite_eq_left hf, filter_apply_toReal]
        have hGood : fA₂ ∈ {fA₂' | GoodZ (Z fA₂')} := by
          have hzf : Z fA₂ = mz.2 := congrArg Prod.snd hf.symm
          simpa [hzf] using hGz
        rw [ite_eq_left hGood]
        field_simp [hE_pos_val.ne']
      · rw [ite_eq_right hf, ite_eq_right hf, ENNReal.toReal_zero, mul_zero]
    have hgoodMZ_prob : (1 / 2 : ℝ) ≤ ∑ mz ∈ goodMZ, ((Uperm.map obs) mz).toReal := by
      have h12 : (2 / 3 : ℝ) ≤ 1 - εA := by norm_num [εA]
      have hE_ge : (2 / 3 : ℝ) ≤ (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal :=
        h12.trans hE_pos
      calc (1 / 2 : ℝ) = (2 / 3 : ℝ) * (3 / 4 : ℝ) := by norm_num
        _ ≤ (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal *
              ∑ mz ∈ goodMZ, ((UpermE.map obs) mz).toReal :=
            mul_le_mul hE_ge hgoodMZ_probE (by positivity) (by positivity)
        _ = ∑ mz ∈ goodMZ, (Uperm.toOuterMeasure {fA₂ | GoodZ (Z fA₂)}).toReal *
              ((UpermE.map obs) mz).toReal := Finset.mul_sum _ _ _
        _ = ∑ mz ∈ goodMZ, ((Uperm.map obs) mz).toReal :=
            Finset.sum_congr rfl fun mz hmz => (hmz_map_eq mz hmz).symm
    have hslice_err : ∀ (mz : Fin M₂ × (Fin r' → Bool)) (_hmz : mz ∈ goodMZ)
        (hex_U : ∃ ω ∈ {fA₂' | obs fA₂' = mz}, ω ∈ Uperm.support), (1 / 500000 : ℝ) ≤
        ∑ fA₂ : Equiv.Perm (Fin n),
          ((Uperm.filter {fA₂' | obs fA₂' = mz} hex_U) fA₂).toReal *
          ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
            if out fB mz.1 ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0 := by
      intro mz hmz hex_U
      have hmemE := (Finset.mem_filter.mp hmz).2.1
      have hGz := (Finset.mem_filter.mp hmz).2.2.1
      have hH_mz := (Finset.mem_filter.mp hmz).2.2.2
      have hex_E : ∃ ω ∈ {fA₂' | obs fA₂' = mz}, ω ∈ UpermE.support := by
        rw [PMF.mem_support_map_iff] at hmemE
        rcases hmemE with ⟨fA₂, hfA₂, hfb⟩
        exact ⟨fA₂, hfb, hfA₂⟩
      let P₂ := Uperm.filter {fA₂' | obs fA₂' = mz} hex_U
      have hP2_eq_E : P₂ = UpermE.filter {fA₂' | obs fA₂' = mz} hex_E :=
        filter_filter_of_subset Uperm (fun fA₂ hobs_eq => by
          have hzf : Z fA₂ = mz.2 := congrArg Prod.snd hobs_eq
          simpa [hzf] using hGz) hE_ne hex_U hex_E
      have hP2_cond : P₂ = conditionalSnd jointE mz := by
        rw [hP2_eq_E]
        have h1 := map_filter_eq_conditionalSnd UpermE obs id mz hex_E
        rwa [PMF.map_id] at h1
      have hH_P2 : (1 - 16 * (1 / (2 : ℝ) ^ 130)) * (n : ℝ) * Real.logb 2 n ≤ entropy P₂ := by
        dsimp only [εA] at hH_mz
        rwa [hP2_cond]
      let J_good : Finset (Fin r') := Finset.univ.filter fun j => mz.2 j = true
      have hJ_good_card : (n : ℝ) / 5800 ≤ (J_good.card : ℝ) := by
        have hc_eq : (J_good.card : ℝ) = ∑ j : Fin r', if mz.2 j then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter]
          simp [J_good]
        have h1 : (1 - 10 / (2 : ℝ) ^ 58) * (r' : ℝ) ≤ (J_good.card : ℝ) := by
          simpa [GoodZ, hc_eq] using hGz
        have h5800 : (n : ℝ) / 5800 ≤ (1 - 10 / (2 : ℝ) ^ 58) * ((n : ℝ) / 5760) := by
          have hc : (1 / 5800 : ℝ) ≤ (1 - 10 / (2 : ℝ) ^ 58) / 5760 := by norm_num
          calc (n : ℝ) / 5800 = (1 / 5800 : ℝ) * (n : ℝ) := by ring
            _ ≤ ((1 - 10 / (2 : ℝ) ^ 58) / 5760) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hc hn_pos.le
            _ = (1 - 10 / (2 : ℝ) ^ 58) * ((n : ℝ) / 5760) := by ring
        have hmul : (1 - 10 / (2 : ℝ) ^ 58) * ((n : ℝ) / 5760) ≤
            (1 - 10 / (2 : ℝ) ^ 58) * (r' : ℝ) :=
          mul_le_mul_of_nonneg_left hr'_ge (by norm_num)
        exact h5800.trans (hmul.trans h1)
      have hP2_supp : ∀ j ∈ J_good,
          (P₂.map fun fA₂ => fA₂ (bEmb j)).support ⊆ (J j : Set (Fin n)) := by
        intro j hj y hy
        have hj_J : mz.2 j = true := (Finset.mem_filter.mp hj).2
        rw [PMF.mem_support_map_iff] at hy
        rcases hy with ⟨fA₂, hfA₂, rfl⟩
        rw [PMF.mem_support_iff] at hfA₂
        have hobs_eq : obs fA₂ = mz := by
          by_contra hne
          apply hfA₂
          dsimp only [P₂]
          have hnot : fA₂ ∉ {fA₂' | obs fA₂' = mz} := hne
          rw [PMF.filter_apply, Set.indicator_of_notMem hnot, zero_mul]
        have hZ_eq : Z fA₂ j = true := by
          have := congrArg (fun p => p.2 j) hobs_eq
          simpa [obs, hj_J] using this
        simpa [Z, Finset.mem_coe] using hZ_eq
      exact claim16_slice_err hn_pos hlog_pos bEmb.toEmbedding P V₄ J P_b F
        (fun _ => rfl)
        (fun j fB => condBobAfterV4_apply_toReal P V₄ (bEmb j)
          (h𝒜₄'_good (bEmb j) (hbEmb_mem j)).2.choose fB)
        (fun j => (h𝒜₄'_good (bEmb j) (hbEmb_mem j)).1) fA₃ hfA3_good P₂ hH_P2
        J_good hJ_good_card hP2_supp mz.1 out
    have htotal := sum_eq_sum_filter Uperm obs (fun fA₂ =>
      ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
        if out fB (msg₂ fA₂) ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0)
    have hscore_eq : ∀ mz ∈ (Uperm.map obs).support,
        ∀ (hmz : ∃ ω ∈ {ω' | obs ω' = mz}, ω ∈ Uperm.support),
        ∑ fA₂ : Equiv.Perm (Fin n), ((Uperm.filter {fA₂' | obs fA₂' = mz} hmz) fA₂).toReal *
          (∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
            if out fB (msg₂ fA₂) ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0) =
        ∑ fA₂ : Equiv.Perm (Fin n), ((Uperm.filter {fA₂' | obs fA₂' = mz} hmz) fA₂).toReal *
          (∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
            if out fB mz.1 ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0) := by
      intro mz _ hmz
      refine Finset.sum_congr rfl fun fA₂ _ => ?_
      by_cases hf : obs fA₂ = mz
      · have hmsg : msg₂ fA₂ = mz.1 := congrArg Prod.fst hf
        rw [hmsg]
      · have hz : ((Uperm.filter {fA₂' | obs fA₂' = mz} hmz) fA₂).toReal = 0 := by
          have hnot : fA₂ ∉ {fA₂' | obs fA₂' = mz} := hf
          rw [PMF.filter_apply, Set.indicator_of_notMem hnot, zero_mul, ENNReal.toReal_zero]
        rw [hz, zero_mul, zero_mul]
    calc (1 / 1000000 : ℝ) = (1 / 2 : ℝ) * (1 / 500000 : ℝ) := by norm_num
      _ ≤ (∑ mz ∈ goodMZ, ((Uperm.map obs) mz).toReal) * (1 / 500000 : ℝ) := by gcongr
      _ = ∑ mz ∈ goodMZ, ((Uperm.map obs) mz).toReal * (1 / 500000 : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ mz ∈ goodMZ, ((Uperm.map obs) mz).toReal *
            (if hmz : mz ∈ (Uperm.map obs).support then
              ∑ fA₂ : Equiv.Perm (Fin n), ((Uperm.filter {fA₂' | obs fA₂' = mz} (by
                rw [PMF.mem_support_map_iff] at hmz
                rcases hmz with ⟨ω, hω, hfb⟩
                exact ⟨ω, hfb, hω⟩)) fA₂).toReal *
                ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                  if out fB mz.1 ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0
            else 0) := by
          refine Finset.sum_le_sum fun mz hmz => ?_
          have hmemE := (Finset.mem_filter.mp hmz).2.1
          have hsupU : mz ∈ (Uperm.map obs).support := by
            rw [PMF.mem_support_map_iff] at hmemE ⊢
            rcases hmemE with ⟨fA₂, hfA₂, hfb⟩
            refine ⟨fA₂, ?_, hfb⟩
            rw [PMF.mem_support_iff] at hfA₂ ⊢
            intro h0; apply hfA₂; simp [UpermE, PMF.filter_apply, h0]
          rw [dite_eq_left hsupU]
          exact mul_le_mul_of_nonneg_left (hslice_err mz hmz _) ENNReal.toReal_nonneg
      _ ≤ ∑ mz : Fin M₂ × (Fin r' → Bool), ((Uperm.map obs) mz).toReal *
            (if hmz : mz ∈ (Uperm.map obs).support then
              ∑ fA₂ : Equiv.Perm (Fin n), ((Uperm.filter {fA₂' | obs fA₂' = mz} (by
                rw [PMF.mem_support_map_iff] at hmz
                rcases hmz with ⟨ω, hω, hfb⟩
                exact ⟨ω, hfb, hω⟩)) fA₂).toReal *
                ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                  if out fB mz.1 ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0
            else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodMZ) fun mz _ _ => ?_
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity)))
          · simp
      _ = ∑ mz : Fin M₂ × (Fin r' → Bool), ((Uperm.map obs) mz).toReal *
            (if hmz : mz ∈ (Uperm.map obs).support then
              ∑ ω : Equiv.Perm (Fin n), ((Uperm.filter {ω' | obs ω' = mz} (by
                rw [PMF.mem_support_map_iff] at hmz
                rcases hmz with ⟨ω₀, hω₀, hfb⟩
                exact ⟨ω₀, hfb, hω₀⟩)) ω).toReal *
                ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                  if out fB (msg₂ ω) ≠ vertexParity (fA₃ (fB 2 (ω (V₄ fB)))) then (1 : ℝ) else 0
            else 0) := by
          refine Finset.sum_congr rfl fun mz _ => ?_
          split_ifs with hmz
          · exact congrArg _ (hscore_eq mz hmz _).symm
          · rfl
      _ = ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
            ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
              if out fB (msg₂ fA₂) ≠ vertexParity (fA₃ (fB 2 (fA₂ (V₄ fB)))) then (1 : ℝ) else 0 :=
          htotal.symm
  calc (1 / 2000000 : ℝ) = (1 / 2 : ℝ) * (1 / 1000000 : ℝ) := by norm_num
    _ ≤ (∑ fA₃ ∈ goodFA3, (Uperm fA₃).toReal) * (1 / 1000000 : ℝ) := by gcongr
    _ = ∑ fA₃ ∈ goodFA3, (Uperm fA₃).toReal * (1 / 1000000 : ℝ) := Finset.sum_mul _ _ _
    _ ≤ ∑ fA₃ ∈ goodFA3, (Uperm fA₃).toReal * _ :=
        Finset.sum_le_sum fun fA₃ hfA₃ => mul_le_mul_of_nonneg_left (hfA3_each fA₃ hfA₃)
          ENNReal.toReal_nonneg
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodFA3) fun _ _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity)))

end BPC7LowerBound

end Papers.lipics_itcs_2026_110

