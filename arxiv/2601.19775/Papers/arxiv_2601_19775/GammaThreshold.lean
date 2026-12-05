module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Basic
public import Papers.arxiv_2601_19775.MinimumFort

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum Fort Thresholds and Sharpness Constructions (Section 3.2)

Formalizes Sections 3.2 and 3.3 of Bjorkman–English–Koch
(`Cost-Benefit Analysis for PMU Placement in Power Grids`):

- **Marginal observance bounds**: Lemmas 3.4 and 3.6 and Observation 3.7 expressed via
  `marginalObs`.
- **β-thresholds for minimum power dominating sets**: Propositions 3.8 and 3.9, the exact
  `γ_P(G) = 1` threshold `1 / n ≤ β`, and the repaired piecewise `Theorem 3.10`
  (`gammaThreshold`).
- **Sharpness constructions and Figure 4**: Case 1 (isolated vertex deletion for `f = 1`),
  Case 2 (`disjointK2 k` for `f = 2`), Case 3 (`case3Graph k` for `2 ≤ k`, `12 ≤ 6k`), and the
  18-vertex Figure 4 witness (`case3Graph 3`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Marginal Observance Bounds via `marginalObs` (Lemmas 3.4, 3.6, Observation 3.7) -/

section MarginalObsBounds

variable {V : Type*}

/-- **Lemma 3.4**: if `2 ≤ G.minFortNumber`, then `2 ≤ marginalObs G i` for all
`1 ≤ i ≤ γ_P(G)`. -/
theorem lemma_3_4_two_le_marginalObs [Finite V] (G : SimpleGraph V)
    (hfort : 2 ≤ G.minFortNumber) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ G.powerDomNumber) :
    2 ≤ marginalObs G i := by
  let _ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    have h0 := (G.minFortNumber_eq_zero_iff).mpr inferInstance
    omega
  rw [marginalObs_apply]
  exact two_le_powerDomMaxObs_sub_pred G hfort hi₁ hi₂

/-- **Lemma 3.6**: if `3 ≤ G.minFortNumber`, then `3 ≤ marginalObs G i` for all
`1 ≤ i ≤ γ_P(G)`. -/
theorem lemma_3_6_three_le_marginalObs [Finite V] (G : SimpleGraph V)
    (hfort : 3 ≤ G.minFortNumber) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ G.powerDomNumber) :
    3 ≤ marginalObs G i := by
  let _ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    have h0 := (G.minFortNumber_eq_zero_iff).mpr inferInstance
    omega
  rw [marginalObs_apply]
  exact three_le_powerDomMaxObs_sub_pred G hfort hi₁ hi₂

/-- **Observation 3.7**: the final marginal observance step at `γ_P(G)` is at least the minimum
fort number `G.minFortNumber`. -/
theorem observation_3_7_minFortNumber_le_marginalObs [Finite V] (G : SimpleGraph V) :
    G.minFortNumber ≤ marginalObs G G.powerDomNumber := by
  by_cases hV : Nonempty V
  · rw [marginalObs_apply]
    exact G.minFortNumber_le_marginalObs_powerDomNumber
  · rw [not_nonempty_iff] at hV
    rw [(G.minFortNumber_eq_zero_iff).mpr hV]
    exact Nat.zero_le _

end MarginalObsBounds

/-! ### 2. Thresholds for Using `γ_P(G)` Sensors (Propositions 3.8, 3.9, Theorem 3.10) -/

section GammaThresholds

variable {V : Type*}

private lemma ncard_observed_le_card [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (G.powerDomClosure (S : Set V)).ncard ≤ Fintype.card V :=
  (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)

/-- **Proposition 3.8**: if `G.minFortNumber = 2` and `1 / 2 ≤ β`, then any minimum power
dominating set is `β`-best. -/
theorem prop_3_8_isBetaBest_of_minFortNumber_eq_two [Fintype V] (G : SimpleGraph V)
    (hfort : G.minFortNumber = 2) {β : ℝ} (hβ : 1 / 2 ≤ β) {S : Finset V}
    (hS : G.IsPowerDominatingSet (S : Set V)) (hcard : S.card = G.powerDomNumber) :
    IsBetaBest G β S := by
  rw [isBetaBest_iff]
  intro S'
  rw [pmuCost_of_isPowerDominatingSet hS, hcard, pmuCost_apply]
  have hβ₀ : 0 ≤ β := by linarith
  have hobs_le : (G.powerDomClosure (S' : Set V)).ncard ≤ Fintype.card V :=
    ncard_observed_le_card G S'
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) -
      ((G.powerDomClosure (S' : Set V)).ncard : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hobs_le)
  rcases le_or_gt G.powerDomNumber S'.card with hge | hlt
  · have hmul : 0 ≤ β * ((Fintype.card V : ℝ) -
        ((G.powerDomClosure (S' : Set V)).ncard : ℝ)) := mul_nonneg hβ₀ hnonneg
    have hcast : (G.powerDomNumber : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hge
    linarith
  · have hsum : ∑ i ∈ Finset.Icc (S'.card + 1) G.powerDomNumber, marginalObs G i =
        G.powerDomMaxObs G.powerDomNumber - G.powerDomMaxObs S'.card :=
      sum_Icc_marginalObs_eq_sub G hlt.le G.powerDomNumber_le_natCard
    have hfull : G.powerDomMaxObs G.powerDomNumber = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using
        G.powerDomMaxObs_eq_natCard_of_powerDomNumber_le le_rfl
          G.powerDomNumber_le_natCard
    have hlb : 2 * (G.powerDomNumber - S'.card) ≤
        ∑ i ∈ Finset.Icc (S'.card + 1) G.powerDomNumber, marginalObs G i := by
      calc 2 * (G.powerDomNumber - S'.card)
          = ∑ _ ∈ Finset.Icc (S'.card + 1) G.powerDomNumber, 2 := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1; omega
        _ ≤ ∑ i ∈ Finset.Icc (S'.card + 1) G.powerDomNumber, marginalObs G i :=
            Finset.sum_le_sum fun i hi ↦ by
              have hi' := Finset.mem_Icc.mp hi
              exact lemma_3_4_two_le_marginalObs G (by omega) (by omega) hi'.2
    have hmax : (G.powerDomClosure (S' : Set V)).ncard ≤
        G.powerDomMaxObs S'.card :=
      G.ncard_powerDomClosure_le_powerDomMaxObs S'
    have hnat : 2 * (G.powerDomNumber - S'.card) ≤
        Fintype.card V - (G.powerDomClosure (S' : Set V)).ncard := by
      omega
    have hreal : 2 * ((G.powerDomNumber : ℝ) - (S'.card : ℝ)) ≤
        (Fintype.card V : ℝ) - ((G.powerDomClosure (S' : Set V)).ncard : ℝ) := by
      have h0 : ((2 * (G.powerDomNumber - S'.card) : ℕ) : ℝ) ≤
          ((Fintype.card V - (G.powerDomClosure (S' : Set V)).ncard : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_sub hobs_le] at h0
      simpa using h0
    nlinarith

/-- **Repair for `γ_P(G) = 1`**: whenever `G.powerDomNumber = 1` and
`1 / |V(G)| ≤ β`, any minimum power dominating set is `β`-best. -/
theorem isBetaBest_of_powerDomNumber_eq_one [Fintype V] (G : SimpleGraph V)
    (hγ : G.powerDomNumber = 1) {β : ℝ} (hβ : 1 / (Fintype.card V : ℝ) ≤ β)
    {S : Finset V} (hS : G.IsPowerDominatingSet (S : Set V))
    (hcard : S.card = G.powerDomNumber) : IsBetaBest G β S := by
  let _ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    have h0 := (G.powerDomNumber_eq_zero_iff).mpr inferInstance
    omega
  have hposV : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hβ₀ : 0 ≤ β := (div_pos one_pos hposV).le.trans hβ
  rw [isBetaBest_iff]
  intro S'
  rw [pmuCost_of_isPowerDominatingSet hS, hcard, hγ, Nat.cast_one]
  by_cases hS' : S' = ∅
  · subst hS'
    rw [pmuCost_empty]
    exact (div_le_iff₀ hposV).mp hβ
  · have hcard1 : (1 : ℝ) ≤ (S'.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS')
    have hobs_le : ((G.powerDomClosure (S' : Set V)).ncard : ℝ) ≤
        (Fintype.card V : ℝ) := by exact_mod_cast ncard_observed_le_card G S'
    have hnonneg : 0 ≤ β * ((Fintype.card V : ℝ) -
        ((G.powerDomClosure (S' : Set V)).ncard : ℝ)) :=
      mul_nonneg hβ₀ (sub_nonneg.mpr hobs_le)
    rw [pmuCost_apply]
    linarith

/-- Helper threshold lemma for `c ≤ minFortNumber` and `c ≤ marginalObs`. -/
lemma isBetaBest_of_marginalObs_ge [Fintype V] (G : SimpleGraph V) {c : ℕ} (hc : 2 ≤ c)
    (hc_fort : c ≤ G.minFortNumber)
    (hc_mobs : ∀ i, 1 ≤ i → i ≤ G.powerDomNumber → c ≤ marginalObs G i)
    (hγ : 2 ≤ G.powerDomNumber) {β : ℝ}
    (hβ₁ : 1 / (c : ℝ) - ((G.minFortNumber : ℝ) - (c : ℝ)) /
        ((c : ℝ) * ((G.minFortNumber : ℝ) + (c : ℝ) * (G.powerDomNumber : ℝ) -
          2 * (c : ℝ))) ≤ β)
    (hβ₂ : (G.powerDomNumber : ℝ) / (Fintype.card V : ℝ) ≤ β)
    {S : Finset V} (hS : G.IsPowerDominatingSet (S : Set V))
    (hcard : S.card = G.powerDomNumber) : IsBetaBest G β S := by
  let _ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    have h0 := (G.minFortNumber_eq_zero_iff).mpr inferInstance
    omega
  have hposV : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hβ₀ : 0 ≤ β := (div_nonneg (Nat.cast_nonneg _) hposV.le).trans hβ₂
  rw [isBetaBest_iff]
  intro S'
  rw [pmuCost_of_isPowerDominatingSet hS, hcard]
  by_cases hS'0 : S'.card = 0
  · rw [Finset.card_eq_zero.mp hS'0, pmuCost_empty]
    exact (div_le_iff₀ hposV).mp hβ₂
  rcases le_or_gt G.powerDomNumber S'.card with hge | hlt
  · rw [pmuCost_apply]
    have hobs_le : ((G.powerDomClosure (S' : Set V)).ncard : ℝ) ≤
        (Fintype.card V : ℝ) := by exact_mod_cast ncard_observed_le_card G S'
    have hnonneg : 0 ≤ β * ((Fintype.card V : ℝ) -
        ((G.powerDomClosure (S' : Set V)).ncard : ℝ)) :=
      mul_nonneg hβ₀ (sub_nonneg.mpr hobs_le)
    have hcast : (G.powerDomNumber : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hge
    linarith
  · rw [pmuCost_apply]
    let j := S'.card
    let k := G.powerDomNumber - j
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hS'0
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ G.powerDomNumber - 1 := by omega
    have hsum : ∑ i ∈ Finset.Icc (j + 1) G.powerDomNumber, marginalObs G i =
        G.powerDomMaxObs G.powerDomNumber - G.powerDomMaxObs j :=
      sum_Icc_marginalObs_eq_sub G hlt.le G.powerDomNumber_le_natCard
    have hsplit : ∑ i ∈ Finset.Icc (j + 1) G.powerDomNumber, marginalObs G i =
        (∑ i ∈ Finset.Icc (j + 1) (G.powerDomNumber - 1), marginalObs G i) +
          marginalObs G G.powerDomNumber := by
      have htop := Finset.sum_Icc_succ_top (f := marginalObs G)
        (a := j + 1) (b := G.powerDomNumber - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ G.powerDomNumber)] at htop
    have hmid : c * (k - 1) ≤
        ∑ i ∈ Finset.Icc (j + 1) (G.powerDomNumber - 1), marginalObs G i := by
      calc c * (k - 1)
          = ∑ _ ∈ Finset.Icc (j + 1) (G.powerDomNumber - 1), c := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1; omega
        _ ≤ ∑ i ∈ Finset.Icc (j + 1) (G.powerDomNumber - 1), marginalObs G i :=
            Finset.sum_le_sum fun i hi ↦ by
              have hi' := Finset.mem_Icc.mp hi
              exact hc_mobs i (by omega) (by omega)
    have hlast : G.minFortNumber ≤ marginalObs G G.powerDomNumber :=
      observation_3_7_minFortNumber_le_marginalObs G
    have hfull : G.powerDomMaxObs G.powerDomNumber = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using
        G.powerDomMaxObs_eq_natCard_of_powerDomNumber_le le_rfl
          G.powerDomNumber_le_natCard
    have hmax : (G.powerDomClosure (S' : Set V)).ncard ≤ G.powerDomMaxObs j :=
      G.ncard_powerDomClosure_le_powerDomMaxObs S'
    have hobs_le : (G.powerDomClosure (S' : Set V)).ncard ≤ Fintype.card V :=
      ncard_observed_le_card G S'
    have hnat : c * (k - 1) + G.minFortNumber ≤
        Fintype.card V - (G.powerDomClosure (S' : Set V)).ncard := by
      omega
    have hreal_obs : (c : ℝ) * ((k : ℝ) - 1) + (G.minFortNumber : ℝ) ≤
        (Fintype.card V : ℝ) - ((G.powerDomClosure (S' : Set V)).ncard : ℝ) := by
      have h0 : ((c * (k - 1) + G.minFortNumber : ℕ) : ℝ) ≤
          ((Fintype.card V - (G.powerDomClosure (S' : Set V)).ncard : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk_pos, Nat.cast_sub hobs_le] at h0
      simpa using h0
    have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hf_r : (c : ℝ) ≤ (G.minFortNumber : ℝ) := by exact_mod_cast hc_fort
    have hγ_r : (2 : ℝ) ≤ (G.powerDomNumber : ℝ) := by exact_mod_cast hγ
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hkγ_r : (k : ℝ) ≤ (G.powerDomNumber : ℝ) - 1 := by
      have h0 : ((k : ℕ) : ℝ) ≤ ((G.powerDomNumber - 1 : ℕ) : ℝ) := by
        exact_mod_cast hk_le
      have hsub :
          ((G.powerDomNumber - 1 : ℕ) : ℝ) = (G.powerDomNumber : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      linarith
    have hden_γ : 0 < (G.minFortNumber : ℝ) + (c : ℝ) * (G.powerDomNumber : ℝ) -
        2 * (c : ℝ) := by nlinarith
    have hden_k : 0 < (c : ℝ) * ((k : ℝ) - 1) + (G.minFortNumber : ℝ) := by nlinarith
    have hc_ne : (c : ℝ) ≠ 0 := by linarith
    have hid : 1 / (c : ℝ) - ((G.minFortNumber : ℝ) - (c : ℝ)) /
        ((c : ℝ) * ((G.minFortNumber : ℝ) + (c : ℝ) * (G.powerDomNumber : ℝ) -
          2 * (c : ℝ))) =
        ((G.powerDomNumber : ℝ) - 1) /
          ((G.minFortNumber : ℝ) + (c : ℝ) * (G.powerDomNumber : ℝ) - 2 * (c : ℝ)) := by
      rw [div_sub_div _ _ hc_ne (mul_ne_zero hc_ne hden_γ.ne'),
        div_eq_div_iff (mul_ne_zero hc_ne (mul_ne_zero hc_ne hden_γ.ne')) hden_γ.ne']
      ring
    have hmono : (k : ℝ) / ((c : ℝ) * ((k : ℝ) - 1) + (G.minFortNumber : ℝ)) ≤
        ((G.powerDomNumber : ℝ) - 1) /
          ((G.minFortNumber : ℝ) + (c : ℝ) * (G.powerDomNumber : ℝ) - 2 * (c : ℝ)) := by
      rw [div_le_div_iff₀ hden_k hden_γ]
      have hnonneg_prod : 0 ≤ ((G.powerDomNumber : ℝ) - 1 - (k : ℝ)) *
          ((G.minFortNumber : ℝ) - (c : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hdiv_le : (k : ℝ) / ((c : ℝ) * ((k : ℝ) - 1) + (G.minFortNumber : ℝ)) ≤ β :=
      hmono.trans (hid ▸ hβ₁)
    have hmul_k : (k : ℝ) ≤ β * ((c : ℝ) * ((k : ℝ) - 1) + (G.minFortNumber : ℝ)) :=
      (div_le_iff₀ hden_k).mp hdiv_le
    have hmul_obs : (k : ℝ) ≤ β * ((Fintype.card V : ℝ) -
        ((G.powerDomClosure (S' : Set V)).ncard : ℝ)) :=
      hmul_k.trans (mul_le_mul_of_nonneg_left hreal_obs hβ₀)
    have hjk : (j : ℝ) + (k : ℝ) = (G.powerDomNumber : ℝ) := by
      have : j + k = G.powerDomNumber := by omega
      exact_mod_cast this
    linarith

/-- **Proposition 3.9**: if `3 ≤ G.minFortNumber` and `2 ≤ γ_P(G)`, then any minimum power
dominating set is `β`-best whenever
`max (1/3 - (f - 3)/(3(f + 3γ_P - 6))) (γ_P / n) ≤ β`. -/
theorem prop_3_9_isBetaBest_of_minFortNumber_ge_three [Fintype V] (G : SimpleGraph V)
    (hfort : 3 ≤ G.minFortNumber) (hγ : 2 ≤ G.powerDomNumber) {β : ℝ}
    (hβ : max (1 / 3 - ((G.minFortNumber : ℝ) - 3) /
        (3 * ((G.minFortNumber : ℝ) + 3 * (G.powerDomNumber : ℝ) - 6)))
      ((G.powerDomNumber : ℝ) / (Fintype.card V : ℝ)) ≤ β)
    {S : Finset V} (hS : G.IsPowerDominatingSet (S : Set V))
    (hcard : S.card = G.powerDomNumber) : IsBetaBest G β S := by
  have hβ₁ := (max_le_iff.mp hβ).1
  have hβ₂ := (max_le_iff.mp hβ).2
  refine isBetaBest_of_marginalObs_ge G (c := 3) (by omega) hfort
    (fun i hi₁ hi₂ ↦ lemma_3_6_three_le_marginalObs G hfort hi₁ hi₂) hγ ?_ hβ₂ hS hcard
  convert hβ₁ using 1
  norm_num

/-- The piecewise minimum-fort threshold `B` from Theorem 3.10, with the `γ_P(G) = 1` repair
(`B = 0` when `3 ≤ f` and `γ_P ≤ 1`, leaving the exact threshold `γ_P / n = 1 / n`). -/
noncomputable def gammaThreshold (G : SimpleGraph V) : ℝ :=
  if G.minFortNumber = 1 then 1
  else if G.minFortNumber = 2 then 1 / 2
  else if G.powerDomNumber ≤ 1 then 0
  else 1 / 3 - ((G.minFortNumber : ℝ) - 3) /
    (3 * ((G.minFortNumber : ℝ) + 3 * (G.powerDomNumber : ℝ) - 6))

/-- Definitional expansion of `gammaThreshold`. -/
theorem gammaThreshold_def :
    (gammaThreshold (V := V)) = fun G ↦
      if G.minFortNumber = 1 then 1
      else if G.minFortNumber = 2 then 1 / 2
      else if G.powerDomNumber ≤ 1 then 0
      else 1 / 3 - ((G.minFortNumber : ℝ) - 3) /
        (3 * ((G.minFortNumber : ℝ) + 3 * (G.powerDomNumber : ℝ) - 6)) := by
  rfl

/-- Evaluation formula for `gammaThreshold`. -/
@[simp]
theorem gammaThreshold_apply (G : SimpleGraph V) :
    gammaThreshold G =
      if G.minFortNumber = 1 then 1
      else if G.minFortNumber = 2 then 1 / 2
      else if G.powerDomNumber ≤ 1 then 0
      else 1 / 3 - ((G.minFortNumber : ℝ) - 3) /
        (3 * ((G.minFortNumber : ℝ) + 3 * (G.powerDomNumber : ℝ) - 6)) := by
  rfl

/-- Branch value of `gammaThreshold` when `G.minFortNumber = 1`. -/
theorem gammaThreshold_eq_one_of_minFortNumber_eq_one (G : SimpleGraph V)
    (h : G.minFortNumber = 1) : gammaThreshold G = 1 := by
  simp [h]

/-- Branch value of `gammaThreshold` when `G.minFortNumber = 2`. -/
theorem gammaThreshold_eq_half_of_minFortNumber_eq_two (G : SimpleGraph V)
    (h : G.minFortNumber = 2) : gammaThreshold G = 1 / 2 := by
  simp [h]

/-- Branch value of `gammaThreshold` when `3 ≤ G.minFortNumber` and
`G.powerDomNumber ≤ 1`. -/
theorem gammaThreshold_eq_zero_of_powerDomNumber_le_one (G : SimpleGraph V)
    (hfort : 3 ≤ G.minFortNumber) (hγ : G.powerDomNumber ≤ 1) :
    gammaThreshold G = 0 := by
  have h1 : G.minFortNumber ≠ 1 := by omega
  have h2 : G.minFortNumber ≠ 2 := by omega
  simp [h1, h2, hγ]

/-- Branch value of `gammaThreshold` when `3 ≤ G.minFortNumber` and
`2 ≤ G.powerDomNumber`. -/
theorem gammaThreshold_eq_of_ge_three (G : SimpleGraph V)
    (hfort : 3 ≤ G.minFortNumber) (hγ : 2 ≤ G.powerDomNumber) :
    gammaThreshold G = 1 / 3 - ((G.minFortNumber : ℝ) - 3) /
      (3 * ((G.minFortNumber : ℝ) + 3 * (G.powerDomNumber : ℝ) - 6)) := by
  have h1 : G.minFortNumber ≠ 1 := by omega
  have h2 : G.minFortNumber ≠ 2 := by omega
  have h3 : ¬ G.powerDomNumber ≤ 1 := by omega
  simp [h1, h2, h3]

/-- **Theorem 3.10 (repaired for `γ_P(G) = 1`)**: for every finite graph `G` and every
`β ≥ max (gammaThreshold G) (γ_P(G) / |V(G)|)`, any minimum power dominating set is `β`-best. -/
theorem theorem_3_10_gamma_threshold [Fintype V] (G : SimpleGraph V) {β : ℝ}
    (hβ : max (gammaThreshold G)
      ((G.powerDomNumber : ℝ) / (Fintype.card V : ℝ)) ≤ β)
    {S : Finset V} (hS : G.IsPowerDominatingSet (S : Set V))
    (hcard : S.card = G.powerDomNumber) : IsBetaBest G β S := by
  by_cases hV : Nonempty V
  · have h1f : 1 ≤ G.minFortNumber := G.one_le_minFortNumber
    have h1γ : 1 ≤ G.powerDomNumber := G.one_le_powerDomNumber
    rcases lt_trichotomy G.minFortNumber 2 with hf1 | hf2 | hf3
    · have hf : G.minFortNumber = 1 := by omega
      have hβ₁ : 1 ≤ β := by
        have h := (max_le_iff.mp hβ).1
        rwa [gammaThreshold_eq_one_of_minFortNumber_eq_one G hf] at h
      exact observation_1_1_minPDS G hβ₁ hS hcard
    · have hβ₁ : 1 / 2 ≤ β := by
        have h := (max_le_iff.mp hβ).1
        rwa [gammaThreshold_eq_half_of_minFortNumber_eq_two G hf2] at h
      exact prop_3_8_isBetaBest_of_minFortNumber_eq_two G hf2 hβ₁ hS hcard
    · rcases le_or_gt G.powerDomNumber 1 with hγ1 | hγ2
      · have hγeq : G.powerDomNumber = 1 := by omega
        have hβ₂ : 1 / (Fintype.card V : ℝ) ≤ β := by
          simpa [hγeq] using (max_le_iff.mp hβ).2
        exact isBetaBest_of_powerDomNumber_eq_one G hγeq hβ₂ hS hcard
      · rw [gammaThreshold_eq_of_ge_three G hf3 hγ2] at hβ
        exact prop_3_9_isBetaBest_of_minFortNumber_ge_three G hf3 hγ2 hβ hS hcard
  · rw [not_nonempty_iff] at hV
    rw [isBetaBest_iff]
    intro S'
    rw [Finset.eq_empty_of_isEmpty S, Finset.eq_empty_of_isEmpty S']

end GammaThresholds

/-! ### 3. Sharpness of Theorem 3.10 (Cases 1–3) and Figure 4 -/

section SharpnessAndFigure4

variable {V : Type*}

private lemma zeroForcingStep_sdiff_singleton_of_isIsolated {G : SimpleGraph V} {v : V}
    (hv : G.IsIsolated v) {B C : Set V} (hBC : B \ {v} ⊆ C) :
    (G.zeroForcingStep B) \ {v} ⊆ G.zeroForcingStep C := by
  intro w ⟨hwB, hwv⟩
  rw [G.mem_zeroForcingStep] at hwB ⊢
  rcases hwB with hw | ⟨u, hu⟩
  · exact Or.inl (hBC ⟨hw, hwv⟩)
  · rw [G.zeroForces_iff] at hu
    have huv : u ≠ v := fun h ↦ hv w (h ▸ hu.2.2.1)
    have huC : u ∈ C := hBC ⟨hu.1, huv⟩
    by_cases hwC : w ∈ C
    · exact Or.inl hwC
    · refine Or.inr ⟨u, (G.zeroForces_iff C u w).mpr ⟨huC, hwC, hu.2.2.1, fun x hux hxC ↦ ?_⟩⟩
      have hxv : x ≠ v := fun h ↦ hv u (h ▸ hux.symm)
      exact hu.2.2.2 x hux fun hxB ↦ hxC (hBC ⟨hxB, hxv⟩)

private lemma observed_erase_of_isIsolated {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : G.IsIsolated v) (hS : G.IsPowerDominatingSet S) :
    G.powerDomClosure (S \ {v}) = ({v} : Set V)ᶜ := by
  refine Set.Subset.antisymm ?_ ?_
  · have hsub : G.setClosedNeighborSet (S \ {v}) ⊆ ({v} : Set V)ᶜ := by
      intro w hw heqv
      rw [Set.mem_singleton_iff] at heqv
      subst heqv
      rcases (G.mem_setClosedNeighborSet _ _).mp hw with hmem | ⟨u, _, huw⟩
      · exact hmem.2 rfl
      · exact hv u huw.symm
    have hzf : G.zeroForcingStep ({v} : Set V)ᶜ = ({v} : Set V)ᶜ := by
      refine Set.Subset.antisymm (fun w hw ↦ ?_) (G.subset_zeroForcingStep _)
      rcases (G.mem_zeroForcingStep _ _).mp hw with hw' | ⟨u, hu⟩
      · exact hw'
      · rw [G.zeroForces_iff] at hu
        intro heqv
        rw [Set.mem_singleton_iff] at heqv
        exact hv u (heqv ▸ hu.2.2.1.symm)
    exact G.powerDomClosure_subset_of_zeroForcingStep_eq hsub hzf
  · have hbase : (G.setClosedNeighborSet S) \ {v} ⊆ G.setClosedNeighborSet (S \ {v}) := by
      intro w ⟨hw, hwv⟩
      rcases (G.mem_setClosedNeighborSet _ _).mp hw with hwS | ⟨u, huS, huw⟩
      · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inl ⟨hwS, hwv⟩)
      · have huv : u ≠ v := fun h ↦ hv w (h ▸ huw)
        exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨u, ⟨huS, huv⟩, huw⟩)
    have hiter : ∀ n : ℕ, ((G.zeroForcingStep)^[n] (G.setClosedNeighborSet S)) \ {v} ⊆
        (G.zeroForcingStep)^[n] (G.setClosedNeighborSet (S \ {v})) := by
      intro n
      induction n with
      | zero => exact hbase
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact zeroForcingStep_sdiff_singleton_of_isIsolated hv ih
    intro w hw
    have hwObs : w ∈ G.powerDomClosure S := by
      rw [(G.isPowerDominatingSet_iff S).mp hS]
      trivial
    obtain ⟨n, hn⟩ := (G.mem_powerDomClosure S w).mp hwObs
    exact (G.mem_powerDomClosure (S \ {v}) w).mpr ⟨n, hiter n ⟨hn, hw⟩⟩

/-- **Theorem 3.10 Sharpness (Case 1)**: for every finite graph with `G.minFortNumber = 1` and
any `β < 1`, no minimum power dominating set is `β`-best. -/
theorem theorem_3_10_sharp_case_1 [Fintype V] (G : SimpleGraph V)
    (hfort : G.minFortNumber = 1) {β : ℝ} (hβ : β < 1) {S : Finset V}
    (hS : G.IsPowerDominatingSet (S : Set V)) (hcard : S.card = G.powerDomNumber) :
    ¬ IsBetaBest G β S := by
  classical
  obtain ⟨v, hv⟩ := (G.minFortNumber_eq_one_iff_exists_isIsolated).mp hfort
  have hF : G.IsFort ({v} : Set V) := (G.isFort_singleton_iff v).mpr hv
  have hfc : G.fortClosure ({v} : Set V) = {v} := by
    ext x
    simp only [mem_fortClosure, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim id fun ⟨y, hy, hxy⟩ ↦ absurd (hy ▸ hxy.symm) (hv x), Or.inl⟩
  obtain ⟨x, hxS, hxf⟩ := hS.inter_fortClosure_nonempty hF
  rw [hfc, Set.mem_singleton_iff] at hxf
  have hvS : v ∈ S := hxf ▸ hxS
  let S' := S.erase v
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
  have hS'card : S'.card = G.powerDomNumber - 1 := by
    rw [← hcard, Finset.card_erase_of_mem hvS]
  have hS'coe : (S' : Set V) = (S : Set V) \ {v} := by ext w; simp [S']
  have hobs : G.powerDomClosure (S' : Set V) = ({v} : Set V)ᶜ := by
    rw [hS'coe]
    exact observed_erase_of_isIsolated hv hS
  have hobs_card : (G.powerDomClosure (S' : Set V)).ncard = Fintype.card V - 1 := by
    rw [hobs]
    have hunion := Set.ncard_union_eq (s := ({v} : Set V)) (t := ({v} : Set V)ᶜ)
      disjoint_compl_right (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card,
      Set.ncard_singleton] at hunion
    omega
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hγpos : 1 ≤ G.powerDomNumber := by omega
  have hcostS' : pmuCost G S' β = (G.powerDomNumber : ℝ) - 1 + β := by
    rw [pmuCost_apply, hS'card, hobs_card, Nat.cast_sub hγpos, Nat.cast_sub hposV]
    norm_num
  have hcostS : pmuCost G S β = (G.powerDomNumber : ℝ) := by
    rw [pmuCost_of_isPowerDominatingSet hS, hcard]
  intro hbest
  rw [isBetaBest_iff] at hbest
  have hle := hbest S'
  linarith

/-- **Theorem 3.10 Sharpness (Case 2)**: on `disjointK2 k` (`1 ≤ k`, `n = 2k`),
`minFortNumber = 2`, `γ_P = k`, `C(disjointK2 k; j, β) = β n + j(1 - 2β)` for `j ≤ k`, and
for `β < 1 / 2` no minimum power dominating set is `β`-best. -/
theorem theorem_3_10_sharp_case_2 {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : β < 1 / 2) :
    (disjointK2 k).minFortNumber = 2 ∧
    (disjointK2 k).powerDomNumber = k ∧
    pmuCost (disjointK2 k) ∅ β < (k : ℝ) ∧
    (∀ j ≤ k, pmuCostSize (disjointK2 k) j β =
      β * ((2 * k : ℕ) : ℝ) + (j : ℝ) * (1 - 2 * β)) ∧
    ∀ S : Finset (Fin k × Fin 2), (disjointK2 k).IsPowerDominatingSet (S : Set _) →
      S.card = (disjointK2 k).powerDomNumber → ¬ IsBetaBest (disjointK2 k) β S := by
  have hfort : (disjointK2 k).minFortNumber = 2 := disjointK2_minFortNumber hk
  have hγ : (disjointK2 k).powerDomNumber = k := disjointK2_powerDomNumber k
  have hcardV : Fintype.card (Fin k × Fin 2) = 2 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hlt : pmuCost (disjointK2 k) ∅ β < (k : ℝ) := by
    rw [pmuCost_empty, hcardV]
    push_cast
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  refine ⟨hfort, hγ, hlt, fun j hj ↦ ?_, fun S hS hcard hbest ↦ ?_⟩
  · rw [pmuCostSize_apply, disjointK2_powerDomMaxObs hj, Nat.card_eq_fintype_card, hcardV]
    push_cast
    ring
  · rw [isBetaBest_iff] at hbest
    have hle := hbest ∅
    rw [pmuCost_of_isPowerDominatingSet hS, hcard, hγ] at hle
    linarith

/-- **Theorem 3.10 Sharpness (Case 3)**: on `case3Graph k` (`2 ≤ k`, `n = 6k ≥ 12`),
`minFortNumber = 3`, `γ_P = k`, `gammaThreshold = 1 / 3`, `γ_P / n = 1 / 6`, and for any
`β < 1 / 3` the singleton `{(0, 0)}` has strictly lower cost than `k`, so no minimum power
dominating set is `β`-best. -/
theorem theorem_3_10_sharp_case_3 {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : β < 1 / 3) :
    let v₀ : Fin k × Fin 6 := (⟨0, by omega⟩, 0)
    (case3Graph k).minFortNumber = 3 ∧
    (case3Graph k).powerDomNumber = k ∧
    gammaThreshold (case3Graph k) = 1 / 3 ∧
    ((case3Graph k).powerDomNumber : ℝ) / (Fintype.card (Fin k × Fin 6) : ℝ) = 1 / 6 ∧
    pmuCost (case3Graph k) {v₀} β < (k : ℝ) ∧
    ∀ S : Finset (Fin k × Fin 6), (case3Graph k).IsPowerDominatingSet (S : Set _) →
      S.card = (case3Graph k).powerDomNumber → ¬ IsBetaBest (case3Graph k) β S := by
  intro v₀
  have hfort : (case3Graph k).minFortNumber = 3 := case3Graph_minFortNumber (by omega)
  have hγ : (case3Graph k).powerDomNumber = k := case3Graph_powerDomNumber k
  have hcardV : Fintype.card (Fin k × Fin 6) = 6 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hthresh : gammaThreshold (case3Graph k) = 1 / 3 := by
    rw [gammaThreshold_eq_of_ge_three _ (by omega) (by omega), hfort]
    norm_num
  have hratio : ((case3Graph k).powerDomNumber : ℝ) /
      (Fintype.card (Fin k × Fin 6) : ℝ) = 1 / 6 := by
    rw [hγ, hcardV, Nat.cast_mul]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk_ne]
    norm_num
  have hobs : ((case3Graph k).powerDomClosure ({v₀} : Set (Fin k × Fin 6))).ncard =
      3 * k + 3 :=
    case3Graph_ncard_observed_singleton (by omega)
  have hcost : pmuCost (case3Graph k) {v₀} β = 1 + β * (3 * (k : ℝ) - 3) := by
    rw [pmuCost_apply, Finset.card_singleton, Finset.coe_singleton, hobs, hcardV]
    push_cast
    ring
  have hlt : pmuCost (case3Graph k) {v₀} β < (k : ℝ) := by
    rw [hcost]
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  refine ⟨hfort, hγ, hthresh, hratio, hlt, fun S hS hcard hbest ↦ ?_⟩
  rw [isBetaBest_iff] at hbest
  have hle := hbest {v₀}
  rw [pmuCost_of_isPowerDominatingSet hS, hcard, hγ] at hle
  linarith

/-- **Figure 4 verification**: `case3Graph 3` has 18 vertices, `minFortNumber = 3`, `γ_P = 3`,
single sensor `{(0, 0)}` observes `12 = 9 + 3` vertices with cost `1 + 6 * β`, and for `β < 1 / 3`
no minimum power dominating set is `β`-best. -/
theorem figure_4_case3Graph_three :
    Fintype.card (Fin 3 × Fin 6) = 18 ∧
    (case3Graph 3).minFortNumber = 3 ∧
    (case3Graph 3).powerDomNumber = 3 ∧
    ((case3Graph 3).powerDomClosure ({((0 : Fin 3), (0 : Fin 6))} :
      Set (Fin 3 × Fin 6))).ncard = 12 ∧
    (∀ β : ℝ, pmuCost (case3Graph 3) {((0 : Fin 3), (0 : Fin 6))} β = 1 + 6 * β) ∧
    ∀ β : ℝ, β < 1 / 3 → ∀ S : Finset (Fin 3 × Fin 6),
      (case3Graph 3).IsPowerDominatingSet (S : Set _) →
      S.card = (case3Graph 3).powerDomNumber →
      pmuCost (case3Graph 3) {((0 : Fin 3), (0 : Fin 6))} β < pmuCost (case3Graph 3) S β ∧
      ¬ IsBetaBest (case3Graph 3) β S := by
  have hcard18 : Fintype.card (Fin 3 × Fin 6) = 18 := by decide
  have hfort : (case3Graph 3).minFortNumber = 3 := case3Graph_minFortNumber (by decide)
  have hγ : (case3Graph 3).powerDomNumber = 3 := case3Graph_powerDomNumber 3
  have hobs : ((case3Graph 3).powerDomClosure ({((0 : Fin 3), (0 : Fin 6))} :
      Set (Fin 3 × Fin 6))).ncard = 12 := by
    simpa using case3Graph_ncard_observed_singleton (k := 3) (by decide)
  have hcost : ∀ β : ℝ, pmuCost (case3Graph 3) {((0 : Fin 3), (0 : Fin 6))} β = 1 + 6 * β := by
    intro β
    rw [pmuCost_apply, Finset.card_singleton, Finset.coe_singleton, hobs, hcard18]
    norm_num
    ring
  refine ⟨hcard18, hfort, hγ, hobs, hcost, fun β hβ S hS hcard ↦ ?_⟩
  have hS_cost : pmuCost (case3Graph 3) S β = 3 := by
    rw [pmuCost_of_isPowerDominatingSet hS, hcard, hγ]; norm_num
  have hlt : pmuCost (case3Graph 3) {((0 : Fin 3), (0 : Fin 6))} β <
      pmuCost (case3Graph 3) S β := by
    rw [hcost β, hS_cost]
    linarith
  refine ⟨hlt, fun hbest ↦ ?_⟩
  rw [isBetaBest_iff] at hbest
  exact absurd (hbest {((0 : Fin 3), (0 : Fin 6))}) (not_le_of_gt hlt)

end SharpnessAndFigure4

end Papers.arxiv_2601_19775
