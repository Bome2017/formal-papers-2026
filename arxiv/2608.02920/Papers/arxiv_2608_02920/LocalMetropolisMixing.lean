module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02920.LocalMetropolis
public import Papers.arxiv_2608_02920.ProbTools
public import CslibFrontier.Probability.MarkovChain.Mixing
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rapid Mixing of Lazy Local Metropolis (Section 3.1, Fact 3.1)

This module proves **Fact 3.1** (`fact:distributed-coloring-sampler`; Feng–Hayes–Yin 2018)
unconditionally under standard Lean axioms via Hamming path coupling on `Ω_χ = V → Fin χ`
with a conditional color swap on the set `W_4` of neighbors of the differing vertex.

## Main results

* `Papers.arxiv_2608_02920.distributed_coloring_sampler`: **Fact 3.1**
  (`fact:distributed-coloring-sampler`): for `χ ≥ (2 + δ) Δ` and any initial coloring
  `x₀ ∈ Ω_χ`, after `t ≥ C_δ (ln n + ln(1 / ζ))` rounds of the Lazy Local Metropolis chain,
  `TVD(ν, π_χ) ≤ ζ` and `P_ν[X is improper] ≤ ζ`.
-/

public section

namespace Papers.arxiv_2608_02920

open scoped ENNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

/-! ### Algebraic Contraction Margin -/

/-- Contraction factor `κ_δ = 1 - p_δ * η_δ` lies in `[0, 1)`. -/
private theorem one_sub_pDelta_mul_etaDelta_nonneg {δ : ℝ} :
    0 ≤ 1 - pDelta δ * etaDelta δ := by
  have hp : pDelta δ ≤ 1 / 2 := pDelta_le_half δ
  have he : etaDelta δ ≤ 3 / 49 := by rw [etaDelta_eq]; exact min_le_right _ _
  by_cases hδ : 0 ≤ δ
  · have hp0 : 0 ≤ pDelta δ := by rw [pDelta_eq]; exact le_min (by linarith) (by norm_num)
    have he0 : 0 ≤ etaDelta δ := by rw [etaDelta_eq]; exact le_min (by positivity) (by norm_num)
    nlinarith
  · have hp0 : pDelta δ ≤ 0 := by rw [pDelta_eq]; exact (min_le_left _ _).trans (by linarith)
    have he0 : 0 ≤ etaDelta δ := by rw [etaDelta_eq]; exact le_min (by positivity) (by norm_num)
    nlinarith

/-- First contraction inequality: for `δ > 0` and `0 ≤ α ≤ 1 / (2 + δ)`,
`η_δ ≤ 1 - 2 α - p_δ α (2 + 2 α)`. -/
private theorem etaDelta_le_branch_one {δ α : ℝ} (hδ : 0 < δ) (hα0 : 0 ≤ α)
    (hα : α ≤ (2 + δ)⁻¹) :
    etaDelta δ ≤ 1 - 2 * α - pDelta δ * α * (2 + 2 * α) := by
  set p := pDelta δ
  set α₀ := (2 + δ)⁻¹
  have hp0 : 0 < p := pDelta_pos hδ
  have h2δ : 0 < 2 + δ := by linarith
  have hmono : 1 - 2 * α₀ - p * α₀ * (2 + 2 * α₀) ≤ 1 - 2 * α - p * α * (2 + 2 * α) := by
    have hdiff : (1 - 2 * α - p * α * (2 + 2 * α)) - (1 - 2 * α₀ - p * α₀ * (2 + 2 * α₀)) =
        (α₀ - α) * (2 + 2 * p + 2 * p * (α + α₀)) := by ring
    have hα₀0 : 0 ≤ α₀ := inv_nonneg.mpr h2δ.le
    have hfac : 0 ≤ 2 + 2 * p + 2 * p * (α + α₀) := by nlinarith
    nlinarith
  refine le_trans ?_ hmono
  have hrew : 1 - 2 * α₀ - p * α₀ * (2 + 2 * α₀) =
      (δ * (2 + δ) - p * (6 + 2 * δ)) / (2 + δ) ^ 2 := by
    dsimp only [α₀]
    have hne : 2 + δ ≠ 0 := h2δ.ne'
    field_simp
    ring
  rw [hrew, etaDelta_eq]
  by_cases hle : δ ≤ 3 / 2
  · have hp_eq : p = δ / 3 := by dsimp only [p]; rw [pDelta_eq]; exact min_eq_left (by linarith)
    rw [hp_eq]
    refine (min_le_left _ _).trans (le_of_eq ?_)
    have hne : 2 + δ ≠ 0 := h2δ.ne'
    field_simp
    ring
  · have hp_eq : p = 1 / 2 := by dsimp only [p]; rw [pDelta_eq]; exact min_eq_right (by linarith)
    rw [hp_eq]
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 49) (sq_pos_of_pos h2δ)]
    nlinarith

/-- Second contraction inequality: for `δ > 0` and `0 ≤ α ≤ 1 / (2 + δ)`,
`η_δ ≤ 1 - 2 α - p_δ α (3 - 3 α)`. -/
private theorem etaDelta_le_branch_two {δ α : ℝ} (hδ : 0 < δ) (hα0 : 0 ≤ α)
    (hα : α ≤ (2 + δ)⁻¹) :
    etaDelta δ ≤ 1 - 2 * α - pDelta δ * α * (3 - 3 * α) := by
  set p := pDelta δ
  set α₀ := (2 + δ)⁻¹
  have hp0 : 0 < p := pDelta_pos hδ
  have hp_half : p ≤ 1 / 2 := pDelta_le_half δ
  have h2δ : 0 < 2 + δ := by linarith
  have hα₀_half : α₀ ≤ 1 / 2 := by
    dsimp only [α₀]
    rw [inv_eq_one_div, div_le_div_iff₀ h2δ (by norm_num)]
    linarith
  have hmono : 1 - 2 * α₀ - p * α₀ * (3 - 3 * α₀) ≤ 1 - 2 * α - p * α * (3 - 3 * α) := by
    have hdiff : (1 - 2 * α - p * α * (3 - 3 * α)) - (1 - 2 * α₀ - p * α₀ * (3 - 3 * α₀)) =
        (α₀ - α) * (2 + 3 * p - 3 * p * (α + α₀)) := by ring
    have hsum1 : α + α₀ ≤ 1 := by linarith
    have hfac : 0 ≤ 2 + 3 * p - 3 * p * (α + α₀) := by nlinarith
    nlinarith
  refine le_trans ?_ hmono
  have hrew : 1 - 2 * α₀ - p * α₀ * (3 - 3 * α₀) =
      (δ * (2 + δ) - p * (3 + 3 * δ)) / (2 + δ) ^ 2 := by
    dsimp only [α₀]
    have hne : 2 + δ ≠ 0 := h2δ.ne'
    field_simp
    ring
  rw [hrew, etaDelta_eq]
  by_cases hle : δ ≤ 3 / 2
  · have hp_eq : p = δ / 3 := by dsimp only [p]; rw [pDelta_eq]; exact min_eq_left (by linarith)
    rw [hp_eq]
    refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos h2δ)]
    have h1 : δ ^ 2 ≤ 3 * (δ * (2 + δ) - δ / 3 * (3 + 3 * δ)) := by nlinarith
    nlinarith [sq_nonneg (2 + δ)]
  · have hp_eq : p = 1 / 2 := by dsimp only [p]; rw [pDelta_eq]; exact min_eq_right (by linarith)
    rw [hp_eq]
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 49) (sq_pos_of_pos h2δ)]
    nlinarith

/-! ### Helper Product-PMF Expectations for Coupling Analysis -/

/-- Expectation of a single-coordinate indicator under `llmVertexRand`. -/
private theorem sum_llmVertexRand_indicator_true_mem {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (S : Finset (Fin χ)) :
    ∑ z : Bool × Fin χ, (llmVertexRand χ hχ p hp0 hp1 z).toReal *
        (if z.1 = true ∧ z.2 ∈ S then (1 : ℝ) else 0) =
      p * (S.card : ℝ) / (χ : ℝ) := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero,
    Finset.sum_const_zero, add_zero]
  have h1 : ∀ c : Fin χ,
      (llmVertexRand χ hχ p hp0 hp1 (true, c)).toReal * (if c ∈ S then (1 : ℝ) else 0) =
        if c ∈ S then p / (χ : ℝ) else 0 := by
    intro c
    rw [llmVertexRand_toReal_true]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Expectation of a single-coordinate indicator under `llmRandLaw` for `(true, c ∈ S)`. -/
private theorem sum_llmRandLaw_indicator_true_mem {V : Type*} [Fintype V] [DecidableEq V]
    {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : V) (S : Finset (Fin χ)) :
    ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if (r v).1 = true ∧ (r v).2 ∈ S then (1 : ℝ) else 0) =
      p * (S.card : ℝ) / (χ : ℝ) := by
  classical
  rw [llmRandLaw_eq]
  rw [sum_pi_mul_eval (fun _ : V => llmVertexRand χ hχ p hp0 hp1) v
    (fun z : Bool × Fin χ => if z.1 = true ∧ z.2 ∈ S then (1 : ℝ) else 0)]
  exact sum_llmVertexRand_indicator_true_mem hχ hp0 hp1 S

/-- Expectation of a two-coordinate conjunction indicator on distinct vertices `u ≠ w` under
`llmRandLaw`. -/
private theorem sum_llmRandLaw_indicator_pair {V : Type*} [Fintype V] [DecidableEq V]
    {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u w : V} (huw : u ≠ w) (Su Sw : Finset (Fin χ)) :
    ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if ((r u).1 = true ∧ (r u).2 ∈ Su) ∧ ((r w).1 = true ∧ (r w).2 ∈ Sw)
          then (1 : ℝ) else 0) =
      (p * (Su.card : ℝ) / (χ : ℝ)) * (p * (Sw.card : ℝ) / (χ : ℝ)) := by
  classical
  set q := fun _ : V => llmVertexRand χ hχ p hp0 hp1
  have hsplit : llmRandLaw V χ hχ p hp0 hp1 =
      (q u).bind fun a => Cslib.Probability.PMF.pi (Function.update q u (PMF.pure a)) := by
    rw [llmRandLaw_eq]
    exact (pi_bind_update q u).symm
  rw [hsplit, sum_bind_mul]
  have hinner : ∀ a : Bool × Fin χ,
      ∑ r : V → Bool × Fin χ,
          (Cslib.Probability.PMF.pi (Function.update q u (PMF.pure a)) r).toReal *
            (if ((r u).1 = true ∧ (r u).2 ∈ Su) ∧ ((r w).1 = true ∧ (r w).2 ∈ Sw)
              then (1 : ℝ) else 0) =
        (if a.1 = true ∧ a.2 ∈ Su then (1 : ℝ) else 0) * (p * (Sw.card : ℝ) / (χ : ℝ)) := by
    intro a
    have hcongr : ∀ r : V → Bool × Fin χ,
        (Cslib.Probability.PMF.pi (Function.update q u (PMF.pure a)) r).toReal *
            (if ((r u).1 = true ∧ (r u).2 ∈ Su) ∧ ((r w).1 = true ∧ (r w).2 ∈ Sw)
              then (1 : ℝ) else 0) =
          (Cslib.Probability.PMF.pi (Function.update q u (PMF.pure a)) r).toReal *
            ((if a.1 = true ∧ a.2 ∈ Su then (1 : ℝ) else 0) *
              (if (r w).1 = true ∧ (r w).2 ∈ Sw then (1 : ℝ) else 0)) := by
      intro r
      by_cases hr : r ∈ (Cslib.Probability.PMF.pi (Function.update q u (PMF.pure a))).support
      · have hru : r u = a := by
          have := (mem_support_pi_iff _ _).mp hr u
          simpa [Function.update_self] using this
        rw [hru]
        by_cases h1 : a.1 = true ∧ a.2 ∈ Su <;>
          by_cases h2 : (r w).1 = true ∧ (r w).2 ∈ Sw <;> simp [h1, h2]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hr]
        simp
    simp_rw [hcongr]
    have hpull : ∑ r : V → Bool × Fin χ,
        (Cslib.Probability.PMF.pi (Function.update q u (PMF.pure a)) r).toReal *
          ((if a.1 = true ∧ a.2 ∈ Su then (1 : ℝ) else 0) *
            (if (r w).1 = true ∧ (r w).2 ∈ Sw then (1 : ℝ) else 0)) =
        (if a.1 = true ∧ a.2 ∈ Su then (1 : ℝ) else 0) *
          ∑ r : V → Bool × Fin χ,
            (Cslib.Probability.PMF.pi (Function.update q u (PMF.pure a)) r).toReal *
              (if (r w).1 = true ∧ (r w).2 ∈ Sw then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    congr 1
    rw [sum_pi_mul_eval (Function.update q u (PMF.pure a)) w
      (fun z : Bool × Fin χ => if z.1 = true ∧ z.2 ∈ Sw then (1 : ℝ) else 0)]
    rw [Function.update_of_ne huw.symm]
    exact sum_llmVertexRand_indicator_true_mem hχ hp0 hp1 Sw
  simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  exact sum_llmVertexRand_indicator_true_mem hχ hp0 hp1 Su

/-! ### Hamming Path Coupling for Lazy Local Metropolis (Feng–Hayes–Yin 2018) -/

/-- Auxiliary set `W_4` for two configurations `x, y` differing at `v₀` (`c₁ = x v₀`, `c₂ = y v₀`):
neighbors `w` of `v₀` having no other neighbor colored `c₁` or `c₂`. -/
private def w4Set {V : Type*} [Fintype V] [DecidableEq V] {χ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin χ) (v₀ : V) (c₁ c₂ : Fin χ) :
    Finset V :=
  (G.neighborFinset v₀).filter fun w =>
    ∀ z : V, G.Adj w z → z ≠ v₀ → x z ≠ c₁ ∧ x z ≠ c₂

/-- Conditional color-swap coupling map `Ψ` swapping `c₁` and `c₂` on proposals of `w ∈ W_4`. -/
private def couplingSwap {V : Type*} [Fintype V] [DecidableEq V] {χ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin χ) (v₀ : V) (c₁ c₂ : Fin χ)
    (r : V → Bool × Fin χ) : V → Bool × Fin χ :=
  fun w => if w ∈ w4Set G x v₀ c₁ c₂ then ((r w).1, Equiv.swap c₁ c₂ (r w).2) else r w

/-- `couplingSwap` preserves `llmRandLaw`. -/
private theorem map_couplingSwap_llmRandLaw {V : Type*} [Fintype V] [DecidableEq V]
    {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin χ) (v₀ : V) (c₁ c₂ : Fin χ) :
    (llmRandLaw V χ hχ p hp0 hp1).map (couplingSwap G x v₀ c₁ c₂) =
      llmRandLaw V χ hχ p hp0 hp1 := by
  classical
  ext r
  have hinvol : ∀ s, couplingSwap G x v₀ c₁ c₂ (couplingSwap G x v₀ c₁ c₂ s) = s := by
    intro s
    ext w
    · dsimp only [couplingSwap]; split_ifs <;> rfl
    · dsimp only [couplingSwap]; split_ifs <;> simp
  rw [PMF.map_apply, tsum_eq_single (couplingSwap G x v₀ c₁ c₂ r)]
  · rw [hinvol, ite_eq_left rfl, llmRandLaw_eq, pi_apply, pi_apply]
    refine Finset.prod_congr rfl fun w _ => ?_
    dsimp only [couplingSwap]
    split_ifs
    · exact llmVertexRand_apply_snd_irrel χ hχ p hp0 hp1 (r w).1 _ (r w).2
    · rfl
  · intro s hs
    rw [ite_eq_right]
    intro heq
    apply hs
    rw [← hinvol s, heq]

/-- Bad proposal set of size `≤ 2` for a neighbor `w ∈ W_4` when `v₀` proposes `c₀`. -/
private def badSetW4 {χ : ℕ} (c₁ c₂ c₀ : Fin χ) : Finset (Fin χ) :=
  if c₀ = c₁ then {c₁, c₂} else {c₁, c₀}

private theorem card_badSetW4_le {χ : ℕ} (c₁ c₂ c₀ : Fin χ) :
    (badSetW4 c₁ c₂ c₀).card ≤ 2 := by
  dsimp only [badSetW4]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)

/-- Key coupling lemma for the `w ∈ W_4` case at `v₀`: if `c ∉ badSetW4 c₁ c₂ c₀`, then `c ≠ c₀`,
`swap c₁ c₂ c ≠ c₀`, `c ≠ c₁`, and `swap c₁ c₂ c ≠ c₂`. -/
private theorem not_mem_badSetW4_props {χ : ℕ} {c₁ c₂ c₀ c : Fin χ}
    (hc : c ∉ badSetW4 c₁ c₂ c₀) :
    c ≠ c₀ ∧ Equiv.swap c₁ c₂ c ≠ c₀ ∧ c ≠ c₁ ∧ Equiv.swap c₁ c₂ c ≠ c₂ := by
  dsimp only [badSetW4] at hc
  by_cases h01 : c₀ = c₁
  · subst h01
    rw [ite_eq_left rfl] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    refine ⟨hc.1, ?_, hc.1, ?_⟩
    · intro h
      have := congrArg (Equiv.swap c₀ c₂) h
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hc.2 this
    · intro h
      have := congrArg (Equiv.swap c₀ c₂) h
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact hc.1 this
  · rw [ite_eq_right h01] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    refine ⟨hc.2, ?_, hc.1, ?_⟩
    · intro h
      by_cases h02 : c₀ = c₂
      · subst h02
        have := congrArg (Equiv.swap c₁ c₀) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact hc.1 this
      · have hfix : Equiv.swap c₁ c₂ c₀ = c₀ := Equiv.swap_apply_of_ne_of_ne h01 h02
        have := congrArg (Equiv.swap c₁ c₂) h
        rw [Equiv.swap_apply_self, hfix] at this
        exact hc.2 this
    · intro h
      have := congrArg (Equiv.swap c₁ c₂) h
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact hc.1 this

/-- Helper for agreement at a vertex `u ≠ v₀` with `cX u ∉ {c₁, c₂}` under `couplingSwap`. -/
private theorem accept_iff_of_not_mem_pair {V : Type*} [Fintype V] [DecidableEq V] {χ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → Fin χ} {v₀ : V}
    (hxy_ne : ∀ w, w ≠ v₀ → x w = y w) (u : V) (huv₀ : u ≠ v₀)
    (r : V → Bool × Fin χ) (hc1 : (r u).2 ≠ x v₀) (hc2 : (r u).2 ≠ y v₀) :
    vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u ↔
      vertexAccepts G y (fun w => (couplingSwap G x v₀ (x v₀) (y v₀) r w).1)
        (fun w => (couplingSwap G x v₀ (x v₀) (y v₀) r w).2) u := by
  set c₁ := x v₀
  set c₂ := y v₀
  set r' := couplingSwap G x v₀ c₁ c₂ r
  have ha_eq : ∀ w, (r' w).1 = (r w).1 := fun w => by
    dsimp only [r', couplingSwap]; split_ifs <;> rfl
  have hru' : (r' u).2 = (r u).2 := by
    dsimp only [r', couplingSwap]
    split_ifs
    · exact Equiv.swap_apply_of_ne_of_ne hc1 hc2
    · rfl
  have hxyu : x u = y u := hxy_ne u huv₀
  simp only [vertexAccepts_iff, ha_eq]
  refine and_congr Iff.rfl (forall_congr' fun z => imp_congr_right fun huz => ?_)
  by_cases hz : z = v₀
  · subst hz
    have hrv₀' : (r' z).2 = (r z).2 := by
      dsimp only [r', couplingSwap]
      have hnot : z ∉ w4Set G x z c₁ c₂ := by simp [w4Set]
      rw [ite_eq_right hnot]
    by_cases haz : (r z).1 = true
    · simp only [ite_eq_left haz, activeEdgePasses_iff, hrv₀', hru', hxyu]
      exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun _ => hc2.symm, fun _ => hc1.symm⟩)
    · simp only [ite_eq_right haz, boundaryEdgePasses_iff, hru']
      exact ⟨fun _ => hc2, fun _ => hc1⟩
  · have hxyz : x z = y z := hxy_ne z hz
    by_cases haz : (r z).1 = true
    · simp only [ite_eq_left haz, activeEdgePasses_iff, hru', hxyu, hxyz]
      by_cases hzw : z ∈ w4Set G x v₀ c₁ c₂
      · have hxune : x u ≠ c₁ ∧ x u ≠ c₂ := (Finset.mem_filter.mp hzw).2 u huz.symm huv₀
        have hrz' : (r' z).2 = Equiv.swap c₁ c₂ (r z).2 := by
          dsimp only [r', couplingSwap]; rw [ite_eq_left hzw]
        rw [hrz']
        have hswap_u : Equiv.swap c₁ c₂ (r u).2 = (r u).2 :=
          Equiv.swap_apply_of_ne_of_ne hc1 hc2
        have hswap_xu : Equiv.swap c₁ c₂ (y u) = y u := by
          rw [← hxyu]; exact Equiv.swap_apply_of_ne_of_ne hxune.1 hxune.2
        have h1 : (r z).2 ≠ (r u).2 ↔ Equiv.swap c₁ c₂ (r z).2 ≠ (r u).2 := by
          conv_rhs => rw [← hswap_u]
          exact (Equiv.swap c₁ c₂).injective.ne_iff.symm
        have h2 : (r z).2 ≠ y u ↔ Equiv.swap c₁ c₂ (r z).2 ≠ y u := by
          conv_rhs => rw [← hswap_xu]
          exact (Equiv.swap c₁ c₂).injective.ne_iff.symm
        rw [h1, h2]
      · have hrz' : (r' z).2 = (r z).2 := by
          dsimp only [r', couplingSwap]; rw [ite_eq_right hzw]
        rw [hrz']
    · simp only [ite_eq_right haz, boundaryEdgePasses_iff, hru', hxyz]

/-- Disagreement bound for a neighbor `u ∈ N(v₀)` under `couplingSwap`: at most one proposal
color can cause a disagreement, so the disagreement probability is `≤ p / χ`. -/
private theorem prob_disagree_neighbor_le {V : Type*} [Fintype V] [DecidableEq V]
    {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → Fin χ} {v₀ : V}
    (hxy_ne : ∀ w, w ≠ v₀ → x w = y w) {u : V} (hu : G.Adj v₀ u) :
    ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if lazyLocalMetropolisNext G x r u ≠
            lazyLocalMetropolisNext G y (couplingSwap G x v₀ (x v₀) (y v₀) r) u
          then (1 : ℝ) else 0) ≤
      p / (χ : ℝ) := by
  classical
  set c₁ := x v₀
  set c₂ := y v₀
  set r' := couplingSwap G x v₀ c₁ c₂
  have huv₀ : u ≠ v₀ := (G.ne_of_adj hu).symm
  have hxyu : x u = y u := hxy_ne u huv₀
  have ha_eq : ∀ r w, (r' r w).1 = (r w).1 := fun r w => by
    dsimp only [r', couplingSwap]; split_ifs <;> rfl
  suffices ∃ cbad : Fin χ, ∀ r : V → Bool × Fin χ,
      lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u →
      (r u).1 = true ∧ (r u).2 = cbad by
    obtain ⟨cbad, hcbad⟩ := this
    calc ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
            (if lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u
              then (1 : ℝ) else 0)
        ≤ ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
            (if (r u).1 = true ∧ (r u).2 ∈ ({cbad} : Finset (Fin χ)) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            obtain ⟨ha, hc⟩ := hcbad r h1
            exact h2 ⟨ha, Finset.mem_singleton.mpr hc⟩
          · norm_num
          · exact le_rfl
      _ = p * (({cbad} : Finset (Fin χ)).card : ℝ) / (χ : ℝ) :=
          sum_llmRandLaw_indicator_true_mem hχ hp0 hp1 u {cbad}
      _ = p / (χ : ℝ) := by simp
  have hau_of_dis : ∀ r : V → Bool × Fin χ,
      lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u → (r u).1 = true := by
    intro r hdis
    by_contra hfa
    have h1 : ¬ vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u :=
      fun h => hfa (vertexAccepts_iff.mp h).1
    have h2 : ¬ vertexAccepts G y (fun w => (r' r w).1) (fun w => (r' r w).2) u := fun h =>
      hfa (by simpa [ha_eq] using (vertexAccepts_iff.mp h).1)
    apply hdis
    rw [lazyLocalMetropolisNext_of_not_accept h1, lazyLocalMetropolisNext_of_not_accept h2, hxyu]
  by_cases huw : u ∈ w4Set G x v₀ c₁ c₂
  · refine ⟨c₂, fun r hdis => ⟨hau_of_dis r hdis, ?_⟩⟩
    by_contra hne2
    by_cases heq1 : (r u).2 = c₁
    · have h1 : ¬ vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u := by
        intro hacc
        have hpass := (vertexAccepts_iff.mp hacc).2 v₀ hu.symm
        by_cases hav₀ : (r v₀).1 = true
        · rw [ite_eq_left hav₀, activeEdgePasses_iff] at hpass
          exact hpass.2.2 heq1.symm
        · rw [ite_eq_right hav₀, boundaryEdgePasses_iff] at hpass
          exact hpass heq1
      have h2 : ¬ vertexAccepts G y (fun w => (r' r w).1) (fun w => (r' r w).2) u := by
        intro hacc
        have hpass := (vertexAccepts_iff.mp hacc).2 v₀ hu.symm
        have hru' : (r' r u).2 = c₂ := by simp [r', couplingSwap, huw, heq1]
        by_cases hav₀ : (r' r v₀).1 = true
        · rw [ite_eq_left hav₀, activeEdgePasses_iff] at hpass
          exact hpass.2.2 hru'.symm
        · rw [ite_eq_right hav₀, boundaryEdgePasses_iff] at hpass
          exact hpass hru'
      apply hdis
      rw [lazyLocalMetropolisNext_of_not_accept h1, lazyLocalMetropolisNext_of_not_accept h2, hxyu]
    · have hiff := accept_iff_of_not_mem_pair (G := G) hxy_ne u huv₀ r heq1 hne2
      have hru' : (r' r u).2 = (r u).2 := by
        simp [r', couplingSwap, huw, Equiv.swap_apply_of_ne_of_ne heq1 hne2]
      apply hdis
      by_cases hacc : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u
      · rw [lazyLocalMetropolisNext_of_accept hacc,
          lazyLocalMetropolisNext_of_accept (hiff.mp hacc), hru']
      · rw [lazyLocalMetropolisNext_of_not_accept hacc,
          lazyLocalMetropolisNext_of_not_accept (mt hiff.mpr hacc), hxyu]
  · have hex : ∃ z₀ : V, G.Adj u z₀ ∧ z₀ ≠ v₀ ∧ (x z₀ = c₁ ∨ x z₀ = c₂) := by
      simp only [w4Set, Finset.mem_filter, SimpleGraph.mem_neighborFinset, hu, true_and,
        not_forall, not_and_or, not_not] at huw
      obtain ⟨z₀, hz₀_adj, hz₀_ne, hcol⟩ := huw
      exact ⟨z₀, hz₀_adj, hz₀_ne, hcol⟩
    obtain ⟨z₀, hz₀_adj, hz₀_ne, hcol⟩ := hex
    have hblock : ∀ r : V → Bool × Fin χ, (r u).2 = x z₀ →
        lazyLocalMetropolisNext G x r u = lazyLocalMetropolisNext G y (r' r) u := by
      intro r hru_eq
      have h1 : ¬ vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u := by
        intro hacc
        have hpass := (vertexAccepts_iff.mp hacc).2 z₀ hz₀_adj
        by_cases haz : (r z₀).1 = true
        · rw [ite_eq_left haz, activeEdgePasses_iff] at hpass
          exact hpass.2.2 hru_eq.symm
        · rw [ite_eq_right haz, boundaryEdgePasses_iff] at hpass
          exact hpass hru_eq
      have h2 : ¬ vertexAccepts G y (fun w => (r' r w).1) (fun w => (r' r w).2) u := by
        intro hacc
        have hpass := (vertexAccepts_iff.mp hacc).2 z₀ hz₀_adj
        have hru' : (r' r u).2 = x z₀ := by simp [r', couplingSwap, huw, hru_eq]
        have hyz₀ : y z₀ = x z₀ := (hxy_ne z₀ hz₀_ne).symm
        by_cases haz : (r' r z₀).1 = true
        · rw [ite_eq_left haz, activeEdgePasses_iff] at hpass
          exact hpass.2.2 (by rw [hyz₀, hru'])
        · rw [ite_eq_right haz, boundaryEdgePasses_iff] at hpass
          exact hpass (by rw [hyz₀, hru'])
      rw [lazyLocalMetropolisNext_of_not_accept h1, lazyLocalMetropolisNext_of_not_accept h2, hxyu]
    rcases hcol with hz1 | hz2
    · refine ⟨c₂, fun r hdis => ⟨hau_of_dis r hdis, ?_⟩⟩
      by_contra hne2
      by_cases heq1 : (r u).2 = c₁
      · exact hdis (hblock r (by rw [heq1, hz1]))
      · have hiff := accept_iff_of_not_mem_pair (G := G) hxy_ne u huv₀ r heq1 hne2
        have hru' : (r' r u).2 = (r u).2 := by simp [r', couplingSwap, huw]
        apply hdis
        by_cases hacc : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u
        · rw [lazyLocalMetropolisNext_of_accept hacc,
            lazyLocalMetropolisNext_of_accept (hiff.mp hacc), hru']
        · rw [lazyLocalMetropolisNext_of_not_accept hacc,
            lazyLocalMetropolisNext_of_not_accept (mt hiff.mpr hacc), hxyu]
    · refine ⟨c₁, fun r hdis => ⟨hau_of_dis r hdis, ?_⟩⟩
      by_contra hne1
      by_cases heq2 : (r u).2 = c₂
      · exact hdis (hblock r (by rw [heq2, hz2]))
      · have hiff := accept_iff_of_not_mem_pair (G := G) hxy_ne u huv₀ r hne1 heq2
        have hru' : (r' r u).2 = (r u).2 := by simp [r', couplingSwap, huw]
        apply hdis
        by_cases hacc : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u
        · rw [lazyLocalMetropolisNext_of_accept hacc,
            lazyLocalMetropolisNext_of_accept (hiff.mp hacc), hru']
        · rw [lazyLocalMetropolisNext_of_not_accept hacc,
            lazyLocalMetropolisNext_of_not_accept (mt hiff.mpr hacc), hxyu]

/-- Disagreement bound for a non-neighbor `u ∉ {v₀} ∪ N(v₀)` under `couplingSwap`: can only occur
if `u` and some `w ∈ N(u) ∩ W_4` are both active and both propose in `{c₁, c₂}`. -/
private theorem prob_disagree_far_le {V : Type*} [Fintype V] [DecidableEq V]
    {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → Fin χ} {v₀ : V}
    (hxy_ne : ∀ w, w ≠ v₀ → x w = y w) {u : V} (huv₀ : u ≠ v₀) (hnadj : ¬ G.Adj v₀ u) :
    ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if lazyLocalMetropolisNext G x r u ≠
            lazyLocalMetropolisNext G y (couplingSwap G x v₀ (x v₀) (y v₀) r) u
          then (1 : ℝ) else 0) ≤
      ∑ _w ∈ (G.neighborFinset u).filter (fun w => w ∈ w4Set G x v₀ (x v₀) (y v₀)),
        4 * p ^ 2 / (χ : ℝ) ^ 2 := by
  classical
  set c₁ := x v₀
  set c₂ := y v₀
  set r' := couplingSwap G x v₀ c₁ c₂
  set pair : Finset (Fin χ) := {c₁, c₂}
  set S_w := (G.neighborFinset u).filter (fun w => w ∈ w4Set G x v₀ c₁ c₂)
  have hu_not_w4 : u ∉ w4Set G x v₀ c₁ c₂ := by simp [w4Set, hnadj]
  have hxyu : x u = y u := hxy_ne u huv₀
  have hneed : ∀ r : V → Bool × Fin χ,
      lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u →
      ∃ w ∈ S_w, ((r u).1 = true ∧ (r u).2 ∈ pair) ∧ ((r w).1 = true ∧ (r w).2 ∈ pair) := by
    intro r hdis
    have hau : (r u).1 = true := by
      by_contra hfa
      have h1 : ¬ vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u :=
        fun h => hfa (vertexAccepts_iff.mp h).1
      have h2 : ¬ vertexAccepts G y (fun w => (r' r w).1) (fun w => (r' r w).2) u := by
        intro h; apply hfa; simpa [r', couplingSwap, hu_not_w4] using (vertexAccepts_iff.mp h).1
      apply hdis
      rw [lazyLocalMetropolisNext_of_not_accept h1, lazyLocalMetropolisNext_of_not_accept h2, hxyu]
    have hru' : (r' r u).2 = (r u).2 := by simp [r', couplingSwap, hu_not_w4]
    have hru_pair : (r u).2 ∈ pair := by
      by_contra hnot
      simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hiff := accept_iff_of_not_mem_pair (G := G) hxy_ne u huv₀ r hnot.1 hnot.2
      apply hdis
      by_cases hacc : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u
      · rw [lazyLocalMetropolisNext_of_accept hacc,
          lazyLocalMetropolisNext_of_accept (hiff.mp hacc), hru']
      · rw [lazyLocalMetropolisNext_of_not_accept hacc,
          lazyLocalMetropolisNext_of_not_accept (mt hiff.mpr hacc), hxyu]
    by_contra hnone
    have hiff : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u ↔
        vertexAccepts G y (fun w => (r' r w).1) (fun w => (r' r w).2) u := by
      have ha_eq : ∀ w, (r' r w).1 = (r w).1 := fun w => by
        dsimp only [r', couplingSwap]; split_ifs <;> rfl
      simp only [vertexAccepts_iff, ha_eq]
      refine and_congr Iff.rfl (forall_congr' fun w => imp_congr_right fun huw => ?_)
      have hwv₀ : w ≠ v₀ := fun heq => hnadj (heq ▸ huw.symm)
      have hxyw : x w = y w := hxy_ne w hwv₀
      by_cases haw : (r w).1 = true
      · simp only [ite_eq_left haw, activeEdgePasses_iff, hru', hxyu, hxyw]
        by_cases hww4 : w ∈ w4Set G x v₀ c₁ c₂
        · have hwS : w ∈ S_w :=
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huw, hww4⟩
          have hrw_not : (r w).2 ∉ pair := fun hmem =>
            hnone ⟨w, hwS, ⟨hau, hru_pair⟩, ⟨haw, hmem⟩⟩
          simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hrw_not
          have hrw' : (r' r w).2 = (r w).2 := by
            simp [r', couplingSwap, hww4, Equiv.swap_apply_of_ne_of_ne hrw_not.1 hrw_not.2]
          rw [hrw']
        · have hrw' : (r' r w).2 = (r w).2 := by simp [r', couplingSwap, hww4]
          rw [hrw']
      · simp only [ite_eq_right haw, boundaryEdgePasses_iff, hru', hxyw]
    apply hdis
    by_cases hacc : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u
    · rw [lazyLocalMetropolisNext_of_accept hacc,
        lazyLocalMetropolisNext_of_accept (hiff.mp hacc), hru']
    · rw [lazyLocalMetropolisNext_of_not_accept hacc,
        lazyLocalMetropolisNext_of_not_accept (mt hiff.mpr hacc), hxyu]
  calc ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
          (if lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u
            then (1 : ℝ) else 0)
      ≤ ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
          ∑ w ∈ S_w, (if ((r u).1 = true ∧ (r u).2 ∈ pair) ∧
              ((r w).1 = true ∧ (r w).2 ∈ pair) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with h1
        · obtain ⟨w, hwS, hcond⟩ := hneed r h1
          have hge : (if ((r u).1 = true ∧ (r u).2 ∈ pair) ∧
              ((r w).1 = true ∧ (r w).2 ∈ pair) then (1 : ℝ) else 0) ≤
              ∑ w' ∈ S_w, (if ((r u).1 = true ∧ (r u).2 ∈ pair) ∧
                ((r w').1 = true ∧ (r w').2 ∈ pair) then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun w' => if ((r u).1 = true ∧ (r u).2 ∈ pair) ∧
                ((r w').1 = true ∧ (r w').2 ∈ pair) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hwS
          rwa [ite_eq_left hcond] at hge
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ w ∈ S_w, ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
          (if ((r u).1 = true ∧ (r u).2 ∈ pair) ∧
            ((r w).1 = true ∧ (r w).2 ∈ pair) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ w ∈ S_w, 4 * p ^ 2 / (χ : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun w hwS => ?_
        have huw : u ≠ w := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_filter.mp hwS).1)
        rw [sum_llmRandLaw_indicator_pair hχ hp0 hp1 huw pair pair]
        have hcard : (pair.card : ℝ) ≤ 2 := by
          exact_mod_cast (Finset.card_insert_le c₁ ({c₂} : Finset (Fin χ))).trans (by simp)
        have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
        have hstep : p * (pair.card : ℝ) / (χ : ℝ) ≤ 2 * p / (χ : ℝ) := by
          rw [div_le_div_iff_of_pos_right hχpos]; nlinarith
        have hnonneg : 0 ≤ p * (pair.card : ℝ) / (χ : ℝ) := by positivity
        calc (p * (pair.card : ℝ) / (χ : ℝ)) * (p * (pair.card : ℝ) / (χ : ℝ))
            ≤ (2 * p / (χ : ℝ)) * (2 * p / (χ : ℝ)) :=
              mul_le_mul hstep hstep hnonneg (by positivity)
          _ = 4 * p ^ 2 / (χ : ℝ) ^ 2 := by ring

/-- Disagreement bound at the differing vertex `v₀` under `couplingSwap`. -/
private theorem prob_disagree_center_le {V : Type*} [Fintype V] [DecidableEq V]
    {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V → Fin χ} {v₀ : V}
    (hxy_ne : ∀ w, w ≠ v₀ → x w = y w)
    (h3pα : 3 * p * (G.maxDegree : ℝ) / (χ : ℝ) ≤ 1) :
    ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if lazyLocalMetropolisNext G x r v₀ ≠
            lazyLocalMetropolisNext G y (couplingSwap G x v₀ (x v₀) (y v₀) r) v₀
          then (1 : ℝ) else 0) ≤
      1 - p * (1 - (G.maxDegree : ℝ) / (χ : ℝ)) +
        p ^ 2 * (1 - (G.maxDegree : ℝ) / (χ : ℝ)) *
          (2 * ((w4Set G x v₀ (x v₀) (y v₀)).card : ℝ) +
            3 * (((G.neighborFinset v₀) \ w4Set G x v₀ (x v₀) (y v₀)).card : ℝ)) / (χ : ℝ) := by
  classical
  set c₁ := x v₀
  set c₂ := y v₀
  set r' := couplingSwap G x v₀ c₁ c₂
  set W4 := w4Set G x v₀ c₁ c₂
  set N0 := G.neighborFinset v₀
  set q := fun _ : V => llmVertexRand χ hχ p hp0 hp1
  set B_err : ℝ := (2 * (W4.card : ℝ) + 3 * ((N0 \ W4).card : ℝ)) * (p / (χ : ℝ))
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hW4_sub : W4 ⊆ N0 := Finset.filter_subset _ _
  have hcard_sum : (W4.card : ℝ) + ((N0 \ W4).card : ℝ) = (G.degree v₀ : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card hW4_sub
    have hdeg : N0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
    exact_mod_cast (by omega : W4.card + (N0 \ W4).card = G.degree v₀)
  have hB_le_one : B_err ≤ 1 := by
    have hdeg : (G.degree v₀ : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v₀
    have h23 : 2 * (W4.card : ℝ) + 3 * ((N0 \ W4).card : ℝ) ≤ 3 * (G.maxDegree : ℝ) := by
      nlinarith
    calc B_err = (2 * (W4.card : ℝ) + 3 * ((N0 \ W4).card : ℝ)) * (p / (χ : ℝ)) := rfl
      _ ≤ (3 * (G.maxDegree : ℝ)) * (p / (χ : ℝ)) :=
          mul_le_mul_of_nonneg_right h23 (by positivity)
      _ = 3 * p * (G.maxDegree : ℝ) / (χ : ℝ) := by ring
      _ ≤ 1 := h3pα
  have hsplit : llmRandLaw V χ hχ p hp0 hp1 =
      (q v₀).bind fun z => Cslib.Probability.PMF.pi (Function.update q v₀ (PMF.pure z)) := by
    rw [llmRandLaw_eq]
    exact (pi_bind_update q v₀).symm
  rw [hsplit, sum_bind_mul]
  have hcond : ∀ z : Bool × Fin χ,
      ∑ r : V → Bool × Fin χ,
          (Cslib.Probability.PMF.pi (Function.update q v₀ (PMF.pure z)) r).toReal *
            (if lazyLocalMetropolisNext G x r v₀ ≠ lazyLocalMetropolisNext G y (r' r) v₀
              then (1 : ℝ) else 0) ≤
        if z.1 = true ∧ z.2 ∈ G.allowedColors x v₀ then B_err else 1 := by
    intro z
    set μz := Cslib.Probability.PMF.pi (Function.update q v₀ (PMF.pure z))
    by_cases hgood : z.1 = true ∧ z.2 ∈ G.allowedColors x v₀
    · rw [ite_eq_left hgood]
      obtain ⟨hz1, hz_allow⟩ := hgood
      have hbad_exists : ∀ r ∈ μz.support,
          lazyLocalMetropolisNext G x r v₀ ≠ lazyLocalMetropolisNext G y (r' r) v₀ →
          ∃ w ∈ N0, (r w).1 = true ∧
            (r w).2 ∈ (if w ∈ W4 then badSetW4 c₁ c₂ z.2
              else ({z.2, c₁, c₂} : Finset (Fin χ))) := by
        intro r hr hdis
        have hrv₀ : r v₀ = z := by
          have := (mem_support_pi_iff _ _).mp hr v₀
          simpa [Function.update_self] using this
        have hrv₀' : r' r v₀ = z := by
          simp [r', couplingSwap, w4Set, hrv₀]
        by_contra hnone
        push Not at hnone
        have hallow := (SimpleGraph.mem_allowedColors G).mp hz_allow
        have haccX : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) v₀ := by
          rw [vertexAccepts_iff]
          refine ⟨by rw [hrv₀, hz1], fun w hvw => ?_⟩
          have hwN0 : w ∈ N0 := (SimpleGraph.mem_neighborFinset G _ _).mpr hvw
          by_cases haw : (r w).1 = true
          · rw [ite_eq_left haw]
            have hnot_bad := hnone w hwN0 haw
            by_cases hww4 : w ∈ W4
            · rw [ite_eq_left hww4] at hnot_bad
              obtain ⟨hc_ne_z, _, hc_ne_c1, _⟩ := not_mem_badSetW4_props hnot_bad
              rw [activeEdgePasses_iff, hrv₀]
              exact ⟨hc_ne_z, hc_ne_c1, hallow w hvw⟩
            · rw [ite_eq_right hww4] at hnot_bad
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_bad
              rw [activeEdgePasses_iff, hrv₀]
              exact ⟨hnot_bad.1, hnot_bad.2.1, hallow w hvw⟩
          · rw [ite_eq_right haw, boundaryEdgePasses_iff, hrv₀]
            exact (hallow w hvw).symm
        have haccY : vertexAccepts G y (fun w => (r' r w).1) (fun w => (r' r w).2) v₀ := by
          rw [vertexAccepts_iff]
          refine ⟨by rw [hrv₀', hz1], fun w hvw => ?_⟩
          have hwN0 : w ∈ N0 := (SimpleGraph.mem_neighborFinset G _ _).mpr hvw
          have hxyw : x w = y w := hxy_ne w (G.ne_of_adj hvw).symm
          have haw_eq : (r' r w).1 = (r w).1 := by
            dsimp only [r', couplingSwap]; split_ifs <;> rfl
          rw [haw_eq]
          by_cases haw : (r w).1 = true
          · rw [ite_eq_left haw]
            have hnot_bad := hnone w hwN0 haw
            by_cases hww4 : w ∈ W4
            · rw [ite_eq_left hww4] at hnot_bad
              obtain ⟨_, hsw_ne_z, _, hsw_ne_c2⟩ := not_mem_badSetW4_props hnot_bad
              have hrw' : (r' r w).2 = Equiv.swap c₁ c₂ (r w).2 := by
                dsimp only [r', couplingSwap]
                rw [ite_eq_left hww4]
              rw [activeEdgePasses_iff, hrv₀', hrw', ← hxyw]
              exact ⟨hsw_ne_z, hsw_ne_c2, hallow w hvw⟩
            · rw [ite_eq_right hww4] at hnot_bad
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_bad
              have hrw' : (r' r w).2 = (r w).2 := by
                dsimp only [r', couplingSwap]
                rw [ite_eq_right hww4]
              rw [activeEdgePasses_iff, hrv₀', hrw', ← hxyw]
              exact ⟨hnot_bad.1, hnot_bad.2.2, hallow w hvw⟩
          · rw [ite_eq_right haw, boundaryEdgePasses_iff, hrv₀', ← hxyw]
            exact (hallow w hvw).symm
        apply hdis
        rw [lazyLocalMetropolisNext_of_accept haccX, lazyLocalMetropolisNext_of_accept haccY,
          hrv₀, hrv₀']
      set badF : V → Finset (Fin χ) :=
        fun w => if w ∈ W4 then badSetW4 c₁ c₂ z.2 else ({z.2, c₁, c₂} : Finset (Fin χ))
      calc ∑ r : V → Bool × Fin χ, (μz r).toReal *
              (if lazyLocalMetropolisNext G x r v₀ ≠ lazyLocalMetropolisNext G y (r' r) v₀
                then (1 : ℝ) else 0)
          ≤ ∑ r : V → Bool × Fin χ, (μz r).toReal *
              ∑ w ∈ N0, (if (r w).1 = true ∧ (r w).2 ∈ badF w then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hr : r ∈ μz.support
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              split_ifs with h1
              · obtain ⟨w, hwN0, hcond⟩ := hbad_exists r hr h1
                have hge := Finset.single_le_sum
                  (f := fun w' => if (r w').1 = true ∧ (r w').2 ∈ badF w' then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hwN0
                rwa [ite_eq_left hcond] at hge
              · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hr]; simp
        _ = ∑ w ∈ N0, ∑ r : V → Bool × Fin χ, (μz r).toReal *
              (if (r w).1 = true ∧ (r w).2 ∈ badF w then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ w ∈ N0, (if w ∈ W4 then (2 : ℝ) else 3) * (p / (χ : ℝ)) := by
            refine Finset.sum_le_sum fun w hwN0 => ?_
            have hwv₀ : w ≠ v₀ :=
              (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hwN0)).symm
            rw [sum_pi_mul_eval (Function.update q v₀ (PMF.pure z)) w
              (fun a : Bool × Fin χ => if a.1 = true ∧ a.2 ∈ badF w then (1 : ℝ) else 0)]
            rw [Function.update_of_ne hwv₀]
            rw [sum_llmVertexRand_indicator_true_mem hχ hp0 hp1 (badF w)]
            have hcard : ((badF w).card : ℝ) ≤ if w ∈ W4 then (2 : ℝ) else 3 := by
              dsimp only [badF]
              split_ifs
              · exact_mod_cast card_badSetW4_le c₁ c₂ z.2
              · exact_mod_cast (Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
            calc p * ((badF w).card : ℝ) / (χ : ℝ)
                = ((badF w).card : ℝ) * (p / (χ : ℝ)) := by ring
              _ ≤ (if w ∈ W4 then (2 : ℝ) else 3) * (p / (χ : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = B_err := by
            rw [← Finset.sum_mul, ← Finset.sum_sdiff hW4_sub]
            have hsum1 : ∑ w ∈ W4, (if w ∈ W4 then (2 : ℝ) else 3) = 2 * (W4.card : ℝ) := by
              rw [Finset.sum_congr rfl fun w hw => ite_eq_left hw, Finset.sum_const, nsmul_eq_mul]
              ring
            have hsum2 : ∑ w ∈ N0 \ W4, (if w ∈ W4 then (2 : ℝ) else 3) =
                3 * ((N0 \ W4).card : ℝ) := by
              rw [Finset.sum_congr rfl fun w hw => ite_eq_right (Finset.mem_sdiff.mp hw).2,
                Finset.sum_const, nsmul_eq_mul]
              ring
            rw [hsum1, hsum2, add_comm]
    · rw [ite_eq_right hgood]
      calc ∑ r : V → Bool × Fin χ, (μz r).toReal *
              (if lazyLocalMetropolisNext G x r v₀ ≠ lazyLocalMetropolisNext G y (r' r) v₀
                then (1 : ℝ) else 0)
          ≤ ∑ r : V → Bool × Fin χ, (μz r).toReal * 1 :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
        _ = 1 := by simp [sum_toReal]
  set q_good : ℝ := p * ((G.allowedColors x v₀).card : ℝ) / (χ : ℝ)
  have hsum_good : ∑ z : Bool × Fin χ, (q v₀ z).toReal *
      (if z.1 = true ∧ z.2 ∈ G.allowedColors x v₀ then (1 : ℝ) else 0) = q_good :=
    sum_llmVertexRand_indicator_true_mem hχ hp0 hp1 (G.allowedColors x v₀)
  have hq_ge : p * (1 - (G.maxDegree : ℝ) / (χ : ℝ)) ≤ q_good := by
    have hallow := G.sub_maxDegree_le_card_allowedColors x v₀
    have hcard_ge : (χ : ℝ) - (G.maxDegree : ℝ) ≤ ((G.allowedColors x v₀).card : ℝ) := by
      by_cases hle : G.maxDegree ≤ χ
      · have h1 : ((χ - G.maxDegree : ℕ) : ℝ) ≤ ((G.allowedColors x v₀).card : ℝ) := by
          exact_mod_cast hallow
        rwa [Nat.cast_sub hle] at h1
      · push Not at hle
        have : (χ : ℝ) - (G.maxDegree : ℝ) ≤ 0 := by
          have : (χ : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hle
          linarith
        linarith [Nat.cast_nonneg (α := ℝ) (G.allowedColors x v₀).card]
    dsimp only [q_good]
    calc p * (1 - (G.maxDegree : ℝ) / (χ : ℝ))
        = p * ((χ : ℝ) - (G.maxDegree : ℝ)) / (χ : ℝ) := by
            have hχne : (χ : ℝ) ≠ 0 := hχpos.ne'
            field_simp
      _ ≤ p * ((G.allowedColors x v₀).card : ℝ) / (χ : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_ge hp0) hχpos.le
  calc ∑ z : Bool × Fin χ, (q v₀ z).toReal *
          ∑ r : V → Bool × Fin χ,
            (Cslib.Probability.PMF.pi (Function.update q v₀ (PMF.pure z)) r).toReal *
              (if lazyLocalMetropolisNext G x r v₀ ≠ lazyLocalMetropolisNext G y (r' r) v₀
                then (1 : ℝ) else 0)
      ≤ ∑ z : Bool × Fin χ, (q v₀ z).toReal *
          (if z.1 = true ∧ z.2 ∈ G.allowedColors x v₀ then B_err else 1) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcond z) ENNReal.toReal_nonneg
    _ = 1 - q_good * (1 - B_err) := by
        have hrew : ∀ z : Bool × Fin χ,
            (q v₀ z).toReal * (if z.1 = true ∧ z.2 ∈ G.allowedColors x v₀ then B_err else 1) =
              (q v₀ z).toReal - (1 - B_err) *
                ((q v₀ z).toReal *
                  (if z.1 = true ∧ z.2 ∈ G.allowedColors x v₀ then (1 : ℝ) else 0)) := by
          intro z; split_ifs <;> ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal, hsum_good]
        ring
    _ ≤ 1 - p * (1 - (G.maxDegree : ℝ) / (χ : ℝ)) * (1 - B_err) := by
        have h1B : 0 ≤ 1 - B_err := by linarith
        nlinarith
    _ = 1 - p * (1 - (G.maxDegree : ℝ) / (χ : ℝ)) +
          p ^ 2 * (1 - (G.maxDegree : ℝ) / (χ : ℝ)) *
            (2 * (W4.card : ℝ) + 3 * ((N0 \ W4).card : ℝ)) / (χ : ℝ) := by
        dsimp only [B_err]; ring

/-- **One-step Hamming path coupling contraction** for the Lazy Local Metropolis chain on all of
`Ω_χ = V → Fin χ` (proper or improper configurations) whenever `χ ≥ (2 + δ) Δ`. -/
private theorem exists_coupling_lazyLocalMetropolis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} (hχ : 0 < χ) {δ : ℝ} (hδ : 0 < δ)
    (hχ_ge : (2 + δ) * (G.maxDegree : ℝ) ≤ (χ : ℝ))
    {x y : V → Fin χ} (hxy : hammingDist x y = 1) :
    ∃ ω : PMF ((V → Fin χ) × (V → Fin χ)),
      ω.map Prod.fst =
        (lazyLocalMetropolisChain G χ hχ (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)).step x ∧
      ω.map Prod.snd =
        (lazyLocalMetropolisChain G χ hχ (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)).step y ∧
      ∑ pair, (ω pair).toReal * (hammingDist pair.1 pair.2 : ℝ) ≤
        (1 - pDelta δ * etaDelta δ) * (hammingDist x y : ℝ) := by
  classical
  set p := pDelta δ
  have hp0 : 0 ≤ p := pDelta_nonneg hδ
  have hp1 : p ≤ 1 := pDelta_le_one δ
  have hp_half : p ≤ 1 / 2 := pDelta_le_half δ
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  set α : ℝ := (G.maxDegree : ℝ) / (χ : ℝ)
  have hα0 : 0 ≤ α := by positivity
  have hα_le : α ≤ (2 + δ)⁻¹ := by
    rw [div_le_iff₀ hχpos, inv_eq_one_div, one_div_mul_eq_div,
      le_div_iff₀ (by linarith : (0 : ℝ) < 2 + δ)]
    linarith
  have hα_half : α ≤ 1 / 2 := hα_le.trans (by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 + δ) (by norm_num)]
    linarith)
  have h3pα : 3 * p * (G.maxDegree : ℝ) / (χ : ℝ) ≤ 1 := by
    have : 3 * p * (G.maxDegree : ℝ) / (χ : ℝ) = 3 * p * α := by dsimp only [α]; ring
    rw [this]; nlinarith
  obtain ⟨v₀, _, hxy_ne⟩ := hammingDist_eq_one_iff.mp hxy
  set c₁ := x v₀
  set c₂ := y v₀
  set r' := couplingSwap G x v₀ c₁ c₂
  set W4 := w4Set G x v₀ c₁ c₂
  set N0 := G.neighborFinset v₀
  refine ⟨(llmRandLaw V χ hχ p hp0 hp1).map fun r =>
      (lazyLocalMetropolisNext G x r, lazyLocalMetropolisNext G y (r' r)), ?_, ?_, ?_⟩
  · rw [lazyLocalMetropolisChain_step_eq, PMF.map_comp]; rfl
  · rw [lazyLocalMetropolisChain_step_eq, PMF.map_comp]
    rw [show (Prod.snd ∘ fun r =>
          (lazyLocalMetropolisNext G x r, lazyLocalMetropolisNext G y (r' r))) =
        lazyLocalMetropolisNext G y ∘ r' from rfl,
      ← PMF.map_comp, map_couplingSwap_llmRandLaw]
  · rw [sum_map_mul, hxy, Nat.cast_one, mul_one]
    have hhd_expand : ∀ r : V → Bool × Fin χ,
        (hammingDist (lazyLocalMetropolisNext G x r) (lazyLocalMetropolisNext G y (r' r)) : ℝ) =
          ∑ u : V, if lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u
            then (1 : ℝ) else 0 := by
      intro r
      simp only [hammingDist, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [hhd_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    set Far : Finset V := Finset.univ.filter fun u => u ≠ v₀ ∧ ¬ G.Adj v₀ u
    have hpart : ∀ f : V → ℝ, ∑ u : V, f u = f v₀ + ∑ u ∈ N0, f u + ∑ u ∈ Far, f u := by
      intro f
      have hdisj1 : Disjoint ({v₀} : Finset V) N0 := by
        simp [N0, Finset.disjoint_singleton_left]
      have hdisj2 : Disjoint ({v₀} ∪ N0) Far := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Far, Finset.mem_filter, Finset.mem_univ, true_and] at hu2
        simp only [Finset.mem_union, Finset.mem_singleton, N0,
          SimpleGraph.mem_neighborFinset] at hu1
        rcases hu1 with rfl | hadj
        · exact hu2.1 rfl
        · exact hu2.2 hadj
      have hunion : ({v₀} ∪ N0) ∪ Far = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_singleton, N0, SimpleGraph.mem_neighborFinset,
          Far, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        tauto
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    rw [hpart]
    have hcenter := prob_disagree_center_le hχ hp0 hp1 hxy_ne h3pα
    have hnbr : ∑ u ∈ N0, ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u
          then (1 : ℝ) else 0) ≤ p * α := by
      calc _ ≤ ∑ _u ∈ N0, (p / (χ : ℝ)) := Finset.sum_le_sum fun u hu =>
              prob_disagree_neighbor_le hχ hp0 hp1 hxy_ne
                ((SimpleGraph.mem_neighborFinset G _ _).mp hu)
        _ = (N0.card : ℝ) * (p / (χ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (G.maxDegree : ℝ) * (p / (χ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [G.card_neighborFinset_eq_degree v₀]
            exact_mod_cast G.degree_le_maxDegree v₀
        _ = p * α := by dsimp only [α]; ring
    have hfar : ∑ u ∈ Far, ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if lazyLocalMetropolisNext G x r u ≠ lazyLocalMetropolisNext G y (r' r) u
          then (1 : ℝ) else 0) ≤
        (W4.card : ℝ) * (4 * p ^ 2 * α / (χ : ℝ)) := by
      calc _ ≤ ∑ u ∈ Far, ∑ w ∈ (G.neighborFinset u).filter (fun w => w ∈ W4),
              4 * p ^ 2 / (χ : ℝ) ^ 2 := Finset.sum_le_sum fun u hu => by
              have hmem := (Finset.mem_filter.mp hu).2
              exact prob_disagree_far_le hχ hp0 hp1 hxy_ne hmem.1 hmem.2
        _ = ∑ u ∈ Far, ∑ w ∈ W4,
              if G.Adj u w then 4 * p ^ 2 / (χ : ℝ) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have heq : (G.neighborFinset u).filter (fun w => w ∈ W4) =
                W4.filter (fun w => G.Adj u w) := by
              ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
            rw [heq, Finset.sum_filter]
        _ = ∑ w ∈ W4, ∑ u ∈ Far,
              if G.Adj u w then 4 * p ^ 2 / (χ : ℝ) ^ 2 else 0 := Finset.sum_comm
        _ ≤ ∑ _w ∈ W4, (4 * p ^ 2 * α / (χ : ℝ)) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hsub : Far.filter (fun u => G.Adj u w) ⊆ G.neighborFinset w := by
              intro u hu
              exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hu).2.symm
            have hcard_le : ((Far.filter (fun u => G.Adj u w)).card : ℝ) ≤ (G.maxDegree : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans
                ((G.card_neighborFinset_eq_degree w).le.trans (G.degree_le_maxDegree w))
            calc ((Far.filter (fun u => G.Adj u w)).card : ℝ) * (4 * p ^ 2 / (χ : ℝ) ^ 2)
                ≤ (G.maxDegree : ℝ) * (4 * p ^ 2 / (χ : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = 4 * p ^ 2 * α / (χ : ℝ) := by dsimp only [α]; ring
        _ = (W4.card : ℝ) * (4 * p ^ 2 * α / (χ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    set M : ℝ := max (2 + 2 * α) (3 - 3 * α)
    have hW4_sub : W4 ⊆ N0 := Finset.filter_subset _ _
    have hcard_deg : (W4.card : ℝ) + ((N0 \ W4).card : ℝ) ≤ (G.maxDegree : ℝ) := by
      have h1 : W4.card + (N0 \ W4).card = G.degree v₀ := by
        rw [← G.card_neighborFinset_eq_degree v₀, add_comm]
        exact Finset.card_sdiff_add_card_eq_card hW4_sub
      exact_mod_cast h1.le.trans (G.degree_le_maxDegree v₀)
    have hcomb : p ^ 2 * (1 - α) * (2 * (W4.card : ℝ) + 3 * ((N0 \ W4).card : ℝ)) / (χ : ℝ) +
          (W4.card : ℝ) * (4 * p ^ 2 * α / (χ : ℝ)) ≤ p ^ 2 * α * M := by
      have hrew : p ^ 2 * (1 - α) * (2 * (W4.card : ℝ) + 3 * ((N0 \ W4).card : ℝ)) / (χ : ℝ) +
          (W4.card : ℝ) * (4 * p ^ 2 * α / (χ : ℝ)) =
          (p ^ 2 / (χ : ℝ)) * ((2 + 2 * α) * (W4.card : ℝ) +
            (3 - 3 * α) * ((N0 \ W4).card : ℝ)) := by ring
      rw [hrew]
      have hM1 : 2 + 2 * α ≤ M := le_max_left _ _
      have hM2 : 3 - 3 * α ≤ M := le_max_right _ _
      have hM0 : 0 ≤ M := by linarith
      have hinner : (2 + 2 * α) * (W4.card : ℝ) + (3 - 3 * α) * ((N0 \ W4).card : ℝ) ≤
          M * (G.maxDegree : ℝ) := by
        have h1 : (2 + 2 * α) * (W4.card : ℝ) ≤ M * (W4.card : ℝ) :=
          mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg _)
        have h2 : (3 - 3 * α) * ((N0 \ W4).card : ℝ) ≤ M * ((N0 \ W4).card : ℝ) :=
          mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg _)
        nlinarith
      calc (p ^ 2 / (χ : ℝ)) * ((2 + 2 * α) * (W4.card : ℝ) +
              (3 - 3 * α) * ((N0 \ W4).card : ℝ))
          ≤ (p ^ 2 / (χ : ℝ)) * (M * (G.maxDegree : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = p ^ 2 * α * M := by dsimp only [α]; ring
    have heta_le : etaDelta δ ≤ 1 - 2 * α - p * α * M := by
      dsimp only [M]
      rcases max_cases (2 + 2 * α) (3 - 3 * α) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; exact etaDelta_le_branch_one hδ hα0 hα_le
      · rw [hmax]; exact etaDelta_le_branch_two hδ hα0 hα_le
    have hfinal : 1 - p * (1 - α) + p * α + p ^ 2 * α * M ≤ 1 - p * etaDelta δ := by
      nlinarith
    have hcenter' : ∑ r : V → Bool × Fin χ, (llmRandLaw V χ hχ p hp0 hp1 r).toReal *
        (if lazyLocalMetropolisNext G x r v₀ ≠ lazyLocalMetropolisNext G y (r' r) v₀
          then (1 : ℝ) else 0) ≤
        1 - p * (1 - α) +
          p ^ 2 * (1 - α) * (2 * (W4.card : ℝ) + 3 * ((N0 \ W4).card : ℝ)) / (χ : ℝ) := hcenter
    linarith

/-! ### Fact 3.1: Distributed Coloring Sampler (Feng–Hayes–Yin 2018) -/

/-- **Fact 3.1 (`fact:distributed-coloring-sampler`; Feng–Hayes–Yin 2018)**:
For every `δ > 0`, with explicit constant `C_δ = samplerConst δ > 0`, whenever
`χ ≥ (2 + δ) Δ` and `0 < ζ < 1`, running the Lazy Local Metropolis chain from ANY initial
coloring `x₀ : V → Fin χ` (not necessarily proper) for `t ≥ C_δ (ln n + ln(1 / ζ))` rounds
yields a coloring distribution `ν` satisfying:
1. `dist ν π_χ ≤ ζ` (total-variation distance to the uniform proper `χ`-coloring measure), and
2. `P_ν[X is improper] ≤ ζ`. -/
theorem distributed_coloring_sampler {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} {δ ζ : ℝ}
    (hδ : 0 < δ) (hχ : 0 < χ) (hχ_ge : (2 + δ) * (G.maxDegree : ℝ) ≤ (χ : ℝ))
    (hζ0 : 0 < ζ) (_hζ1 : ζ < 1) {t : ℕ}
    (ht : samplerConst δ * (Real.log (Fintype.card V : ℝ) + Real.log (1 / ζ)) ≤ (t : ℝ))
    (x₀ : V → Fin χ) :
    have hχ_gt : G.maxDegree < χ := by
      by_cases hd : G.maxDegree = 0
      · omega
      · have hd_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
        have : (G.maxDegree : ℝ) < (χ : ℝ) := by nlinarith
        exact_mod_cast this
    let P := lazyLocalMetropolisChain G χ hχ (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)
    let ν := (P ^ t) x₀
    let π := uniformProperColoring G χ hχ_gt
    dist ν π ≤ ζ ∧
      (ν.toOuterMeasure {x : V → Fin χ | ¬ G.IsProperColoring x}).toReal ≤ ζ := by
  intro hχ_gt P ν π
  have hstat : P.IsStationary π :=
    isStationary_lazyLocalMetropolis G χ hχ_gt (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)
  have hκ0 : 0 ≤ 1 - pDelta δ * etaDelta δ := one_sub_pDelta_mul_etaDelta_nonneg
  have hdist : dist ν π ≤ ζ := by
    by_cases hV : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
      have huniq : ∀ x y : V → Fin χ, x = y := fun x y => funext fun v => isEmptyElim v
      have hνeq : ν = π := PMF.ext fun x => by
        have h1 : ν x = 1 := by
          have hs := ν.tsum_coe
          rw [tsum_fintype, Finset.sum_eq_single x (fun y _ hy => absurd (huniq y x) hy)
            (fun h => absurd (Finset.mem_univ x) h)] at hs
          exact hs
        have h2 : π x = 1 := by
          have hs := π.tsum_coe
          rw [tsum_fintype, Finset.sum_eq_single x (fun y _ hy => absurd (huniq y x) hy)
            (fun h => absurd (Finset.mem_univ x) h)] at hs
          exact hs
        rw [h1, h2]
      rw [hνeq, dist_self]
      exact hζ0.le
    · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hV
      have hdiam : ∀ x y : V → Fin χ, (hammingDist x y : ℝ) ≤ (Fintype.card V : ℝ) := by
        intro x y
        exact_mod_cast hammingDist_le_card_fintype
      have hpc := hstat.distToStationary_le_of_pathCoupling isPathMetric_hammingDist hκ0
        (fun a b hab => exists_coupling_lazyLocalMetropolis G hχ hδ hχ_ge hab) hdiam t
      have hle_exp : 1 - pDelta δ * etaDelta δ ≤ Real.exp (-(pDelta δ * etaDelta δ)) := by
        linarith [Real.add_one_le_exp (-(pDelta δ * etaDelta δ))]
      have hgap_pos : 0 < pDelta δ * etaDelta δ := mul_pos (pDelta_pos hδ) (etaDelta_pos hδ)
      have hgap_t : Real.log (Fintype.card V : ℝ) + Real.log (1 / ζ) ≤
          (pDelta δ * etaDelta δ) * (t : ℝ) := by
        have ht' := mul_le_mul_of_nonneg_left ht hgap_pos.le
        rwa [samplerConst_eq, mul_inv_cancel_left₀ hgap_pos.ne'] at ht'
      calc dist ν π ≤ P.distToStationary π t := P.dist_le_distToStationary π t x₀
        _ ≤ (1 - pDelta δ * etaDelta δ) ^ t * (Fintype.card V : ℝ) := hpc
        _ ≤ (Real.exp (-(pDelta δ * etaDelta δ))) ^ t * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 hle_exp t) hn_pos.le
        _ = Real.exp (Real.log (Fintype.card V : ℝ) - (pDelta δ * etaDelta δ) * (t : ℝ)) := by
            rw [← Real.exp_nat_mul, Real.exp_sub, Real.exp_log hn_pos, div_eq_mul_inv,
              ← Real.exp_neg]
            ring_nf
        _ ≤ Real.exp (-Real.log (1 / ζ)) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = ζ := by
            rw [one_div, Real.log_inv, neg_neg, Real.exp_log hζ0]
  refine ⟨hdist, ?_⟩
  have hπ_zero : (π.toOuterMeasure {x : V → Fin χ | ¬ G.IsProperColoring x}).toReal = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hzero : ∑ x : V → Fin χ,
        ({x : V → Fin χ | ¬ G.IsProperColoring x}).indicator (⇑π) x = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : G.IsProperColoring x
      · rw [Set.indicator_of_notMem (by simpa using hx)]
      · rw [Set.indicator_of_mem (by simpa using hx)]
        exact (PMF.apply_eq_zero_iff π x).mpr (by
          rw [mem_support_uniformProperColoring]; exact hx)
    rw [hzero, ENNReal.toReal_zero]
  have hdiff := abs_toOuterMeasure_toReal_sub_le_dist ν π {x : V → Fin χ | ¬ G.IsProperColoring x}
  rw [hπ_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdiff
  exact hdiff.trans hdist

end Papers.arxiv_2608_02920
