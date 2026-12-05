module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.DemandORBase
public import Papers.arxiv_2610_18777.RandUpperBoundCorollaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Demand-OR First-Divergence Coupling, Constant Approximation, and Vertex Cover

Formalizes the Demand-OR random-neighbour simulation layer and the high-probability coupling
results of Section 5.3 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `or-query-ub.tex:18-28, 165-252`):

- `orSampleNbr`, `prob_orSampleNbr_mem_ge`, `prob_exists_orSampleNbr_mem_ge`, and
  `orSampleNbr_tv_le`: one-call conditional uniformity, availability lower bound, and total-
  variation distance `≤ δ` to an ideal uniform random neighbour `sampleNbr`.
- `pmfExpect_runStepState_tv_le`: `m`-step sequential telescoping (`m * δ` total-variation bound).
- `orHighDetAlgCore`, `orHighStateAt`, `orGreedyHigh`: Demand-OR implementation of the
  high-budget independent-neighbour greedy algorithm.
- `demand_or_constant_approx_whp`: high-probability `(2 + ε)`-approximation part of
  `thm:demand-or-upper` in `O(log n / log log n)` rounds and `O(n log³ n)` queries per round.
- `demand_or_vertex_cover_approx`: `cor:demand-or-vertex-cover`, `(2 + ε)`-approximate minimum
  vertex cover in `O(log n / log log n)` rounds and `O(n log³ n)` Demand-OR queries per round.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF

/-! ### Demand-OR matching probability helper & one-call sampler wrapper -/

/-- Probability that a randomised Demand-OR matching algorithm outputs a valid matching of size
at least `B` on graph `G`. -/
noncomputable def RandDemandORAlg.probMatchingGe {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandORAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) (B : ℝ) : ℝ :=
  pmfProb A.dist {ω | B ≤ (validMatchingSize G ((A.alg ω).eval G) : ℝ)}

/-- Unfolding equation for `RandDemandORAlg.probMatchingGe`. -/
theorem RandDemandORAlg.probMatchingGe_eq {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (A : RandDemandORAlg n k q Ω (Finset (Fin n × Fin n))) (G : BipartiteGraph n) (B : ℝ) :
    A.probMatchingGe G B =
      pmfProb A.dist {ω | B ≤ (validMatchingSize G ((A.alg ω).eval G) : ℝ)} := by rfl

/-- Option-valued wrapper around `samplerEvalPure`: returns `some v` on `.nbr v`, and `none` on
`.noNbr` or `.fail` (treating detectable failure as an empty sample). -/
noncomputable def orSampleNbr {n T : ℕ} (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n)
    (ω : SamplerTape n T) : Option (Fin n) :=
  match samplerEvalPure G u S ω with
  | .nbr v => some v
  | _ => none

/-- Unfolding equation for `orSampleNbr`. -/
theorem orSampleNbr_eq {n T : ℕ} (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n)
    (ω : SamplerTape n T) :
    orSampleNbr G S u ω = match samplerEvalPure G u S ω with | .nbr v => some v | _ => none := by
  rfl

/-- If `orSampleNbr` returns `some v`, then `v ∈ N(u) ∩ S`. -/
theorem orSampleNbr_eq_some_mem {n T : ℕ} (G : BipartiteGraph n) (S : Finset (Fin n)) (u v : Fin n)
    (ω : SamplerTape n T) (h : orSampleNbr G S u ω = some v) : v ∈ leftNeighborsIn G S u := by
  unfold orSampleNbr at h
  cases hs : samplerEvalPure G u S ω with
  | noNbr => rw [hs] at h; cases h
  | fail => rw [hs] at h; cases h
  | nbr w =>
    rw [hs] at h
    cases h
    exact samplerEvalPure_nbr_mem G u S ω hs

/-- If `N(u) ∩ S = ∅`, then `orSampleNbr G S u ω = none` deterministically. -/
theorem orSampleNbr_eq_none_of_empty {n T : ℕ} (G : BipartiteGraph n) (S : Finset (Fin n))
    (u : Fin n) (ω : SamplerTape n T) (hemp : leftNeighborsIn G S u = ∅) :
    orSampleNbr G S u ω = none := by
  cases h : orSampleNbr G S u ω with
  | none => rfl
  | some v =>
    have hv := orSampleNbr_eq_some_mem G S u v ω h
    rw [hemp] at hv
    exact absurd hv (Finset.notMem_empty v)

/-- Exact uniformity of `orSampleNbr` over `N(u) ∩ S`: any two neighbours have identical return
probability. -/
theorem prob_orSampleNbr_eq_some_uniform {n T : ℕ} (G : BipartiteGraph n) (S : Finset (Fin n))
    (u : Fin n) {v₁ v₂ : Fin n}
    (hv₁ : v₁ ∈ leftNeighborsIn G S u) (hv₂ : v₂ ∈ leftNeighborsIn G S u) :
    pmfProb (samplerDist n T) {ω | orSampleNbr G S u ω = some v₁} =
      pmfProb (samplerDist n T) {ω | orSampleNbr G S u ω = some v₂} := by
  have heq : ∀ v : Fin n, {ω : SamplerTape n T | orSampleNbr G S u ω = some v} =
      {ω : SamplerTape n T | samplerEvalPure G u S ω = .nbr v} := fun v ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, orSampleNbr]
    cases hs : samplerEvalPure G u S ω <;> simp
  rw [heq v₁, heq v₂]
  exact samplerEvalPure_uniform G u S hv₁ hv₂

/-- When `N(u) ∩ S` is nonempty and `8 * log(1 / δ) ≤ T`, the total success probability
`p_succ := Pr[orSampleNbr G S u ω ≠ none]` satisfies `1 - δ ≤ p_succ`, and every neighbour
`v ∈ N(u) ∩ S` is returned with exact probability `p_succ / |N(u) ∩ S|`. -/
theorem prob_orSampleNbr_eq_some_and_succ {n T : ℕ} (G : BipartiteGraph n) (S : Finset (Fin n))
    (u : Fin n) (hne : (leftNeighborsIn G S u).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hT : 8 * Real.log (1 / δ) ≤ (T : ℝ)) :
    let pSucc := pmfProb (samplerDist n T) {ω | (orSampleNbr G S u ω).isSome}
    1 - δ ≤ pSucc ∧
    ∀ v ∈ leftNeighborsIn G S u,
      pmfProb (samplerDist n T) {ω | orSampleNbr G S u ω = some v} =
        pSucc / ((leftNeighborsIn G S u).card : ℝ) := by
  classical
  set N := leftNeighborsIn G S u
  set μ := samplerDist n T
  set pSucc := pmfProb μ {ω | (orSampleNbr G S u ω).isSome}
  have hfail_eq : {ω : SamplerTape n T | ¬ (orSampleNbr G S u ω).isSome} =
      {ω : SamplerTape n T | samplerEvalPure G u S ω = .fail} := by
    ext ω
    simp only [Set.mem_ofPred_eq, orSampleNbr]
    cases hs : samplerEvalPure G u S ω with
    | noNbr => exact absurd hs (samplerEvalPure_ne_noNbr_of_nonempty G u S ω hne)
    | nbr v => simp
    | fail => simp
  have hpSucc_ge : 1 - δ ≤ pSucc := by
    have hcomp := pmfProb_compl μ {ω : SamplerTape n T | (orSampleNbr G S u ω).isSome}
    have hcset : ({ω : SamplerTape n T | (orSampleNbr G S u ω).isSome})ᶜ =
        {ω : SamplerTape n T | samplerEvalPure G u S ω = .fail} := by
      rw [← hfail_eq]; rfl
    rw [hcset] at hcomp
    have hfail_le := samplerEvalPure_fail_le G u S hne hδ0 hT
    linarith
  -- Partition `{ω | (orSampleNbr G S u ω).isSome}` by the returned neighbour `v ∈ N`.
  have hsum_succ : ∑ v ∈ N, pmfProb μ {ω | orSampleNbr G S u ω = some v} = pSucc := by
    dsimp only [pSucc]
    simp_rw [pmfProb_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hnone : orSampleNbr G S u ω = none
    · simp only [Set.mem_ofPred_eq, hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_eq_zero fun v _ ↦ by simp
    · obtain ⟨w, h⟩ := Option.ne_none_iff_exists'.mp hnone
      have hwN : w ∈ N := orSampleNbr_eq_some_mem G S u w ω h
      simp only [Set.mem_ofPred_eq, h, Option.isSome_some, ↓reduceIte]
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [Ne.symm hvw]
      · intro hnot; exact absurd hwN hnot
  refine ⟨hpSucc_ge, fun v hv ↦ ?_⟩
  have hconst : ∑ w ∈ N, pmfProb μ {ω | orSampleNbr G S u ω = some w} =
      (N.card : ℝ) * pmfProb μ {ω | orSampleNbr G S u ω = some v} := by
    rw [Finset.sum_congr rfl fun w hw ↦ prob_orSampleNbr_eq_some_uniform G S u hw hv,
      Finset.sum_const, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  rw [eq_div_iff hNpos.ne', mul_comm]
  linarith

/-- Lower bound on the probability that one Demand-OR sampler call returns a neighbour in `A`:
`Pr[∃ v ∈ A, orSampleNbr G S u ω = some v] ≥ (1 - δ) * |N_S(u) ∩ A| / |N_S(u)|`. -/
theorem prob_orSampleNbr_mem_ge {n T : ℕ} (G : BipartiteGraph n) (S A : Finset (Fin n))
    (u : Fin n) (hne : (leftNeighborsIn G S u).Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hT : 8 * Real.log (1 / δ) ≤ (T : ℝ)) :
    (1 - δ) * (((leftNeighborsIn G S u ∩ A).card : ℝ) / ((leftNeighborsIn G S u).card : ℝ)) ≤
      pmfProb (samplerDist n T) {ω | ∃ v ∈ A, orSampleNbr G S u ω = some v} := by
  classical
  set N := leftNeighborsIn G S u
  set μ := samplerDist n T
  obtain ⟨hpSucc_ge, heach⟩ := prob_orSampleNbr_eq_some_and_succ G S u hne hδ0 hT
  have hpart : pmfProb μ {ω | ∃ v ∈ A, orSampleNbr G S u ω = some v} =
      ∑ v ∈ N ∩ A, pmfProb μ {ω | orSampleNbr G S u ω = some v} := by
    simp_rw [pmfProb_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hnone : orSampleNbr G S u ω = none
    · simp only [Set.mem_ofPred_eq, hnone, reduceCtorEq, and_false, exists_false, ↓reduceIte]
      exact (Finset.sum_eq_zero fun v _ ↦ by simp).symm
    · obtain ⟨w, h⟩ := Option.ne_none_iff_exists'.mp hnone
      have hwN : w ∈ N := orSampleNbr_eq_some_mem G S u w ω h
      by_cases hwA : w ∈ A
      · have hwNA : w ∈ N ∩ A := Finset.mem_inter.mpr ⟨hwN, hwA⟩
        have hex : ∃ v ∈ A, some w = some v := ⟨w, hwA, rfl⟩
        simp only [Set.mem_ofPred_eq, h, hex, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single w]
        · simp
        · intro v _ hvw; simp [Ne.symm hvw]
        · intro hnot; exact absurd hwNA hnot
      · have hno : ¬ ∃ v ∈ A, some w = some v := by rintro ⟨v, hvA, hvw⟩; cases hvw; exact hwA hvA
        simp only [Set.mem_ofPred_eq, h, hno, ↓reduceIte]
        exact (Finset.sum_eq_zero fun v hv ↦ by
          have hvw : w ≠ v := fun heq ↦ hwA (heq ▸ (Finset.mem_inter.mp hv).2)
          simp [hvw]).symm
  rw [hpart]
  have hsum : ∑ v ∈ N ∩ A, pmfProb μ {ω | orSampleNbr G S u ω = some v} =
      pmfProb μ {ω | (orSampleNbr G S u ω).isSome} *
        (((N ∩ A).card : ℝ) / (N.card : ℝ)) := by
    rw [Finset.sum_congr rfl fun v hv ↦ heach v (Finset.mem_inter.mp hv).1,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_right hpSucc_ge (by positivity)

/-- With `t` independent Demand-OR sampler calls (`8 log(1 / δ) ≤ T`), the probability that at
least one call returns a neighbour in `A` is at least
`1 - (1 - (1 - δ) * |N_S(u) ∩ A| / |N_S(u)|) ^ t`. -/
theorem prob_exists_orSampleNbr_mem_ge {n T t : ℕ} (G : BipartiteGraph n) (S A : Finset (Fin n))
    (u : Fin n) (hne : (leftNeighborsIn G S u).Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hT : 8 * Real.log (1 / δ) ≤ (T : ℝ)) :
    let f : ℝ := ((leftNeighborsIn G S u ∩ A).card : ℝ) / ((leftNeighborsIn G S u).card : ℝ)
    1 - (1 - (1 - δ) * f) ^ t ≤
      pmfProb (pi fun _ : Fin t ↦ samplerDist n T)
        {ωs | ∃ i : Fin t, ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v} := by
  classical
  set p1 : ℝ := pmfProb (samplerDist n T) {ω | ∃ v ∈ A, orSampleNbr G S u ω = some v}
  have hp1_ge := prob_orSampleNbr_mem_ge G S A u hne hδ0 hT
  have hp1_le1 : p1 ≤ 1 := pmfProb_le_one _ _
  have hfail_prod : ∀ m : ℕ,
      pmfProb (pi fun _ : Fin m ↦ samplerDist n T)
        {ωs | ∀ i : Fin m, ¬ ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v} = (1 - p1) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pmfProb_eq_expect]
      have : (fun ωs : Fin 0 → SamplerTape n T ↦
          if ωs ∈ {ωs | ∀ i : Fin 0, ¬ ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v}
          then (1 : ℝ) else 0) = fun _ ↦ 1 := by
        funext ωs; simp
      rw [this, pmfExpect_const]
    | succ m ih =>
      rw [pmfProb_eq_expect, pmfExpect_pi_fin_succ]
      have hfactor : ∀ (ω₀ : SamplerTape n T) (rest : Fin m → SamplerTape n T),
          (if Fin.cons (α := fun _ ↦ SamplerTape n T) ω₀ rest ∈ {ωs | ∀ i : Fin (m + 1),
              ¬ ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v} then (1 : ℝ) else 0) =
          (if ¬ ∃ v ∈ A, orSampleNbr G S u ω₀ = some v then (1 : ℝ) else 0) *
            (if rest ∈ {ωs | ∀ i : Fin m,
              ¬ ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v} then (1 : ℝ) else 0) := by
        intro ω₀ rest
        have hiff : (∀ i : Fin (m + 1),
            ¬ ∃ v ∈ A, orSampleNbr G S u (Fin.cons (α := fun _ ↦ SamplerTape n T) ω₀ rest i) =
              some v) ↔
            (¬ ∃ v ∈ A, orSampleNbr G S u ω₀ = some v) ∧
            (∀ i : Fin m, ¬ ∃ v ∈ A, orSampleNbr G S u (rest i) = some v) := by
          constructor
          · intro h; exact ⟨h 0, fun i ↦ h i.succ⟩
          · rintro ⟨h0, hr⟩ i; refine Fin.cases ?_ ?_ i <;> [exact h0; exact hr]
        simp only [Set.mem_ofPred_eq, hiff]
        split_ifs <;> simp_all
      simp_rw [hfactor, pmfExpect_smul]
      rw [← pmfProb_eq_expect, ih]
      have hmul_out : pmfExpect (samplerDist n T)
          (fun ω₀ ↦ (if ¬ ∃ v ∈ A, orSampleNbr G S u ω₀ = some v then (1 : ℝ) else 0) *
            (1 - p1) ^ m) =
          (1 - p1) ^ m * pmfExpect (samplerDist n T)
            (fun ω₀ ↦ if ¬ ∃ v ∈ A, orSampleNbr G S u ω₀ = some v then (1 : ℝ) else 0) := by
        rw [← pmfExpect_smul]
        exact pmfExpect_congr_fun _ fun ω₀ ↦ mul_comm _ _
      rw [hmul_out]
      have hcomp1 : pmfExpect (samplerDist n T)
          (fun ω₀ ↦ if ¬ ∃ v ∈ A, orSampleNbr G S u ω₀ = some v then (1 : ℝ) else 0) = 1 - p1 := by
        have h := pmfProb_compl (samplerDist n T) {ω | ∃ v ∈ A, orSampleNbr G S u ω = some v}
        rw [pmfProb_eq_expect] at h
        exact h
      rw [hcomp1, pow_succ]
  have hcomp := pmfProb_compl (pi fun _ : Fin t ↦ samplerDist n T)
    {ωs | ∃ i : Fin t, ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v}
  have hcset : ({ωs : Fin t → SamplerTape n T |
      ∃ i : Fin t, ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v})ᶜ =
      {ωs | ∀ i : Fin t, ¬ ∃ v ∈ A, orSampleNbr G S u (ωs i) = some v} := by
    ext ωs; simp
  rw [hcset, hfail_prod t] at hcomp
  have hpow : (1 - p1) ^ t ≤
      (1 - (1 - δ) * (((leftNeighborsIn G S u ∩ A).card : ℝ) /
        ((leftNeighborsIn G S u).card : ℝ))) ^ t :=
    pow_le_pow_left₀ (by linarith) (by linarith) t
  linarith

/-- Total-variation bound (`≤ δ`) between one Demand-OR sampler call `orSampleNbr` and one ideal
uniform random-neighbour call `sampleNbr` on any `[0, 1]`-valued test function `f`. -/
theorem orSampleNbr_tv_le {n T : ℕ} (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n)
    {δ : ℝ} (hδ0 : 0 < δ) (hT : 8 * Real.log (1 / δ) ≤ (T : ℝ))
    (f : Option (Fin n) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |pmfExpect (samplerDist n T) (fun ω ↦ f (orSampleNbr G S u ω)) -
      pmfExpect (uniformOfFintype (Equiv.Perm (Fin n))) (fun π ↦ f (sampleNbr G S u π))| ≤ δ := by
  classical
  set N := leftNeighborsIn G S u
  by_cases hne : N.Nonempty
  · obtain ⟨hpSucc_ge, heach⟩ := prob_orSampleNbr_eq_some_and_succ G S u hne hδ0 hT
    set μ := samplerDist n T
    set pSucc := pmfProb μ {ω | (orSampleNbr G S u ω).isSome}
    have hpSucc_le1 : pSucc ≤ 1 := pmfProb_le_one _ _
    set E_id : ℝ := (∑ v ∈ N, f (some v)) / (N.card : ℝ)
    have hE_id_eq : pmfExpect (uniformOfFintype (Equiv.Perm (Fin n)))
        (fun π ↦ f (sampleNbr G S u π)) = E_id := by
      have hpart : pmfExpect (uniformOfFintype (Equiv.Perm (Fin n)))
          (fun π ↦ f (sampleNbr G S u π)) =
          ∑ v ∈ N, pmfProb (uniformOfFintype (Equiv.Perm (Fin n)))
            {π | sampleNbr G S u π = some v} * f (some v) := by
        rw [pmfExpect_eq_sum]
        simp_rw [pmfProb_eq_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        by_cases hnone : sampleNbr G S u π = none
        · have hemp := (sampleNbr_eq_none_iff G S u π).mp hnone
          exact absurd hemp hne.ne_empty
        · obtain ⟨w, h⟩ := Option.ne_none_iff_exists'.mp hnone
          have hwN : w ∈ N := ((sampleNbr_eq_some_iff G S u w π).mp h).1
          simp only [Set.mem_ofPred_eq, h]
          symm
          rw [Finset.sum_eq_single w]
          · simp
          · intro v _ hvw; simp [Ne.symm hvw]
          · intro hnot; exact absurd hwN hnot
      rw [hpart]
      rw [Finset.sum_congr rfl fun v hv ↦ by
        rw [prob_sampleNbr_eq G S u hv, leftDegIn_eq_card]]
      rw [← Finset.mul_sum]
      dsimp only [E_id]
      ring
    have hE_real_eq : pmfExpect μ (fun ω ↦ f (orSampleNbr G S u ω)) =
        (1 - pSucc) * f none + pSucc * E_id := by
      have hpart : pmfExpect μ (fun ω ↦ f (orSampleNbr G S u ω)) =
          pmfProb μ {ω | orSampleNbr G S u ω = none} * f none +
          ∑ v ∈ N, pmfProb μ {ω | orSampleNbr G S u ω = some v} * f (some v) := by
        rw [pmfExpect_eq_sum]
        simp_rw [pmfProb_eq_sum, Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hnone : orSampleNbr G S u ω = none
        · simp only [Set.mem_ofPred_eq, hnone, ↓reduceIte, reduceCtorEq, zero_mul,
            Finset.sum_const_zero, add_zero]
        · obtain ⟨w, h⟩ := Option.ne_none_iff_exists'.mp hnone
          have hwN : w ∈ N := orSampleNbr_eq_some_mem G S u w ω h
          simp only [Set.mem_ofPred_eq, h, reduceCtorEq, ↓reduceIte, zero_mul, zero_add]
          symm
          rw [Finset.sum_eq_single w]
          · simp
          · intro v _ hvw; simp [Ne.symm hvw]
          · intro hnot; exact absurd hwN hnot
      rw [hpart]
      have hnone_eq : pmfProb μ {ω | orSampleNbr G S u ω = none} = 1 - pSucc := by
        have h := pmfProb_compl μ {ω | (orSampleNbr G S u ω).isSome}
        have hset : ({ω : SamplerTape n T | (orSampleNbr G S u ω).isSome})ᶜ =
            {ω | orSampleNbr G S u ω = none} := by
          ext ω; cases orSampleNbr G S u ω <;> simp
        rw [hset] at h; exact h
      rw [hnone_eq]
      congr 1
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [heach v hv]]
      rw [← Finset.mul_sum]
      dsimp only [E_id]
      ring
    rw [hE_real_eq, hE_id_eq]
    have hdiff : (1 - pSucc) * f none + pSucc * E_id - E_id = (1 - pSucc) * (f none - E_id) := by
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith)]
    have hE_id_Icc : E_id ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [E_id]
      have hNpos : (0 : ℝ) < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      refine ⟨div_nonneg (Finset.sum_nonneg fun v _ ↦ (hf _).1) hNpos.le, ?_⟩
      rw [div_le_one hNpos]
      calc
        ∑ v ∈ N, f (some v) ≤ ∑ _v ∈ N, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ (hf _).2
        _ = (N.card : ℝ) := by simp
    have habs_le1 : |f none - E_id| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [(hf none).1, hE_id_Icc.2], by linarith [(hf none).2, hE_id_Icc.1]⟩
    calc
      (1 - pSucc) * |f none - E_id| ≤ (1 - pSucc) * 1 :=
        mul_le_mul_of_nonneg_left habs_le1 (by linarith)
      _ = 1 - pSucc := mul_one _
      _ ≤ δ := by linarith
  · have hemp : N = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hreal : (fun ω : SamplerTape n T ↦ f (orSampleNbr G S u ω)) = fun _ ↦ f none := by
      funext ω; rw [orSampleNbr_eq_none_of_empty G S u ω hemp]
    have hid : (fun π : Equiv.Perm (Fin n) ↦ f (sampleNbr G S u π)) = fun _ ↦ f none := by
      funext π; rw [(sampleNbr_eq_none_iff G S u π).mpr hemp]
    rw [hreal, hid, pmfExpect_const, pmfExpect_const, sub_self, abs_zero]
    exact hδ0.le

/-! ### Sequential total-variation telescoping on `runStepState` -/

/-- `m`-step sequential total-variation telescoping on `runStepState`: if at every step `i < m`
and every state `st`, the one-step transition laws of `upd₁ i st` (under `p₁ i`) and `upd₂ i st`
(under `p₂ i`) differ by at most `δ` on every `[0, 1]`-valued test function, then after `m` steps
their terminal state expectations differ by at most `m * δ` on any `[0, 1]`-valued `φ`. -/
theorem pmfExpect_runStepState_tv_le {σ : Type*} :
    ∀ {m : ℕ} {α₁ α₂ : Fin m → Type*} [∀ i, Fintype (α₁ i)] [∀ i, Fintype (α₂ i)]
      (p₁ : ∀ i, PMF (α₁ i)) (p₂ : ∀ i, PMF (α₂ i))
      (upd₁ : ∀ i, σ → α₁ i → σ) (upd₂ : ∀ i, σ → α₂ i → σ)
      {δ : ℝ}, 0 ≤ δ →
      (∀ (i : Fin m) (st : σ) (g : σ → ℝ), (∀ s, g s ∈ Set.Icc 0 1) →
        |pmfExpect (p₁ i) (fun x ↦ g (upd₁ i st x)) -
          pmfExpect (p₂ i) (fun y ↦ g (upd₂ i st y))| ≤ δ) →
      ∀ (s₀ : σ) (φ : σ → ℝ), (∀ s, φ s ∈ Set.Icc 0 1) →
      |pmfExpect (pi p₁) (fun ω₁ ↦ φ (runStepState upd₁ s₀ ω₁)) -
        pmfExpect (pi p₂) (fun ω₂ ↦ φ (runStepState upd₂ s₀ ω₂))| ≤ (m : ℝ) * δ
  | 0, _, _, _, _, p₁, p₂, upd₁, upd₂, _, _, _, s₀, φ, _ => by
      simp only [runStepState_zero, pmfExpect_const, sub_self, abs_zero, Nat.cast_zero, zero_mul,
        le_refl]
  | m + 1, α₁, α₂, _, _, p₁, p₂, upd₁, upd₂, δ, hδ, hstep, s₀, φ, hφ => by
      rw [pmfExpect_pi_fin_succ, pmfExpect_pi_fin_succ]
      simp_rw [runStepState_succ, Fin.cons_zero, Fin.cons_succ]
      set g₁ : σ → ℝ := fun s ↦
        pmfExpect (pi fun i : Fin m ↦ p₁ i.succ)
          (fun rest ↦ φ (runStepState (fun i ↦ upd₁ i.succ) s rest))
      set g₂ : σ → ℝ := fun s ↦
        pmfExpect (pi fun i : Fin m ↦ p₂ i.succ)
          (fun rest ↦ φ (runStepState (fun i ↦ upd₂ i.succ) s rest))
      have hg₂_Icc : ∀ s : σ, g₂ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
        ⟨pmfExpect_nonneg _ fun _ ↦ (hφ _).1,
          (pmfExpect_mono _ fun _ ↦ (hφ _).2).trans_eq (pmfExpect_const _ 1)⟩
      have htail : ∀ s : σ, |g₁ s - g₂ s| ≤ (m : ℝ) * δ := fun s ↦
        pmfExpect_runStepState_tv_le (fun i ↦ p₁ i.succ) (fun i ↦ p₂ i.succ)
          (fun i ↦ upd₁ i.succ) (fun i ↦ upd₂ i.succ) hδ (fun i ↦ hstep i.succ) s φ hφ
      have h1 : |pmfExpect (p₁ 0) (fun x ↦ g₁ (upd₁ 0 s₀ x)) -
          pmfExpect (p₁ 0) (fun x ↦ g₂ (upd₁ 0 s₀ x))| ≤ (m : ℝ) * δ := by
        have hsub : pmfExpect (p₁ 0) (fun x ↦ g₁ (upd₁ 0 s₀ x)) -
            pmfExpect (p₁ 0) (fun x ↦ g₂ (upd₁ 0 s₀ x)) =
            pmfExpect (p₁ 0) (fun x ↦ g₁ (upd₁ 0 s₀ x) - g₂ (upd₁ 0 s₀ x)) := by
          simp_rw [pmfExpect_eq_sum, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [hsub]
        calc
          |pmfExpect (p₁ 0) (fun x ↦ g₁ (upd₁ 0 s₀ x) - g₂ (upd₁ 0 s₀ x))|
              = |∑ x, (p₁ 0 x).toReal * (g₁ (upd₁ 0 s₀ x) - g₂ (upd₁ 0 s₀ x))| := by
                rw [pmfExpect_eq_sum]
          _ ≤ ∑ x, |(p₁ 0 x).toReal * (g₁ (upd₁ 0 s₀ x) - g₂ (upd₁ 0 s₀ x))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = pmfExpect (p₁ 0) (fun x ↦ |g₁ (upd₁ 0 s₀ x) - g₂ (upd₁ 0 s₀ x)|) := by
                rw [pmfExpect_eq_sum]
                refine Finset.sum_congr rfl fun x _ ↦ by
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ (m : ℝ) * δ :=
                (pmfExpect_mono (p₁ 0) fun x ↦ htail (upd₁ 0 s₀ x)).trans_eq
                  (pmfExpect_const (p₁ 0) _)
      have h2 : |pmfExpect (p₁ 0) (fun x ↦ g₂ (upd₁ 0 s₀ x)) -
          pmfExpect (p₂ 0) (fun y ↦ g₂ (upd₂ 0 s₀ y))| ≤ δ :=
        hstep 0 s₀ g₂ hg₂_Icc
      have htri := abs_sub_le
        (pmfExpect (p₁ 0) (fun x ↦ g₁ (upd₁ 0 s₀ x)))
        (pmfExpect (p₁ 0) (fun x ↦ g₂ (upd₁ 0 s₀ x)))
        (pmfExpect (p₂ 0) (fun y ↦ g₂ (upd₂ 0 s₀ y)))
      have hcast : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
      linarith

/-! ### High-Budget Demand-OR Independent-Neighbour Greedy (`q ≥ n`) -/

/-- Random tape for the high-budget Demand-OR greedy algorithm (`k` rounds, `t` calls per vertex,
`T` trials per scale in each Demand-OR sampler). -/
abbrev OrHighTape (n k t T : ℕ) : Type := Fin (k * n) → Fin t → SamplerTape n T

/-- Single-step state transition for the high-budget Demand-OR greedy algorithm. -/
noncomputable def orHighStepUpd {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (ωs : Fin t → SamplerTape n T) : GreedyState n :=
  let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
  let st' : GreedyState n :=
    if u ∈ st.L then
      match firstAvail st.R (fun i ↦ orSampleNbr G st.Rstart u (ωs i)) with
      | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
      | none => st
    else st
  if (j.1 + 1) % n = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st'

/-- Step-indicator increment (`0` or `1`) of the high-budget Demand-OR greedy algorithm. -/
noncomputable def orHighStepVal {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (ωs : Fin t → SamplerTape n T) : ℝ :=
  let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
  if u ∈ st.L ∧ (firstAvail st.R (fun i ↦ orSampleNbr G st.Rstart u (ωs i))).isSome then 1 else 0

/-- State after `m ≤ k * n` steps of the high-budget Demand-OR greedy algorithm. -/
noncomputable def orHighStateAt {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) : (m : ℕ) → m ≤ k * n → GreedyState n
  | 0, _ => GreedyState.init n
  | m + 1, hm =>
      orHighStepUpd hn G ⟨m, hm⟩ (orHighStateAt hn G ω m (Nat.le_of_succ_le hm)) (ω ⟨m, hm⟩)

/-- Unfolding equation for `orHighStepUpd`. -/
theorem orHighStepUpd_eq {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (ωs : Fin t → SamplerTape n T) :
    orHighStepUpd hn G j st ωs =
      let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
      let st' : GreedyState n :=
        if u ∈ st.L then
          match firstAvail st.R (fun i ↦ orSampleNbr G st.Rstart u (ωs i)) with
          | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
          | none => st
        else st
      if (j.1 + 1) % n = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st' := by rfl

/-- Unfolding equation for `orHighStepVal`. -/
theorem orHighStepVal_eq {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (ωs : Fin t → SamplerTape n T) :
    orHighStepVal hn G j st ωs =
      let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
      if u ∈ st.L ∧ (firstAvail st.R (fun i ↦ orSampleNbr G st.Rstart u (ωs i))).isSome
      then 1 else 0 := by rfl

/-- `orHighStateAt` at step `0`. -/
theorem orHighStateAt_zero {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) (h0 : 0 ≤ k * n) :
    orHighStateAt hn G ω 0 h0 = GreedyState.init n := by rfl

/-- `orHighStateAt` at step `m + 1`. -/
theorem orHighStateAt_succ {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) (m : ℕ) (hm : m + 1 ≤ k * n) :
    orHighStateAt hn G ω (m + 1) hm =
      orHighStepUpd hn G ⟨m, hm⟩ (orHighStateAt hn G ω m (Nat.le_of_succ_le hm)) (ω ⟨m, hm⟩) := by
  rfl

/-- Peeling the last step off `runStepState` on `N + 1` steps. -/
private lemma runStepState_snoc {σ : Type*} :
    ∀ {N : ℕ} {β : Fin (N + 1) → Type*}
      (upd : ∀ i : Fin (N + 1), σ → β i → σ) (s₀ : σ) (τ : ∀ i, β i),
      runStepState upd s₀ τ =
        upd (Fin.last N)
          (runStepState (fun i : Fin N ↦ upd i.castSucc) s₀ (fun i ↦ τ i.castSucc))
          (τ (Fin.last N))
  | 0, _, upd, s₀, τ => by
      simp only [runStepState_succ, runStepState_zero]; rfl
  | N + 1, _, upd, s₀, τ => by
      rw [runStepState_succ]
      conv_rhs => rw [runStepState_succ]
      exact runStepState_snoc (fun i ↦ upd i.succ) (upd 0 s₀ (τ 0)) (fun i ↦ τ i.succ)

/-- `orHighStateAt` at `k * n` equals `runStepState (orHighStepUpd hn G) (GreedyState.init n) ω`. -/
theorem orHighStateAt_eq_runStepState {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) :
    orHighStateAt hn G ω (k * n) le_rfl =
      runStepState (orHighStepUpd hn G) (GreedyState.init n) ω := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * n),
      orHighStateAt hn G ω m hm =
        runStepState (fun (i : Fin m) st x ↦
            orHighStepUpd hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ st x)
          (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) := by
    intro m
    induction m with
    | zero => intro _; simp only [orHighStateAt_zero, runStepState_zero]
    | succ m ih =>
      intro hm
      rw [runStepState_snoc (β := fun _ ↦ Fin t → SamplerTape n T),
        orHighStateAt_succ, ih (Nat.le_of_succ_le hm)]
      rfl
  exact hgen (k * n) le_rfl

/-- Analogous identity for `highStateAt` and `runStepState (highStepUpd hn G)`. -/
theorem highStateAt_eq_runStepState {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) :
    highStateAt hn G ω (k * n) le_rfl =
      runStepState (highStepUpd hn G) (GreedyState.init n) ω := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * n),
      highStateAt hn G ω m hm =
        runStepState (fun (i : Fin m) st x ↦
            highStepUpd hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ st x)
          (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) := by
    intro m
    induction m with
    | zero => intro _; simp only [highStateAt_zero, runStepState_zero]
    | succ m ih =>
      intro hm
      rw [runStepState_snoc (β := fun _ ↦ Fin t → Equiv.Perm (Fin n)),
        highStateAt_succ, ih (Nat.le_of_succ_le hm)]
      rfl
  exact hgen (k * n) le_rfl

/-- State invariants of `orHighStateAt`: `st.M` is always a valid matching, `st.L`/`st.R` are the
unmatched vertices, `st.R ⊆ st.Rstart`, and `st.Rstart = st.R` at round boundaries. -/
theorem orHighStateAt_inv {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) :
    ∀ (m : ℕ) (hm : m ≤ k * n),
      let st := orHighStateAt hn G ω m hm
      IsMatching G st.M ∧
      st.L = Finset.univ \ st.M.image Prod.fst ∧
      st.R = Finset.univ \ st.M.image Prod.snd ∧
      st.R ⊆ st.Rstart ∧
      (m % n = 0 → st.Rstart = st.R) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [orHighStateAt_zero, GreedyState.init_M, GreedyState.init_L, GreedyState.init_R,
      GreedyState.init_Rstart, Finset.image_empty, Finset.sdiff_empty, Finset.Subset.rfl,
      implies_true, and_true]
    refine ⟨fun e he ↦ absurd he (Finset.notMem_empty e),
      fun _ _ _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    set st := orHighStateAt hn G ω m (Nat.le_of_succ_le hm)
    set u : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
    set samps : Fin t → Option (Fin n) := fun i ↦ orSampleNbr G st.Rstart u (ω ⟨m, hm⟩ i)
    set st' : GreedyState n :=
      if u ∈ st.L then
        match firstAvail st.R samps with
        | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
        | none => st
      else st
    have hst'_inv :
        IsMatching G st'.M ∧
        st'.L = Finset.univ \ st'.M.image Prod.fst ∧
        st'.R = Finset.univ \ st'.M.image Prod.snd ∧
        st'.R ⊆ st'.Rstart := by
      dsimp only [st']
      by_cases huL : u ∈ st.L
      · simp only [huL, ↓reduceIte]
        cases hfa : firstAvail st.R samps with
        | none => exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1⟩
        | some v =>
          obtain ⟨hvR, i, hi⟩ := firstAvail_eq_some_spec hfa
          have hvNbr : v ∈ leftNeighborsIn G st.Rstart u :=
            orSampleNbr_eq_some_mem G st.Rstart u v _ hi
          have huvG : G (u, v) = true := (mem_leftNeighborsIn.mp hvNbr).2
          have hu_notM : ∀ w, (u, w) ∉ st.M := by
            intro w hw
            have h1 : u ∈ st.M.image Prod.fst := Finset.mem_image.mpr ⟨(u, w), hw, rfl⟩
            rw [hprev.2.1, Finset.mem_sdiff] at huL
            exact huL.2 h1
          have hv_notM : ∀ w, (w, v) ∉ st.M := by
            intro w hw
            have h1 : v ∈ st.M.image Prod.snd := Finset.mem_image.mpr ⟨(w, v), hw, rfl⟩
            rw [hprev.2.2.1, Finset.mem_sdiff] at hvR
            exact hvR.2 h1
          refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | heM
            · exact huvG
            · exact hprev.1.1 e heM
          · intro u' v₁ v₂ h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
              rcases Finset.mem_insert.mp h₂ with h₂ | h₂
            · exact (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
            · exact absurd ((Prod.mk.inj h₁).1 ▸ h₂) (hu_notM v₂)
            · exact absurd ((Prod.mk.inj h₂).1 ▸ h₁) (hu_notM v₁)
            · exact hprev.1.2.1 u' v₁ v₂ h₁ h₂
          · intro u₁ u₂ v' h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
              rcases Finset.mem_insert.mp h₂ with h₂ | h₂
            · exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
            · exact absurd ((Prod.mk.inj h₁).2 ▸ h₂) (hv_notM u₂)
            · exact absurd ((Prod.mk.inj h₂).2 ▸ h₁) (hv_notM u₁)
            · exact hprev.1.2.2 u₁ u₂ v' h₁ h₂
          · ext w
            simp only [Finset.mem_erase, hprev.2.1, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.image_insert, Finset.mem_insert, not_or]
          · ext w
            simp only [Finset.mem_erase, hprev.2.2.1, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.image_insert, Finset.mem_insert, not_or]
          · exact (Finset.erase_subset v st.R).trans hprev.2.2.2.1
      · simp only [huL, ↓reduceIte]
        exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1⟩
    have hstep_eq : orHighStateAt hn G ω (m + 1) hm =
        if (m + 1) % n = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st' := rfl
    dsimp only
    rw [hstep_eq]
    split_ifs with hmod
    · exact ⟨hst'_inv.1, hst'_inv.2.1, hst'_inv.2.2.1, Finset.Subset.rfl, fun _ ↦ rfl⟩
    · exact ⟨hst'_inv.1, hst'_inv.2.1, hst'_inv.2.2.1, hst'_inv.2.2.2, fun h ↦ absurd h hmod⟩

/-- One round of the deterministic Demand-OR high-budget greedy algorithm (`n * t` parallel copies
of `orSamplerDetAlg`, using `n * t * samplerQueryCount n T` Demand-OR queries in 1 round). -/
noncomputable def orHighOneRound {n k t T : ℕ} (_hn : 1 ≤ n) (ω : OrHighTape n k t T)
    (r : ℕ) (hr : r < k) (st : GreedyState n) :
    DetDemandORAlg n (GreedyState n) 1 (n * t * samplerQueryCount n T) :=
  let algs : List (DetDemandORAlg n (SampleOutcome n) 1 (samplerQueryCount n T)) :=
    (List.finRange n).flatMap fun u ↦
      (List.finRange t).map fun i ↦
        orSamplerDetAlg u st.R (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i)
  have hlen : algs.length = n * t := by
    simp only [algs, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  let raw := (DetDemandORAlg.parList algs).map fun outs ↦
    let sampsOf (u : Fin n) : Fin t → Option (Fin n) := fun i ↦
      if hlt : u.1 * t + i.1 < outs.length then
        match outs[u.1 * t + i.1]'hlt with
        | .nbr v => some v
        | _ => none
      else none
    let stEnd := (List.finRange n).foldl (fun (acc : GreedyState n) (u : Fin n) ↦
      if u ∈ acc.L then
        match firstAvail acc.R (sampsOf u) with
        | some v => ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
        | none => acc
      else acc) ⟨st.M, st.L, st.R, st.R⟩
    ⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩
  (by rw [hlen] : algs.length * samplerQueryCount n T = n * t * samplerQueryCount n T) ▸ raw

/-- Evaluation of `orHighOneRound` advances `orHighStateAt` from `r * n` to `(r + 1) * n`. -/
theorem orHighOneRound_eval {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) (r : ℕ) (hr : r < k) :
    (orHighOneRound hn ω r hr (orHighStateAt hn G ω (r * n) (by nlinarith))).eval G =
      orHighStateAt hn G ω ((r + 1) * n) (by nlinarith) := by
  have hcast : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (a : DetDemandORAlg n (GreedyState n) 1 q₁),
      (hq ▸ a).eval G = a.eval G := by rintro q₁ _ rfl a; rfl
  unfold orHighOneRound
  rw [hcast, DetDemandORAlg.eval_map, DetDemandORAlg.eval_parList]
  set st := orHighStateAt hn G ω (r * n) (by nlinarith)
  have hRstart : st.Rstart = st.R :=
    (orHighStateAt_inv hn G ω (r * n) (by nlinarith)).2.2.2.2 (Nat.mul_mod_left r n)
  set outs := ((List.finRange n).flatMap fun u ↦
      (List.finRange t).map fun i ↦
        orSamplerDetAlg u st.R (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i)).map (fun a ↦ a.eval G)
  have houts_eq : outs = (List.finRange n).flatMap fun u ↦
      (List.finRange t).map fun i ↦
        samplerEvalPure G u st.R (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i) := by
    dsimp only [outs]
    rw [List.map_flatMap]
    refine List.flatMap_congr fun u _ ↦ ?_
    rw [List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    exact orSamplerDetAlg_eval_eq_pure G u st.R _
  have hsamps : ∀ (u : Fin n) (i : Fin t),
      (if hlt : u.1 * t + i.1 < outs.length then
        match outs[u.1 * t + i.1]'hlt with
        | .nbr v => some v
        | _ => none
      else none) =
      orSampleNbr G st.R u (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i) := by
    intro u i
    have hlen_outs : outs.length = n * t := by
      rw [houts_eq, List.length_flatMap]
      simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
        smul_eq_mul]
    have hlt : u.1 * t + i.1 < outs.length := by
      rw [hlen_outs]
      have h1 : u.1 * t + i.1 < (u.1 + 1) * t := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right t u.isLt)
    simp only [hlt, ↓reduceDIte]
    have hget : outs[u.1 * t + i.1]'hlt =
        samplerEvalPure G u st.R (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i) := by
      have hget_flat : ∀ (l : List (Fin n)) (f : Fin n → List (SampleOutcome n))
          (hfl : ∀ a ∈ l, (f a).length = t) (idx : Fin l.length) (off : Fin t)
          (hk : idx.1 * t + off.1 < (l.flatMap f).length),
          (l.flatMap f)[idx.1 * t + off.1]'hk =
            (f (l[idx.1]'idx.isLt))[off.1]'(by
              rw [hfl _ (List.getElem_mem idx.isLt)]; exact off.isLt) := by
        intro l f hfl idx off
        induction l with
        | nil => exact Fin.elim0 idx
        | cons a l ih =>
          have hal : (f a).length = t := hfl a List.mem_cons_self
          have hcons : ((a :: l).flatMap f) = f a ++ l.flatMap f := rfl
          have hget' : ∀ {l₁ l₂ : List (SampleOutcome n)} (he : l₁ = l₂) {k : ℕ}
              (hk : k < l₁.length), l₁[k]'hk = l₂[k]'(he ▸ hk) := by
            rintro _ _ rfl _ _; rfl
          rcases idx with ⟨idx_val, hidx_lt⟩
          cases idx_val with
          | zero =>
            intro hk
            simp only [Nat.zero_mul, Nat.zero_add]
            rw [hget' hcons, List.getElem_append_left (by rw [hal]; exact off.isLt)]
            simp only [List.getElem_cons_zero]
          | succ r' =>
            intro hk
            have hr' : r' < l.length := by simp only [List.length_cons] at hidx_lt; omega
            have hge : (f a).length ≤ (r' + 1) * t + off.1 := by rw [hal, Nat.succ_mul]; omega
            rw [hget' hcons, List.getElem_append_right hge]
            have hsub : (r' + 1) * t + off.1 - (f a).length = r' * t + off.1 := by
              rw [hal, Nat.succ_mul]; omega
            simp only [hsub, List.getElem_cons_succ]
            exact ih (fun b hb ↦ hfl b (List.mem_cons_of_mem a hb)) ⟨r', hr'⟩ _
      let outsFlat := (List.finRange n).flatMap fun u' ↦
        (List.finRange t).map fun i' ↦
          samplerEvalPure G u' st.R (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i')
      have houts_eq' : outs = outsFlat := houts_eq
      have h1 : outs[u.1 * t + i.1]'hlt = outsFlat[u.1 * t + i.1]'(houts_eq' ▸ hlt) := by
        congr 1
      rw [h1]
      have h2 := hget_flat (List.finRange n)
        (fun u' ↦ (List.finRange t).map fun i' ↦
          samplerEvalPure G u' st.R (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i'))
        (fun _ _ ↦ by simp) ⟨u.1, by simp⟩ i (houts_eq' ▸ hlt)
      rw [h2]
      simp [List.getElem_finRange]
    rw [hget]
    rfl
  -- Match the `List.finRange n` foldl with `orHighStateAt` step by step.
  have hfold : ∀ (m : ℕ) (hm : m ≤ n),
      let acc := (List.finRange m).foldl (fun (acc : GreedyState n) (u : Fin m) ↦
        let u' : Fin n := ⟨u.1, by omega⟩
        if u' ∈ acc.L then
          match firstAvail acc.R (fun i ↦
              orSampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)) with
          | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
          | none => acc
        else acc) ⟨st.M, st.L, st.R, st.R⟩
      (m < n → acc = orHighStateAt hn G ω (r * n + m) (by nlinarith)) ∧
      (m = n → GreedyState.mk acc.M acc.L acc.R acc.R =
        orHighStateAt hn G ω ((r + 1) * n) (by nlinarith)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (by omega)⟩
      change GreedyState.mk st.M st.L st.R st.R = st
      dsimp only [st] at hRstart ⊢
      cases hst : orHighStateAt hn G ω (r * n) (by nlinarith) with
      | mk M L R Rstart =>
        rw [hst] at hRstart
        dsimp only at hRstart
        rw [hRstart]
    | succ m ih =>
      intro hm
      have hprev := (ih (by omega)).1 (by omega)
      have hfr : List.finRange (m + 1) =
          (List.finRange m).map Fin.castSucc ++ [Fin.last m] := List.finRange_succ_last
      have hstep_fold :
          (List.finRange (m + 1)).foldl (fun (acc : GreedyState n) (u : Fin (m + 1)) ↦
            let u' : Fin n := ⟨u.1, by omega⟩
            if u' ∈ acc.L then
              match firstAvail acc.R (fun i ↦
                  orSampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)) with
              | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩ =
          (let acc := orHighStateAt hn G ω (r * n + m) (by nlinarith)
           let u' : Fin n := ⟨m, by omega⟩
           if u' ∈ acc.L then
             match firstAvail acc.R (fun i ↦
                 orSampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)) with
             | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
             | none => acc
           else acc) := by
        rw [hfr, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hprev]
      rw [hstep_fold]
      set acc := orHighStateAt hn G ω (r * n + m) (by nlinarith)
      have hacc_Rs : acc.Rstart = st.R := by
        have hstep_Rs : ∀ (j : ℕ) (hj : j < n),
            (orHighStateAt hn G ω (r * n + j) (by nlinarith)).Rstart = st.R := by
          intro j
          induction j with
          | zero => intro _; simpa using hRstart
          | succ j ihj =>
            intro hj
            have hjp := ihj (by omega)
            have heq_st : orHighStateAt hn G ω (r * n + (j + 1)) (by nlinarith) =
                orHighStateAt hn G ω ((r * n + j) + 1) (by nlinarith) := by congr 1
            rw [heq_st, orHighStateAt_succ, orHighStepUpd_eq]
            have hmod : (r * n + j + 1) % n ≠ 0 := by
              rw [show r * n + j + 1 = r * n + (j + 1) by omega, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt hj]
              omega
            dsimp only
            simp only [hmod, ↓reduceIte]
            split_ifs
            · cases firstAvail _ _ <;> [exact hjp; exact hjp]
            · exact hjp
        exact hstep_Rs m (by omega)
      have hmod_m : (r * n + m) % n = m := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hsucc_eq : orHighStateAt hn G ω (r * n + m + 1) (by nlinarith) =
          let u' : Fin n := ⟨m, by omega⟩
          let st' : GreedyState n :=
            if u' ∈ acc.L then
              match firstAvail acc.R (fun i ↦
                  orSampleNbr G st.R u' (ω ⟨r * n + m, by nlinarith⟩ i)) with
              | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
              | none => acc
            else acc
          if (r * n + m + 1) % n = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st' := by
        rw [orHighStateAt_succ, orHighStepUpd_eq]
        have hu_eq : (⟨(r * n + m) % n, Nat.mod_lt (r * n + m) hn⟩ : Fin n) = ⟨m, by omega⟩ :=
          Fin.ext hmod_m
        dsimp only [acc] at hacc_Rs ⊢
        rw [hu_eq, hacc_Rs]
        split_ifs <;> rfl
      refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
      · have hmod0 : (r * n + m + 1) % n ≠ 0 := by
          rw [show r * n + m + 1 = r * n + (m + 1) by omega, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hlt]
          omega
        have heq_st : orHighStateAt hn G ω (r * n + (m + 1)) (by nlinarith) =
            orHighStateAt hn G ω (r * n + m + 1) (by nlinarith) := by congr 1
        rw [heq_st, hsucc_eq]
        simp only [hmod0, ↓reduceIte]
      · have hmod0 : (r * n + m + 1) % n = 0 := by
          rw [show r * n + m + 1 = (r + 1) * n by nlinarith]
          exact Nat.mul_mod_left (r + 1) n
        have hr1 : (r + 1) * n = r * n + m + 1 := by nlinarith
        rw [show orHighStateAt hn G ω ((r + 1) * n) (by nlinarith) =
            orHighStateAt hn G ω (r * n + m + 1) (by nlinarith) by congr 1, hsucc_eq]
        simp only [hmod0, ↓reduceIte]
  have hfold_n := (hfold n le_rfl).2 rfl
  refine Eq.trans ?_ hfold_n
  dsimp only
  have hfold_eq :
      (List.finRange n).foldl (fun (acc : GreedyState n) (u : Fin n) ↦
        if u ∈ acc.L then
          match firstAvail acc.R (fun i : Fin t ↦
            if hlt : u.1 * t + i.1 < outs.length then
              match outs[u.1 * t + i.1]'hlt with
              | .nbr v => some v
              | _ => none
            else none) with
          | some v => ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
          | none => acc
        else acc) ⟨st.M, st.L, st.R, st.R⟩ =
      (List.finRange n).foldl (fun (acc : GreedyState n) (u : Fin n) ↦
        if u ∈ acc.L then
          match firstAvail acc.R (fun i ↦
              orSampleNbr G st.R u (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i)) with
          | some v => ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
          | none => acc
        else acc) ⟨st.M, st.L, st.R, st.R⟩ := by
    congr 1
    funext acc u
    have hfun : (fun i : Fin t ↦
        if hlt : u.1 * t + i.1 < outs.length then
          match outs[u.1 * t + i.1]'hlt with
          | .nbr v => some v
          | _ => none
        else none) =
        fun i : Fin t ↦ orSampleNbr G st.R u (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i) :=
      funext (hsamps u)
    simp only [hfun]
  rw [hfold_eq]

/-- `k`-round deterministic Demand-OR high-budget greedy algorithm (`rem` remaining rounds starting
at round `r`). -/
noncomputable def orHighDetAlgCore {n k t T : ℕ} (hn : 1 ≤ n) (ω : OrHighTape n k t T) :
    (rem r : ℕ) → (hsum : r + rem = k) → GreedyState n →
      DetDemandORAlg n (GreedyState n) rem (n * t * samplerQueryCount n T)
  | 0, _, _, st => .done st
  | rem + 1, r, hsum, st =>
      have hadd : 1 + rem = rem + 1 := by omega
      hadd ▸ (orHighOneRound hn ω r (by omega) st).bind fun st' ↦
        orHighDetAlgCore hn ω rem (r + 1) (by omega) st'

/-- Evaluation of `orHighDetAlgCore` matches `orHighStateAt`. -/
theorem orHighDetAlgCore_eval_eq {n k t T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : OrHighTape n k t T) :
    ∀ (rem r : ℕ) (hsum : r + rem = k),
      (orHighDetAlgCore hn ω rem r hsum (orHighStateAt hn G ω (r * n) (by nlinarith))).eval G =
        orHighStateAt hn G ω ((r + rem) * n) (by nlinarith) := by
  intro rem
  induction rem with
  | zero =>
    intro r hsum
    simp only [orHighDetAlgCore, DetDemandORAlg.eval_done, Nat.add_zero]
  | succ rem ih =>
    intro r hsum
    have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
        (a : DetDemandORAlg n (GreedyState n) k₁ (n * t * samplerQueryCount n T)),
        (hk ▸ a).eval G = a.eval G := by rintro k₁ _ rfl a; rfl
    unfold orHighDetAlgCore
    rw [hcast, DetDemandORAlg.eval_bind, orHighOneRound_eval hn G ω r (by omega)]
    have hih := ih (r + 1) (by omega)
    refine hih.trans ?_
    congr 1
    ring

/-- The `k`-round randomised Demand-OR high-budget greedy matching algorithm using
`n * t * samplerQueryCount n T` queries per round. -/
noncomputable def orGreedyHigh {n k t T : ℕ} (hn : 1 ≤ n) :
    RandDemandORAlg n k (n * t * samplerQueryCount n T)
      (OrHighTape n k t T) (Finset (Fin n × Fin n)) where
  dist := pi fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ samplerDist n T
  alg := fun ω ↦ (orHighDetAlgCore hn ω k 0 (Nat.zero_add k) (GreedyState.init n)).map GreedyState.M

/-- Distribution equation lemma for `orGreedyHigh`. -/
theorem orGreedyHigh_dist {n k t T : ℕ} (hn : 1 ≤ n) :
    (orGreedyHigh (n := n) (k := k) (t := t) (T := T) hn).dist =
      pi fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ samplerDist n T := by rfl

/-- Algorithm equation lemma for `orGreedyHigh`. -/
theorem orGreedyHigh_alg {n k t T : ℕ} (hn : 1 ≤ n) (ω : OrHighTape n k t T) :
    (orGreedyHigh (n := n) (k := k) (t := t) (T := T) hn).alg ω =
      (orHighDetAlgCore hn ω k 0 (Nat.zero_add k) (GreedyState.init n)).map GreedyState.M := by rfl

/-- `orGreedyHigh` is always valid (every execution outputs a genuine matching). -/
theorem orGreedyHigh_alwaysValid {n k t T : ℕ} (hn : 1 ≤ n) :
    (orGreedyHigh (n := n) (k := k) (t := t) (T := T) hn).AlwaysValid := by
  rw [RandDemandORAlg.alwaysValid_iff]
  intro ω G
  change IsMatching G (((orHighDetAlgCore hn ω k 0 (Nat.zero_add k)
    (GreedyState.init n)).map GreedyState.M).eval G)
  rw [DetDemandORAlg.eval_map]
  have h0 : GreedyState.init n = orHighStateAt hn G ω (0 * n) (by omega) := by
    simp [orHighStateAt_zero]
  rw [h0, orHighDetAlgCore_eval_eq hn G ω k 0 (Nat.zero_add k)]
  simpa using (orHighStateAt_inv hn G ω (k * n) le_rfl).1

/-- Total-variation transfer from `orHighStateAt` (with `t = 1` Demand-OR call per vertex and
`8 * log(1 / δ) ≤ T`) to `highStateAt` (with `t = 1` ideal uniform random-neighbour call per
vertex) on any `[0, 1]`-valued function `φ : GreedyState n → ℝ`. -/
theorem orHighStateAt_tv_le {n k T : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    {δ : ℝ} (hδ0 : 0 < δ) (hT : 8 * Real.log (1 / δ) ≤ (T : ℝ))
    (φ : GreedyState n → ℝ) (hφ : ∀ s, φ s ∈ Set.Icc 0 1) :
    |pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ samplerDist n T)
        (fun ω ↦ φ (orHighStateAt hn G ω (k * n) le_rfl)) -
      pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun ω ↦ φ (highStateAt hn G ω (k * n) le_rfl))| ≤ ((k * n : ℕ) : ℝ) * δ := by
  simp_rw [orHighStateAt_eq_runStepState, highStateAt_eq_runStepState]
  refine pmfExpect_runStepState_tv_le
    (fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ samplerDist n T)
    (fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
    (orHighStepUpd hn G) (highStepUpd hn G) hδ0.le ?_ (GreedyState.init n) φ hφ
  intro j st g hg
  let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
  let nextOf : Option (Fin n) → GreedyState n := fun o ↦
    let st' : GreedyState n :=
      if u ∈ st.L then
        match o with
        | some v => if v ∈ st.R then ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
            else st
        | none => st
      else st
    if (j.1 + 1) % n = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st'
  have hfa1 : ∀ (o : Option (Fin n)),
      firstAvail st.R (fun _ : Fin 1 ↦ o) =
        match o with
        | some v => if v ∈ st.R then some v else none
        | none => none := by
    intro o
    cases o with
    | none =>
      cases h : firstAvail st.R (fun _ : Fin 1 ↦ none) with
      | none => rfl
      | some w =>
        obtain ⟨_, _, hi⟩ := firstAvail_eq_some_spec h
        cases hi
    | some v =>
      by_cases hv : v ∈ st.R
      · simp only [hv, ↓reduceIte]
        have hsome : (firstAvail st.R (fun _ : Fin 1 ↦ some v)).isSome :=
          (firstAvail_isSome_iff st.R _).mpr ⟨0, v, hv, rfl⟩
        cases h : firstAvail st.R (fun _ : Fin 1 ↦ some v) with
        | none => simp [h] at hsome
        | some w =>
          obtain ⟨_, _, hi⟩ := firstAvail_eq_some_spec h
          cases hi; rfl
      · simp only [hv, ↓reduceIte]
        cases h : firstAvail st.R (fun _ : Fin 1 ↦ some v) with
        | none => rfl
        | some w =>
          obtain ⟨hwR, _, hi⟩ := firstAvail_eq_some_spec h
          cases hi; exact absurd hwR hv
  have hmod_iff : j.1 % n + 1 = n ↔ (j.1 + 1) % n = 0 := by
    have hlt : j.1 % n < n := Nat.mod_lt j.1 hn
    have hdiv := Nat.div_add_mod j.1 n
    constructor
    · intro h
      have h1 : j.1 + 1 = (j.1 / n + 1) * n := by nlinarith
      rw [h1]; exact Nat.mul_mod_left _ _
    · intro h
      have hmod1 : (j.1 % n + 1) % n = (j.1 + 1) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← hmod1] at h
      by_cases hlt1 : j.1 % n + 1 < n
      · rw [Nat.mod_eq_of_lt hlt1] at h; omega
      · omega
  have hupd₁ : ∀ x : Fin 1 → SamplerTape n T,
      orHighStepUpd hn G j st x = nextOf (orSampleNbr G st.Rstart u (x 0)) := by
    intro x
    rw [orHighStepUpd_eq]
    dsimp only [nextOf, u]
    have hfun : (fun i : Fin 1 ↦ orSampleNbr G st.Rstart u (x i)) =
        fun _ : Fin 1 ↦ orSampleNbr G st.Rstart u (x 0) :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [hfun, hfa1]
    cases orSampleNbr G st.Rstart u (x 0) with
    | none => rfl
    | some v => by_cases hv : v ∈ st.R <;> simp [hv]
  have hupd₂ : ∀ y : Fin 1 → Equiv.Perm (Fin n),
      highStepUpd hn G j st y = nextOf (sampleNbr G st.Rstart u (y 0)) := by
    intro y
    rw [highStepUpd_eq]
    dsimp only [nextOf, u]
    have hfun : (fun i : Fin 1 ↦ sampleNbr G st.Rstart u (y i)) =
        fun _ : Fin 1 ↦ sampleNbr G st.Rstart u (y 0) :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [hfun, hfa1]
    simp only [hmod_iff]
    cases sampleNbr G st.Rstart u (y 0) with
    | none => rfl
    | some v => by_cases hv : v ∈ st.R <;> simp [hv]
  simp_rw [hupd₁, hupd₂]
  have hpush₁ : pmfExpect (pi fun _ : Fin 1 ↦ samplerDist n T)
      (fun x ↦ g (nextOf (orSampleNbr G st.Rstart u (x 0)))) =
      pmfExpect (samplerDist n T) (fun ω ↦ g (nextOf (orSampleNbr G st.Rstart u ω))) := by
    let e1 : (Fin 1 → SamplerTape n T) ≃ SamplerTape n T :=
      { toFun := fun x ↦ x 0
        invFun := fun ω _ ↦ ω
        left_inv := fun x ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]
        right_inv := fun _ ↦ rfl }
    rw [pmfExpect_eq_sum, pmfExpect_eq_sum, ← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun x _ ↦ by simp [e1, pi_apply]
  have hpush₂ : pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      (fun y ↦ g (nextOf (sampleNbr G st.Rstart u (y 0)))) =
      pmfExpect (uniformOfFintype (Equiv.Perm (Fin n)))
        (fun π ↦ g (nextOf (sampleNbr G st.Rstart u π))) := by
    let e1 : (Fin 1 → Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun y ↦ y 0
        invFun := fun π _ ↦ π
        left_inv := fun y ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]
        right_inv := fun _ ↦ rfl }
    rw [pmfExpect_eq_sum, pmfExpect_eq_sum, ← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun y _ ↦ by simp [e1, pi_apply]
  rw [hpush₁, hpush₂]
  exact orSampleNbr_tv_le G st.Rstart u hδ0 hT (fun o ↦ g (nextOf o)) (fun o ↦ hg (nextOf o))

/-! ### High-Probability Constant Approximation (`thm:demand-or-upper`, Part 3) -/

/-- For `n ≥ 27`, `⌈2 log n / log log n⌉₊ ≤ n`. -/
private lemma ceil_two_log_div_loglog_le_self {n : ℕ} (hn : 27 ≤ n) :
    (⌈2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌉₊ : ℝ) ≤ (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp3_le : Real.exp 3 ≤ 27 := by
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]; nlinarith
  have hlogn_ge3 : 3 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 3) (hexp3_le.trans hn27)
    rwa [Real.log_exp] at this
  have hloglog : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have := Real.log_le_log he_pos (le_trans he_lt3.le hlogn_ge3)
    rwa [Real.log_exp] at this
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
    have h1 : Real.log ((n : ℝ) / 8) ≤ (n : ℝ) / 8 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h8 : Real.log 8 ≤ 3 := by
      have h8e : (8 : ℝ) ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        rw [h3]; nlinarith
      have := Real.log_le_log (by norm_num) h8e
      rwa [Real.log_exp] at this
    have hdiv : Real.log ((n : ℝ) / 8) = Real.log (n : ℝ) - Real.log 8 :=
      Real.log_div hnpos.ne' (by norm_num)
    linarith
  have hk_ub : (⌈2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌉₊ : ℝ) ≤
      2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))).le
  have hdiv_le : 2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log (n : ℝ) :=
    div_le_self (by linarith) hloglog
  linarith

/-- Query-budget helper: with `δ = n ^ (-(c + 4))`, `n * samplerQueryCount n (samplerTrials δ)`
is at most `28 * (c + 5) * n * (log n / log 2 + 2) ^ 3` for all `n ≥ 2` and `c > 0`. -/
theorem whp_sampler_query_budget_le {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    let δ : ℝ := (n : ℝ) ^ (-(c + 4))
    let T := samplerTrials δ
    ((n * 1 * samplerQueryCount n T : ℕ) : ℝ) ≤
      28 * (c + 5) * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 3 := by
  dsimp only
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ0 : 0 < (n : ℝ) ^ (-(c + 4)) := Real.rpow_pos_of_pos hnpos _
  have hδ1 : (n : ℝ) ^ (-(c + 4)) < 1 := by
    rw [Real.rpow_neg hnpos.le]
    have hgt1 : (1 : ℝ) < (n : ℝ) ^ (c + 4) :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (by linarith)
    exact inv_lt_one_of_one_lt₀ hgt1
  have hq1 := (demand_or_rand_neighbour hn ⟨0, by omega⟩ ∅ hδ0 hδ1).1
  have hlog_inv : Real.log (1 / (n : ℝ) ^ (-(c + 4))) = (c + 4) * Real.log (n : ℝ) := by
    rw [one_div, ← Real.rpow_neg hnpos.le, neg_neg, Real.log_rpow hnpos]
  rw [hlog_inv] at hq1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    le_div_self (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlog2_pos hlog2_le1
  set L : ℝ := Real.log (n : ℝ) / Real.log 2 + 2
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have : 0 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlog2_pos.le
    dsimp only [L]; linarith
  have hfac : 1 + (c + 4) * Real.log (n : ℝ) ≤ (c + 5) * L := by
    have h1 : Real.log (n : ℝ) ≤ L := by dsimp only [L]; linarith
    have hc4 : (0 : ℝ) ≤ c + 4 := by linarith
    nlinarith
  have hsq_nn : 0 ≤ 28 * L ^ 2 := by positivity
  have hq2 : (samplerQueryCount n (samplerTrials ((n : ℝ) ^ (-(c + 4)))) : ℝ) ≤
      28 * (c + 5) * L ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hfac hsq_nn
    have hL3 : 28 * L ^ 2 * ((c + 5) * L) = 28 * (c + 5) * L ^ 3 := by ring
    linarith
  have hcast : ((n * 1 * samplerQueryCount n (samplerTrials ((n : ℝ) ^ (-(c + 4)))) : ℕ) : ℝ) =
      (n : ℝ) * (samplerQueryCount n (samplerTrials ((n : ℝ) ^ (-(c + 4)))) : ℝ) := by
    push_cast; ring
  rw [hcast]
  have := mul_le_mul_of_nonneg_left hq2 hnpos.le
  linarith

/-- **High-probability `(2 + ε)`-approximation part of Theorem `thm:demand-or-upper`**
(`or-query-ub.tex:24-27, 210-234`):
For every fixed `ε > 0` and `c > 0`, for all sufficiently large `n`, with
`k := ⌈2 log n / log log n⌉` rounds and `Q ≤ 28 (c + 5) n (log₂ n + 2)³` Demand-OR queries per
round, there is an always-valid randomised Demand-OR algorithm finding a `(2 + ε)`-approximate
maximum matching with probability at least `1 - n ^ (-c)` on every `n × n` bipartite graph `G`. -/
theorem demand_or_constant_approx_whp {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
      let Q := n * 1 * samplerQueryCount n (samplerTrials ((n : ℝ) ^ (-(c + 4))))
      (Q : ℝ) ≤ 28 * (c + 5) * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 3 ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (alg : RandDemandORAlg n k Q Ω (Finset (Fin n × Fin n))),
        alg.AlwaysValid ∧
        ∀ G : BipartiteGraph n,
          1 - (n : ℝ) ^ (-c) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / (2 + ε)) := by
  classical
  obtain ⟨N₁, hN₁⟩ := indep_nbr_greedy_constant_approx hε (by linarith : 0 < c + 1)
  refine ⟨max N₁ 27, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn27 : 27 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  set k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
  set δ : ℝ := (n : ℝ) ^ (-(c + 4))
  set T := samplerTrials δ
  set Q := n * 1 * samplerQueryCount n T
  refine ⟨whp_sampler_query_budget_le (by omega) hc,
    OrHighTape n k 1 T, inferInstance, orGreedyHigh hn_pos, orGreedyHigh_alwaysValid hn_pos, ?_⟩
  intro G
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hnpos _
  have hT_ge : 8 * Real.log (1 / δ) ≤ (T : ℝ) := eight_mul_log_le_samplerTrials δ
  set B : ℝ := (maxMatchingSize G : ℝ) / (2 + ε)
  set φ : GreedyState n → ℝ := fun st ↦ if B ≤ (st.M.card : ℝ) then 1 else 0
  have hφ_Icc : ∀ s, φ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
    dsimp only [φ]; split_ifs <;> norm_num
  have htv := orHighStateAt_tv_le (k := k) hn_pos G hδ0 hT_ge φ hφ_Icc
  have hreal_eq : (orGreedyHigh (n := n) (k := k) (t := 1) (T := T) hn_pos).probMatchingGe G B =
      pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ samplerDist n T)
        (fun ω ↦ φ (orHighStateAt hn_pos G ω (k * n) le_rfl)) := by
    rw [RandDemandORAlg.probMatchingGe_eq, pmfProb_eq_expect]
    refine pmfExpect_congr_fun _ fun ω ↦ ?_
    change (if ω ∈ {ω | B ≤ (validMatchingSize G
      (((orHighDetAlgCore hn_pos ω k 0 (Nat.zero_add k)
        (GreedyState.init n)).map GreedyState.M).eval G) : ℝ)} then (1 : ℝ) else 0) = _
    have h0 : GreedyState.init n = orHighStateAt hn_pos G ω (0 * n) (by omega) := by
      simp [orHighStateAt_zero]
    have hev : (((orHighDetAlgCore hn_pos ω k 0 (Nat.zero_add k)
        (GreedyState.init n)).map GreedyState.M).eval G) =
        (orHighStateAt hn_pos G ω (k * n) le_rfl).M := by
      rw [DetDemandORAlg.eval_map, h0, orHighDetAlgCore_eval_eq hn_pos G ω k 0 (Nat.zero_add k)]
      congr 2; ring
    have hinv := (orHighStateAt_inv hn_pos G ω (k * n) le_rfl).1
    simp only [Set.mem_ofPred_eq, hev, validMatchingSize_eq_card hinv, φ]
  have hid_eq : (indepNbrGreedyHigh (k := k) hn_pos le_rfl).probMatchingGe G B =
      pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun ω ↦ φ (highStateAt hn_pos G ω (k * n) le_rfl)) := by
    have ht1 : n / n = 1 := Nat.div_self hn_pos
    rw [RandDemandAlg.probMatchingGe_eq, indepNbrGreedyHigh_dist, pmfProb_eq_expect]
    have hgen : ∀ (t : ℕ) (ht : t = 1) (h : n ≤ n),
        pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦
          uniformOfFintype (Equiv.Perm (Fin n)))
        (fun ω ↦ if B ≤ ((highStateAt hn_pos G ω (k * n) le_rfl).M.card : ℝ)
          then (1 : ℝ) else 0) =
        pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦
          uniformOfFintype (Equiv.Perm (Fin n)))
        (fun ω ↦ φ (highStateAt hn_pos G ω (k * n) le_rfl)) := by
      rintro _ rfl _; rfl
    rw [← hgen (n / n) ht1 le_rfl]
    refine pmfExpect_congr_fun _ fun ω ↦ ?_
    simp only [Set.mem_ofPred_eq, indepNbrGreedyHigh_alg, DetDemandAlg.eval_weakenBudget]
    have h0 : highStateAt hn_pos G ω (0 * n) (by omega) = GreedyState.init n := by
      simpa using highStateAt_zero hn_pos G ω (by omega)
    rw [← h0, highDetAlgCore_eval_eq_highStateAt hn_pos G ω k 0 (Nat.zero_add k),
      validMatchingSize_eq_card (highStateAt_inv hn_pos G ω (k * n) le_rfl).1]
  have hid_prob := hN₁ n hn1 hn_pos G
  have hid_ge : 1 - (n : ℝ) ^ (-(c + 1)) ≤
      pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun ω ↦ φ (highStateAt hn_pos G ω (k * n) le_rfl)) := by
    rw [← hid_eq]; linarith [hid_prob.1, hid_prob.2]
  have hreal_ge : 1 - (n : ℝ) ^ (-(c + 1)) - ((k * n : ℕ) : ℝ) * δ ≤
      (orGreedyHigh (n := n) (k := k) (t := 1) (T := T) hn_pos).probMatchingGe G B := by
    rw [hreal_eq]
    linarith [(abs_le.mp htv).1]
  -- Bound `n^{-(c+1)} + (k * n) * n^{-(c+4)} ≤ n^{-c}` for `n ≥ 27` (since `k ≤ n`).
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := ceil_two_log_div_loglog_le_self hn27
  have herr_le : (n : ℝ) ^ (-(c + 1)) + ((k * n : ℕ) : ℝ) * δ ≤ (n : ℝ) ^ (-c) := by
    have h1 : (n : ℝ) ^ (-(c + 1)) = (n : ℝ) ^ (-c) / (n : ℝ) := by
      rw [← Real.rpow_sub_one hnpos.ne']; congr 1; ring
    have h2 : δ = (n : ℝ) ^ (-c) / (n : ℝ) ^ (4 : ℝ) := by
      dsimp only [δ]; rw [← Real.rpow_sub hnpos]; congr 1; ring
    have hkn_le : ((k * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      rw [Nat.cast_mul, show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) by norm_cast; ring]
      exact mul_le_mul_of_nonneg_right hk_le_n hnpos.le
    have hterm2 : ((k * n : ℕ) : ℝ) * δ ≤ (n : ℝ) ^ (-c) / (n : ℝ) ^ (2 : ℝ) := by
      rw [h2, mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hnpos _)
        (Real.rpow_pos_of_pos hnpos _)]
      have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hnpos]; norm_num
      rw [h4]
      have hmul := mul_le_mul_of_nonneg_right hkn_le
        (mul_nonneg (Real.rpow_nonneg hnpos.le (-c)) (Real.rpow_nonneg hnpos.le 2))
      linarith
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hnc_pos : 0 < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos hnpos _
    have hle1 : (n : ℝ) ^ (-c) / (n : ℝ) ≤ (n : ℝ) ^ (-c) / 2 :=
      div_le_div_of_nonneg_left hnc_pos.le (by norm_num) (by linarith)
    have hle2 : (n : ℝ) ^ (-c) / (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (-c) / 2 := by
      refine div_le_div_of_nonneg_left hnc_pos.le (by norm_num) ?_
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) by norm_cast; ring]
      nlinarith
    linarith
  linarith

/-! ### Randomised Vertex Cover using Demand-OR Queries (`cor:demand-or-vertex-cover`) -/

/-- Final 1-round exact Demand-OR post-processing for vertex cover: asks `(u, st.R)` for every
`u : Fin n` (total `n` queries) and returns `V(st.M) ∪ {u ∈ st.L | N(u) ∩ st.R ≠ ∅}`. -/
noncomputable def orVertexCoverPostRound {n : ℕ} (st : GreedyState n) :
    DetDemandORAlg n (VertexCover (Fin n) (Fin n)) 1 n :=
  let queries : List (DemandORQuery n) := (List.finRange n).map fun u ↦ ⟨u, st.R⟩
  .step queries (by simp [queries]) fun ans ↦
    let U : Finset (Fin n) :=
      st.L.filter fun u ↦ ans ⟨u.1, by simp [queries]⟩ = true
    .done ⟨st.M.image Prod.fst ∪ U, st.M.image Prod.snd⟩

/-- Exact evaluation of `orVertexCoverPostRound`: returns `stateVertexCover G st` exactly. -/
theorem orVertexCoverPostRound_eval {n : ℕ} (G : BipartiteGraph n) (st : GreedyState n) :
    (orVertexCoverPostRound st).eval G = stateVertexCover G st := by
  classical
  unfold orVertexCoverPostRound
  rw [DetDemandORAlg.eval_step, DetDemandORAlg.eval_done, stateVertexCover_eq]
  dsimp only
  congr 1
  ext u
  simp only [Finset.mem_union, Finset.mem_filter, Fin.getElem_fin]
  have hget : ((List.finRange n).map fun u' : Fin n ↦ DemandORQuery.mk u' st.R)[u.1]'(by simp) =
      ⟨u, st.R⟩ := by
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  rw [hget, demOR_eq_true_iff]
  have hiff : (∃ v ∈ st.R, G (u, v) = true) ↔ (leftNeighborsIn G st.R u).Nonempty := by
    constructor
    · rintro ⟨v, hvR, hG⟩; exact ⟨v, mem_leftNeighborsIn.mpr ⟨hvR, hG⟩⟩
    · rintro ⟨v, hv⟩; exact ⟨v, (mem_leftNeighborsIn.mp hv).1, (mem_leftNeighborsIn.mp hv).2⟩
  rw [hiff]

/-- **Corollary `cor:demand-or-vertex-cover`** (`or-query-ub.tex:236`):
For every fixed `ε > 0` and `c > 0`, for all sufficiently large `n`, with
`k + 1 = ⌈2 log n / log log n⌉ + 1` rounds and at most `28 (c + 5) n (log₂ n + 2)³` Demand-OR
queries per round, there is a randomised Demand-OR algorithm that always outputs a valid vertex
cover of `G` and achieves size at most `(2 + ε) * minVertexCoverSize G` with probability at least
`1 - n ^ (-c)` on every `n × n` bipartite graph `G`. -/
theorem demand_or_vertex_cover_approx {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
      let Q := n * 1 * samplerQueryCount n (samplerTrials ((n : ℝ) ^ (-(c + 4))))
      (Q : ℝ) ≤ 28 * (c + 5) * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 3 ∧
      ∃ (Ω : Type) (_ : Fintype Ω)
        (alg : RandDemandORAlg n (k + 1) Q Ω (VertexCover (Fin n) (Fin n))),
        (∀ (ω : Ω) (G : BipartiteGraph n), IsVertexCover G ((alg.alg ω).eval G)) ∧
        ∀ G : BipartiteGraph n,
          1 - (n : ℝ) ^ (-c) ≤
            pmfProb alg.dist
              {ω | (((alg.alg ω).eval G).size : ℝ) ≤ (2 + ε) * (minVertexCoverSize G : ℝ)} := by
  classical
  obtain ⟨N₁, hN₁⟩ := highStateAt_vertex_cover_prob hε (by linarith : 0 < c + 1)
  refine ⟨max N₁ 27, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn27 : 27 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  set k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
  set δ : ℝ := (n : ℝ) ^ (-(c + 4))
  set T := samplerTrials δ
  set Q := n * 1 * samplerQueryCount n T
  have hn_le_Q : n ≤ Q := by
    have hsq : 1 ≤ samplerQueryCount n T := one_le_samplerQueryCount n T
    dsimp only [Q]; nlinarith
  let alg : RandDemandORAlg n (k + 1) Q (OrHighTape n k 1 T) (VertexCover (Fin n) (Fin n)) :=
    { dist := pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ samplerDist n T
      alg := fun ω ↦
        (orHighDetAlgCore hn_pos ω k 0 (Nat.zero_add k) (GreedyState.init n)).bind fun st ↦
          (orVertexCoverPostRound st).weakenBudget hn_le_Q }
  have heval : ∀ (ω : OrHighTape n k 1 T) (G : BipartiteGraph n),
      (alg.alg ω).eval G = stateVertexCover G (orHighStateAt hn_pos G ω (k * n) le_rfl) := by
    intro ω G
    change ((orHighDetAlgCore hn_pos ω k 0 (Nat.zero_add k) (GreedyState.init n)).bind fun st ↦
        (orVertexCoverPostRound st).weakenBudget hn_le_Q).eval G = _
    rw [DetDemandORAlg.eval_bind, DetDemandORAlg.eval_weakenBudget, orVertexCoverPostRound_eval]
    have h0 : GreedyState.init n = orHighStateAt hn_pos G ω (0 * n) (by omega) := by
      simp [orHighStateAt_zero]
    rw [h0, orHighDetAlgCore_eval_eq hn_pos G ω k 0 (Nat.zero_add k)]
    congr 2; ring
  refine ⟨whp_sampler_query_budget_le (by omega) hc, OrHighTape n k 1 T, inferInstance, alg, ?_, ?_⟩
  · intro ω G
    rw [heval ω G]
    have hinv := orHighStateAt_inv hn_pos G ω (k * n) le_rfl
    exact stateVertexCover_isVertexCover G _ hinv.2.1 hinv.2.2.1
  · intro G
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hnpos _
    have hT_ge : 8 * Real.log (1 / δ) ≤ (T : ℝ) := eight_mul_log_le_samplerTrials δ
    set φ : GreedyState n → ℝ := fun st ↦
      if ((stateVertexCover G st).size : ℝ) ≤ (2 + ε) * (minVertexCoverSize G : ℝ) then 1 else 0
    have hφ_Icc : ∀ s, φ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
      dsimp only [φ]; split_ifs <;> norm_num
    have htv := orHighStateAt_tv_le (k := k) hn_pos G hδ0 hT_ge φ hφ_Icc
    have hreal_eq : pmfProb alg.dist
        {ω | (((alg.alg ω).eval G).size : ℝ) ≤ (2 + ε) * (minVertexCoverSize G : ℝ)} =
        pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ samplerDist n T)
          (fun ω ↦ φ (orHighStateAt hn_pos G ω (k * n) le_rfl)) := by
      rw [pmfProb_eq_expect]
      refine pmfExpect_congr_fun _ fun ω ↦ by simp [heval ω G, φ]
    have hid_ge : 1 - (n : ℝ) ^ (-(c + 1)) ≤
        pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦
            uniformOfFintype (Equiv.Perm (Fin n)))
          (fun ω ↦ φ (highStateAt hn_pos G ω (k * n) le_rfl)) := by
      have h := hN₁ n hn1 hn_pos G
      rw [pmfProb_eq_expect] at h
      exact h
    -- Same `n^{-(c+1)} + (k * n) * n^{-(c+4)} ≤ n^{-c}` bound as above.
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := ceil_two_log_div_loglog_le_self hn27
    have herr_le : (n : ℝ) ^ (-(c + 1)) + ((k * n : ℕ) : ℝ) * δ ≤ (n : ℝ) ^ (-c) := by
      have h1 : (n : ℝ) ^ (-(c + 1)) = (n : ℝ) ^ (-c) / (n : ℝ) := by
        rw [← Real.rpow_sub_one hnpos.ne']; congr 1; ring
      have h2 : δ = (n : ℝ) ^ (-c) / (n : ℝ) ^ (4 : ℝ) := by
        dsimp only [δ]; rw [← Real.rpow_sub hnpos]; congr 1; ring
      have hkn_le : ((k * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        rw [Nat.cast_mul, show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) by norm_cast; ring]
        exact mul_le_mul_of_nonneg_right hk_le_n hnpos.le
      have hterm2 : ((k * n : ℕ) : ℝ) * δ ≤ (n : ℝ) ^ (-c) / (n : ℝ) ^ (2 : ℝ) := by
        rw [h2, mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hnpos _)
          (Real.rpow_pos_of_pos hnpos _)]
        have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_add hnpos]; norm_num
        rw [h4]
        have hmul := mul_le_mul_of_nonneg_right hkn_le
          (mul_nonneg (Real.rpow_nonneg hnpos.le (-c)) (Real.rpow_nonneg hnpos.le 2))
        linarith
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      have hnc_pos : 0 < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos hnpos _
      have hle1 : (n : ℝ) ^ (-c) / (n : ℝ) ≤ (n : ℝ) ^ (-c) / 2 :=
        div_le_div_of_nonneg_left hnc_pos.le (by norm_num) (by linarith)
      have hle2 : (n : ℝ) ^ (-c) / (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (-c) / 2 := by
        refine div_le_div_of_nonneg_left hnc_pos.le (by norm_num) ?_
        rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) by norm_cast; ring]
        nlinarith
      linarith
    rw [hreal_eq]
    linarith [(abs_le.mp htv).1, hid_ge, herr_le]

end Papers.arxiv_2610_18777
