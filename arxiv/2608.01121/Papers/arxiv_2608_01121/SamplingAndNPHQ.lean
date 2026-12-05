module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs
public import Papers.arxiv_2608_01121.OFMKernel
public import Papers.arxiv_2608_01121.LipschitzNoise
public import Papers.arxiv_2608_01121.HeavyHitters

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# PHQC Sampling, NP-HQ Post-Processing, and Noise-Robust Shot Bounds (`arXiv:2608.01121v1`)

This module formalizes the polynomial-time hybrid quantum--classical (`PHQC`) grid-search
selection routine, the i.i.d. hit/no-hit probability bounds and exact-recovery complexity theorem,
the noisy polytime hybrid quantum--classical (`NP-HQ`) classical repair and post-processing loop,
the CPTP noise-robustness bound linking diamond-norm gate error to noisy optimal mass and shot
complexity, and the per-layer noise threshold bound, all under standard Lean axioms.

## Main declarations

- `phqcStep`, `phqcGridSelect`, `phqcGridSelect_eq_none_iff`, `phqcGridSelect_spec`,
  `phqcGridSelect_opt_of_hit`: `PHQC` grid search with feasibility filtering and minimum-cost
  selection.
- `one_sub_pow_le_exp_neg`, `one_sub_pow_le_of_log_div_le`, `one_sub_pow_le_of_ceil_le`,
  `nohit_prob_eq_one_sub_pow`, `phqc_nohit_bound`, `phqc_hit_prob_ge`: scalar and i.i.d.
  product-measure hit/no-hit probability bounds.
- `thm_phqc_exact`, `thm_phqc_exact_constrainedMinFamily`,
  `thm_phqc_exact_ceQAOA`, `phqc_poly_shot_runtime_bound`: exact-recovery and polynomial
  shot/runtime complexity guarantees for `PHQC`.
- `nphqRepairCand`, `nphqPostProcess`, `nphqPostProcess_spec`, `nphqPostProcess_opt_of_hit`,
  `nphqPostProcess_opt_of_raw_hit`, `nphq_postprocess_ops_bound`,
  `nphq_postprocess_decomposed_ops_bound`: `NP-HQ` deterministic candidate repair, post-processing
  specification, and $O(S n^3)$ classical work bounds.
- `optimal_mass_sub_le_tv`, `optimal_mass_ge_sub_tv`, `cptp_noisy_optimal_mass_ge`,
  `thm_noise_robust`, `thm_noise_robust_cptp`, `eps_th_bound`: total-variation optimal-mass
  stability, noise-robust shot budget, and per-layer noise threshold
  bound.

## Source correspondence

- `main.tex` (`arXiv:2608.01121v1`):
  - `\label{alg:PHQC}`: `phqcStep`, `phqcGridSelect`, `phqcGridSelect_eq_none_iff`,
    `phqcGridSelect_spec`, `phqcGridSelect_opt_of_hit`.
  - `\label{lem:phqc-nohit}`: `one_sub_pow_le_exp_neg`, `one_sub_pow_le_of_log_div_le`,
    `one_sub_pow_le_of_ceil_le`, `nohit_prob_eq_one_sub_pow`, `phqc_nohit_bound`,
    `phqc_hit_prob_ge`.
  - `\label{thm:phqc-exact}`: `thm_phqc_exact`, `thm_phqc_exact_constrainedMinFamily`,
    `thm_phqc_exact_ceQAOA`, `phqc_poly_shot_runtime_bound`.
  - `\label{alg:NP-HQ}`, `\label{sec:ehqc}`: `nphqRepairCand`, `nphqPostProcess`,
    `nphqPostProcess_spec`, `nphqPostProcess_opt_of_hit`, `nphqPostProcess_opt_of_raw_hit`,
    `nphq_postprocess_ops_bound`, `nphq_postprocess_decomposed_ops_bound`.
  - `\label{thm:noise_robust}`:
    `optimal_mass_sub_le_tv`, `optimal_mass_ge_sub_tv`, `cptp_noisy_optimal_mass_ge`,
    `thm_noise_robust`, `thm_noise_robust_cptp`.
- `app3.tex`:
  - Per-layer noise threshold bound (`app3.tex:605-656`): `eps_th_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01121

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

/-! ### Section 1: PHQC Grid Search -/

section PHQCGridSearch

/-- Single update step of `PHQC`: if candidate `b` passes `feasible`, keep the
minimum-cost candidate between `acc` and `(b, cost b)` (breaking ties in favor of the earlier
candidate); otherwise leave `acc` unchanged. -/
noncomputable def phqcStep {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    (acc : Option (Cand × ℝ)) (b : Cand) : Option (Cand × ℝ) :=
  if feasible b then
    match acc with
    | none => some (b, cost b)
    | some (bBest, cBest) =>
        if cost b < cBest then some (b, cost b) else some (bBest, cBest)
  else acc

/-- Definitional unfolding of `phqcStep`. -/
lemma phqcStep_def {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ) :
    phqcStep feasible cost = fun acc b ↦
      if feasible b then
        match acc with
        | none => some (b, cost b)
        | some (bBest, cBest) =>
            if cost b < cBest then some (b, cost b) else some (bBest, cBest)
      else acc := by rfl

/-- Pointwise evaluation of `phqcStep`. -/
@[simp]
lemma phqcStep_apply {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    (acc : Option (Cand × ℝ)) (b : Cand) :
    phqcStep feasible cost acc b =
      if feasible b then
        match acc with
        | none => some (b, cost b)
        | some (bBest, cBest) =>
            if cost b < cBest then some (b, cost b) else some (bBest, cBest)
      else acc := by rfl

/-- Full `PHQC` parameter-grid search, scanning all grid points `g : Fin G`
and shots `s : Fin S` via nested `Fin.foldl` to return the lowest-cost feasible sample, if any. -/
noncomputable def phqcGridSelect {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    {G S : ℕ} (samples : Fin G → Fin S → Cand) : Option (Cand × ℝ) :=
  Fin.foldl G
    (fun acc g ↦ Fin.foldl S (fun acc' s ↦ phqcStep feasible cost acc' (samples g s)) acc)
    none

/-- Definitional unfolding of `phqcGridSelect`. -/
lemma phqcGridSelect_def {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    {G S : ℕ} (samples : Fin G → Fin S → Cand) :
    phqcGridSelect feasible cost samples =
      Fin.foldl G
        (fun acc g ↦ Fin.foldl S (fun acc' s ↦ phqcStep feasible cost acc' (samples g s)) acc)
        none := by rfl

/-- Evaluation of `phqcGridSelect`. -/
@[simp]
lemma phqcGridSelect_apply {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    {G S : ℕ} (samples : Fin G → Fin S → Cand) :
    phqcGridSelect feasible cost samples =
      Fin.foldl G
        (fun acc g ↦ Fin.foldl S (fun acc' s ↦ phqcStep feasible cost acc' (samples g s)) acc)
        none := by rfl

private lemma foldl_phqcStep_none_iff {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ) :
    ∀ {n : ℕ} (v : Fin n → Cand) (init : Option (Cand × ℝ)),
      Fin.foldl n (fun acc i ↦ phqcStep feasible cost acc (v i)) init = none ↔
        init = none ∧ ∀ i : Fin n, feasible (v i) = false
  | 0, _, init => by
      simp only [Fin.foldl_zero]
      exact ⟨fun h ↦ ⟨h, fun i ↦ Fin.elim0 i⟩, fun ⟨h, _⟩ ↦ h⟩
  | n + 1, v, init => by
      rw [Fin.foldl_succ_last]
      set prev := Fin.foldl n (fun acc i ↦ phqcStep feasible cost acc (v i.castSucc)) init
      have ih := foldl_phqcStep_none_iff feasible cost (fun i : Fin n ↦ v i.castSucc) init
      constructor
      · intro hnone
        cases hprev : prev with
        | none =>
            have h1 := ih.mp hprev
            rw [hprev, phqcStep_apply] at hnone
            cases hfeas : feasible (v (Fin.last n)) with
            | true => simp [hfeas] at hnone
            | false =>
                refine ⟨h1.1, Fin.lastCases hfeas h1.2⟩
        | some p =>
            rcases p with ⟨b', c'⟩
            rw [hprev, phqcStep_apply] at hnone
            dsimp only at hnone
            split_ifs at hnone
      · rintro ⟨rfl, hfalse⟩
        have hprev : prev = none := ih.mpr ⟨rfl, fun i ↦ hfalse i.castSucc⟩
        rw [hprev, phqcStep_apply, hfalse (Fin.last n)]
        simp

private lemma foldl_phqcStep_spec {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ) :
    ∀ {n : ℕ} (v : Fin n → Cand) (init : Option (Cand × ℝ)),
      (∀ b₀ c₀, init = some (b₀, c₀) → feasible b₀ = true ∧ c₀ = cost b₀) →
      ∀ {b : Cand} {c : ℝ},
        Fin.foldl n (fun acc i ↦ phqcStep feasible cost acc (v i)) init = some (b, c) →
          feasible b = true ∧ c = cost b ∧
            (init = some (b, c) ∨ ∃ i : Fin n, v i = b) ∧
            (∀ b₀ c₀, init = some (b₀, c₀) → c ≤ c₀) ∧
            (∀ i : Fin n, feasible (v i) = true → c ≤ cost (v i))
  | 0, _, init, hinit, b, c, hres => by
      rw [Fin.foldl_zero] at hres
      rcases hinit b c hres with ⟨hfb, hcb⟩
      refine ⟨hfb, hcb, Or.inl hres, ?_, fun i ↦ Fin.elim0 i⟩
      intro b₀ c₀ h0
      rw [hres] at h0
      cases h0
      exact le_rfl
  | n + 1, v, init, hinit, b, c, hres => by
      rw [Fin.foldl_succ_last] at hres
      set prev := Fin.foldl n (fun acc i ↦ phqcStep feasible cost acc (v i.castSucc)) init
      cases hprev : prev with
      | none =>
          have hnone := (foldl_phqcStep_none_iff feasible cost
            (fun i : Fin n ↦ v i.castSucc) init).mp hprev
          rw [hprev, phqcStep_apply] at hres
          cases hfeas : feasible (v (Fin.last n)) with
          | false => simp [hfeas] at hres
          | true =>
              simp only [hfeas, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
              rcases hres with ⟨rfl, rfl⟩
              refine ⟨hfeas, rfl, Or.inr ⟨Fin.last n, rfl⟩, ?_, ?_⟩
              · intro b₀ c₀ h0
                rw [hnone.1] at h0
                cases h0
              · refine Fin.lastCases (fun _ ↦ le_rfl) fun i hi ↦ ?_
                have hf := hnone.2 i
                simp [hf] at hi
      | some p =>
          rcases p with ⟨b', c'⟩
          have ih := foldl_phqcStep_spec feasible cost
            (fun i : Fin n ↦ v i.castSucc) init hinit hprev
          rcases ih with ⟨hfb', hcb', hor', hle_init', hmin'⟩
          rw [hprev, phqcStep_apply] at hres
          cases hfeas : feasible (v (Fin.last n)) with
          | false =>
              simp only [hfeas, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hres
              rcases hres with ⟨rfl, rfl⟩
              refine ⟨hfb', hcb', hor'.imp id fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩, hle_init', ?_⟩
              refine Fin.lastCases (fun h ↦ by simp [hfeas] at h) hmin'
          | true =>
              simp only [hfeas, ↓reduceIte] at hres
              split_ifs at hres with hlt
              · simp only [Option.some.injEq, Prod.mk.injEq] at hres
                rcases hres with ⟨rfl, rfl⟩
                refine ⟨hfeas, rfl, Or.inr ⟨Fin.last n, rfl⟩, ?_, ?_⟩
                · intro b₀ c₀ h0
                  exact hlt.le.trans (hle_init' b₀ c₀ h0)
                · refine Fin.lastCases (fun _ ↦ le_rfl) fun i hi ↦ ?_
                  exact hlt.le.trans (hmin' i hi)
              · simp only [Option.some.injEq, Prod.mk.injEq] at hres
                rcases hres with ⟨rfl, rfl⟩
                have hle_last : c' ≤ cost (v (Fin.last n)) := not_lt.mp hlt
                refine ⟨hfb', hcb', hor'.imp id fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩, hle_init', ?_⟩
                exact Fin.lastCases (fun _ ↦ hle_last) hmin'

private lemma phqcGrid_fold_none_iff {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ) :
    ∀ {G S : ℕ} (samples : Fin G → Fin S → Cand) (init : Option (Cand × ℝ)),
      Fin.foldl G
        (fun acc g ↦ Fin.foldl S (fun acc' s ↦ phqcStep feasible cost acc' (samples g s)) acc)
        init = none ↔ init = none ∧ ∀ (g : Fin G) (s : Fin S), feasible (samples g s) = false
  | 0, _, _, init => by
      simp only [Fin.foldl_zero]
      exact ⟨fun h ↦ ⟨h, fun g ↦ Fin.elim0 g⟩, fun ⟨h, _⟩ ↦ h⟩
  | G + 1, S, samples, init => by
      rw [Fin.foldl_succ_last]
      rw [foldl_phqcStep_none_iff]
      rw [phqcGrid_fold_none_iff feasible cost (fun g : Fin G ↦ samples g.castSucc) init]
      constructor
      · rintro ⟨⟨rfl, hprev⟩, hlast⟩
        exact ⟨rfl, Fin.lastCases hlast hprev⟩
      · rintro ⟨rfl, hfalse⟩
        exact ⟨⟨rfl, fun g ↦ hfalse g.castSucc⟩, hfalse (Fin.last G)⟩

private lemma phqcGrid_fold_spec {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ) :
    ∀ {G S : ℕ} (samples : Fin G → Fin S → Cand) (init : Option (Cand × ℝ)),
      (∀ b₀ c₀, init = some (b₀, c₀) → feasible b₀ = true ∧ c₀ = cost b₀) →
      ∀ {b : Cand} {c : ℝ},
        Fin.foldl G
          (fun acc g ↦ Fin.foldl S (fun acc' s ↦ phqcStep feasible cost acc' (samples g s)) acc)
          init = some (b, c) →
          feasible b = true ∧ c = cost b ∧
            (init = some (b, c) ∨ ∃ (g : Fin G) (s : Fin S), samples g s = b) ∧
            (∀ b₀ c₀, init = some (b₀, c₀) → c ≤ c₀) ∧
            (∀ (g : Fin G) (s : Fin S), feasible (samples g s) = true → c ≤ cost (samples g s))
  | 0, _, _, init, hinit, b, c, hres => by
      rw [Fin.foldl_zero] at hres
      rcases hinit b c hres with ⟨hfb, hcb⟩
      refine ⟨hfb, hcb, Or.inl hres, ?_, fun g ↦ Fin.elim0 g⟩
      intro b₀ c₀ h0
      rw [hres] at h0
      cases h0
      exact le_rfl
  | G + 1, S, samples, init, hinit, b, c, hres => by
      rw [Fin.foldl_succ_last] at hres
      set prev := Fin.foldl G
        (fun acc g ↦ Fin.foldl S
          (fun acc' s ↦ phqcStep feasible cost acc' (samples g.castSucc s)) acc)
        init
      have hprev_init : ∀ b₀ c₀, prev = some (b₀, c₀) → feasible b₀ = true ∧ c₀ = cost b₀ := by
        intro b₀ c₀ h0
        have h := phqcGrid_fold_spec feasible cost (fun g : Fin G ↦ samples g.castSucc)
          init hinit h0
        exact ⟨h.1, h.2.1⟩
      have hstep := foldl_phqcStep_spec feasible cost (samples (Fin.last G)) prev hprev_init hres
      rcases hstep with ⟨hfb, hcb, hor_step, hle_prev, hmin_last⟩
      refine ⟨hfb, hcb, ?_, ?_, ?_⟩
      · rcases hor_step with hprev_eq | ⟨s, hs⟩
        · have ih := phqcGrid_fold_spec feasible cost (fun g : Fin G ↦ samples g.castSucc)
            init hinit hprev_eq
          exact ih.2.2.1.imp id fun ⟨g, s, hgs⟩ ↦ ⟨g.castSucc, s, hgs⟩
        · exact Or.inr ⟨Fin.last G, s, hs⟩
      · intro b₀ c₀ h0
        cases hprev : prev with
        | none =>
            have hnone := (phqcGrid_fold_none_iff feasible cost
              (fun g : Fin G ↦ samples g.castSucc) init).mp hprev
            rw [hnone.1] at h0
            cases h0
        | some p =>
            rcases p with ⟨b', c'⟩
            have ih := phqcGrid_fold_spec feasible cost (fun g : Fin G ↦ samples g.castSucc)
              init hinit hprev
            exact (hle_prev b' c' hprev).trans (ih.2.2.2.1 b₀ c₀ h0)
      · refine Fin.lastCases hmin_last fun g s hs ↦ ?_
        cases hprev : prev with
        | none =>
            have hnone := (phqcGrid_fold_none_iff feasible cost
              (fun g : Fin G ↦ samples g.castSucc) init).mp hprev
            have hf := hnone.2 g s
            simp [hf] at hs
        | some p =>
            rcases p with ⟨b', c'⟩
            have ih := phqcGrid_fold_spec feasible cost (fun g : Fin G ↦ samples g.castSucc)
              init hinit hprev
            exact (hle_prev b' c' hprev).trans (ih.2.2.2.2 g s hs)

/-- `phqcGridSelect` returns `none` if and only if no sampled candidate across the entire grid
satisfies `feasible`. -/
theorem phqcGridSelect_eq_none_iff {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    {G S : ℕ} (samples : Fin G → Fin S → Cand) :
    phqcGridSelect feasible cost samples = none ↔
      ∀ (g : Fin G) (s : Fin S), feasible (samples g s) = false := by
  rw [phqcGridSelect_apply, phqcGrid_fold_none_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Correctness specification for `phqcGridSelect`: whenever it returns
`some (b, c)`, `b` is feasible, `c = cost b`, `b` appeared among the samples, and `c` is minimal
among all feasible samples. -/
theorem phqcGridSelect_spec {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    {G S : ℕ} (samples : Fin G → Fin S → Cand) {b : Cand} {c : ℝ}
    (hres : phqcGridSelect feasible cost samples = some (b, c)) :
    feasible b = true ∧ c = cost b ∧ (∃ g s, samples g s = b) ∧
      ∀ g s, feasible (samples g s) = true → c ≤ cost (samples g s) := by
  rw [phqcGridSelect_apply] at hres
  have h := phqcGrid_fold_spec feasible cost samples none (fun _ _ h0 ↦ by cases h0) hres
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2⟩
  rcases h.2.2.1 with h0 | hex
  · cases h0
  · exact hex

/-- Exact optimality of `phqcGridSelect` on a hit: if any sample `(g, s)` hits
`optSet`, whose elements are feasible with minimum feasible cost `optCost`, then `phqcGridSelect`
returns `some (b, optCost)` for some feasible candidate `b` with `cost b = optCost`. -/
theorem phqcGridSelect_opt_of_hit {Cand : Type*} (feasible : Cand → Bool) (cost : Cand → ℝ)
    {G S : ℕ} (samples : Fin G → Fin S → Cand) (optSet : Finset Cand) (optCost : ℝ)
    (hopt : ∀ x ∈ optSet, feasible x = true ∧ cost x = optCost)
    (hmin : ∀ x, feasible x = true → optCost ≤ cost x)
    (hhit : ∃ (g : Fin G) (s : Fin S), samples g s ∈ optSet) :
    ∃ b : Cand, phqcGridSelect feasible cost samples = some (b, optCost) ∧
      feasible b = true ∧ cost b = optCost := by
  rcases hhit with ⟨g, s, hmem⟩
  rcases hopt (samples g s) hmem with ⟨hfeas, hcost⟩
  have hne : phqcGridSelect feasible cost samples ≠ none := by
    intro hnone
    have hfalse := (phqcGridSelect_eq_none_iff feasible cost samples).mp hnone g s
    simp [hfeas] at hfalse
  obtain ⟨⟨b, c⟩, hres⟩ := Option.ne_none_iff_exists'.mp hne
  rcases phqcGridSelect_spec feasible cost samples hres with ⟨hfb, hcb, _, hmin_samp⟩
  have hle : c ≤ optCost := hcost ▸ hmin_samp g s hfeas
  have hge : optCost ≤ c := hcb ▸ hmin b hfb
  have hceq : c = optCost := le_antisymm hle hge
  subst hceq
  exact ⟨b, hres, hfb, hcb.symm⟩

end PHQCGridSearch

/-! ### Section 2: PHQC No-Hit Bound -/

section PHQCNoHit

/-- Elementary exponential upper bound `(1 - p) ^ S ≤ exp (-p * S)` for `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_le_exp_neg {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : ℕ) :
    (1 - p) ^ S ≤ Real.exp (-p * (S : ℝ)) := by
  have hbase : 1 - p ≤ Real.exp (-p) := Real.one_sub_le_exp_neg p
  have hpow : (1 - p) ^ S ≤ (Real.exp (-p)) ^ S :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp1) hbase S
  refine hpow.trans_eq ?_
  rw [← Real.exp_nat_mul]
  ring_nf

/-- Sample-budget reduction: if `Real.log (1 / δ) / p ≤ S` for `0 < p ≤ 1` and `δ > 0`, then
`(1 - p) ^ S ≤ δ` and `1 - δ ≤ 1 - (1 - p) ^ S`. -/
theorem one_sub_pow_le_of_log_div_le {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    {S : ℕ} (hS : Real.log (1 / δ) / p ≤ (S : ℝ)) :
    (1 - p) ^ S ≤ δ ∧ 1 - δ ≤ 1 - (1 - p) ^ S := by
  have hlog_mul : Real.log (1 / δ) ≤ p * (S : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hS hp0.le
    have h1 : p * (Real.log (1 / δ) / p) = Real.log (1 / δ) := by field_simp [hp0.ne']
    linarith
  have hneg : -p * (S : ℝ) ≤ Real.log δ := by
    rw [one_div, Real.log_inv] at hlog_mul
    linarith
  have hexp : Real.exp (-p * (S : ℝ)) ≤ δ := by
    have h := Real.exp_le_exp.mpr hneg
    rwa [Real.exp_log hδ] at h
  have hpow := (one_sub_pow_le_exp_neg hp0.le hp1 S).trans hexp
  exact ⟨hpow, by linarith⟩

/-- Ceiling sample-budget bound: if `⌈Real.log (1 / δ) / p⌉₊ ≤ S` for `0 < p ≤ 1` and `δ > 0`, then
`(1 - p) ^ S ≤ δ` and `1 - δ ≤ 1 - (1 - p) ^ S`. -/
theorem one_sub_pow_le_of_ceil_le {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    {S : ℕ} (hS : Nat.ceil (Real.log (1 / δ) / p) ≤ S) :
    (1 - p) ^ S ≤ δ ∧ 1 - δ ≤ 1 - (1 - p) ^ S :=
  one_sub_pow_le_of_log_div_le hp0 hp1 hδ (Nat.le_of_ceil_le hS)

private lemma toPMF_toMeasure_finset {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (A : Finset Ω) :
    hq.toPMF.toMeasure (A : Set Ω) = ENNReal.ofReal (∑ x ∈ A, q x) := by
  classical
  have hbi : (A : Set Ω) = ⋃ x ∈ A, ({x} : Set Ω) := by ext x; simp
  rw [hbi, measure_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
    (fun x _ ↦ measurableSet_singleton x)]
  have hpt : ∀ x : Ω, hq.toPMF.toMeasure {x} = ENNReal.ofReal (q x) := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), hq.toPMF_apply]
  simp_rw [hpt]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hq.nonneg x]

private lemma toPMF_toMeasure_finset_compl {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (A : Finset Ω) :
    hq.toPMF.toMeasure (A : Set Ω)ᶜ = ENNReal.ofReal (1 - ∑ x ∈ A, q x) := by
  have hmeas : MeasurableSet (A : Set Ω) := Finset.measurableSet A
  rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, toPMF_toMeasure_finset hq A,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Finset.sum_nonneg fun x _ ↦ hq.nonneg x)]

private lemma sum_finset_le_one {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    (A : Finset Ω) : ∑ x ∈ A, q x ≤ 1 := by
  calc ∑ x ∈ A, q x ≤ ∑ x : Ω, q x := Finset.sum_le_univ_sum_of_nonneg hq.nonneg
    _ = 1 := hq.sum_eq_one

/-- Exact i.i.d. no-hit probability: under `S` independent draws from
`q`, the probability that none falls in `optSet` equals `(1 - ∑ x ∈ optSet, q x) ^ S`. -/
theorem nohit_prob_eq_one_sub_pow {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (optSet : Finset Ω) (S : ℕ) :
    (Measure.pi fun _ : Fin S ↦ hq.toPMF.toMeasure).real {ω | ∀ s, ω s ∉ optSet} =
      (1 - ∑ x ∈ optSet, q x) ^ S := by
  let μS := Measure.pi fun _ : Fin S ↦ hq.toPMF.toMeasure
  have hset : {ω : Fin S → Ω | ∀ s, ω s ∉ optSet} =
      Set.pi Set.univ (fun _ : Fin S ↦ (optSet : Set Ω)ᶜ) := by
    ext ω; simp
  have hnonneg : 0 ≤ 1 - ∑ x ∈ optSet, q x := sub_nonneg.mpr (sum_finset_le_one hq optSet)
  rw [measureReal_def, hset, Measure.pi_pi]
  simp only [toPMF_toMeasure_finset_compl hq optSet, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow hnonneg, ENNReal.toReal_ofReal (pow_nonneg hnonneg S)]

/-- Exponential no-hit upper bound: if `p_star ≤ ∑ x ∈ optSet, q x`
with `0 ≤ p_star`, then the `S`-shot no-hit probability is at most `exp (-p_star * S)`. -/
theorem phqc_nohit_bound {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (optSet : Finset Ω)
    {p_star : ℝ} (hp0 : 0 ≤ p_star) (hp : p_star ≤ ∑ x ∈ optSet, q x) (S : ℕ) :
    (Measure.pi fun _ : Fin S ↦ hq.toPMF.toMeasure).real {ω | ∀ s, ω s ∉ optSet} ≤
      Real.exp (-p_star * (S : ℝ)) := by
  rw [nohit_prob_eq_one_sub_pow hq optSet S]
  have hm1 : ∑ x ∈ optSet, q x ≤ 1 := sum_finset_le_one hq optSet
  have hpow : (1 - ∑ x ∈ optSet, q x) ^ S ≤ (1 - p_star) ^ S :=
    pow_le_pow_left₀ (sub_nonneg.mpr hm1) (by linarith) S
  exact hpow.trans (one_sub_pow_le_exp_neg hp0 (hp.trans hm1) S)

/-- Single-grid-point hit guarantee: if `0 < p_star ≤ ∑ x ∈ optSet, q x`,
`δ > 0`, and `S ≥ ⌈log(1 / δ) / p_star⌉₊`, then at least one of `S` i.i.d. draws lands in
`optSet` with probability at least `1 - δ`. -/
theorem phqc_hit_prob_ge {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (optSet : Finset Ω)
    {p_star δ : ℝ} (hp0 : 0 < p_star) (hp : p_star ≤ ∑ x ∈ optSet, q x) (hδ : 0 < δ)
    {S : ℕ} (hS : Nat.ceil (Real.log (1 / δ) / p_star) ≤ S) :
    1 - δ ≤ (Measure.pi fun _ : Fin S ↦ hq.toPMF.toMeasure).real {ω | ∃ s, ω s ∈ optSet} := by
  let μS := Measure.pi fun _ : Fin S ↦ hq.toPMF.toMeasure
  have hcompl : {ω : Fin S → Ω | ∃ s, ω s ∈ optSet} = {ω : Fin S → Ω | ∀ s, ω s ∉ optSet}ᶜ := by
    ext ω; simp
  have hnohit_set : {ω : Fin S → Ω | ∀ s, ω s ∉ optSet} =
      Set.pi Set.univ (fun _ : Fin S ↦ (optSet : Set Ω)ᶜ) := by
    ext ω; simp
  have hmeas_nohit : MeasurableSet {ω : Fin S → Ω | ∀ s, ω s ∉ optSet} := by
    rw [hnohit_set]
    exact MeasurableSet.univ_pi fun _ ↦ (Finset.measurableSet optSet).compl
  have hprob_compl : μS.real {ω | ∃ s, ω s ∈ optSet} =
      1 - μS.real {ω | ∀ s, ω s ∉ optSet} := by
    rw [hcompl, probReal_compl_eq_one_sub hmeas_nohit]
  have hm1 : ∑ x ∈ optSet, q x ≤ 1 := sum_finset_le_one hq optSet
  have hle_p : (1 - ∑ x ∈ optSet, q x) ^ S ≤ (1 - p_star) ^ S :=
    pow_le_pow_left₀ (sub_nonneg.mpr hm1) (by linarith) S
  have hle_delta := hle_p.trans (one_sub_pow_le_of_ceil_le hp0 (hp.trans hm1) hδ hS).1
  rw [hprob_compl, nohit_prob_eq_one_sub_pow hq optSet S]
  linarith

end PHQCNoHit

/-! ### Section 3: Exact-Recovery Guarantee for PHQC -/

section PHQCExact

/-- **Theorem:** if the grid contains an index `gSharp` whose optimal
mass `∑ x ∈ optSet, q gSharp x` is at least `p_star > 0`, and each grid point receives
`S ≥ ⌈log(1 / δ) / p_star⌉₊` i.i.d. draws (`0 < δ < 1`), then `phqcGridSelect` returns an optimal
feasible candidate with cost `optCost` with probability at least `1 - δ > 0`. -/
theorem thm_phqc_exact {Cand : Type*} [Fintype Cand] [MeasurableSpace Cand]
    [MeasurableSingletonClass Cand] (feasible : Cand → Bool) (cost : Cand → ℝ)
    (optCost : ℝ) (optSet : Finset Cand)
    (hopt : ∀ x ∈ optSet, feasible x = true ∧ cost x = optCost)
    (hmin : ∀ x, feasible x = true → optCost ≤ cost x)
    {G S : ℕ} {q : Fin G → Cand → ℝ} (hq : ∀ g, IsProbDist (q g))
    (gSharp : Fin G) {p_star δ : ℝ}
    (hp0 : 0 < p_star) (hp : p_star ≤ ∑ x ∈ optSet, q gSharp x)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : Nat.ceil (Real.log (1 / δ) / p_star) ≤ S) :
    let μGS := Measure.pi fun g : Fin G ↦ Measure.pi fun _ : Fin S ↦ (hq g).toPMF.toMeasure
    1 - δ ≤ μGS.real {ω | ∃ b, phqcGridSelect feasible cost ω = some (b, optCost) ∧
      feasible b = true ∧ cost b = optCost} ∧
    0 < μGS.real {ω | ∃ b, phqcGridSelect feasible cost ω = some (b, optCost) ∧
      feasible b = true ∧ cost b = optCost} := by
  intro μGS
  let μS := Measure.pi fun _ : Fin S ↦ (hq gSharp).toPMF.toMeasure
  have mp : MeasurePreserving (Function.eval gSharp) μGS μS :=
    measurePreserving_eval (fun g : Fin G ↦ Measure.pi fun _ : Fin S ↦ (hq g).toPMF.toMeasure)
      gSharp
  let hitS : Set (Fin S → Cand) := {ω' | ∃ s, ω' s ∈ optSet}
  have hmeas_hitS : MeasurableSet hitS := by
    have hnohit : {ω' : Fin S → Cand | ∀ s, ω' s ∉ optSet} =
        Set.pi Set.univ (fun _ : Fin S ↦ (optSet : Set Cand)ᶜ) := by
      ext ω'; simp
    have hcompl : hitS = {ω' : Fin S → Cand | ∀ s, ω' s ∉ optSet}ᶜ := by
      ext ω'; simp [hitS]
    rw [hcompl]
    exact (hnohit ▸ MeasurableSet.univ_pi fun _ ↦ (Finset.measurableSet optSet).compl).compl
  have hpre : μGS.real (Function.eval gSharp ⁻¹' hitS) = μS.real hitS :=
    mp.measureReal_preimage hmeas_hitS.nullMeasurableSet
  have hsub : Function.eval gSharp ⁻¹' hitS ⊆
      {ω : Fin G → Fin S → Cand | ∃ b, phqcGridSelect feasible cost ω = some (b, optCost) ∧
        feasible b = true ∧ cost b = optCost} := by
    intro ω hω
    rcases hω with ⟨s, hs⟩
    exact phqcGridSelect_opt_of_hit feasible cost ω optSet optCost hopt hmin ⟨gSharp, s, hs⟩
  have hprob : 1 - δ ≤
      μGS.real {ω | ∃ b, phqcGridSelect feasible cost ω = some (b, optCost) ∧
        feasible b = true ∧ cost b = optCost} :=
    (phqc_hit_prob_ge (hq gSharp) optSet hp0 hp hδ0 hS).trans
      (hpre ▸ measureReal_mono hsub (measure_ne_top μGS _))
  exact ⟨hprob, lt_of_lt_of_le (sub_pos.mpr hδ1) hprob⟩

/-- Specialization of `thm_phqc_exact` to a `ConstrainedMinFamily` instance `I`, using the
canonical optimal set `F.optSet I` and optimal value `F.optCost I`. -/
theorem thm_phqc_exact_constrainedMinFamily {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι)
    [DecidableEq (F.Cand I)] [MeasurableSpace (F.Cand I)] [MeasurableSingletonClass (F.Cand I)]
    {G S : ℕ} {q : Fin G → F.Cand I → ℝ} (hq : ∀ g, IsProbDist (q g))
    (gSharp : Fin G) {p_star δ : ℝ}
    (hp0 : 0 < p_star) (hp : p_star ≤ ∑ x ∈ F.optSet I, q gSharp x)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : Nat.ceil (Real.log (1 / δ) / p_star) ≤ S) :
    let μGS := Measure.pi fun g : Fin G ↦ Measure.pi fun _ : Fin S ↦ (hq g).toPMF.toMeasure
    let feas := fun x : F.Cand I ↦ decide (x ∈ F.feasible I)
    1 - δ ≤ μGS.real {ω | ∃ b, phqcGridSelect feas (F.cost I) ω = some (b, F.optCost I) ∧
      b ∈ F.optSet I} ∧
    0 < μGS.real {ω | ∃ b, phqcGridSelect feas (F.cost I) ω = some (b, F.optCost I) ∧
      b ∈ F.optSet I} := by
  intro μGS feas
  have hopt : ∀ x ∈ F.optSet I, feas x = true ∧ F.cost I x = F.optCost I := by
    intro x hx
    rw [ConstrainedMinFamily.mem_optSet] at hx
    exact ⟨decide_eq_true hx.1, hx.2⟩
  have hmin : ∀ x, feas x = true → F.optCost I ≤ F.cost I x := by
    intro x hx
    rw [ConstrainedMinFamily.optCost_def]
    exact Finset.inf'_le (F.cost I) (of_decide_eq_true hx)
  have hmain := thm_phqc_exact feas (F.cost I) (F.optCost I) (F.optSet I) hopt hmin
    hq gSharp hp0 hp hδ0 hδ1 hS
  refine ⟨hmain.1.trans (measureReal_mono ?_ (measure_ne_top _ _)),
    lt_of_lt_of_le (sub_pos.mpr hδ1)
      (hmain.1.trans (measureReal_mono ?_ (measure_ne_top _ _)))⟩
  all_goals
    intro ω ⟨b, hsel, hfb, hcb⟩
    exact ⟨b, hsel, ConstrainedMinFamily.mem_optSet.mpr ⟨of_decide_eq_true hfb, hcb⟩⟩


/-- Specialization of `thm_phqc_exact` to a grid of `CE--QAOA` angle schedules `(βGrid, γGrid)`
on an `OFMKernel` instance `K`, using `K.optSet`, `K.optCost`, and `ceQAOAOptMass`. -/
theorem thm_phqc_exact_ceQAOA {m nLoc p : ℕ} (K : OFMKernel m nLoc)
    {G S : ℕ} (βGrid γGrid : Fin G → Fin p → ℝ)
    (gSharp : Fin G) {p_star δ : ℝ}
    (hp0 : 0 < p_star) (hp : p_star ≤ ceQAOAOptMass K (βGrid gSharp) (γGrid gSharp))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : Nat.ceil (Real.log (1 / δ) / p_star) ≤ S) :
    let μGS := Measure.pi fun g : Fin G ↦
      Measure.pi fun _ : Fin S ↦ (isProbDist_ceQAOADist K (βGrid g) (γGrid g)).toPMF.toMeasure
    let feas := fun x : Fin m → Fin nLoc ↦ decide (x ∈ K.feasible)
    1 - δ ≤ μGS.real {ω | ∃ b, phqcGridSelect feas K.hObj ω = some (b, K.optCost) ∧
      b ∈ K.optSet} ∧
    0 < μGS.real {ω | ∃ b, phqcGridSelect feas K.hObj ω = some (b, K.optCost) ∧
      b ∈ K.optSet} := by
  intro μGS feas
  let q : Fin G → (Fin m → Fin nLoc) → ℝ := fun g ↦ ceQAOADist K (βGrid g) (γGrid g)
  have hopt : ∀ x ∈ K.optSet, feas x = true ∧ K.hObj x = K.optCost := by
    intro x hx
    rw [OFMKernel.mem_optSet] at hx
    exact ⟨decide_eq_true hx.1, hx.2⟩
  have hmin : ∀ x, feas x = true → K.optCost ≤ K.hObj x := by
    intro x hx
    rw [OFMKernel.optCost_def]
    exact Finset.inf'_le K.hObj (of_decide_eq_true hx)
  have hp' : p_star ≤ ∑ x ∈ K.optSet, q gSharp x := by
    simpa [q, ceQAOAOptMass_def] using hp
  have hmain := thm_phqc_exact feas K.hObj K.optCost K.optSet hopt hmin
    (fun g ↦ isProbDist_ceQAOADist K (βGrid g) (γGrid g)) gSharp hp0 hp' hδ0 hδ1 hS
  refine ⟨hmain.1.trans (measureReal_mono ?_ (measure_ne_top _ _)),
    lt_of_lt_of_le (sub_pos.mpr hδ1)
      (hmain.1.trans (measureReal_mono ?_ (measure_ne_top _ _)))⟩
  all_goals
    intro ω ⟨b, hsel, hfb, hcb⟩
    exact ⟨b, hsel, OFMKernel.mem_optSet.mpr ⟨of_decide_eq_true hfb, hcb⟩⟩

/-- Polynomial shot and runtime bound for `PHQC`: if
`p_star ≥ n ^ (-k)` and grid size `G ≤ C_G * n ^ d`, then the required per-point shots
`S₀ = ⌈log(1 / δ) / p_star⌉₊` satisfy `S₀ ≤ n ^ k * log(1 / δ) + 1`, total shots satisfy
`G * S₀ ≤ C_G * n ^ d * (n ^ k * log(1 / δ) + 1)`, and total runtime with per-shot cost
`T_step ≤ C_T * n ^ r` is `O(n ^ (d + k + r) * log(1 / δ) + n ^ (d + r))`. -/
theorem phqc_poly_shot_runtime_bound {n G : ℕ} {k d r p_star δ C_G C_T T_step : ℝ}
    (hn : 1 ≤ n) (hp_star : (n : ℝ) ^ (-k) ≤ p_star)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC_G : 0 ≤ C_G) (hG : (G : ℝ) ≤ C_G * (n : ℝ) ^ d)
    (hT0 : 0 ≤ T_step) (hT : T_step ≤ C_T * (n : ℝ) ^ r) :
    let S₀ := Nat.ceil (Real.log (1 / δ) / p_star)
    (S₀ : ℝ) ≤ (n : ℝ) ^ k * Real.log (1 / δ) + 1 ∧
    (G : ℝ) * (S₀ : ℝ) ≤ C_G * (n : ℝ) ^ d * ((n : ℝ) ^ k * Real.log (1 / δ) + 1) ∧
    (G : ℝ) * (S₀ : ℝ) * T_step ≤
      C_G * C_T * (n : ℝ) ^ (d + r) * ((n : ℝ) ^ k * Real.log (1 / δ) + 1) := by
  intro S₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpow_pos : 0 < (n : ℝ) ^ (-k) := Real.rpow_pos_of_pos hn_pos (-k)
  have hp_pos : 0 < p_star := hpow_pos.trans_le hp_star
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have harg_nn : 0 ≤ Real.log (1 / δ) / p_star := div_nonneg hlog_pos.le hp_pos.le
  have hceil : (S₀ : ℝ) < Real.log (1 / δ) / p_star + 1 := Nat.ceil_lt_add_one harg_nn
  have hdiv_le : Real.log (1 / δ) / p_star ≤ (n : ℝ) ^ k * Real.log (1 / δ) := by
    have h1 := div_le_div_of_nonneg_left hlog_pos.le hpow_pos hp_star
    have h2 : Real.log (1 / δ) / (n : ℝ) ^ (-k) = (n : ℝ) ^ k * Real.log (1 / δ) := by
      rw [Real.rpow_neg hn_pos.le k, div_inv_eq_mul, mul_comm]
    exact h1.trans_eq h2
  have hS₀ : (S₀ : ℝ) ≤ (n : ℝ) ^ k * Real.log (1 / δ) + 1 := hceil.le.trans (by linarith)
  have hS₀_nn : 0 ≤ (S₀ : ℝ) := Nat.cast_nonneg S₀
  have hGS : (G : ℝ) * (S₀ : ℝ) ≤ C_G * (n : ℝ) ^ d * ((n : ℝ) ^ k * Real.log (1 / δ) + 1) :=
    mul_le_mul hG hS₀ hS₀_nn (mul_nonneg hC_G (Real.rpow_nonneg hn_pos.le d))
  have hGS_nn : 0 ≤ (G : ℝ) * (S₀ : ℝ) := mul_nonneg (Nat.cast_nonneg G) hS₀_nn
  have hrhs_nn : 0 ≤ C_G * (n : ℝ) ^ d * ((n : ℝ) ^ k * Real.log (1 / δ) + 1) :=
    mul_nonneg (mul_nonneg hC_G (Real.rpow_nonneg hn_pos.le d))
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le k) hlog_pos.le) zero_le_one)
  have hrun : (G : ℝ) * (S₀ : ℝ) * T_step ≤
      C_G * C_T * (n : ℝ) ^ (d + r) * ((n : ℝ) ^ k * Real.log (1 / δ) + 1) := by
    have h1 := mul_le_mul hGS hT hT0 hrhs_nn
    refine h1.trans_eq ?_
    rw [Real.rpow_add hn_pos d r]
    ring
  exact ⟨hS₀, hGS, hrun⟩

end PHQCExact

/-! ### Section 4: NP-HQ Repair and Post-Processing -/

section NPHQ

/-- Deterministic candidate projection: preserves feasible candidates and
applies `repair` to infeasible candidates. -/
def nphqRepairCand {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (b : Cand) : Cand :=
  if feasible b then b else repair b

/-- Definitional unfolding of `nphqRepairCand`. -/
lemma nphqRepairCand_def {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand) :
    nphqRepairCand feasible repair = fun b ↦ if feasible b then b else repair b := by rfl

/-- Pointwise evaluation of `nphqRepairCand`. -/
@[simp]
lemma nphqRepairCand_apply {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (b : Cand) :
    nphqRepairCand feasible repair b = if feasible b then b else repair b := by rfl

/-- When `repair` always produces feasible candidates, `nphqRepairCand` always produces a feasible
candidate. -/
lemma feasible_nphqRepairCand {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (hrep : ∀ b, feasible (repair b) = true) (b : Cand) :
    feasible (nphqRepairCand feasible repair b) = true := by
  rw [nphqRepairCand_apply]
  split_ifs with h
  · exact h
  · exact hrep b

/-- On an already-feasible candidate, `nphqRepairCand` is the identity. -/
lemma nphqRepairCand_eq_self_of_feasible {Cand : Type*} (feasible : Cand → Bool)
    (repair : Cand → Cand) {b : Cand} (hb : feasible b = true) :
    nphqRepairCand feasible repair b = b := by
  simp [hb]

/-- Deterministic post-processing loop of `NP-HQ`: repairs each of the `S`
measured samples via `nphqRepairCand` and returns the feasible repaired sample minimizing `cost`. -/
noncomputable def nphqPostProcess {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (samples : Fin S → Cand) : Option (Cand × ℝ) :=
  Fin.foldl S
    (fun acc s ↦ phqcStep feasible cost acc (nphqRepairCand feasible repair (samples s)))
    none

/-- Definitional unfolding of `nphqPostProcess`. -/
lemma nphqPostProcess_def {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (samples : Fin S → Cand) :
    nphqPostProcess feasible repair cost samples =
      Fin.foldl S
        (fun acc s ↦ phqcStep feasible cost acc (nphqRepairCand feasible repair (samples s)))
        none := by rfl

/-- Evaluation of `nphqPostProcess`. -/
@[simp]
lemma nphqPostProcess_apply {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (samples : Fin S → Cand) :
    nphqPostProcess feasible repair cost samples =
      Fin.foldl S
        (fun acc s ↦ phqcStep feasible cost acc (nphqRepairCand feasible repair (samples s)))
        none := by rfl

/-- Specification of `nphqPostProcess`: if `0 < S` and `repair` always yields
a feasible candidate, `nphqPostProcess` always returns `some (b, c)` with `feasible b = true`,
`c = cost b`, `c ≤ cost (nphqRepairCand feasible repair (samples s))` for all `s`, and if any
repaired sample lands in a minimum-cost feasible set `optSet`, then `c = optCost` and `b ∈ optSet`.
-/
theorem nphqPostProcess_spec {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (hS : 0 < S) (samples : Fin S → Cand)
    (hrep : ∀ b, feasible (repair b) = true) :
    ∃ (b : Cand) (c : ℝ),
      nphqPostProcess feasible repair cost samples = some (b, c) ∧
      feasible b = true ∧ c = cost b ∧
      (∀ s : Fin S, c ≤ cost (nphqRepairCand feasible repair (samples s))) ∧
      (∀ (optSet : Finset Cand) (optCost : ℝ),
        (∀ x, feasible x = true → optCost ≤ cost x) →
        (∀ x, x ∈ optSet ↔ feasible x = true ∧ cost x = optCost) →
        (∃ s : Fin S, nphqRepairCand feasible repair (samples s) ∈ optSet) →
        c = optCost ∧ b ∈ optSet) := by
  let v : Fin S → Cand := fun s ↦ nphqRepairCand feasible repair (samples s)
  have hres_ne : nphqPostProcess feasible repair cost samples ≠ none := by
    intro hnone
    rw [nphqPostProcess_apply, foldl_phqcStep_none_iff] at hnone
    have h0 := hnone.2 ⟨0, hS⟩
    have ht := feasible_nphqRepairCand feasible repair hrep (samples ⟨0, hS⟩)
    rw [ht] at h0
    cases h0
  obtain ⟨⟨b, c⟩, hres⟩ := Option.ne_none_iff_exists'.mp hres_ne
  have hres' := hres
  rw [nphqPostProcess_apply] at hres'
  have hspec := foldl_phqcStep_spec feasible cost v none (fun _ _ h0 ↦ by cases h0) hres'
  rcases hspec with ⟨hfb, hcb, _, _, hmin_samp⟩
  refine ⟨b, c, hres, hfb, hcb,
    fun s ↦ hmin_samp s (feasible_nphqRepairCand feasible repair hrep (samples s)), ?_⟩
  intro optSet optCost hmin hopt ⟨s, hs⟩
  rcases (hopt (v s)).mp hs with ⟨hfs, hcs⟩
  have hle : c ≤ optCost := hcs ▸ hmin_samp s hfs
  have hge : optCost ≤ c := hcb ▸ hmin b hfb
  have hceq : c = optCost := le_antisymm hle hge
  exact ⟨hceq, (hopt b).mpr ⟨hfb, hcb.symm.trans hceq⟩⟩

/-- Corollary of `nphqPostProcess_spec` when a repaired sample lies in `optSet`. -/
theorem nphqPostProcess_opt_of_hit {Cand : Type*} (feasible : Cand → Bool) (repair : Cand → Cand)
    (cost : Cand → ℝ) {S : ℕ} (hS : 0 < S) (samples : Fin S → Cand)
    (hrep : ∀ b, feasible (repair b) = true)
    (optSet : Finset Cand) (optCost : ℝ)
    (hmin : ∀ x, feasible x = true → optCost ≤ cost x)
    (hopt : ∀ x, x ∈ optSet ↔ feasible x = true ∧ cost x = optCost)
    (hhit : ∃ s : Fin S, nphqRepairCand feasible repair (samples s) ∈ optSet) :
    ∃ b : Cand,
      nphqPostProcess feasible repair cost samples = some (b, optCost) ∧
      feasible b = true ∧ cost b = optCost ∧ b ∈ optSet := by
  rcases nphqPostProcess_spec feasible repair cost hS samples hrep with
    ⟨b, c, hres, hfb, hcb, _, hopt_impl⟩
  rcases hopt_impl optSet optCost hmin hopt hhit with ⟨rfl, hb⟩
  exact ⟨b, hres, hfb, hcb.symm, hb⟩

/-- Corollary of `nphqPostProcess_spec` when a raw sample already lies in `optSet`. -/
theorem nphqPostProcess_opt_of_raw_hit {Cand : Type*} (feasible : Cand → Bool)
    (repair : Cand → Cand) (cost : Cand → ℝ) {S : ℕ} (hS : 0 < S) (samples : Fin S → Cand)
    (hrep : ∀ b, feasible (repair b) = true)
    (optSet : Finset Cand) (optCost : ℝ)
    (hmin : ∀ x, feasible x = true → optCost ≤ cost x)
    (hopt : ∀ x, x ∈ optSet ↔ feasible x = true ∧ cost x = optCost)
    (hhit : ∃ s : Fin S, samples s ∈ optSet) :
    ∃ b : Cand,
      nphqPostProcess feasible repair cost samples = some (b, optCost) ∧
      feasible b = true ∧ cost b = optCost ∧ b ∈ optSet := by
  rcases hhit with ⟨s, hs⟩
  have hfeas : feasible (samples s) = true := ((hopt (samples s)).mp hs).1
  have hrep_hit : nphqRepairCand feasible repair (samples s) ∈ optSet := by
    rwa [nphqRepairCand_eq_self_of_feasible feasible repair hfeas]
  exact nphqPostProcess_opt_of_hit feasible repair cost hS samples hrep optSet optCost hmin hopt
    ⟨s, hrep_hit⟩

/-- Total classical post-processing operation bound:
if per-shot checking, repairing, and scoring costs at most `c_rep * n^3`, then across `S` shots
the total work is at most `c_rep * S * n^3`. -/
theorem nphq_postprocess_ops_bound {Cand : Type*} {S n : ℕ} (samples : Fin S → Cand)
    (shotWork : Cand → ℝ) {c_rep : ℝ} (hwork : ∀ b, shotWork b ≤ c_rep * (n : ℝ) ^ 3) :
    ∑ s : Fin S, shotWork (samples s) ≤ c_rep * (S : ℝ) * (n : ℝ) ^ 3 := by
  calc ∑ s : Fin S, shotWork (samples s)
      ≤ ∑ _s : Fin S, c_rep * (n : ℝ) ^ 3 := Finset.sum_le_sum fun s _ ↦ hwork (samples s)
    _ = (S : ℝ) * (c_rep * (n : ℝ) ^ 3) := by simp
    _ = c_rep * (S : ℝ) * (n : ℝ) ^ 3 := by ring

/-- Decomposed `NP-HQ` post-processing cost bound: feasibility checking in
`O(n^2)`, conditional repair in `O(n^3)`, and objective scoring in `O(n^2)` sum to at most
`(c_chk + c_rep + c_scr) * S * n^3` operations for `n ≥ 1`. -/
theorem nphq_postprocess_decomposed_ops_bound {Cand : Type*} (feasible : Cand → Bool)
    (repair : Cand → Cand) {S n : ℕ} (hn : 1 ≤ n) (samples : Fin S → Cand)
    (checkCost repairCost scoreCost : Cand → ℝ) {c_chk c_rep c_scr : ℝ}
    (hc_chk : 0 ≤ c_chk) (hc_rep : 0 ≤ c_rep) (hc_scr : 0 ≤ c_scr)
    (hchk : ∀ b, checkCost b ≤ c_chk * (n : ℝ) ^ 2)
    (hrep : ∀ b, repairCost b ≤ c_rep * (n : ℝ) ^ 3)
    (hscr : ∀ b, scoreCost b ≤ c_scr * (n : ℝ) ^ 2) :
    ∑ s : Fin S, (checkCost (samples s) +
      (if feasible (samples s) then 0 else repairCost (samples s)) +
      scoreCost (nphqRepairCand feasible repair (samples s))) ≤
        (c_chk + c_rep + c_scr) * (S : ℝ) * (n : ℝ) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hshot : ∀ b : Cand,
      checkCost b + (if feasible b then 0 else repairCost b) +
        scoreCost (nphqRepairCand feasible repair b) ≤
          (c_chk + c_rep + c_scr) * (n : ℝ) ^ 3 := by
    intro b
    have h1 : checkCost b ≤ c_chk * (n : ℝ) ^ 3 :=
      (hchk b).trans (mul_le_mul_of_nonneg_left hn23 hc_chk)
    have h2 : (if feasible b then (0 : ℝ) else repairCost b) ≤ c_rep * (n : ℝ) ^ 3 := by
      split_ifs
      · exact mul_nonneg hc_rep (pow_nonneg hn_nn 3)
      · exact hrep b
    have h3 : scoreCost (nphqRepairCand feasible repair b) ≤ c_scr * (n : ℝ) ^ 3 :=
      (hscr _).trans (mul_le_mul_of_nonneg_left hn23 hc_scr)
    linarith
  calc ∑ s : Fin S, (checkCost (samples s) +
          (if feasible (samples s) then 0 else repairCost (samples s)) +
          scoreCost (nphqRepairCand feasible repair (samples s)))
      ≤ ∑ _s : Fin S, (c_chk + c_rep + c_scr) * (n : ℝ) ^ 3 :=
          Finset.sum_le_sum fun s _ ↦ hshot (samples s)
    _ = (S : ℝ) * ((c_chk + c_rep + c_scr) * (n : ℝ) ^ 3) := by simp
    _ = (c_chk + c_rep + c_scr) * (S : ℝ) * (n : ℝ) ^ 3 := by ring

end NPHQ

/-! ### Section 5: Noise-Robust Exact-Hit Complexity -/

section NoiseRobust

/-- Total-variation stability of optimal set mass: for any probability distributions `P₀` and
`P_eps` and subset `optSet`, `|P_eps(optSet) - P₀(optSet)| ≤ d_TV(P_eps, P₀)`. -/
theorem optimal_mass_sub_le_tv {Ω : Type*} [Fintype Ω] {P₀ P_eps : Ω → ℝ}
    (hP₀ : IsProbDist P₀) (hP_eps : IsProbDist P_eps) (optSet : Finset Ω) :
    |(∑ x ∈ optSet, P_eps x) - (∑ x ∈ optSet, P₀ x)| ≤ tvDistVec P_eps P₀ := by
  rw [← Finset.sum_sub_distrib]
  exact ProbabilityTheory.abs_sum_sub_le_tvDistVec (hP_eps.sum_eq_one.trans hP₀.sum_eq_one.symm)
    optSet

/-- Lower bound on noisy optimal mass from total-variation distance:
`P₀(optSet) - d_TV(P_eps, P₀) ≤ P_eps(optSet)`. -/
lemma optimal_mass_ge_sub_tv {Ω : Type*} [Fintype Ω] {P₀ P_eps : Ω → ℝ}
    (hP₀ : IsProbDist P₀) (hP_eps : IsProbDist P_eps) (optSet : Finset Ω) :
    ∑ x ∈ optSet, P₀ x - tvDistVec P_eps P₀ ≤ ∑ x ∈ optSet, P_eps x := by
  have habs := optimal_mass_sub_le_tv hP₀ hP_eps optSet
  have hneg : ∑ x ∈ optSet, P₀ x - ∑ x ∈ optSet, P_eps x ≤ tvDistVec P_eps P₀ := by
    rw [← neg_sub]
    exact (neg_le_abs _).trans habs
  linarith

/-- CPTP noisy optimal-mass bound: instantiating
`lipschitz_noise_tv_bound_one` on a sequence of `G` noisy CPTP channels `E j` approximating ideal
CPTP channels `U j` within `ε` in diamond norm guarantees that computational-basis measurement
outputs `P_eps` and `P₀` satisfy `P₀(optSet) - (1 / 2) * G * ε ≤ P_eps(optSet)`. -/
theorem cptp_noisy_optimal_mass_ge {qDim : Type*} [Fintype qDim] (G : ℕ)
    (E U : Fin G → Module.End ℂ (Matrix qDim qDim ℂ))
    (hE : ∀ j, Matrix.IsCPTP (E j)) (hU : ∀ j, Matrix.IsCPTP (U j))
    {ε : ℝ} (hbd : ∀ j, diamondNorm (E j - U j) ≤ ε)
    {ρ₀ : Matrix qDim qDim ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (optSet : Finset qDim) :
    let P₀ : qDim → ℝ := measProbDist (seqSuperop U ρ₀)
    let P_eps : qDim → ℝ := measProbDist (seqSuperop E ρ₀)
    IsProbDist P₀ ∧ IsProbDist P_eps ∧
    tvDistVec P_eps P₀ ≤ (1 / 2 : ℝ) * (G : ℝ) * ε ∧
    ∑ x ∈ optSet, P₀ x - (1 / 2 : ℝ) * (G : ℝ) * ε ≤ ∑ x ∈ optSet, P_eps x := by
  intro P₀ P_eps
  have hP₀ : IsProbDist P₀ :=
    isProbDist_measProbDist_of_isDensityMatrix (IsCPTP.isDensityMatrix (isCPTP_seqSuperop hU) hρ₀)
  have hP_eps : IsProbDist P_eps :=
    isProbDist_measProbDist_of_isDensityMatrix (IsCPTP.isDensityMatrix (isCPTP_seqSuperop hE) hρ₀)
  have htv : tvDistVec P_eps P₀ ≤ (1 / 2 : ℝ) * (G : ℝ) * ε :=
    lipschitz_noise_tv_bound_one G E U hE hU hbd hρ₀
  have hmass : ∑ x ∈ optSet, P₀ x - (1 / 2 : ℝ) * (G : ℝ) * ε ≤ ∑ x ∈ optSet, P_eps x := by
    linarith [optimal_mass_ge_sub_tv hP₀ hP_eps optSet]
  exact ⟨hP₀, hP_eps, htv, hmass⟩

/-- **Theorem:** if `p_0 = P₀(optSet) ≥ c * n ^ (-k)` (`n > 0`,
`c > 0`, `k ≥ 0`), effective depth `G > 1`, per-layer error satisfies
`ε ≤ (2 * p_0 / G) * (1 - 1 / G)`, and
`d_TV(P_eps, P₀) ≤ (1 / 2) * G * ε`, then:
(i) `p_min = P_eps(optSet) ≥ p_0 / G ≥ (c / G) * n ^ (-k)`;
(ii) for `0 < δ < 1` and `S ≥ ⌈(G / c) * n ^ k * log(1 / δ)⌉₊`, `S` i.i.d. draws from `P_eps`
hit `optSet` with
probability at least `1 - δ`;
(iii) if `G ≤ C_G * p * n`, then `S₀ ≤ (C_G / c) * p * n ^ (k + 1) * log(1 / δ) + 1`. -/
theorem thm_noise_robust {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P₀ P_eps : Ω → ℝ}
    (hP₀ : IsProbDist P₀) (hP_eps : IsProbDist P_eps) (optSet : Finset Ω)
    {n : ℕ} {c k G ε : ℝ} (hn : 0 < n) (hc : 0 < c) (_hk : 0 ≤ k)
    (hp0_lb : c * (n : ℝ) ^ (-k) ≤ ∑ x ∈ optSet, P₀ x)
    (hG : 1 < G) (_hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 * (∑ x ∈ optSet, P₀ x) / G) * (1 - 1 / G))
    (htv : tvDistVec P_eps P₀ ≤ (1 / 2 : ℝ) * G * ε) :
    let p_0 := ∑ x ∈ optSet, P₀ x
    let p_min := ∑ x ∈ optSet, P_eps x
    p_0 / G ≤ p_min ∧
    (c / G) * (n : ℝ) ^ (-k) ≤ p_min ∧
    (∀ {δ : ℝ} {S : ℕ}, 0 < δ → δ < 1 →
      Nat.ceil ((G / c) * (n : ℝ) ^ k * Real.log (1 / δ)) ≤ S →
      1 - δ ≤ (Measure.pi fun _ : Fin S ↦ hP_eps.toPMF.toMeasure).real
        {ω | ∃ s, ω s ∈ optSet}) ∧
    (∀ {C_G δ : ℝ} {p : ℕ}, 0 < δ → δ < 1 → G ≤ C_G * (p : ℝ) * (n : ℝ) →
      ((Nat.ceil ((G / c) * (n : ℝ) ^ k * Real.log (1 / δ)) : ℕ) : ℝ) ≤
        (C_G / c) * (p : ℝ) * (n : ℝ) ^ (k + 1) * Real.log (1 / δ) + 1) := by
  intro p_0 p_min
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hG_pos : 0 < G := by linarith
  have h_halfG_ε : (1 / 2 : ℝ) * G * ε ≤ p_0 - p_0 / G := by
    have hmul := mul_le_mul_of_nonneg_left hε (by linarith : 0 ≤ (1 / 2 : ℝ) * G)
    have hid : (1 / 2 : ℝ) * G * ((2 * p_0 / G) * (1 - 1 / G)) = p_0 - p_0 / G := by
      field_simp [hG_pos.ne']
    linarith
  have hp_div_G : p_0 / G ≤ p_min := by
    have hmass := optimal_mass_ge_sub_tv hP₀ hP_eps optSet
    linarith
  have hpoly_lb : (c / G) * (n : ℝ) ^ (-k) ≤ p_min := by
    have hdiv := div_le_div_of_nonneg_right hp0_lb hG_pos.le
    have heq : c * (n : ℝ) ^ (-k) / G = (c / G) * (n : ℝ) ^ (-k) := by ring
    exact (heq ▸ hdiv).trans hp_div_G
  refine ⟨hp_div_G, hpoly_lb, ?_, ?_⟩
  · intro δ S hδ0 _hδ1 hS
    let q_low : ℝ := (c / G) * (n : ℝ) ^ (-k)
    have hq_low_pos : 0 < q_low := mul_pos (div_pos hc hG_pos) (Real.rpow_pos_of_pos hn_pos (-k))
    have hlog_eq : Real.log (1 / δ) / q_low = (G / c) * (n : ℝ) ^ k * Real.log (1 / δ) := by
      dsimp only [q_low]
      rw [Real.rpow_neg hn_pos.le k]
      have hnk_ne : (n : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos hn_pos k).ne'
      field_simp [hc.ne', hG_pos.ne', hnk_ne]
    rw [← hlog_eq] at hS
    exact phqc_hit_prob_ge hP_eps optSet hq_low_pos hpoly_lb hδ0 hS
  · intro C_G δ p hδ0 hδ1 hG_bd
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    have hpow_nn : 0 ≤ (n : ℝ) ^ k := Real.rpow_nonneg hn_pos.le k
    have hB_nn : 0 ≤ (G / c) * (n : ℝ) ^ k * Real.log (1 / δ) := by positivity
    have hceil : ((Nat.ceil ((G / c) * (n : ℝ) ^ k * Real.log (1 / δ)) : ℕ) : ℝ) <
        (G / c) * (n : ℝ) ^ k * Real.log (1 / δ) + 1 := Nat.ceil_lt_add_one hB_nn
    have hG_div : G / c ≤ C_G * (p : ℝ) * (n : ℝ) / c :=
      div_le_div_of_nonneg_right hG_bd hc.le
    have hmul : (G / c) * (n : ℝ) ^ k * Real.log (1 / δ) ≤
        (C_G * (p : ℝ) * (n : ℝ) / c) * (n : ℝ) ^ k * Real.log (1 / δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_div hpow_nn) hlog_pos.le
    have hrhs : (C_G * (p : ℝ) * (n : ℝ) / c) * (n : ℝ) ^ k * Real.log (1 / δ) =
        (C_G / c) * (p : ℝ) * (n : ℝ) ^ (k + 1) * Real.log (1 / δ) := by
      rw [Real.rpow_add_one hn_pos.ne' k]
      ring
    linarith

/-- End-to-end `CPTP` circuit instantiation of `thm_noise_robust`, deriving both output
distributions and the `TV` bound directly from `lipschitz_noise_tv_bound_one`. -/
theorem thm_noise_robust_cptp {qDim : Type*} [Fintype qDim] [MeasurableSpace qDim]
    [MeasurableSingletonClass qDim] {G : ℕ} (hG : 1 < G)
    (E U : Fin G → Module.End ℂ (Matrix qDim qDim ℂ))
    (hE : ∀ j, Matrix.IsCPTP (E j)) (hU : ∀ j, Matrix.IsCPTP (U j))
    {ρ₀ : Matrix qDim qDim ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (optSet : Finset qDim)
    {n : ℕ} {c k ε : ℝ} (hn : 0 < n) (hc : 0 < c) (hk : 0 ≤ k)
    (hbd : ∀ j, diamondNorm (E j - U j) ≤ ε)
    (hp0_lb : c * (n : ℝ) ^ (-k) ≤ ∑ x ∈ optSet, measProbDist (seqSuperop U ρ₀) x)
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 * (∑ x ∈ optSet, measProbDist (seqSuperop U ρ₀) x) / (G : ℝ)) *
      (1 - 1 / (G : ℝ))) :
    let P₀ : qDim → ℝ := measProbDist (seqSuperop U ρ₀)
    let P_eps : qDim → ℝ := measProbDist (seqSuperop E ρ₀)
    ∃ (hP_eps : IsProbDist P_eps),
      (∑ x ∈ optSet, P₀ x) / (G : ℝ) ≤ ∑ x ∈ optSet, P_eps x ∧
      (c / (G : ℝ)) * (n : ℝ) ^ (-k) ≤ ∑ x ∈ optSet, P_eps x ∧
      ∀ {δ : ℝ} {S : ℕ}, 0 < δ → δ < 1 →
        Nat.ceil (((G : ℝ) / c) * (n : ℝ) ^ k * Real.log (1 / δ)) ≤ S →
        1 - δ ≤ (Measure.pi fun _ : Fin S ↦ hP_eps.toPMF.toMeasure).real
          {ω | ∃ s, ω s ∈ optSet} := by
  intro P₀ P_eps
  rcases cptp_noisy_optimal_mass_ge G E U hE hU hbd hρ₀ optSet with
    ⟨hP₀, hP_eps, htv, _⟩
  have hGR : (1 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hmain := thm_noise_robust hP₀ hP_eps optSet hn hc hk hp0_lb hGR hε0 hε htv
  exact ⟨hP_eps, hmain.1, hmain.2.1, hmain.2.2.1⟩

/-- Appendix B.1 per-layer noise threshold bound (`app3.tex:605-656`): under
`d_TV(P_eps, P₀) ≤ L * G * ε` with `L, G > 0`, `((n : ℝ) ^ (k + 1))⁻¹ < p_0`, and
`ε ≤ (p_0 - ((n : ℝ) ^ (k + 1))⁻¹) / (L * G)`, the noisy optimal mass remains at least
`((n : ℝ) ^ (k + 1))⁻¹`, and `S ≥ ⌈log(1 / δ) / (p_0 - L * G * ε)⌉₊` shots give failure
probability at most `δ` (hit probability at least `1 - δ`). -/
theorem eps_th_bound {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P₀ P_eps : Ω → ℝ}
    (hP₀ : IsProbDist P₀) (hP_eps : IsProbDist P_eps) (optSet : Finset Ω)
    {n : ℕ} {k L G ε δ : ℝ} (hn : 0 < n) (hL : 0 < L) (hG : 0 < G)
    (_hp0_gt : ((n : ℝ) ^ (k + 1))⁻¹ < ∑ x ∈ optSet, P₀ x)
    (hε : ε ≤ (∑ x ∈ optSet, P₀ x - ((n : ℝ) ^ (k + 1))⁻¹) / (L * G))
    (htv : tvDistVec P_eps P₀ ≤ L * G * ε)
    (hδ : 0 < δ) {S : ℕ}
    (hS : Nat.ceil (Real.log (1 / δ) / (∑ x ∈ optSet, P₀ x - L * G * ε)) ≤ S) :
    let p_0 := ∑ x ∈ optSet, P₀ x
    let p_min := ∑ x ∈ optSet, P_eps x
    ((n : ℝ) ^ (k + 1))⁻¹ ≤ p_0 - L * G * ε ∧
    p_0 - L * G * ε ≤ p_min ∧
    ((n : ℝ) ^ (k + 1))⁻¹ ≤ p_min ∧
    (Measure.pi fun _ : Fin S ↦ hP_eps.toPMF.toMeasure).real {ω | ∀ s, ω s ∉ optSet} ≤ δ ∧
    1 - δ ≤ (Measure.pi fun _ : Fin S ↦ hP_eps.toPMF.toMeasure).real
      {ω | ∃ s, ω s ∈ optSet} := by
  intro p_0 p_min
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_pos : 0 < ((n : ℝ) ^ (k + 1))⁻¹ :=
    inv_pos.mpr (Real.rpow_pos_of_pos hn_pos (k + 1))
  have hLG_pos : 0 < L * G := mul_pos hL hG
  have hLGε : L * G * ε ≤ p_0 - ((n : ℝ) ^ (k + 1))⁻¹ := (le_div_iff₀' hLG_pos).mp hε
  have hinv_le_gap : ((n : ℝ) ^ (k + 1))⁻¹ ≤ p_0 - L * G * ε := by linarith
  have hgap_pos : 0 < p_0 - L * G * ε := lt_of_lt_of_le hinv_pos hinv_le_gap
  have hgap_le_min : p_0 - L * G * ε ≤ p_min := by
    linarith [optimal_mass_ge_sub_tv hP₀ hP_eps optSet]
  have hinv_le_min : ((n : ℝ) ^ (k + 1))⁻¹ ≤ p_min := hinv_le_gap.trans hgap_le_min
  have hm1 : p_min ≤ 1 := sum_finset_le_one hP_eps optSet
  have hgap_le_one : p_0 - L * G * ε ≤ 1 := hgap_le_min.trans hm1
  have hnohit_le :
      (Measure.pi fun _ : Fin S ↦ hP_eps.toPMF.toMeasure).real {ω | ∀ s, ω s ∉ optSet} ≤ δ := by
    rw [nohit_prob_eq_one_sub_pow hP_eps optSet S]
    have hpow : (1 - p_min) ^ S ≤ (1 - (p_0 - L * G * ε)) ^ S :=
      pow_le_pow_left₀ (sub_nonneg.mpr hm1) (by linarith) S
    exact hpow.trans (one_sub_pow_le_of_ceil_le hgap_pos hgap_le_one hδ hS).1
  have hhit_ge :
      1 - δ ≤ (Measure.pi fun _ : Fin S ↦ hP_eps.toPMF.toMeasure).real {ω | ∃ s, ω s ∈ optSet} :=
    phqc_hit_prob_ge hP_eps optSet hgap_pos hgap_le_min hδ hS
  exact ⟨hinv_le_gap, hgap_le_min, hinv_le_min, hnohit_le, hhit_ge⟩

end NoiseRobust

end Papers.arxiv_2608_01121
