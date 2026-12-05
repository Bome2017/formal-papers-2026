module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doan Dai Nguyen, Ana Bušić, "Stability in
   stochastic hypergraph matching I: necessary and sufficient criteria", arXiv:2607.23778,
   https://arxiv.org/abs/2607.23778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23778.OnlineAssignment
public import Papers.arxiv_2607_23778.OnlineNecessity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `L_+`-MaxWeight Policy and Theorem 3.1 (Section 3.3)

This module formalizes the deterministic, arrival-rate agnostic `L_+`-MaxWeight online assignment
policy and Theorem 3.1 of Doan Dai Nguyen and Ana Bušić, *Stability in stochastic hypergraph
matching I: necessary and sufficient criteria* (`arXiv:2607.23778`, `main.tex:388-390, 472-480`).

## Main definitions

* `lplusMaxWeightPair`: given reduced state `c` and arriving vertex `v`, picks an incidence pair
  `p` with `p.vertex = v` minimizing `L_+(assignStep c p) - L_+(c)`.
* `lplusMaxWeightRule` and `lplusMaxWeightKernel`: the deterministic assignment rule and Markov
  kernel on `ReducedState M`.

## Main results

* `lplusMaxWeight_drift_le`: `L_+`-MaxWeight achieves expected `L_+` drift at most that of any
  valid assignment rate `ν` (`main.tex:473`).
* `lplusMaxWeightKernel_reaches_zero`: whenever every hyperedge has size at least `2`, every
  reduced state reaches `0` under `L_+`-MaxWeight.
* `lplusMaxWeight_isPositiveRecurrent_and_stabilizes`: under `OnlCond M` and `∀ e, 2 ≤ |e|`,
  `L_+`-MaxWeight is positive recurrent at `0` and stabilizes `M`.
* `theorem_necessity_and_sufficiency_of_onlcond` (Theorem 3.1, `main.tex:477-480`):
  `IsOnlineStabilizable M ↔ OnlCond M`, with `L_+`-MaxWeight stabilization whenever `∀ e, 2 ≤ |e|`.
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Every vertex belongs to some hyperedge whenever `(eq:onlcond)` holds. -/
theorem exists_incPair_of_onlcond (M : MatchingModel V) (hOnl : OnlCond M) (v : V) :
    ∃ p : M.IncPair, p.vertex = v := by
  obtain ⟨ν, hν, _⟩ := (onlCond_iff M).1 hOnl ∅ (isSupport_empty M)
  by_contra hno
  push Not at hno
  have h0 : ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), ν p = 0 :=
    Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2 (hno p)
  linarith [hν.sum_vertex v, M.arrivalRate_pos v]

/-- Deterministic, arrival-rate agnostic `L_+`-MaxWeight assignment choice (`main.tex:388-390,
472-474`): given state `c` and arriving vertex `v`, picks an incident pair `p` with `p.vertex = v`
minimizing `L_+(assignStep c p) - L_+(c)`. -/
noncomputable def lplusMaxWeightPair (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) (c : ReducedState M) (v : V) : M.IncPair :=
  let s := Finset.univ.filter (fun p : M.IncPair => p.vertex = v)
  have hsne : s.Nonempty := by
    obtain ⟨p, hp⟩ := hcov v
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
  (Finset.exists_min_image s
    (fun p => lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) hsne).choose

/-- `lplusMaxWeightPair` chooses an incidence pair with vertex `v`. -/
theorem lplusMaxWeightPair_vertex (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) (c : ReducedState M) (v : V) :
    (lplusMaxWeightPair M hcov c v).vertex = v := by
  let s := Finset.univ.filter (fun p : M.IncPair => p.vertex = v)
  have hsne : s.Nonempty := by
    obtain ⟨p, hp⟩ := hcov v
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
  exact (Finset.mem_filter.1
    (Finset.exists_min_image s
      (fun p => lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c)
      hsne).choose_spec.1).2

/-- Optimality of `lplusMaxWeightPair`: it minimizes `L_+(assignStep c p) - L_+(c)` over all
hyperedges containing `v`. -/
theorem lplusMaxWeightPair_min (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) (c : ReducedState M)
    (p : M.IncPair) :
    lyapunovPlusState M (c.assignStep (lplusMaxWeightPair M hcov c p.vertex)) -
      lyapunovPlusState M c ≤
    lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c := by
  let s := Finset.univ.filter (fun q : M.IncPair => q.vertex = p.vertex)
  have hsne : s.Nonempty := ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩⟩
  exact (Finset.exists_min_image s
    (fun q => lyapunovPlusState M (c.assignStep q) - lyapunovPlusState M c)
    hsne).choose_spec.2 p (Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩)

/-- The deterministic assignment rate rule of `L_+`-MaxWeight: all arrival rate `μ_v` is routed to
`lplusMaxWeightPair M hcov c v`. -/
noncomputable def lplusMaxWeightRule (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) (c : ReducedState M) (p : M.IncPair) : ℝ :=
  if p = lplusMaxWeightPair M hcov c p.vertex then M.arrivalRate p.vertex else 0

/-- `lplusMaxWeightRule` is a valid assignment rate at every reduced state `c`. -/
theorem lplusMaxWeightRule_valid (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) (c : ReducedState M) :
    IsAssignmentRate M (lplusMaxWeightRule M hcov c) := by
  rw [isAssignmentRate_iff]
  refine ⟨fun p => ?_, fun v => ?_⟩
  · unfold lplusMaxWeightRule
    split_ifs
    · exact (M.arrivalRate_pos p.vertex).le
    · exact le_rfl
  · let pstar := lplusMaxWeightPair M hcov c v
    have hpv : pstar.vertex = v := lplusMaxWeightPair_vertex M hcov c v
    rw [Finset.sum_eq_single pstar]
    · simp only [lplusMaxWeightRule, hpv, pstar, ↓reduceIte]
    · intro p hp hpne
      have hpv' : p.vertex = v := (Finset.mem_filter.1 hp).2
      have hpne' : p ≠ lplusMaxWeightPair M hcov c v := hpne
      simp only [lplusMaxWeightRule, hpv', hpne', ↓reduceIte]
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ pstar, hpv⟩) hnot

/-- The deterministic `L_+`-MaxWeight Markov kernel on `ReducedState M`. -/
noncomputable def lplusMaxWeightKernel (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) :
    Kernel (ReducedState M) (ReducedState M) :=
  onlineRuleKernel M (lplusMaxWeightRule M hcov) (lplusMaxWeightRule_valid M hcov)

instance instIsMarkovKernelLplusMaxWeight (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) :
    IsMarkovKernel (lplusMaxWeightKernel M hcov) := by
  unfold lplusMaxWeightKernel
  infer_instance

/-- Lebesgue expectation of any function under `lplusMaxWeightKernel`. -/
theorem lintegral_lplusMaxWeightKernel (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v)
    (c : ReducedState M) (f : ReducedState M → ℝ≥0∞) :
    ∫⁻ y, f y ∂lplusMaxWeightKernel M hcov c =
      ∑ v : V, ENNReal.ofReal (M.arrivalRate v) *
        f (c.assignStep (lplusMaxWeightPair M hcov c v)) := by
  unfold lplusMaxWeightKernel
  rw [lintegral_onlineRuleKernel, M.sum_incPair_eq_sum_vertices]
  refine Finset.sum_congr rfl fun v _ => ?_
  let pstar := lplusMaxWeightPair M hcov c v
  have hpv : pstar.vertex = v := lplusMaxWeightPair_vertex M hcov c v
  rw [Finset.sum_eq_single pstar]
  · simp only [lplusMaxWeightRule, hpv, pstar, ↓reduceIte]
  · intro p hp hpne
    have hpv' : p.vertex = v := (Finset.mem_filter.1 hp).2
    have hpne' : p ≠ lplusMaxWeightPair M hcov c v := hpne
    simp only [lplusMaxWeightRule, hpv', hpne', ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ pstar, hpv⟩) hnot

/-- `lplusMaxWeightKernel` transitions from `c` to `c.assignStep (lplusMaxWeightPair M hcov c v)`
with positive probability for every arriving vertex `v`. -/
theorem lplusMaxWeightKernel_step_pos (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v)
    (c : ReducedState M) (v : V) :
    0 < lplusMaxWeightKernel M hcov c {c.assignStep (lplusMaxWeightPair M hcov c v)} := by
  unfold lplusMaxWeightKernel
  refine onlineRuleKernel_step_pos M (lplusMaxWeightRule M hcov) (lplusMaxWeightRule_valid M hcov)
    c (lplusMaxWeightPair M hcov c v) ?_
  simp only [lplusMaxWeightRule, lplusMaxWeightPair_vertex M hcov c v, ↓reduceIte]
  exact M.arrivalRate_pos v

/-- Drift comparison (`main.tex:473`): `L_+`-MaxWeight achieves expected `L_+` drift at most that
of ANY assignment rate `ν`. -/
theorem lplusMaxWeight_drift_le (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v) (c : ReducedState M)
    (ν : M.IncPair → ℝ) (hν : IsAssignmentRate M ν) :
    ∑ p : M.IncPair, lplusMaxWeightRule M hcov c p *
      (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) ≤
    ∑ p : M.IncPair, ν p * (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) := by
  rw [M.sum_incPair_eq_sum_vertices, M.sum_incPair_eq_sum_vertices]
  refine Finset.sum_le_sum fun v _ => ?_
  let pstar := lplusMaxWeightPair M hcov c v
  have hpv : pstar.vertex = v := lplusMaxWeightPair_vertex M hcov c v
  have hL :
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
        lplusMaxWeightRule M hcov c p *
          (lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c) =
      M.arrivalRate v *
        (lyapunovPlusState M (c.assignStep pstar) - lyapunovPlusState M c) := by
    rw [Finset.sum_eq_single pstar]
    · simp only [lplusMaxWeightRule, hpv, pstar, ↓reduceIte]
    · intro p hp hpne
      have hpv' : p.vertex = v := (Finset.mem_filter.1 hp).2
      have hpne' : p ≠ lplusMaxWeightPair M hcov c v := hpne
      simp only [lplusMaxWeightRule, hpv', hpne', ↓reduceIte, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ pstar, hpv⟩) hnot
  rw [hL, ← hν.sum_vertex v, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpv' : p.vertex = v := (Finset.mem_filter.1 hp).2
  refine mul_le_mul_of_nonneg_left ?_ (hν.nonneg p)
  dsimp only [pstar]
  rw [← hpv']
  exact lplusMaxWeightPair_min M hcov c p

/-- Level-`k` deficit: sum of `edgeDeficit` over all hyperedges of size `k`. -/
private def levelDeficit (M : MatchingModel V) (k : ℕ) (c : ReducedState M) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : M.Edge => M.edgeCard e = k), edgeDeficit M c e

/-- Key invariant of `assignStep`: assigning to `p` strictly increases
`|p.edge| * c.count p - c.edgeSum p.edge` by `|p.edge| - 1` (whether or not a match occurs). -/
private theorem assignStep_imbalance_increase (M : MatchingModel V) (c : ReducedState M)
    (p : M.IncPair) :
    ((M.edgeCard p.edge : ℝ) * ((c.assignStep p).count p : ℝ) -
      ((c.assignStep p).edgeSum p.edge : ℝ)) =
    ((M.edgeCard p.edge : ℝ) * (c.count p : ℝ) - (c.edgeSum p.edge : ℝ)) +
      ((M.edgeCard p.edge : ℝ) - 1) := by
  let flag := c.assignMatchFlag p
  have hflag_le : ∀ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge),
      flag ≤ if q = p then c.count q + 1 else c.count q := fun q hq =>
    c.assignMatchFlag_le p q (Finset.mem_filter.1 hq).2
  have hp_cnt : ((c.assignStep p).count p : ℝ) = (c.count p : ℝ) + 1 - (flag : ℝ) := by
    rw [c.assignStep_count p p]
    simp only [↓reduceIte]
    have hle : flag ≤ c.count p + 1 := by
      have := hflag_le p (Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩)
      simpa using this
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  have hsum : ((c.assignStep p).edgeSum p.edge : ℝ) =
      (c.edgeSum p.edge : ℝ) + 1 - (M.edgeCard p.edge : ℝ) * (flag : ℝ) := by
    rw [ReducedState.edgeSum_eq_sum, ReducedState.edgeSum_eq_sum, Nat.cast_sum, Nat.cast_sum]
    have hcongr :
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge),
          ((c.assignStep p).count q : ℝ) =
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge),
          ((c.count q : ℝ) + (if q = p then 1 else 0) - (flag : ℝ)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqe : q.edge = p.edge := (Finset.mem_filter.1 hq).2
      rw [c.assignStep_count p q, ite_eq_left hqe, Nat.cast_sub (hflag_le q hq)]
      by_cases hqp : q = p <;> simp [hqp]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge)).card : ℝ) =
        (M.edgeCard p.edge : ℝ) := by exact_mod_cast M.card_incPair_edge p.edge
    have hite : ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge),
        (if q = p then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq']
      simp
    rw [hcard, hite]
  rw [hp_cnt, hsum]
  ring

/-- Universal reachability of `0` under deterministic `L_+`-MaxWeight whenever every hyperedge has
size at least `2` (`∀ e : M.Edge, 2 ≤ M.edgeCard e`). -/
theorem lplusMaxWeightKernel_reaches_zero (M : MatchingModel V)
    (hcov : ∀ v : V, ∃ p : M.IncPair, p.vertex = v)
    (hcard2 : ∀ e : M.Edge, 2 ≤ M.edgeCard e)
    (c : ReducedState M) : (lplusMaxWeightKernel M hcov).Reaches c 0 := by
  let step : ReducedState M → V → ReducedState M :=
    fun d v => d.assignStep (lplusMaxWeightPair M hcov d v)
  have hstep_reaches : ∀ (d : ReducedState M) (v : V),
      (lplusMaxWeightKernel M hcov).Reaches d (step d v) := by
    intro d v
    rw [Kernel.reaches_def]
    refine ⟨1, ?_⟩
    rw [pow_one]
    have hpos : 0 < lplusMaxWeightRule M hcov d (lplusMaxWeightPair M hcov d v) := by
      simp only [lplusMaxWeightRule, lplusMaxWeightPair_vertex M hcov d v, ↓reduceIte]
      exact M.arrivalRate_pos v
    exact onlineRuleKernel_step_pos M _ _ d _ hpos
  -- Step 1: If all edges of size `> k` are zero in `d` and `levelDeficit M k d > 0`,
  -- we can reach `d'` keeping all edges of size `> k` zero while dropping `levelDeficit M k`.
  have hdrop_level : ∀ (k : ℕ) (d : ReducedState M),
      (∀ e : M.Edge, k < M.edgeCard e → ∀ p : M.IncPair, p.edge = e → d.count p = 0) →
      0 < levelDeficit M k d →
      ∃ d' : ReducedState M, (lplusMaxWeightKernel M hcov).Reaches d d' ∧
        (∀ e : M.Edge, k < M.edgeCard e → ∀ p : M.IncPair, p.edge = e → d'.count p = 0) ∧
        levelDeficit M k d' < levelDeficit M k d := by
    intro k d hhi hpos_def
    have hex_e₀ : ∃ e₀ : M.Edge, M.edgeCard e₀ = k ∧ 0 < d.edgeSum e₀ := by
      by_contra hno
      push Not at hno
      have hzero : levelDeficit M k d = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hek : M.edgeCard e = k := (Finset.mem_filter.1 he).2
        have hsum0 : d.edgeSum e = 0 := Nat.eq_zero_of_le_zero (hno e hek)
        have hall0 := (d.edgeSum_eq_zero_iff e).1 hsum0
        have hmax0 : edgeMax M d e = 0 := by
          rw [edgeMax_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp => (hall0 p hp).le)
        rw [edgeDeficit_eq_sum]
        exact Finset.sum_eq_zero fun p _ => by simp [hmax0]
      omega
    obtain ⟨e₀, he₀k, he₀pos⟩ := hex_e₀
    obtain ⟨u, hu, hdu0⟩ := d.exists_zero e₀
    let p₀ : M.IncPair := ⟨u, e₀, hu⟩
    have hΔ₀_le : lyapunovPlusState M (d.assignStep p₀) - lyapunovPlusState M d ≤
        ((k : ℝ) - 1) / 2 - 1 := by
      rw [lyapunovPlusState_assignStep]
      have hcnt0 : d.count p₀ = 0 := hdu0
      have hsum1 : (1 : ℝ) ≤ (d.edgeSum e₀ : ℝ) := by exact_mod_cast he₀pos
      change (M.edgeCard e₀ : ℝ) * (d.count p₀ : ℝ) - (d.edgeSum e₀ : ℝ) +
        ((M.edgeCard e₀ : ℝ) - 1) / 2 ≤ _
      rw [he₀k, hcnt0]
      linarith
    let seq : ℕ → ReducedState M := fun n => (fun x => step x u)^[n] d
    have hseq_reach : ∀ n : ℕ, (lplusMaxWeightKernel M hcov).Reaches d (seq n) := by
      intro n
      induction n with
      | zero => exact Kernel.Reaches.refl d
      | succ n ih =>
        rw [show seq (n + 1) = step (seq n) u from Function.iterate_succ_apply' _ n d]
        exact ih.trans (hstep_reaches (seq n) u)
    have hex_hit : ∃ n : ℕ, k ≤ M.edgeCard (lplusMaxWeightPair M hcov (seq n) u).edge := by
      by_contra hlt_all
      push Not at hlt_all
      have hkeep_ge : ∀ (n : ℕ) (q : M.IncPair), k ≤ M.edgeCard q.edge →
          (seq n).count q = d.count q := by
        intro n
        induction n with
        | zero => intro _ _; rfl
        | succ n ih =>
          intro q hqk
          rw [show seq (n + 1) = (seq n).assignStep (lplusMaxWeightPair M hcov (seq n) u) from
            Function.iterate_succ_apply' _ n d, ReducedState.assignStep_count]
          have hne_e : q.edge ≠ (lplusMaxWeightPair M hcov (seq n) u).edge := by
            intro heq
            have hlt := hlt_all n
            rw [← heq] at hlt
            omega
          have hne_p : q ≠ lplusMaxWeightPair M hcov (seq n) u :=
            fun h => hne_e (congrArg MatchingModel.IncPair.edge h)
          rw [ite_eq_right hne_p, ite_eq_right hne_e, Nat.sub_zero]
          exact ih q hqk
      let smallU : Finset M.IncPair :=
        Finset.univ.filter (fun p : M.IncPair => p.vertex = u ∧ M.edgeCard p.edge < k)
      let pot : ReducedState M → ℝ := fun x =>
        ∑ p ∈ smallU, (lyapunovPlusState M (x.assignStep p) - lyapunovPlusState M x)
      have hpot_inc : ∀ n : ℕ, pot (seq n) + 1 ≤ pot (seq (n + 1)) := by
        intro n
        let p_n := lplusMaxWeightPair M hcov (seq n) u
        have hpn_mem : p_n ∈ smallU :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, lplusMaxWeightPair_vertex M hcov (seq n) u,
            hlt_all n⟩
        have hstep_n : seq (n + 1) = (seq n).assignStep p_n :=
          Function.iterate_succ_apply' _ n d
        have hterm : ∀ q ∈ smallU,
            (lyapunovPlusState M ((seq (n + 1)).assignStep q) -
              lyapunovPlusState M (seq (n + 1))) =
            (lyapunovPlusState M ((seq n).assignStep q) - lyapunovPlusState M (seq n)) +
              if q = p_n then ((M.edgeCard p_n.edge : ℝ) - 1) else 0 := by
          intro q hq
          rw [hstep_n, lyapunovPlusState_assignStep, lyapunovPlusState_assignStep]
          by_cases hqp : q = p_n
          · subst hqp
            simp only [↓reduceIte]
            linarith [assignStep_imbalance_increase M (seq n) p_n]
          · simp only [hqp, ↓reduceIte, add_zero]
            have hne_e : q.edge ≠ p_n.edge := by
              intro heq
              exact hqp (MatchingModel.IncPair.ext
                ((Finset.mem_filter.1 hq).2.1.trans
                  (lplusMaxWeightPair_vertex M hcov (seq n) u).symm)
                heq)
            have hcnt_q : ((seq n).assignStep p_n).count q = (seq n).count q := by
              rw [ReducedState.assignStep_count, ite_eq_right hqp, ite_eq_right hne_e, Nat.sub_zero]
            have hsum_q : ((seq n).assignStep p_n).edgeSum q.edge = (seq n).edgeSum q.edge := by
              rw [ReducedState.edgeSum_eq_sum, ReducedState.edgeSum_eq_sum]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hre : r.edge = q.edge := (Finset.mem_filter.1 hr).2
              have hrne_e : r.edge ≠ p_n.edge := hre.symm ▸ hne_e
              have hrne : r ≠ p_n := fun h => hrne_e (congrArg MatchingModel.IncPair.edge h)
              rw [ReducedState.assignStep_count, ite_eq_right hrne, ite_eq_right hrne_e,
                Nat.sub_zero]
            rw [hcnt_q, hsum_q]
        dsimp [pot]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left hpn_mem]
        have hge2 : (2 : ℝ) ≤ (M.edgeCard p_n.edge : ℝ) := by exact_mod_cast hcard2 p_n.edge
        linarith
      have hpot_ge : ∀ n : ℕ, pot d + (n : ℝ) ≤ pot (seq n) := by
        intro n
        induction n with
        | zero => simp [seq]
        | succ n ih =>
          push_cast
          linarith [hpot_inc n]
      have hΔp₀_const : ∀ n : ℕ,
          lyapunovPlusState M ((seq n).assignStep p₀) - lyapunovPlusState M (seq n) =
          lyapunovPlusState M (d.assignStep p₀) - lyapunovPlusState M d := by
        intro n
        rw [lyapunovPlusState_assignStep, lyapunovPlusState_assignStep]
        have h1 : (seq n).count p₀ = d.count p₀ :=
          hkeep_ge n p₀ (by change k ≤ M.edgeCard e₀; omega)
        have h2 : (seq n).edgeSum p₀.edge = d.edgeSum p₀.edge := by
          rw [ReducedState.edgeSum_eq_sum, ReducedState.edgeSum_eq_sum]
          refine Finset.sum_congr rfl fun r hr => hkeep_ge n r ?_
          rw [(Finset.mem_filter.1 hr).2]
          change k ≤ M.edgeCard e₀
          omega
        rw [h1, h2]
      let Bq : M.IncPair → ℝ := fun q =>
        max (lyapunovPlusState M (d.assignStep q) - lyapunovPlusState M d)
          ((lyapunovPlusState M (d.assignStep p₀) - lyapunovPlusState M d) + (Fintype.card V : ℝ))
      have hq_upper : ∀ (n : ℕ) (q : M.IncPair), q ∈ smallU →
          lyapunovPlusState M ((seq n).assignStep q) - lyapunovPlusState M (seq n) ≤ Bq q := by
        intro n
        induction n with
        | zero =>
          intro q _
          exact le_max_left _ _
        | succ n ih =>
          intro q hq
          let p_n := lplusMaxWeightPair M hcov (seq n) u
          have hstep_n : seq (n + 1) = (seq n).assignStep p_n :=
            Function.iterate_succ_apply' _ n d
          by_cases hqp : q = p_n
          · subst hqp
            have hmin_n :
                lyapunovPlusState M ((seq n).assignStep p_n) - lyapunovPlusState M (seq n) ≤
                lyapunovPlusState M (d.assignStep p₀) - lyapunovPlusState M d := by
              rw [← hΔp₀_const n]
              exact lplusMaxWeightPair_min M hcov (seq n) p₀
            rw [hstep_n, lyapunovPlusState_assignStep]
            have hinc := assignStep_imbalance_increase M (seq n) p_n
            have hcard_le : (M.edgeCard p_n.edge : ℝ) ≤ (Fintype.card V : ℝ) :=
              Nat.cast_le.2 (M.edgeCard_le_card p_n.edge)
            have hbefore :
                (M.edgeCard p_n.edge : ℝ) * ((seq n).count p_n : ℝ) -
                  ((seq n).edgeSum p_n.edge : ℝ) + ((M.edgeCard p_n.edge : ℝ) - 1) / 2 ≤
                lyapunovPlusState M (d.assignStep p₀) - lyapunovPlusState M d := by
              rw [← lyapunovPlusState_assignStep]; exact hmin_n
            have hle_right :
                lyapunovPlusState M (d.assignStep p₀) - lyapunovPlusState M d +
                  (Fintype.card V : ℝ) ≤ Bq p_n := le_max_right _ _
            linarith
          · have hne_e : q.edge ≠ p_n.edge := by
              intro heq
              exact hqp (MatchingModel.IncPair.ext
                ((Finset.mem_filter.1 hq).2.1.trans
                  (lplusMaxWeightPair_vertex M hcov (seq n) u).symm)
                heq)
            have hcnt_q : (seq (n + 1)).count q = (seq n).count q := by
              rw [hstep_n, ReducedState.assignStep_count, ite_eq_right hqp, ite_eq_right hne_e,
                Nat.sub_zero]
            have hsum_q : (seq (n + 1)).edgeSum q.edge = (seq n).edgeSum q.edge := by
              rw [ReducedState.edgeSum_eq_sum, ReducedState.edgeSum_eq_sum]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hre : r.edge = q.edge := (Finset.mem_filter.1 hr).2
              have hrne_e : r.edge ≠ p_n.edge := hre.symm ▸ hne_e
              have hrne : r ≠ p_n := fun h => hrne_e (congrArg MatchingModel.IncPair.edge h)
              rw [hstep_n, ReducedState.assignStep_count, ite_eq_right hrne, ite_eq_right hrne_e,
                Nat.sub_zero]
            rw [lyapunovPlusState_assignStep, hcnt_q, hsum_q, ← lyapunovPlusState_assignStep]
            exact ih q hq
      have hpot_upper : ∀ n : ℕ, pot (seq n) ≤ ∑ q ∈ smallU, Bq q :=
        fun n => Finset.sum_le_sum fun q hq => hq_upper n q hq
      let N : ℕ := Nat.ceil (∑ q ∈ smallU, Bq q - pot d) + 1
      have h1 := hpot_ge N
      have h2 := hpot_upper N
      have hN : ∑ q ∈ smallU, Bq q - pot d < (N : ℝ) := by
        have := Nat.le_ceil (∑ q ∈ smallU, Bq q - pot d)
        push_cast [N]
        linarith
      linarith
    classical
    let n₀ := Nat.find hex_hit
    have hn₀_ge : k ≤ M.edgeCard (lplusMaxWeightPair M hcov (seq n₀) u).edge :=
      Nat.find_spec hex_hit
    have hn₀_min : ∀ m < n₀, M.edgeCard (lplusMaxWeightPair M hcov (seq m) u).edge < k :=
      fun m hm => not_le.1 (Nat.find_min hex_hit hm)
    have hkeep_n₀ : ∀ q : M.IncPair, k ≤ M.edgeCard q.edge → (seq n₀).count q = d.count q := by
      suffices ∀ m ≤ n₀, ∀ q : M.IncPair, k ≤ M.edgeCard q.edge → (seq m).count q = d.count q from
        this n₀ le_rfl
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ih =>
        intro hm q hqk
        rw [show seq (m + 1) = (seq m).assignStep (lplusMaxWeightPair M hcov (seq m) u) from
          Function.iterate_succ_apply' _ m d, ReducedState.assignStep_count]
        have hne_e : q.edge ≠ (lplusMaxWeightPair M hcov (seq m) u).edge := by
          intro heq
          have hlt := hn₀_min m (Nat.lt_of_succ_le hm)
          rw [← heq] at hlt
          omega
        have hne_p : q ≠ lplusMaxWeightPair M hcov (seq m) u :=
          fun h => hne_e (congrArg MatchingModel.IncPair.edge h)
        rw [ite_eq_right hne_p, ite_eq_right hne_e, Nat.sub_zero]
        exact ih (Nat.le_of_succ_le hm) q hqk
    let pStar := lplusMaxWeightPair M hcov (seq n₀) u
    have hΔ_pStar_le : lyapunovPlusState M ((seq n₀).assignStep pStar) -
        lyapunovPlusState M (seq n₀) ≤ ((k : ℝ) - 1) / 2 - 1 := by
      have hmin := lplusMaxWeightPair_min M hcov (seq n₀) p₀
      have hsame : lyapunovPlusState M ((seq n₀).assignStep p₀) - lyapunovPlusState M (seq n₀) =
          lyapunovPlusState M (d.assignStep p₀) - lyapunovPlusState M d := by
        rw [lyapunovPlusState_assignStep, lyapunovPlusState_assignStep]
        have h1 : (seq n₀).count p₀ = d.count p₀ :=
          hkeep_n₀ p₀ (by change k ≤ M.edgeCard e₀; omega)
        have h2 : (seq n₀).edgeSum p₀.edge = d.edgeSum p₀.edge := by
          rw [ReducedState.edgeSum_eq_sum, ReducedState.edgeSum_eq_sum]
          refine Finset.sum_congr rfl fun r hr => hkeep_n₀ r ?_
          rw [(Finset.mem_filter.1 hr).2]
          change k ≤ M.edgeCard e₀
          omega
        rw [h1, h2]
      exact hmin.trans (hsame ▸ hΔ₀_le)
    have hpStar_card : M.edgeCard pStar.edge = k := by
      by_contra hne
      have hgt : k < M.edgeCard pStar.edge := lt_of_le_of_ne hn₀_ge (Ne.symm hne)
      have h0_p : (seq n₀).count pStar = 0 := by
        rw [hkeep_n₀ pStar hn₀_ge]
        exact hhi pStar.edge hgt pStar rfl
      have h0_sum : (seq n₀).edgeSum pStar.edge = 0 := by
        rw [ReducedState.edgeSum_eq_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [hkeep_n₀ r (by rw [(Finset.mem_filter.1 hr).2]; exact hn₀_ge)]
        exact hhi pStar.edge hgt r (Finset.mem_filter.1 hr).2
      rw [lyapunovPlusState_assignStep, h0_p, h0_sum] at hΔ_pStar_le
      have hcast : (k : ℝ) < (M.edgeCard pStar.edge : ℝ) := Nat.cast_lt.2 hgt
      linarith
    have hpStar_lt_max : (seq n₀).count pStar < edgeMax M (seq n₀) pStar.edge := by
      by_contra hge
      push Not at hge
      have hsum_le :
          (seq n₀).edgeSum pStar.edge ≤ M.edgeCard pStar.edge * (seq n₀).count pStar := by
        rw [ReducedState.edgeSum_eq_sum]
        calc
          ∑ r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = pStar.edge), (seq n₀).count r
              ≤ ∑ _r ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = pStar.edge),
                  (seq n₀).count pStar :=
                Finset.sum_le_sum fun r hr => by
                  have hre : r.edge = pStar.edge := (Finset.mem_filter.1 hr).2
                  have hle := count_le_edgeMax M (seq n₀) r
                  rw [hre] at hle
                  exact hle.trans hge
          _ = M.edgeCard pStar.edge * (seq n₀).count pStar := by
                rw [Finset.sum_const, M.card_incPair_edge, smul_eq_mul]
      have hcast : ((seq n₀).edgeSum pStar.edge : ℝ) ≤
          (M.edgeCard pStar.edge : ℝ) * ((seq n₀).count pStar : ℝ) := by exact_mod_cast hsum_le
      rw [lyapunovPlusState_assignStep, hpStar_card] at hΔ_pStar_le
      rw [hpStar_card] at hcast
      linarith
    refine ⟨seq (n₀ + 1), hseq_reach (n₀ + 1), ?_, ?_⟩
    · intro e he q hqe
      rw [show seq (n₀ + 1) = (seq n₀).assignStep pStar from Function.iterate_succ_apply' _ n₀ d,
        ReducedState.assignStep_count]
      have hne_e : q.edge ≠ pStar.edge := by
        intro h
        rw [hqe] at h
        rw [h, hpStar_card] at he
        omega
      have hne_p : q ≠ pStar := fun h => hne_e (congrArg MatchingModel.IncPair.edge h)
      rw [ite_eq_right hne_p, ite_eq_right hne_e, Nat.sub_zero, hkeep_n₀ q (by rw [hqe]; omega)]
      exact hhi e he q hqe
    · have hsame_k : levelDeficit M k (seq n₀) = levelDeficit M k d := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hek : M.edgeCard e = k := (Finset.mem_filter.1 he).2
        have hcnt : ∀ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
            (seq n₀).count q = d.count q :=
          fun q hq => hkeep_n₀ q (by rw [(Finset.mem_filter.1 hq).2, hek])
        have hmax : edgeMax M (seq n₀) e = edgeMax M d e := by
          rw [edgeMax_eq_sup, edgeMax_eq_sup]
          exact Finset.sup_congr rfl hcnt
        rw [edgeDeficit_eq_sum, edgeDeficit_eq_sum]
        exact Finset.sum_congr rfl fun q hq => by rw [hmax, hcnt q hq]
      rw [← hsame_k, show seq (n₀ + 1) = (seq n₀).assignStep pStar from
        Function.iterate_succ_apply' _ n₀ d]
      unfold levelDeficit
      refine Finset.sum_lt_sum (fun e _ => ?_)
        ⟨pStar.edge, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpStar_card⟩,
          edgeDeficit_assignStep_lt M (seq n₀) pStar hpStar_lt_max⟩
      by_cases he : e = pStar.edge
      · subst he; exact (edgeDeficit_assignStep_lt M (seq n₀) pStar hpStar_lt_max).le
      · rw [edgeDeficit_assignStep_of_ne M (seq n₀) pStar he]
  have hclear_below : ∀ (k : ℕ) (d : ReducedState M),
      (∀ e : M.Edge, k < M.edgeCard e → ∀ p : M.IncPair, p.edge = e → d.count p = 0) →
      (lplusMaxWeightKernel M hcov).Reaches d 0 := by
    intro k
    induction k with
    | zero =>
      intro d hhi
      have hd0 : d = 0 := by
        ext p
        exact hhi p.edge (M.edgeCard_pos p.edge) p rfl
      subst hd0
      exact Kernel.Reaches.refl 0
    | succ k ih_k =>
      suffices ∀ D : ℕ, ∀ d : ReducedState M,
          (∀ e : M.Edge, k + 1 < M.edgeCard e → ∀ p : M.IncPair, p.edge = e → d.count p = 0) →
          levelDeficit M (k + 1) d = D → (lplusMaxWeightKernel M hcov).Reaches d 0 from
        fun d hhi => this (levelDeficit M (k + 1) d) d hhi rfl
      intro D
      induction D using Nat.strong_induction_on with
      | ind D ihD =>
        intro d hhi hD
        by_cases hD0 : D = 0
        · apply ih_k d
          intro e he p hpe
          by_cases hgt : k + 1 < M.edgeCard e
          · exact hhi e hgt p hpe
          · have hek : M.edgeCard e = k + 1 := by omega
            have hdef0 : levelDeficit M (k + 1) d = 0 := hD0 ▸ hD
            have he0 : edgeDeficit M d e = 0 :=
              Finset.sum_eq_zero_iff.1 hdef0 e (Finset.mem_filter.2 ⟨Finset.mem_univ e, hek⟩)
            obtain ⟨v₀, hv₀, hv0⟩ := d.exists_zero e
            let r₀ : M.IncPair := ⟨v₀, e, hv₀⟩
            have hr₀ : edgeMax M d e - d.count r₀ = 0 := by
              rw [edgeDeficit_eq_sum] at he0
              exact Finset.sum_eq_zero_iff.1 he0 r₀ (Finset.mem_filter.2 ⟨Finset.mem_univ r₀, rfl⟩)
            have hmax0 : edgeMax M d e = 0 := by
              have : d.count r₀ = 0 := hv0
              omega
            have hle : d.count p ≤ edgeMax M d e := by
              rw [← hpe]
              exact count_le_edgeMax M d p
            omega
        · obtain ⟨d', hreach', hhi', hlt'⟩ := hdrop_level (k + 1) d hhi (by omega)
          exact hreach'.trans (ihD _ (hD ▸ hlt') d' hhi' rfl)
  exact hclear_below (Fintype.card V) c fun e he _ _ =>
    absurd he (not_lt_of_ge (M.edgeCard_le_card e))

/-- **Remark 3.2 / Theorem 3.1 (Part 2, `main.tex:472-480`)**:
Under `(eq:onlcond)` and the matching assumption `∀ e : M.Edge, 2 ≤ M.edgeCard e`, deterministic
arrival-rate agnostic `L_+`-MaxWeight is positive recurrent at `0` and stabilizes `M` from every
initial buffer state. -/
theorem lplusMaxWeight_isPositiveRecurrent_and_stabilizes (M : MatchingModel V) (hOnl : OnlCond M)
    (hcard2 : ∀ e : M.Edge, 2 ≤ M.edgeCard e) :
    (lplusMaxWeightKernel M (exists_incPair_of_onlcond M hOnl)).IsPositiveRecurrent 0 ∧
      IsOnlineStabilizable M := by
  let hcov := exists_incPair_of_onlcond M hOnl
  let rule := (exists_onlcond_rule_with_gap M hOnl).choose
  let εG := (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose
  have hεpos : 0 < εG := (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.1
  have hrule : ∀ c, IsAssignmentRate M (rule c) :=
    (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.2.1
  have hgap : ∀ c p, p ∈ c.support →
      rule c p - edgeRate (rule c) p.edge / (M.edgeCard p.edge : ℝ) ≤ -εG :=
    (exists_onlcond_rule_with_gap M hOnl).choose_spec.choose_spec.2.2
  refine foster_of_online_rule_drift M (lplusMaxWeightRule M hcov)
    (lplusMaxWeightRule_valid M hcov) εG hεpos (fun c => ?_)
    (lplusMaxWeightKernel_reaches_zero M hcov hcard2)
  exact (lplusMaxWeight_drift_le M hcov c (rule c) (hrule c)).trans
    (drift_le_of_gap M c (hrule c) hεpos (hgap c))

/-- **Theorem 3.1 (`main.tex:477-480`)**:
Condition `(eq:onlcond)` is necessary and sufficient for stability within the class of online
assignment policies. Moreover, when every hyperedge has cardinality at least `2`, if `M` is
stabilizable by an online assignment policy then `L_+`-MaxWeight is positive recurrent at `0` and
stabilizes `M`. (See `counterexample_lplusMaxWeight_singleton_edge` for the necessity of `|e| ≥ 2`
for `L_+`-MaxWeight.) -/
theorem theorem_necessity_and_sufficiency_of_onlcond (M : MatchingModel V) :
    (IsOnlineStabilizable M ↔ OnlCond M) ∧
    ((∀ e : M.Edge, 2 ≤ M.edgeCard e) →
      ∀ hOnl : OnlCond M,
        (lplusMaxWeightKernel M (exists_incPair_of_onlcond M hOnl)).IsPositiveRecurrent 0) :=
  ⟨⟨lemma_necessity_online_assignment M, fun h => (lemma_sufficiency_online_assignment M h).2⟩,
    fun hcard2 hOnl => (lplusMaxWeight_isPositiveRecurrent_and_stabilizes M hOnl hcard2).1⟩

end Papers.arxiv_2607_23778

end
