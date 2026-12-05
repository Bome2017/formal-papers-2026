module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.CandidateGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Graph-Based Mixed-Integer Program for the Optimal Refinement Problem

This module formalizes the graph-based time-point characterisation and mixed-integer program for
the Optimal Refinement Problem (ORP), all under standard Lean axioms:

- **Arc intervals and graph-based time-point characterisation**: feasible arc intervals
  $I_{w'w} = (t' - \mathrm{req}(w), t'] \cap \mathbb{N}$ (`teArcInterval`, `teArcIntervalMin`),
  interval localization (`mem_teArcInterval_of_teGraphTimeFeasible`,
  `mem_teArcInterval_of_teGraphTimeWitness`), and the graph-based time-point equivalence
  (`all_minimalTooLong_relaxedTooLong_iff_exists_teGraphTimeWitness`).
- **Graph-based mixed-integer program**: candidate arc times `teArcCandidateTimes`, objective
  `graphORPIPObj`, feasibility predicate `GraphORPIPFeasible`, and exact equivalence with making
  all minimal too-long paths $\mathcal{T}$-relaxed too-long
  (`graphORPIP_feasible_iff_all_minimalTooLong_relaxedTooLong`).
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-! ### Private Walk and Summing Helpers -/

section PrivateHelpers

private lemma cons_comp_walk {α : Type*} {D : Digraph α} {a b c d : α}
    (p : ArrowWalk D.AdjHom a b) (e : D.AdjHom b c) (q : ArrowWalk D.AdjHom c d) :
    (p.cons e).comp q = p.comp (((ArrowWalk.nil (Q := D.AdjHom) b).cons e).comp q) := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction q with
  | nil => rfl
  | cons q' e' ih =>
    change ((p.cons e).comp q').cons e' =
      (p.comp (((ArrowWalk.nil b).cons e).comp q')).cons e'
    exact congrArg (fun r => r.cons e') ih

private lemma walkVertex_of_walk_eq' {α : Type*} {D : Digraph α} {a b : α}
    {P Q : ArrowWalk D.AdjHom a b} (h : P = Q) (i : ℕ) (hi : i ≤ P.length) :
    walkVertex P i hi = walkVertex Q i (h ▸ hi) := by
  subst h; rfl

private lemma walkVertex_comp_left' {α : Type*} {D : Digraph α} {a b c : α}
    (p : ArrowWalk D.AdjHom a b) (q : ArrowWalk D.AdjHom b c)
    {i : ℕ} (hi : i ≤ p.length) (hi' : i ≤ (p.comp q).length) :
    walkVertex (p.comp q) i hi' = walkVertex p i hi := by
  let sp := walkSplit p i hi
  have hcomp : sp.pref.comp (sp.suff.comp q) = p.comp q := by
    rw [← arrowWalk_comp_assoc, sp.comp_eq]
  have hs : walkSplit (p.comp q) i hi' =
      ⟨sp.mid, sp.pref, sp.suff.comp q, sp.pref_length, hcomp⟩ :=
    walkSplit_unique _ hi'
  rw [walkVertex_def, walkVertex_def, hs]

private lemma walkVertex_comp_right' {α : Type*} {D : Digraph α} {a b c : α}
    (p : ArrowWalk D.AdjHom a b) (q : ArrowWalk D.AdjHom b c)
    {j : ℕ} (hj : j ≤ q.length) (hj' : p.length + j ≤ (p.comp q).length) :
    walkVertex (p.comp q) (p.length + j) hj' = walkVertex q j hj := by
  let sq := walkSplit q j hj
  have hcomp : (p.comp sq.pref).comp sq.suff = p.comp q := by
    rw [arrowWalk_comp_assoc, sq.comp_eq]
  have hlen : (p.comp sq.pref).length = p.length + j := by
    rw [arrowWalk_length_comp, sq.pref_length]
  have hs : walkSplit (p.comp q) (p.length + j) hj' =
      ⟨sq.mid, p.comp sq.pref, sq.suff, hlen, hcomp⟩ :=
    walkSplit_unique _ hj'
  rw [walkVertex_def, walkVertex_def, hs]

private lemma exists_unique_of_sum_binary_eq_one {s : Finset ℕ} {f : ℕ → ℕ}
    (hbin : ∀ t ∈ s, f t = 0 ∨ f t = 1) (hsum : ∑ t ∈ s, f t = 1) :
    ∃ t₀ ∈ s, f t₀ = 1 ∧ (∀ t ∈ s, t ≠ t₀ → f t = 0) ∧ (∑ t ∈ s, t * f t) = t₀ := by
  have hne : ∃ t₀ ∈ s, f t₀ ≠ 0 := by
    by_contra h; push Not at h
    have h0 : ∑ t ∈ s, f t = 0 := Finset.sum_eq_zero h
    omega
  obtain ⟨t₀, ht₀, hft₀_ne⟩ := hne
  have hft₀ : f t₀ = 1 := (hbin t₀ ht₀).resolve_left hft₀_ne
  have hrest_sum : ∑ t ∈ s.erase t₀, f t = 0 := by
    have hsplit := Finset.add_sum_erase s f ht₀
    rw [hft₀, hsum] at hsplit; omega
  have hrest : ∀ t ∈ s, t ≠ t₀ → f t = 0 := fun t ht hne =>
    Finset.sum_eq_zero_iff.mp hrest_sum t (Finset.mem_erase.mpr ⟨hne, ht⟩)
  refine ⟨t₀, ht₀, hft₀, hrest, ?_⟩
  rw [← Finset.add_sum_erase s (fun t => t * f t) ht₀, hft₀, mul_one]
  have h0 : ∑ t ∈ s.erase t₀, t * f t = 0 := Finset.sum_eq_zero fun t ht => by
    rw [hrest t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht), mul_zero]
  omega

end PrivateHelpers

/-! ### Part 1: Arc Intervals and Graph-Based Time-Point Characterisation -/

section ArcIntervals

variable {I : SNDInstance V K}

/-- Natural-number value of the requirement $\mathrm{req}(w)$ for a timed node $w$. -/
noncomputable def candReqNat (S : SNDSolution I) (w : (V × K) × ℕ) : ℕ :=
  (candReq S w).toNat

lemma candReqNat_def (S : SNDSolution I) (w : (V × K) × ℕ) :
    candReqNat S w = (candReq S w).toNat := by rfl

/-- For every arc $w'w \in A(D_\mathcal{W})$, the requirement $\mathrm{req}(w)$ is finite and
coincides with `candReqNat S w`. -/
theorem candReq_eq_natCast_candReqNat {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) :
    candReq S w = (candReqNat S w : ℕ∞) ∧ 0 < candReqNat S w := by
  have hc := teGraph_le_candGraph S w' w hadj
  have hfin : candReq S w < ⊤ := ((teGraph_adj_iff_marking_rule hc).mp hadj).1
  obtain ⟨l, hlext, hreq⟩ := exists_isLExtendable_of_candReq_lt_top hfin
  obtain ⟨wₙ, _, hwₙ, hlat, _⟩ := (isLExtendable_iff S w l).mp hlext
  have hnat : candReqNat S w = l := by rw [candReqNat_def, hreq]; rfl
  have hlpos : 0 < l := by have := ((mem_candBoundaries_iff S wₙ).mp hwₙ).2; omega
  exact ⟨by rw [hnat, hreq], by omega⟩

/-- Every arc tail $w'$ in $D_\mathcal{W}$ has timestamp strictly below the time horizon $H$. -/
theorem time_lt_horizon_of_teGraph_adj {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : w'.2 < I.horizon := by
  have hlat := (candGraph_adj_spec (teGraph_le_candGraph S w' w hadj)).2.2.1
  have hlt := I.ldt_lt_horizon w'.1.2 w'.1.1
  rw [SNDInstance.lateness_def] at hlat
  omega

/-- Lower endpoint $\min I_{w'w} = \max(0, t' + 1 - \mathrm{req}(w))$ of the arc interval
$I_{w'w} = (t' - \mathrm{req}(w), t'] \cap \mathbb{N}$. -/
noncomputable def teArcIntervalMin (S : SNDSolution I) (w' w : (V × K) × ℕ) : ℕ :=
  w'.2 + 1 - candReqNat S w

lemma teArcIntervalMin_def (S : SNDSolution I) (w' w : (V × K) × ℕ) :
    teArcIntervalMin S w' w = w'.2 + 1 - candReqNat S w := by rfl

/-- The lower endpoint $\min I_{w'w}$ always satisfies $t' - \mathrm{req}(w) < \min I_{w'w}$ in
$\mathbb{Z}$. -/
lemma sub_candReqNat_lt_teArcIntervalMin (S : SNDSolution I) (w' w : (V × K) × ℕ) :
    (w'.2 : ℤ) - (candReqNat S w : ℤ) < (teArcIntervalMin S w' w : ℤ) := by
  rw [teArcIntervalMin_def]; omega

/-- For every arc $w'w \in A(D_\mathcal{W})$, $\min I_{w'w} \le t'$. -/
lemma teArcIntervalMin_le_time {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : teArcIntervalMin S w' w ≤ w'.2 := by
  have hpos := (candReq_eq_natCast_candReqNat hadj).2
  rw [teArcIntervalMin_def]; omega

/-- Feasible time-point interval $I_{w'w} = (t' - \mathrm{req}(w), t'] \cap \mathbb{N}$ for an arc
$w'w \in A(D_\mathcal{W})$. -/
noncomputable def teArcInterval (S : SNDSolution I) (w' w : (V × K) × ℕ) : Finset ℕ :=
  (Finset.Iic w'.2).filter (fun t => (w'.2 : ℤ) - (candReqNat S w : ℤ) < (t : ℤ))

@[simp]
lemma mem_teArcInterval_iff (S : SNDSolution I) (w' w : (V × K) × ℕ) (t : ℕ) :
    t ∈ teArcInterval S w' w ↔
      (w'.2 : ℤ) - (candReqNat S w : ℤ) < (t : ℤ) ∧ t ≤ w'.2 := by
  simp only [teArcInterval, Finset.mem_filter, Finset.mem_Iic]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- Interval membership expressed via the integer bounds $[\min I_{w'w}, t']$. -/
lemma mem_teArcInterval_iff_bounds {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) (t : ℕ) :
    t ∈ teArcInterval S w' w ↔ teArcIntervalMin S w' w ≤ t ∧ t ≤ w'.2 := by
  have hpos := (candReq_eq_natCast_candReqNat hadj).2
  rw [mem_teArcInterval_iff, teArcIntervalMin_def]
  omega

/-- Every arc $w'w \in A(D_\mathcal{W})$ has $t' \in I_{w'w}$. -/
lemma time_mem_teArcInterval {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : w'.2 ∈ teArcInterval S w' w := by
  have hpos := (candReq_eq_natCast_candReqNat hadj).2
  rw [mem_teArcInterval_iff]; omega

/-- Every arc $w'w \in A(D_\mathcal{W})$ has $\min I_{w'w} \in I_{w'w}$. -/
lemma teArcIntervalMin_mem_teArcInterval {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : teArcIntervalMin S w' w ∈ teArcInterval S w' w := by
  rw [mem_teArcInterval_iff_bounds hadj]
  exact ⟨le_rfl, teArcIntervalMin_le_time hadj⟩

/-- Every arc $w'w \in A(D_\mathcal{W})$ has a nonempty feasible interval $I_{w'w}$. -/
lemma teArcInterval_nonempty {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : (teArcInterval S w' w).Nonempty :=
  ⟨w'.2, time_mem_teArcInterval hadj⟩

/-- The minimum element of $I_{w'w}$ is `teArcIntervalMin S w' w`. -/
lemma teArcInterval_min' {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) :
    (teArcInterval S w' w).min' (teArcInterval_nonempty hadj) = teArcIntervalMin S w' w := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ _ (teArcIntervalMin_mem_teArcInterval hadj)
  · exact Finset.le_min' _ _ _ fun t ht => ((mem_teArcInterval_iff_bounds hadj t).mp ht).1

/-- The maximum element of $I_{w'w}$ is $t' = w'.2$. -/
lemma teArcInterval_max' {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) :
    (teArcInterval S w' w).max' (teArcInterval_nonempty hadj) = w'.2 := by
  refine le_antisymm ?_ ?_
  · exact Finset.max'_le _ _ _ fun t ht => ((mem_teArcInterval_iff S w' w t).mp ht).2
  · exact Finset.le_max' _ _ (time_mem_teArcInterval hadj)

/-- Every time point $t \in I_{w'w}$ for $w'w \in A(D_\mathcal{W})$ satisfies $t < H$. -/
lemma lt_horizon_of_mem_teArcInterval {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) {t : ℕ} (ht : t ∈ teArcInterval S w' w) :
    t < I.horizon :=
  lt_of_le_of_lt ((mem_teArcInterval_iff S w' w t).mp ht).2 (time_lt_horizon_of_teGraph_adj hadj)

/-- The four time-point inequalities on $D_\mathcal{W}$ (without restricting `t` to a fixed
discretisation). -/
def TEGraphTimeFeasible (S : SNDSolution I)
    (t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ) (π : ((V × K) × ℕ) → ℕ) : Prop :=
  (∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
  (∀ w' w, (teGraph S).Adj w' w → t w' w ≤ π w') ∧
  (∀ w' w, (teGraph S).Adj w' w → π w ≤ t w' w + I.travelTime w'.1.1 w.1.1) ∧
  (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))

lemma teGraphTimeFeasible_def (S : SNDSolution I)
    (t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ) (π : ((V × K) × ℕ) → ℕ) :
    TEGraphTimeFeasible S t π =
      ((∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
        (∀ w' w, (teGraph S).Adj w' w → t w' w ≤ π w') ∧
        (∀ w' w, (teGraph S).Adj w' w → π w ≤ t w' w + I.travelTime w'.1.1 w.1.1) ∧
        (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))) := by rfl

/-- Graph-based time-point witness `(t, π)` with $t(w'w) \in \mathcal{T}_{w'w}$ satisfying the four
inequalities on $D_\mathcal{W}$. -/
def TEGraphTimeWitness (S : SNDSolution I) (T : TimeDiscretisation I)
    (t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ) (π : ((V × K) × ℕ) → ℕ) : Prop :=
  (∀ w' w, (teGraph S).Adj w' w → t w' w ∈ T.points w'.1.1 w.1.1) ∧
  TEGraphTimeFeasible S t π

lemma teGraphTimeWitness_def (S : SNDSolution I) (T : TimeDiscretisation I)
    (t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ) (π : ((V × K) × ℕ) → ℕ) :
    TEGraphTimeWitness S T t π =
      ((∀ w' w, (teGraph S).Adj w' w → t w' w ∈ T.points w'.1.1 w.1.1) ∧
        TEGraphTimeFeasible S t π) := by rfl

@[simp]
lemma teGraphTimeWitness_iff (S : SNDSolution I) (T : TimeDiscretisation I)
    (t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ) (π : ((V × K) × ℕ) → ℕ) :
    TEGraphTimeWitness S T t π ↔
      (∀ w' w, (teGraph S).Adj w' w → t w' w ∈ T.points w'.1.1 w.1.1) ∧
      (∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
      (∀ w' w, (teGraph S).Adj w' w → t w' w ≤ π w') ∧
      (∀ w' w, (teGraph S).Adj w' w → π w ≤ t w' w + I.travelTime w'.1.1 w.1.1) ∧
      (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ)) := by
  rfl

/-- Every arc $w'w \in A(D_\mathcal{W})$ lies on a minimal too-long path whose final lateness
equals $\mathrm{req}(w)$. -/
theorem exists_minimalTooLong_arc_lateness_eq_candReq {S : SNDSolution I} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) :
    ∃ (p : SNDInstance.PosWalk S.dispatchGraph),
      S.IsMinimalTooLong p.walk ∧
      ∃ (k : ℕ) (hk : k < p.walk.length),
        I.walkTimedNode p.walk k hk.le = w' ∧
        I.walkTimedNode p.walk (k + 1) hk = w ∧
        I.lateness (p.dst, I.realArrivalTime p.walk) = (candReqNat S w : ℤ) := by
  have he : (candGraph S).Adj w' w := teGraph_le_candGraph S w' w hadj
  have ⟨hfin, hle⟩ := (teGraph_adj_iff_marking_rule he).mp hadj
  obtain ⟨l, hlext, hreq_eq⟩ := exists_isLExtendable_of_candReq_lt_top hfin
  obtain ⟨wₙ, P₂, hwₙ, hlat_eq, hsc₂⟩ := (isLExtendable_iff S w l).mp hlext
  have hl_eq : candReqNat S w = l := by rw [candReqNat_def, hreq_eq]; rfl
  rw [hreq_eq] at hle
  obtain ⟨w₀, P₁, hw₀, hsc₁⟩ :=
    (isSReachable_iff S w' l).mp (isSReachable_of_coe_le_candCap (candGraph_adj_spec he).1 hle)
  set P := P₁.comp (((ArrowWalk.nil (Q := (candGraph S).AdjHom) w').cons ⟨he⟩).comp P₂)
  let W := projCandWalk P
  have hlenW : W.length = P.length := projCandWalk_length P
  have hlenP : P.length = P₁.length + (1 + P₂.length) := by
    simp only [P, arrowWalk_length_comp]; rfl
  have hdisp : S.IsDispatchWalk W :=
    (S.isDispatchWalk_iff W).mpr
      (fst_mem_dispatchVertices_of_mem_candVertices ((mem_candStarts_iff S w₀).mp hw₀).1)
  have hnode_eq : ∀ (i : ℕ) (hiW : i ≤ W.length) (hiP : i ≤ P.length),
      I.walkTimedNode W i hiW = walkVertex P i hiP := fun i _ hiP =>
    (walkVertex_eq_walkTimedNode_projCandWalk P hw₀ i hiP).symm
  have hslack : ∀ (i : ℕ), 0 < i → ∀ (hi : i ≤ P.length),
      I.lateness wₙ ≤ I.slackConsumption (walkVertex P i hi) := by
    intro i hi0 hi
    by_cases hile : i ≤ P₁.length
    · rw [walkVertex_comp_left' P₁ (((ArrowWalk.nil w').cons ⟨he⟩).comp P₂) hile hi, hlat_eq]
      exact hsc₁ i hi0 hile
    · have hj : i - (P₁.length + 1) ≤ P₂.length := by omega
      have hidx : (P₁.cons ⟨he⟩).length + (i - (P₁.length + 1)) = i := by
        change (P₁.length + 1) + (i - (P₁.length + 1)) = i; omega
      rw [walkVertex_of_walk_eq' (cons_comp_walk P₁ ⟨he⟩ P₂).symm i hi,
        walkVertex_eq_of_eq _ _ (by rw [hidx]; exact (cons_comp_walk P₁ ⟨he⟩ P₂).symm ▸ hi)
          hidx.symm,
        walkVertex_comp_right' (P₁.cons ⟨he⟩) P₂ hj _, hlat_eq]
      exact hsc₂ _ hj
  have hmin : S.IsMinimalTooLong W := by
    rw [isMinimalTooLong_iff_lateness_slackConsumption hdisp]
    refine ⟨fun i hi => ?_, ?_, fun i hi0 hi => ?_⟩
    · rw [hnode_eq i hi.le (by omega)]
      exact (candGraph_adj_spec (walkVertex_adj P i (by omega))).2.2.1
    · rw [hnode_eq W.length le_rfl (by omega),
        walkVertex_eq_of_eq P (by omega) le_rfl hlenW, walkVertex_length]
      exact ((mem_candBoundaries_iff S wₙ).mp hwₙ).2
    · rw [hnode_eq i hi (by omega), hnode_eq W.length le_rfl (by omega),
        walkVertex_eq_of_eq P (by omega) le_rfl hlenW, walkVertex_length]
      exact hslack i hi0 (by omega)
  let p : SNDInstance.PosWalk S.dispatchGraph := ⟨w₀.1, wₙ.1, W, by omega⟩
  have hend : (p.dst, I.realArrivalTime p.walk) = wₙ := by
    have h1 := hnode_eq W.length le_rfl (by omega)
    rw [I.walkTimedNode_length, walkVertex_eq_of_eq P (by omega) le_rfl hlenW,
      walkVertex_length] at h1
    exact h1
  refine ⟨p, hmin, P₁.length, by change P₁.length < W.length; omega, ?_, ?_, ?_⟩
  · rw [hnode_eq P₁.length (by omega) (by omega)]
    exact walkVertex_of_comp P₁ (((ArrowWalk.nil w').cons ⟨he⟩).comp P₂) rfl
      (by change P₁.length ≤ P.length; omega)
  · rw [hnode_eq (P₁.length + 1) (by omega) (by omega),
      walkVertex_of_walk_eq' (cons_comp_walk P₁ ⟨he⟩ P₂).symm (P₁.length + 1)
        (by change P₁.length + 1 ≤ P.length; omega)]
    exact walkVertex_of_comp (P₁.cons ⟨he⟩) P₂ rfl
      (by rw [arrowWalk_length_comp]; change P₁.length + 1 ≤ (P₁.length + 1) + P₂.length; omega)
  · rw [hend, hlat_eq, hl_eq]

/-- Interval localization: any `(t, π)` satisfying the four inequalities on $D_\mathcal{W}$
satisfies $t(w'w) \in I_{w'w} = (t' - \mathrm{req}(w), t'] \cap \mathbb{N}$ for every arc
$w'w \in A(D_\mathcal{W})$. -/
theorem mem_teArcInterval_of_teGraphTimeFeasible {S : SNDSolution I}
    {t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ} {π : ((V × K) × ℕ) → ℕ}
    (hfeas : TEGraphTimeFeasible S t π) {w' w : (V × K) × ℕ} (hadj : (teGraph S).Adj w' w) :
    t w' w ∈ teArcInterval S w' w := by
  obtain ⟨hstart, hle_pi, hpi_le, hbound⟩ := hfeas
  obtain ⟨p, hp, k, hk, hw', hw, hlat⟩ := exists_minimalTooLong_arc_lateness_eq_candReq hadj
  have hprefix : ∀ (j : ℕ) (hj : j ≤ p.walk.length),
      π (I.walkTimedNode p.walk j hj) ≤ (I.walkTimedNode p.walk j hj).2 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hmem : I.walkTimedNode p.walk 0 hj ∈ teStarts S :=
        (mem_teStarts_iff S _).mpr ⟨p, hp, I.walkTimedNode_zero p.walk hj⟩
      have h0 := hstart _ hmem
      rw [I.walkTimedNode_zero] at h0 ⊢
      exact h0
    | succ j ih =>
      intro hj
      have hj' : j < p.walk.length := hj
      have hej : (teGraph S).Adj (I.walkTimedNode p.walk j hj'.le)
          (I.walkTimedNode p.walk (j + 1) hj') :=
        (teGraph_adj_iff S _ _).mpr ⟨p, hp, j, hj', rfl, rfl⟩
      have hstep := (teGraph_adj_spec hej).2.1
      have h1 := hpi_le _ _ hej
      have h2 := hle_pi _ _ hej
      have h3 := ih hj'.le
      omega
  have ht_upper : t w' w ≤ w'.2 := by
    have h1 := hle_pi w' w hadj
    have h2 := hprefix k hk.le
    rw [hw'] at h2
    omega
  have hsuffix : ∀ (d : ℕ) (hd : k + 1 + d ≤ p.walk.length),
      π (I.walkTimedNode p.walk (k + 1 + d) hd) + w'.2 ≤
        t w' w + (I.walkTimedNode p.walk (k + 1 + d) hd).2 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hnode : I.walkTimedNode p.walk (k + 1 + 0) hd = w := by
        simpa only [Nat.add_zero] using hw
      rw [hnode]
      have h1 := hpi_le w' w hadj
      have hstep := (teGraph_adj_spec hadj).2.1
      omega
    | succ d ih =>
      intro hd
      have hd' : k + 1 + d < p.walk.length := by omega
      have hej : (teGraph S).Adj (I.walkTimedNode p.walk (k + 1 + d) hd'.le)
          (I.walkTimedNode p.walk (k + 1 + d + 1) hd') :=
        (teGraph_adj_iff S _ _).mpr ⟨p, hp, k + 1 + d, hd', rfl, rfl⟩
      have hstep := (teGraph_adj_spec hej).2.1
      have h1 := hpi_le _ _ hej
      have h2 := hle_pi _ _ hej
      have h3 := ih hd'.le
      have heq : I.walkTimedNode p.walk (k + 1 + (d + 1)) hd =
          I.walkTimedNode p.walk (k + 1 + d + 1) hd' := by
        simp only [SNDInstance.walkTimedNode_def,
          walkVertex_eq_of_eq p.walk hd hd' (by omega),
          I.walkRealTime_eq_of_eq p.walk hd hd' (by omega)]
      rw [heq]; omega
  have htail := hsuffix (p.walk.length - (k + 1)) (by omega)
  have hlast : I.walkTimedNode p.walk (k + 1 + (p.walk.length - (k + 1))) (by omega) =
      (p.dst, I.realArrivalTime p.walk) := by
    rw [← I.walkTimedNode_length p.walk le_rfl, SNDInstance.walkTimedNode_def,
      SNDInstance.walkTimedNode_def]
    exact Prod.ext (walkVertex_eq_of_eq p.walk (by omega) le_rfl (by omega))
      (I.walkRealTime_eq_of_eq p.walk (by omega) le_rfl (by omega))
  rw [hlast] at htail
  have hmemB : (p.dst, I.realArrivalTime p.walk) ∈ teBoundaries S :=
    (mem_teBoundaries_iff S _).mpr ⟨p, hp, rfl⟩
  have hgt := hbound _ hmemB
  dsimp only at hgt htail
  rw [SNDInstance.lateness_apply] at hlat
  rw [mem_teArcInterval_iff]
  refine ⟨?_, ht_upper⟩
  omega

/-- Interval localization corollary for `TEGraphTimeWitness`. -/
theorem mem_teArcInterval_of_teGraphTimeWitness {S : SNDSolution I} {T : TimeDiscretisation I}
    {t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ} {π : ((V × K) × ℕ) → ℕ}
    (hwit : TEGraphTimeWitness S T t π) {w' w : (V × K) × ℕ} (hadj : (teGraph S).Adj w' w) :
    t w' w ∈ teArcInterval S w' w :=
  mem_teArcInterval_of_teGraphTimeFeasible hwit.2 hadj

/-- Graph-based time-point characterisation: assuming no single-node too-long paths, all minimal
too-long paths are $\mathcal{T}$-relaxed too-long if and only if there exists a witness `(t, π)`
satisfying `TEGraphTimeWitness S T t π`. -/
theorem all_minimalTooLong_relaxedTooLong_iff_exists_teGraphTimeWitness {S : SNDSolution I}
    (hns : S.NoSingleNodeTooLong) (T : TimeDiscretisation I) :
    (∀ (u v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      S.IsMinimalTooLong W → I.IsRelaxedTooLong T W) ↔
    ∃ (t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ) (π : ((V × K) × ℕ) → ℕ),
      TEGraphTimeWitness S T t π := by
  rw [all_minimalTooLong_relaxedTooLong_iff_teRelaxedTime_gt_ldt hns T]
  constructor
  · intro hbound
    refine ⟨fun w' w => T.roundDown w'.1.1 w.1.1 (teRelaxedTime S T w'),
      fun w => teRelaxedTime S T w, ?_⟩
    rw [teGraphTimeWitness_iff]
    refine ⟨fun w' w _ => T.roundDown_mem w'.1.1 w.1.1 _, ?_, ?_, ?_, hbound⟩
    · intro w hw
      have hemp := (inNeighborSet_teGraph_eq_empty_iff (teStarts_subset_teVertices S hw)).mpr hw
      rw [teRelaxedTime_of_inNeighborSet_empty S T hemp]
    · intro w' w _
      exact T.roundDown_le w'.1.1 w.1.1 _
    · intro w' w hadj
      exact teRelaxedTime_le_of_adj S T hadj
  · rintro ⟨t, π, hwit⟩
    rw [teGraphTimeWitness_iff] at hwit
    obtain ⟨hmemT, hstart, hle_pi, hpi_le, hbound⟩ := hwit
    have hle_rel : ∀ (n : ℕ) (w : (V × K) × ℕ), w.2 ≤ n → w ∈ teVertices S →
        π w ≤ teRelaxedTime S T w := by
      intro n
      induction n with
      | zero =>
        intro w hw0 hwV
        have hemp : (teGraph S).inNeighborSet w = ∅ := by
          ext w'
          simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          intro hadj
          have hlt := (teGraph_adj_spec hadj).2.2.1
          omega
        rw [teRelaxedTime_of_inNeighborSet_empty S T hemp]
        exact hstart w ((inNeighborSet_teGraph_eq_empty_iff hwV).mp hemp)
      | succ n ih =>
        intro w hwn hwV
        by_cases hst : w ∈ teStarts S
        · have hemp := (inNeighborSet_teGraph_eq_empty_iff hwV).mpr hst
          rw [teRelaxedTime_of_inNeighborSet_empty S T hemp]
          exact hstart w hst
        · have hne : ((teGraph S).inNeighborSet w).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hst ((inNeighborSet_teGraph_eq_empty_iff hwV).mp hemp)
          obtain ⟨w', hadj, heq⟩ := exists_pred_teRelaxedTime_eq S T hne
          have hspec := teGraph_adj_spec hadj
          have hw'le : π w' ≤ teRelaxedTime S T w' := ih w' (by omega) hspec.2.2.2.1
          have ht_le : t w' w ≤ T.roundDown w'.1.1 w.1.1 (π w') :=
            T.le_roundDown (hmemT w' w hadj) (hle_pi w' w hadj)
          have hmono := T.roundDown_mono w'.1.1 w.1.1 hw'le
          have hpi := hpi_le w' w hadj
          rw [heq]; omega
    intro w hwB
    have hle := hle_rel w.2 w le_rfl (teBoundaries_subset_teVertices S hwB)
    have hgt := hbound w hwB
    omega

end ArcIntervals

/-! ### Part 2: Graph-Based Mixed-Integer Program for the ORP -/

section GraphBasedMIP

variable {I : SNDInstance V K}

/-- Union $I_a = \bigcup_{w'w \in A(D_\mathcal{W}) : a(w'w) = a} I_{w'w}$ of feasible time points
on physical arc $a = (a_1, a_2)$. -/
noncomputable def teArcCandidateTimes (S : SNDSolution I) (a₁ a₂ : V) : Finset ℕ := by
  classical
  exact ((constructTimeExpandedGraph S).arcs.filter
    (fun e => e.1.1.1 = a₁ ∧ e.2.1.1 = a₂)).biUnion (fun e => teArcInterval S e.1 e.2)

lemma mem_teArcCandidateTimes_iff (S : SNDSolution I) (a₁ a₂ : V) (t : ℕ) :
    t ∈ teArcCandidateTimes S a₁ a₂ ↔
      ∃ w' w : (V × K) × ℕ,
        (teGraph S).Adj w' w ∧ w'.1.1 = a₁ ∧ w.1.1 = a₂ ∧ t ∈ teArcInterval S w' w := by
  classical
  simp only [teArcCandidateTimes, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨⟨w', w⟩, ⟨hadj, h1, h2⟩, ht⟩
    exact ⟨w', w, (mem_constructTimeExpandedGraph_arcs_iff S w' w).mp hadj, h1, h2, ht⟩
  · rintro ⟨w', w, hadj, h1, h2, ht⟩
    exact ⟨(w', w), ⟨(mem_constructTimeExpandedGraph_arcs_iff S w' w).mpr hadj, h1, h2⟩, ht⟩

/-- Objective $\sum_{a \in A(D)} \sum_{t \in I_a} y_{at}$ of the graph-based ORP MIP. -/
noncomputable def graphORPIPObj (S : SNDSolution I) [DecidableRel I.network.Adj]
    (y : V → V → ℕ → ℕ) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun p : V × V => I.network.Adj p.1 p.2),
    ∑ t ∈ teArcCandidateTimes S a.1 a.2, y a.1 a.2 t

lemma graphORPIPObj_def (S : SNDSolution I) [DecidableRel I.network.Adj] (y : V → V → ℕ → ℕ) :
    graphORPIPObj S y =
      ∑ a ∈ Finset.univ.filter (fun p : V × V => I.network.Adj p.1 p.2),
        ∑ t ∈ teArcCandidateTimes S a.1 a.2, y a.1 a.2 t := by rfl

/-- Feasibility of `(x, y, π)` for the graph-based mixed-integer program for ORP. -/
def GraphORPIPFeasible (S : SNDSolution I)
    (x : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ → ℕ)
    (y : V → V → ℕ → ℕ) (π : ((V × K) × ℕ) → ℕ) : Prop :=
  (∀ w' w, (teGraph S).Adj w' w → ∑ t ∈ teArcInterval S w' w, x w' w t = 1) ∧
  (∀ w' w, (teGraph S).Adj w' w → ∀ t ∈ teArcInterval S w' w, x w' w t ≤ y w'.1.1 w.1.1 t) ∧
  (∀ w' w, (teGraph S).Adj w' w → ∑ t ∈ teArcInterval S w' w, t * x w' w t ≤ π w') ∧
  (∀ w' w, (teGraph S).Adj w' w →
    π w ≤ (∑ t ∈ teArcInterval S w' w, t * x w' w t) + I.travelTime w'.1.1 w.1.1) ∧
  (∀ w ∈ teStarts S, π w = w.2) ∧
  (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 + 1 ≤ (π w : ℤ)) ∧
  (∀ a₁ a₂ t, t ∈ teArcCandidateTimes S a₁ a₂ → y a₁ a₂ t = 0 ∨ y a₁ a₂ t = 1) ∧
  (∀ w' w, (teGraph S).Adj w' w → ∀ t ∈ teArcInterval S w' w, x w' w t = 0 ∨ x w' w t = 1)

lemma graphORPIPFeasible_def (S : SNDSolution I)
    (x : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ → ℕ)
    (y : V → V → ℕ → ℕ) (π : ((V × K) × ℕ) → ℕ) :
    GraphORPIPFeasible S x y π =
      ((∀ w' w, (teGraph S).Adj w' w → ∑ t ∈ teArcInterval S w' w, x w' w t = 1) ∧
        (∀ w' w, (teGraph S).Adj w' w → ∀ t ∈ teArcInterval S w' w,
          x w' w t ≤ y w'.1.1 w.1.1 t) ∧
        (∀ w' w, (teGraph S).Adj w' w → ∑ t ∈ teArcInterval S w' w, t * x w' w t ≤ π w') ∧
        (∀ w' w, (teGraph S).Adj w' w →
          π w ≤ (∑ t ∈ teArcInterval S w' w, t * x w' w t) + I.travelTime w'.1.1 w.1.1) ∧
        (∀ w ∈ teStarts S, π w = w.2) ∧
        (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 + 1 ≤ (π w : ℤ)) ∧
        (∀ a₁ a₂ t, t ∈ teArcCandidateTimes S a₁ a₂ → y a₁ a₂ t = 0 ∨ y a₁ a₂ t = 1) ∧
        (∀ w' w, (teGraph S).Adj w' w → ∀ t ∈ teArcInterval S w' w,
          x w' w t = 0 ∨ x w' w t = 1)) := by rfl

/-- A binary arc-time selection `y` encoding a discretisation `T` admits a feasible `(x, π)` for
the graph-based ORP MIP if and only if all minimal too-long paths are $\mathcal{T}$-relaxed
too-long. -/
theorem graphORPIP_feasible_iff_all_minimalTooLong_relaxedTooLong {S : SNDSolution I}
    (hns : S.NoSingleNodeTooLong) (T : TimeDiscretisation I) (y : V → V → ℕ → ℕ)
    (hy_bin : ∀ a₁ a₂ t, t ∈ teArcCandidateTimes S a₁ a₂ → y a₁ a₂ t = 0 ∨ y a₁ a₂ t = 1)
    (hy_iff : ∀ a₁ a₂ t, t ∈ teArcCandidateTimes S a₁ a₂ →
      (y a₁ a₂ t = 1 ↔ t ∈ T.points a₁ a₂)) :
    (∃ x π, GraphORPIPFeasible S x y π) ↔
    (∀ (u v : V × K) (W : ArrowWalk S.dispatchGraph.AdjHom u v),
      S.IsMinimalTooLong W → I.IsRelaxedTooLong T W) := by
  classical
  rw [all_minimalTooLong_relaxedTooLong_iff_exists_teGraphTimeWitness hns T]
  constructor
  · rintro ⟨x, π, hsum, hxy, hle_pi, hpi_le, hstart, hbound, -, hxbin⟩
    let t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ :=
      fun w' w => ∑ s ∈ teArcInterval S w' w, s * x w' w s
    refine ⟨t, π, ?_⟩
    rw [teGraphTimeWitness_iff]
    refine ⟨?_, ?_, hle_pi, hpi_le, fun w hw => by have := hbound w hw; omega⟩
    · intro w' w hadj
      obtain ⟨t₀, ht₀, hxt₀, -, hteq⟩ :=
        exists_unique_of_sum_binary_eq_one (hxbin w' w hadj) (hsum w' w hadj)
      have hcand : t₀ ∈ teArcCandidateTimes S w'.1.1 w.1.1 :=
        (mem_teArcCandidateTimes_iff S _ _ _).mpr ⟨w', w, hadj, rfl, rfl, ht₀⟩
      have hle := hxy w' w hadj t₀ ht₀
      have hy1 : y w'.1.1 w.1.1 t₀ = 1 := by
        rcases hy_bin _ _ _ hcand with h0 | h1
        · rw [hxt₀, h0] at hle; omega
        · exact h1
      have hmem := (hy_iff _ _ _ hcand).mp hy1
      change (∑ s ∈ teArcInterval S w' w, s * x w' w s) ∈ T.points w'.1.1 w.1.1
      rwa [hteq]
    · intro w hw
      have hsc := (mem_teStarts_iff_slackConsumption_eq_zero
        (teStarts_subset_teVertices S hw)).mp hw
      rw [SNDInstance.slackConsumption_def] at hsc
      have heq := hstart w hw
      omega
  · rintro ⟨t₀, π₀, hwit₀⟩
    have hgt : ∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (teRelaxedTime S T w : ℤ) :=
      (all_minimalTooLong_relaxedTooLong_iff_teRelaxedTime_gt_ldt hns T).mp
        ((all_minimalTooLong_relaxedTooLong_iff_exists_teGraphTimeWitness hns T).mpr
          ⟨t₀, π₀, hwit₀⟩)
    let π : ((V × K) × ℕ) → ℕ := fun w => teRelaxedTime S T w
    let t : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ :=
      fun w' w => T.roundDown w'.1.1 w.1.1 (π w')
    have hwit : TEGraphTimeWitness S T t π := by
      rw [teGraphTimeWitness_iff]
      refine ⟨fun w' w _ => T.roundDown_mem w'.1.1 w.1.1 _, ?_, ?_, ?_, hgt⟩
      · intro w hw
        have hemp := (inNeighborSet_teGraph_eq_empty_iff (teStarts_subset_teVertices S hw)).mpr hw
        simp only [π, teRelaxedTime_of_inNeighborSet_empty S T hemp, le_rfl]
      · intro w' w _; exact T.roundDown_le w'.1.1 w.1.1 _
      · intro w' w hadj; exact teRelaxedTime_le_of_adj S T hadj
    let x : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ → ℕ :=
      fun w' w s => if s = t w' w then 1 else 0
    have hint : ∀ w' w, (teGraph S).Adj w' w → t w' w ∈ teArcInterval S w' w :=
      fun _ _ hadj => mem_teArcInterval_of_teGraphTimeWitness hwit hadj
    have hsum_t : ∀ w' w, (teGraph S).Adj w' w →
        ∑ s ∈ teArcInterval S w' w, s * x w' w s = t w' w := by
      intro w' w hadj
      have hcongr : ∀ s ∈ teArcInterval S w' w,
          s * x w' w s = if s = t w' w then s else 0 := fun s _ => by
        simp only [x]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp [hint w' w hadj]
    refine ⟨x, π, ?_, ?_, ?_, ?_, ?_, ?_, hy_bin, ?_⟩
    · intro w' w hadj
      simp only [x, Finset.sum_ite_eq', hint w' w hadj, ↓reduceIte]
    · intro w' w hadj s hs
      simp only [x]
      split_ifs with hst
      · subst hst
        have hcand : t w' w ∈ teArcCandidateTimes S w'.1.1 w.1.1 :=
          (mem_teArcCandidateTimes_iff S _ _ _).mpr ⟨w', w, hadj, rfl, rfl, hs⟩
        rw [(hy_iff _ _ _ hcand).mpr (T.roundDown_mem w'.1.1 w.1.1 _)]
      · exact Nat.zero_le _
    · intro w' w hadj
      rw [hsum_t w' w hadj]
      exact T.roundDown_le w'.1.1 w.1.1 _
    · intro w' w hadj
      rw [hsum_t w' w hadj]
      exact teRelaxedTime_le_of_adj S T hadj
    · intro w hw
      have hemp := (inNeighborSet_teGraph_eq_empty_iff (teStarts_subset_teVertices S hw)).mpr hw
      have hsc := (mem_teStarts_iff_slackConsumption_eq_zero
        (teStarts_subset_teVertices S hw)).mp hw
      rw [SNDInstance.slackConsumption_def] at hsc
      simp only [π, teRelaxedTime_of_inNeighborSet_empty S T hemp]
      omega
    · intro w hw
      have := hgt w hw; dsimp only [π]; omega
    · intro w' w _ s _
      simp only [x]; split_ifs <;> simp

end GraphBasedMIP

end Papers.arxiv_2609_39269
