module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gierasimczuk, Katrine B. P. Thoft,
   "Strategies in Sabotage Games: Temporal and Epistemic Perspectives", arXiv:2604.03872,
   https://arxiv.org/abs/2604.03872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03872.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Tauto

/-!
# Sabotage Modal Logic Characterizations of Reachability and Liveness Games

Formalization of Section 2 winning-strategy characterizations
from *Strategies in Sabotage Games: Temporal and Epistemic Perspectives* (`arXiv:2604.03872`).

## Main definitions

- `livenessStateModel`: SML sabotage model `M((E', v))` for LSG (Section 2, L257).
- `pathTwoGraph`: three-vertex, two-edge loopless directed path `0 → 1 → 2` used as counterexample
  for the literal `n ≥ b` reading of Definition 2.3(2).

## Main results

- `hasWinningStrategyRSG_iff_step`, `hasWinningStrategyLSG_one_iff`,
  `hasWinningStrategyLSG_succ_iff`: one-round recursive characterizations of history-dependent
  winning strategies in turn-based RSG and LSG.
- `exists_rsgMatch_consistent`, `exists_lsgMatch_consistent`: non-vacuity of matches consistent
  with any runner strategy on a finite graph.
- `prop_reachabilityWin`: Proposition 2.4 (`prop:reachabilityWin`, citing van Benthem 2005).
- `prop_livenessWin`: Proposition 2.5 (`prop:livenessWin`, Appendix Proposition 2.5).
- `literal_lsg_discrepancy_at_two`: counterexample showing that the literal transition-count
  reading `n ≥ b` of Definition 2.3(2) disagrees with `γ₂` in Proposition 2.5.
-/

public section

namespace Papers.arxiv_2604_03872

/-! ### Liveness sabotage state model and SML valuation invariance -/

/-- The SML sabotage model `M(s) = (V, E', Val)` for a liveness sabotage game-state `s = (E', v)`
(Section 2, L257), with `Val(r) = {v}` and `Val(g) = ∅`. -/
def livenessStateModel {V : Type*} {G : Digraph V} (s : GameState G) :
    SabotageModel V SMLGameAtom where
  rel := s.edges
  val
    | .runner => {s.pos}
    | .goal => ∅

/-- Relation of `livenessStateModel s` is `s.edges`. -/
@[simp]
theorem livenessStateModel_rel {V : Type*} {G : Digraph V} (s : GameState G) :
    (livenessStateModel s).rel = s.edges := by
  cases s
  rw [livenessStateModel]

/-- `rho n` holds at any world satisfying `goal`. -/
theorem rho_sat_of_goal {W : Type*} (M : SabotageModel W SMLGameAtom) (v : W)
    (hv : v ∈ M.val .goal) (n : ℕ) : (rho n).Sat M v := by
  cases M
  cases n with
  | zero =>
    rw [rho_zero, SMLFormula.sat_atom]
    exact hv
  | succ k =>
    rw [rho_succ, SMLFormula.sat_or_iff, SMLFormula.sat_atom]
    exact Or.inl hv

/-- Satisfaction of `rho n` depends only on the relation and the `goal` valuation. -/
theorem rho_sat_congr {W : Type*} {M₁ M₂ : SabotageModel W SMLGameAtom}
    (hrel : M₁.rel = M₂.rel) (hgoal : M₁.val .goal = M₂.val .goal) (n : ℕ) (v : W) :
    (rho n).Sat M₁ v ↔ (rho n).Sat M₂ v := by
  induction n generalizing M₁ M₂ v with
  | zero =>
    simp only [rho_zero, SMLFormula.sat_atom, hgoal]
  | succ k ih =>
    simp only [rho_succ, SMLFormula.sat_or_iff, SMLFormula.sat_atom, SMLFormula.sat_diamond_iff,
      SMLFormula.sat_sabotageBox_iff, hrel, hgoal]
    refine or_congr_right (exists_congr fun u => and_congr_right fun _ =>
      forall_congr' fun e => imp_congr_right fun _ => ?_)
    exact ih (by simp [hrel]) (by simp [hgoal]) u

/-- Satisfaction of `gamma b` depends only on the relation (and not on valuations). -/
theorem gamma_sat_congr {W : Type*} {M₁ M₂ : SabotageModel W SMLGameAtom}
    (hrel : M₁.rel = M₂.rel) (b : ℕ) (v : W) :
    (gamma b).Sat M₁ v ↔ (gamma b).Sat M₂ v := by
  induction b generalizing M₁ M₂ v with
  | zero =>
    simp only [gamma_zero, SMLFormula.sat_top]
  | succ n ih =>
    cases n with
    | zero =>
      change (gamma 1).Sat M₁ v ↔ (gamma 1).Sat M₂ v
      simp only [gamma_one, SMLFormula.sat_diamond_iff, SMLFormula.sat_top, hrel]
    | succ m =>
      have hge : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      simp only [gamma_succ hge, SMLFormula.sat_diamond_iff, SMLFormula.sat_sabotageBox_iff, hrel]
      refine exists_congr fun u => and_congr_right fun _ =>
        forall_congr' fun e => imp_congr_right fun _ => ?_
      exact ih (by simp [hrel]) u

/-! ### Strategy restriction and synthesis across rounds -/

/-- Restrict a runner strategy on `(G, v₀)` to the reduced graph `(delEdgeDigraph G e, v₁)` after
runner's opening move `v₀ → v₁` and demon's deletion `e`. -/
private def restrictStrategy {V : Type*} {G : Digraph V} {v₀ v₁ : V} {e : V × V}
    (σ : RunnerStrategy G v₀) (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G) :
    RunnerStrategy (delEdgeDigraph G e) v₁ where
  move q := σ.move (q.prependRound hmove he)
  legal q heven hout := by
    have heven' : Even (q.prependRound hmove he).len := by
      rw [TBPlay.prependRound_len]
      exact heven.add (by decide)
    have hlast := q.prependRound_last hmove he
    have hout' : HasOutgoing (q.prependRound hmove he).last.edges
        (q.prependRound hmove he).last.pos := by
      simpa [hlast] using hout
    have hleg := σ.legal (q.prependRound hmove he) heven' hout'
    simpa [hlast] using hleg

private theorem prependRound_consistentWith {V : Type*} {G : Digraph V} {v₀ v₁ : V} {e : V × V}
    {σ : RunnerStrategy G v₀} (hfirst : σ.move (TBPlay.singleton G v₀) = v₁)
    (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G)
    {q : TBPlay (delEdgeDigraph G e) v₁}
    (hq : q.ConsistentWith (restrictStrategy σ hmove he)) :
    (q.prependRound hmove he).ConsistentWith σ := by
  rw [TBPlay.consistentWith_iff] at hq ⊢
  intro k hk hev
  match k with
  | 0 =>
    rw [TBPlay.prependRound_get_one, GameState.moveTo_pos, TBPlay.takePrefix_zero, hfirst]
  | 1 =>
    exact absurd hev (by decide)
  | k' + 2 =>
    have hk' : k' + 1 ≤ q.len := by
      rw [TBPlay.prependRound_len] at hk
      omega
    have hev' : Even k' := by
      obtain ⟨r, hr⟩ := hev
      exact ⟨r - 1, by omega⟩
    have hstep := hq k' hk' hev'
    have hget := TBPlay.prependRound_get_add_two hmove he q (k' + 1) hk'
    have hpre := TBPlay.takePrefix_prependRound_add_two hmove he q k' (Nat.le_of_succ_le hk')
    have hget_eq : (q.prependRound hmove he).get (k' + 2 + 1) hk =
        (q.prependRound hmove he).get ((k' + 1) + 2) (by simp [hk']) :=
      TBPlay.get_congr _ _ _ (by omega)
    rw [hget_eq, hget, GameState.liftSub_pos, hpre]
    exact hstep

/-- Build a runner strategy on `(G, v₀)` that plays `v₁` on move 1 and delegates to `σ_sub e`
after demon deletes edge `e ∈ edgeSet G`. -/
private noncomputable def buildStrategy {V : Type*} {G : Digraph V} {v₀ v₁ : V}
    (hmove : (v₀, v₁) ∈ edgeSet G)
    (σ_sub : ∀ e ∈ edgeSet G, RunnerStrategy (delEdgeDigraph G e) v₁) :
    RunnerStrategy G v₀ := by
  classical
  refine ⟨fun p =>
    if p.len = 0 then v₁
    else if h : ∃ (hlen : 2 ≤ p.len) (hpos : (p.get 1 (by omega)).pos = v₁)
        (e : V × V) (he : e ∈ edgeSet G) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e}),
        True then
      let hlen := h.choose
      let hpos := h.choose_spec.choose
      let e := h.choose_spec.choose_spec.choose
      let he := h.choose_spec.choose_spec.choose_spec.choose
      let hdel := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
      (σ_sub e he).move (p.dropRound hlen hpos e hdel)
    else if hout : ∃ u : V, (p.last.pos, u) ∈ p.last.edges then hout.choose
    else p.last.pos, ?_⟩
  intro p heven hout
  have hout' : ∃ u : V, (p.last.pos, u) ∈ p.last.edges := (hasOutgoing_iff _ _).mp hout
  split_ifs with h0 hsub
  · have hlast := p.last_eq_initState_of_len_zero h0
    simpa [hlast] using hmove
  · set hlen := hsub.choose
    set hpos := hsub.choose_spec.choose
    set e := hsub.choose_spec.choose_spec.choose
    set he := hsub.choose_spec.choose_spec.choose_spec.choose
    set hdel := hsub.choose_spec.choose_spec.choose_spec.choose_spec.choose
    set q := p.dropRound hlen hpos e hdel
    have hq_len : q.len = p.len - 2 := p.dropRound_len hlen hpos e hdel
    have hq_even : Even q.len := by
      rw [hq_len]
      obtain ⟨r, hr⟩ := heven
      exact ⟨r - 1, by omega⟩
    have hq_last_pos : q.last.pos = p.last.pos := p.dropRound_last_pos hlen hpos e hdel
    have hq_last_edges : q.last.edges = p.last.edges := p.dropRound_last_edges hlen hpos e hdel
    have hq_out : HasOutgoing q.last.edges q.last.pos := by
      rwa [hq_last_edges, hq_last_pos]
    have hleg := (σ_sub e he).legal q hq_even hq_out
    rwa [hq_last_pos, hq_last_edges] at hleg
  · exact hout'.choose_spec

private theorem buildStrategy_move_zero {V : Type*} {G : Digraph V} {v₀ v₁ : V}
    (hmove : (v₀, v₁) ∈ edgeSet G)
    (σ_sub : ∀ e ∈ edgeSet G, RunnerStrategy (delEdgeDigraph G e) v₁)
    (p : TBPlay G v₀) (h0 : p.len = 0) :
    (buildStrategy hmove σ_sub).move p = v₁ := by
  unfold buildStrategy
  simp [h0]

private theorem dropRound_consistentWith_buildStrategy {V : Type*} {G : Digraph V} {v₀ v₁ : V}
    (hmove : (v₀, v₁) ∈ edgeSet G)
    (σ_sub : ∀ e ∈ edgeSet G, RunnerStrategy (delEdgeDigraph G e) v₁)
    (p : TBPlay G v₀) (hc : p.ConsistentWith (buildStrategy hmove σ_sub))
    (hlen : 2 ≤ p.len) (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (he : e ∈ edgeSet G) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e}) :
    (p.dropRound hlen hpos e hdel).ConsistentWith (σ_sub e he) := by
  have he_unique :
      ∀ (e' : V × V), e' ∈ edgeSet G → edgeSet G \ {e'} = edgeSet G \ {e} → e' = e := by
    intro e' he' heq
    by_contra hne
    have hmem : e' ∈ edgeSet G \ {e} := ⟨he', hne⟩
    rw [← heq] at hmem
    exact hmem.2 rfl
  rw [TBPlay.consistentWith_iff] at hc ⊢
  intro k hk hev
  have hk2 : k + 2 + 1 ≤ p.len := by
    rw [TBPlay.dropRound_len] at hk
    omega
  have hev2 : Even (k + 2) := hev.add (by decide)
  have hstep := hc (k + 2) hk2 hev2
  set pre := p.takePrefix (k + 2) (Nat.le_of_succ_le hk2)
  have hpre_ne0 : pre.len ≠ 0 := by simp [pre]
  have hpre_ge2 : 2 ≤ pre.len := by simp [pre]
  have hpre_pos : (pre.get 1 (by omega)).pos = v₁ := by
    have h1 := p.takePrefix_get (k + 2) (Nat.le_of_succ_le hk2) 1 (by omega)
    simpa [pre, h1] using hpos
  have hpre_del : (pre.get 2 hpre_ge2).edges = edgeSet G \ {e} := by
    have h2 := p.takePrefix_get (k + 2) (Nat.le_of_succ_le hk2) 2 (by omega)
    simpa [pre, h2] using hdel
  have hex : ∃ (hl : 2 ≤ pre.len) (hp : (pre.get 1 (by omega)).pos = v₁)
      (e' : V × V) (he' : e' ∈ edgeSet G) (hd : (pre.get 2 hl).edges = edgeSet G \ {e'}), True :=
    ⟨hpre_ge2, hpre_pos, e, he, hpre_del, trivial⟩
  have hmove_eq : (buildStrategy hmove σ_sub).move pre =
      (σ_sub e he).move (pre.dropRound hpre_ge2 hpre_pos e hpre_del) := by
    have hcongr : ∀ {e₁ e₂ : V × V} (he₁ : e₁ ∈ edgeSet G) (he₂ : e₂ ∈ edgeSet G)
        (hl₁ hl₂ : 2 ≤ pre.len) (hp₁ : (pre.get 1 (by omega)).pos = v₁)
        (hp₂ : (pre.get 1 (by omega)).pos = v₁)
        (hd₁ : (pre.get 2 hl₁).edges = edgeSet G \ {e₁})
        (hd₂ : (pre.get 2 hl₂).edges = edgeSet G \ {e₂}),
        e₁ = e₂ →
        (σ_sub e₁ he₁).move (pre.dropRound hl₁ hp₁ e₁ hd₁) =
          (σ_sub e₂ he₂).move (pre.dropRound hl₂ hp₂ e₂ hd₂) := by
      intro e₁ e₂ he₁ he₂ hl₁ hl₂ hp₁ hp₂ hd₁ hd₂ heq
      subst heq
      rfl
    unfold buildStrategy
    simp only [hpre_ne0, ↓reduceIte, hex, ↓reduceDIte]
    exact hcongr _ _ _ _ _ _ _ _
      (he_unique _ hex.choose_spec.choose_spec.choose_spec.choose
        (hex.choose_spec.choose_spec.choose_spec.choose_spec.choose.symm.trans hpre_del))
  rw [hmove_eq] at hstep
  have hlhs : ((p.dropRound hlen hpos e hdel).get (k + 1) hk).pos =
      (p.get (k + 2 + 1) hk2).pos := by
    rw [TBPlay.dropRound_get_pos]
  have hrhs : (p.dropRound hlen hpos e hdel).takePrefix k (Nat.le_of_succ_le hk) =
      pre.dropRound hpre_ge2 hpre_pos e hpre_del :=
    p.dropRound_takePrefix hlen hpos e hdel k (Nat.le_of_succ_le hk)
  rw [hlhs, hrhs]
  exact hstep

/-! ### Non-vacuity of matches consistent with any strategy on a finite graph -/

/-- Every turn-based play on a finite graph has length at most `2 * |E|`. -/
theorem TBPlay.len_le_two_mul_ncard {V : Type*} [Finite V] {G : Digraph V} {v₀ : V}
    (p : TBPlay G v₀) : p.len ≤ 2 * (edgeSet G).ncard := by
  suffices h : ∀ k (hk : k ≤ p.len),
      (p.get k hk).edges.ncard + k / 2 ≤ (edgeSet G).ncard by
    have hlast := h p.len le_rfl
    have hge : p.len / 2 ≤ (edgeSet G).ncard := by omega
    by_cases hev : Even p.len
    · obtain ⟨r, hr⟩ := hev
      omega
    · have hodd : Odd p.len := Nat.not_even_iff_odd.mp hev
      have hpos : 0 < p.len := by obtain ⟨m, hm⟩ := hodd; omega
      have hstep := p.step_valid_get (p.len - 1) (by omega)
      have hev_prev : Even (p.len - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
      simp only [hev_prev, ↓reduceIte] at hstep
      have hne : (p.get (p.len - 1) (by omega)).edges.Nonempty := ⟨_, hstep.2⟩
      have hfin : (p.get (p.len - 1) (by omega)).edges.Finite := Set.toFinite _
      have hnc : 1 ≤ (p.get (p.len - 1) (by omega)).edges.ncard := by
        have hpos_nc : 0 < (p.get (p.len - 1) (by omega)).edges.ncard :=
          (Set.ncard_pos hfin).mpr hne
        omega
      have hprev := h (p.len - 1) (by omega)
      omega
  intro k
  induction k with
  | zero =>
    intro hk
    simp
  | succ m ih =>
    intro hm
    have hm' : m ≤ p.len := Nat.le_of_succ_le hm
    have hih := ih hm'
    have hstep := p.step_valid_get m hm
    by_cases hev : Even m
    · simp only [hev, ↓reduceIte] at hstep
      have hdiv : (m + 1) / 2 = m / 2 := by obtain ⟨r, hr⟩ := hev; omega
      rw [hstep.1, hdiv]
      exact hih
    · simp only [hev, ↓reduceIte] at hstep
      rcases hstep.2 with ⟨e, he, heq⟩
      have hfin : (p.get m hm').edges.Finite := Set.toFinite _
      have hcard : ((p.get m hm').edges \ {e}).ncard + 1 = (p.get m hm').edges.ncard :=
        Set.ncard_sdiff_singleton_add_one he hfin
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
        omega
      rw [heq, hdiv]
      omega

/-- Every runner strategy on a finite graph admits at least one consistent RSG match. -/
theorem exists_rsgMatch_consistent {V : Type*} [Finite V] (G : Digraph V) (v₀ v_g : V)
    (σ : RunnerStrategy G v₀) :
    ∃ p : TBPlay G v₀, p.ConsistentWith σ ∧ IsRSGMatch p v_g := by
  suffices h : ∀ (fuel : ℕ) (p : TBPlay G v₀),
      2 * (edgeSet G).ncard - p.len ≤ fuel →
      p.ConsistentWith σ →
      (∀ k (hk : k < p.len), (p.get k (Nat.le_of_lt hk)).pos ≠ v_g) →
      ∃ q : TBPlay G v₀, q.ConsistentWith σ ∧ IsRSGMatch q v_g by
    exact h (2 * (edgeSet G).ncard) (TBPlay.singleton G v₀) (by simp)
      (TBPlay.singleton_consistentWith σ) (fun k hk => by simp at hk)
  intro fuel
  induction fuel with
  | zero =>
    intro p hfuel hc hprev
    by_cases hgoal : p.last.pos = v_g
    · exact ⟨p, hc, (isRSGMatch_iff _ _).mpr ⟨hprev, Or.inl hgoal⟩⟩
    · by_cases hout : HasOutgoing p.last.edges p.last.pos
      · exfalso
        have hlen_le := p.len_le_two_mul_ncard
        have hlen_eq : p.len = 2 * (edgeSet G).ncard := by omega
        have hev : Even p.len := ⟨(edgeSet G).ncard, by omega⟩
        have hmove := σ.legal p hev hout
        have hlen_next := (p.snocRunner hev (σ.move p) hmove).len_le_two_mul_ncard
        rw [TBPlay.snocRunner_len] at hlen_next
        omega
      · exact ⟨p, hc, (isRSGMatch_iff _ _).mpr ⟨hprev, Or.inr ⟨hgoal, hout⟩⟩⟩
  | succ n ih =>
    intro p hfuel hc hprev
    by_cases hgoal : p.last.pos = v_g
    · exact ⟨p, hc, (isRSGMatch_iff _ _).mpr ⟨hprev, Or.inl hgoal⟩⟩
    · by_cases hout : HasOutgoing p.last.edges p.last.pos
      · by_cases hev : Even p.len
        · have hmove := σ.legal p hev hout
          refine ih (p.snocRunner hev (σ.move p) hmove) (by simp; omega)
            (p.snocRunner_consistentWith hc hev hmove) ?_
          intro k hk
          rw [TBPlay.snocRunner_len] at hk
          rw [p.snocRunner_get_of_le hev (σ.move p) hmove (by omega)]
          by_cases hlt : k < p.len
          · exact hprev k hlt
          · rw [p.get_eq_last (by omega) (by omega)]
            exact hgoal
        · have hodd : Odd p.len := Nat.not_even_iff_odd.mp hev
          rcases (hasOutgoing_iff _ _).mp hout with ⟨u, hu⟩
          refine ih (p.snocDemon hodd (p.last.pos, u) hu) (by simp; omega)
            (p.snocDemon_consistentWith hc hodd (p.last.pos, u) hu) ?_
          intro k hk
          rw [TBPlay.snocDemon_len] at hk
          rw [p.snocDemon_get_of_le hodd (p.last.pos, u) hu (by omega)]
          by_cases hlt : k < p.len
          · exact hprev k hlt
          · rw [p.get_eq_last (by omega) (by omega)]
            exact hgoal
      · exact ⟨p, hc, (isRSGMatch_iff _ _).mpr ⟨hprev, Or.inr ⟨hgoal, hout⟩⟩⟩

/-- Every runner strategy on a finite graph admits at least one consistent LSG match. -/
theorem exists_lsgMatch_consistent {V : Type*} [Finite V] (G : Digraph V) (v₀ : V) (b : ℕ)
    (σ : RunnerStrategy G v₀) :
    ∃ p : TBPlay G v₀, p.ConsistentWith σ ∧ IsLSGMatch p b := by
  suffices h : ∀ (fuel : ℕ) (p : TBPlay G v₀),
      2 * (edgeSet G).ncard - p.len ≤ fuel →
      p.ConsistentWith σ →
      (∀ k, k < p.len → runnerMoves k < b) →
      ∃ q : TBPlay G v₀, q.ConsistentWith σ ∧ IsLSGMatch q b by
    exact h (2 * (edgeSet G).ncard) (TBPlay.singleton G v₀) (by simp)
      (TBPlay.singleton_consistentWith σ) (fun k hk => by simp at hk)
  intro fuel
  induction fuel with
  | zero =>
    intro p hfuel hc hprev
    by_cases hwin : b ≤ runnerMoves p.len
    · exact ⟨p, hc, (isLSGMatch_iff _ _).mpr ⟨hprev, Or.inl hwin⟩⟩
    · have hlt : runnerMoves p.len < b := Nat.lt_of_not_ge hwin
      by_cases hout : HasOutgoing p.last.edges p.last.pos
      · exfalso
        have hlen_le := p.len_le_two_mul_ncard
        have hlen_eq : p.len = 2 * (edgeSet G).ncard := by omega
        have hev : Even p.len := ⟨(edgeSet G).ncard, by omega⟩
        have hmove := σ.legal p hev hout
        have hlen_next := (p.snocRunner hev (σ.move p) hmove).len_le_two_mul_ncard
        rw [TBPlay.snocRunner_len] at hlen_next
        omega
      · exact ⟨p, hc, (isLSGMatch_iff _ _).mpr ⟨hprev, Or.inr ⟨hlt, hout⟩⟩⟩
  | succ n ih =>
    intro p hfuel hc hprev
    by_cases hwin : b ≤ runnerMoves p.len
    · exact ⟨p, hc, (isLSGMatch_iff _ _).mpr ⟨hprev, Or.inl hwin⟩⟩
    · have hlt : runnerMoves p.len < b := Nat.lt_of_not_ge hwin
      by_cases hout : HasOutgoing p.last.edges p.last.pos
      · by_cases hev : Even p.len
        · have hmove := σ.legal p hev hout
          refine ih (p.snocRunner hev (σ.move p) hmove) (by simp; omega)
            (p.snocRunner_consistentWith hc hev hmove) ?_
          intro k hk
          rw [TBPlay.snocRunner_len] at hk
          by_cases hkl : k < p.len
          · exact hprev k hkl
          · have hkeq : k = p.len := by omega
            subst hkeq
            exact hlt
        · have hodd : Odd p.len := Nat.not_even_iff_odd.mp hev
          rcases (hasOutgoing_iff _ _).mp hout with ⟨u, hu⟩
          refine ih (p.snocDemon hodd (p.last.pos, u) hu) (by simp; omega)
            (p.snocDemon_consistentWith hc hodd (p.last.pos, u) hu) ?_
          intro k hk
          rw [TBPlay.snocDemon_len] at hk
          by_cases hkl : k < p.len
          · exact hprev k hkl
          · have hkeq : k = p.len := by omega
            subst hkeq
            exact hlt
      · exact ⟨p, hc, (isLSGMatch_iff _ _).mpr ⟨hprev, Or.inr ⟨hlt, hout⟩⟩⟩

/-! ### Recursive characterizations of RSG and LSG winning strategies -/

/-- One-round recursive characterization of runner winning strategies in a turn-based RSG. -/
theorem hasWinningStrategyRSG_iff_step {V : Type*} (G : Digraph V) (v₀ v_g : V) :
    HasWinningStrategyRSG G v₀ v_g ↔
      v₀ = v_g ∨ ∃ v₁, (v₀, v₁) ∈ edgeSet G ∧
        (v₁ = v_g ∨ ∀ e ∈ edgeSet G, HasWinningStrategyRSG (delEdgeDigraph G e) v₁ v_g) := by
  constructor
  · intro hwin
    rcases (hasWinningStrategyRSG_iff _ _ _).mp hwin with ⟨σ, hσ⟩
    by_cases h0 : v₀ = v_g
    · exact Or.inl h0
    · right
      have hout : HasOutgoing (edgeSet G) v₀ := by
        by_contra hno
        have hm : IsRSGMatch (TBPlay.singleton G v₀) v_g :=
          (isRSGMatch_iff _ _).mpr ⟨fun k hk => by simp at hk,
            Or.inr ⟨by simpa using h0, by simpa using hno⟩⟩
        have hw := (runnerWinsRSGMatch_iff _ _).mp
          (hσ (TBPlay.singleton G v₀) (TBPlay.singleton_consistentWith σ) hm)
        exact h0 (by simpa using hw)
      set v₁ := σ.move (TBPlay.singleton G v₀)
      have hmove : (v₀, v₁) ∈ edgeSet G := by
        have h := σ.legal (TBPlay.singleton G v₀) (by simp) (by simpa using hout)
        simpa using h
      refine ⟨v₁, hmove, ?_⟩
      by_cases h1 : v₁ = v_g
      · exact Or.inl h1
      · right
        intro e he
        rw [hasWinningStrategyRSG_iff]
        refine ⟨restrictStrategy σ hmove he, ?_⟩
        intro q hqc hqm
        rw [isRSGMatch_iff] at hqm
        have hpc := prependRound_consistentWith rfl hmove he hqc
        have hpm : IsRSGMatch (q.prependRound hmove he) v_g := by
          rw [isRSGMatch_iff]
          constructor
          · intro k hk
            rw [TBPlay.prependRound_len] at hk
            match k with
            | 0 =>
              rw [TBPlay.get_zero, initState_pos]
              exact h0
            | 1 =>
              rw [TBPlay.prependRound_get_one, GameState.moveTo_pos]
              exact h1
            | k' + 2 =>
              have hk' : k' < q.len := by omega
              rw [TBPlay.prependRound_get_add_two hmove he q k' (Nat.le_of_lt hk'),
                GameState.liftSub_pos]
              exact hqm.1 k' hk'
          · rw [TBPlay.prependRound_last, GameState.liftSub_pos, GameState.liftSub_edges]
            exact hqm.2
        have hw := (runnerWinsRSGMatch_iff _ _).mp (hσ (q.prependRound hmove he) hpc hpm)
        rw [runnerWinsRSGMatch_iff]
        simpa [TBPlay.prependRound_last] using hw
  · rintro (rfl | ⟨v₁, hmove, hsub⟩)
    · rw [hasWinningStrategyRSG_iff]
      obtain ⟨σ⟩ := nonempty_runnerStrategy G v₀
      refine ⟨σ, fun p _ hm => ?_⟩
      rw [isRSGMatch_iff] at hm
      rw [runnerWinsRSGMatch_iff]
      by_cases h0 : p.len = 0
      · rw [p.last_eq_initState_of_len_zero h0, initState_pos]
      · exfalso
        have hne := hm.1 0 (Nat.pos_of_ne_zero h0)
        rw [TBPlay.get_zero, initState_pos] at hne
        exact hne rfl
    · rw [hasWinningStrategyRSG_iff]
      by_cases h0 : v₀ = v_g
      · subst h0
        obtain ⟨σ⟩ := nonempty_runnerStrategy G v₀
        refine ⟨σ, fun p _ hm => ?_⟩
        rw [isRSGMatch_iff] at hm
        rw [runnerWinsRSGMatch_iff]
        by_cases hlen : p.len = 0
        · rw [p.last_eq_initState_of_len_zero hlen, initState_pos]
        · exfalso
          have hne := hm.1 0 (Nat.pos_of_ne_zero hlen)
          rw [TBPlay.get_zero, initState_pos] at hne
          exact hne rfl
      · classical
        let σ_sub : ∀ e ∈ edgeSet G, RunnerStrategy (delEdgeDigraph G e) v₁ := fun e he =>
          if hs : ∀ e' ∈ edgeSet G, HasWinningStrategyRSG (delEdgeDigraph G e') v₁ v_g then
            ((hasWinningStrategyRSG_iff _ _ _).mp (hs e he)).choose
          else
            (nonempty_runnerStrategy (delEdgeDigraph G e) v₁).some
        refine ⟨buildStrategy hmove σ_sub, fun p hc hm => ?_⟩
        rw [isRSGMatch_iff] at hm
        rw [runnerWinsRSGMatch_iff]
        by_cases hlen0 : p.len = 0
        · exfalso
          have hlast := p.last_eq_initState_of_len_zero hlen0
          rcases hm.2 with hw | ⟨_, hno⟩
          · exact h0 (by simpa [hlast] using hw)
          · exact hno (by
              rw [hlast, initState_edges, initState_pos, hasOutgoing_iff]
              exact ⟨v₁, hmove⟩)
        · have h1_le : 1 ≤ p.len := Nat.pos_of_ne_zero hlen0
          have hpos1 : (p.get 1 h1_le).pos = v₁ := by
            have hc0 := (TBPlay.consistentWith_iff _ _).mp hc 0 h1_le Even.zero
            have hpre0 : (p.takePrefix 0 (Nat.zero_le _)).len = 0 := by simp
            rw [buildStrategy_move_zero hmove σ_sub _ hpre0] at hc0
            exact hc0
          have hstep0 := p.step_valid_get 0 h1_le
          simp only [Even.zero, ↓reduceIte, TBPlay.get_zero, initState_edges] at hstep0
          by_cases hlen1 : p.len = 1
          · have hlast_eq : p.last = p.get 1 h1_le := (p.get_eq_last h1_le hlen1.symm).symm
            have hlast_pos : p.last.pos = v₁ := by rw [hlast_eq, hpos1]
            have hlast_edges : p.last.edges = edgeSet G := by rw [hlast_eq, hstep0.1]
            rcases hsub with rfl | hwin_all
            · exact hlast_pos
            · rcases hm.2 with hw | ⟨hne, hno⟩
              · exact hw
              · exfalso
                obtain ⟨σ₁, hσ₁⟩ := (hasWinningStrategyRSG_iff _ _ _).mp (hwin_all (v₀, v₁) hmove)
                have hno' : ¬ HasOutgoing (edgeSet (delEdgeDigraph G (v₀, v₁))) v₁ := by
                  rw [edgeSet_delEdgeDigraph]
                  intro hout
                  exact hno (by rw [hlast_edges, hlast_pos]; exact hout.mono Set.sdiff_subset)
                have hm₁ : IsRSGMatch (TBPlay.singleton (delEdgeDigraph G (v₀, v₁)) v₁) v_g :=
                  (isRSGMatch_iff _ _).mpr ⟨fun k hk => by simp at hk,
                    Or.inr ⟨by simpa [hlast_pos] using hne, by simpa using hno'⟩⟩
                have hw₁ := (runnerWinsRSGMatch_iff _ _).mp
                  (hσ₁ _ (TBPlay.singleton_consistentWith σ₁) hm₁)
                exact hne (by simpa [hlast_pos] using hw₁)
          · have hlen2 : 2 ≤ p.len := by omega
            rcases hsub with rfl | hwin_all
            · exfalso
              exact hm.1 1 (by omega) hpos1
            · have hstep1 := p.step_valid_get 1 hlen2
              have hneven1 : ¬ Even (1 : ℕ) := by decide
              simp only [hneven1, ↓reduceIte, hstep0.1] at hstep1
              rcases hstep1.2 with ⟨e, he, hdel⟩
              have hqc := dropRound_consistentWith_buildStrategy hmove σ_sub p hc hlen2 hpos1
                e he hdel
              have hσ_eq : σ_sub e he =
                  ((hasWinningStrategyRSG_iff _ _ _).mp (hwin_all e he)).choose := by
                dsimp only [σ_sub]
                split_ifs
                rfl
              rw [hσ_eq] at hqc
              set q := p.dropRound hlen2 hpos1 e hdel
              have hqm : IsRSGMatch q v_g := by
                rw [isRSGMatch_iff]
                constructor
                · intro k hk
                  rw [TBPlay.dropRound_get_pos]
                  rw [TBPlay.dropRound_len] at hk
                  exact hm.1 (k + 2) (by omega)
                · rw [p.dropRound_last_pos hlen2 hpos1 e hdel,
                    p.dropRound_last_edges hlen2 hpos1 e hdel]
                  exact hm.2
              have hqw := (runnerWinsRSGMatch_iff _ _).mp
                (((hasWinningStrategyRSG_iff _ _ _).mp (hwin_all e he)).choose_spec q hqc hqm)
              rwa [p.dropRound_last_pos hlen2 hpos1 e hdel] at hqw

/-- Base case (`b = 1`) characterization of runner winning strategies in a turn-based LSG. -/
theorem hasWinningStrategyLSG_one_iff {V : Type*} (G : Digraph V) (v₀ : V) :
    HasWinningStrategyLSG G v₀ 1 ↔ HasOutgoing (edgeSet G) v₀ := by
  constructor
  · intro hwin
    rcases (hasWinningStrategyLSG_iff _ _ _).mp hwin with ⟨σ, hσ⟩
    by_contra hno
    have hm : IsLSGMatch (TBPlay.singleton G v₀) 1 :=
      (isLSGMatch_iff _ _).mpr ⟨fun k hk => by simp at hk, Or.inr ⟨by simp, by simpa using hno⟩⟩
    have hw := (runnerWinsLSGMatch_iff _ _).mp
      (hσ (TBPlay.singleton G v₀) (TBPlay.singleton_consistentWith σ) hm)
    simp at hw
  · intro hout
    rw [hasWinningStrategyLSG_iff]
    obtain ⟨σ⟩ := nonempty_runnerStrategy G v₀
    refine ⟨σ, fun p _ hm => ?_⟩
    rw [isLSGMatch_iff] at hm
    rw [runnerWinsLSGMatch_iff]
    by_cases h0 : p.len = 0
    · exfalso
      have hlast := p.last_eq_initState_of_len_zero h0
      rcases hm.2 with hw | ⟨_, hno⟩
      · simp [h0] at hw
      · exact hno (by simpa [hlast] using hout)
    · exact one_le_runnerMoves_of_pos (Nat.pos_of_ne_zero h0)

/-- Inductive step (`b ≥ 1`) characterization of runner winning strategies in a turn-based LSG. -/
theorem hasWinningStrategyLSG_succ_iff {V : Type*} (G : Digraph V) (v₀ : V) {b : ℕ}
    (hb : 1 ≤ b) :
    HasWinningStrategyLSG G v₀ (b + 1) ↔
      ∃ v₁, (v₀, v₁) ∈ edgeSet G ∧
        ∀ e ∈ edgeSet G, HasWinningStrategyLSG (delEdgeDigraph G e) v₁ b := by
  constructor
  · intro hwin
    rcases (hasWinningStrategyLSG_iff _ _ _).mp hwin with ⟨σ, hσ⟩
    have hout : HasOutgoing (edgeSet G) v₀ := by
      by_contra hno
      have hm : IsLSGMatch (TBPlay.singleton G v₀) (b + 1) :=
        (isLSGMatch_iff _ _).mpr ⟨fun k hk => by simp at hk,
          Or.inr ⟨by simp, by simpa using hno⟩⟩
      have hw := (runnerWinsLSGMatch_iff _ _).mp
        (hσ (TBPlay.singleton G v₀) (TBPlay.singleton_consistentWith σ) hm)
      simp at hw
    set v₁ := σ.move (TBPlay.singleton G v₀)
    have hmove : (v₀, v₁) ∈ edgeSet G := by
      have h := σ.legal (TBPlay.singleton G v₀) (by simp) (by simpa using hout)
      simpa using h
    refine ⟨v₁, hmove, fun e he => (hasWinningStrategyLSG_iff _ _ _).mpr
      ⟨restrictStrategy σ hmove he, ?_⟩⟩
    intro q hqc hqm
    rw [isLSGMatch_iff] at hqm
    have hpc := prependRound_consistentWith rfl hmove he hqc
    have hpm : IsLSGMatch (q.prependRound hmove he) (b + 1) := by
      rw [isLSGMatch_iff]
      constructor
      · intro k hk
        rw [TBPlay.prependRound_len] at hk
        match k with
        | 0 => simp
        | 1 => simp; omega
        | k' + 2 =>
          rw [runnerMoves_add_two]
          have hlt := hqm.1 k' (by omega)
          omega
      · rw [TBPlay.prependRound_len, runnerMoves_add_two, TBPlay.prependRound_last,
          GameState.liftSub_pos, GameState.liftSub_edges]
        rcases hqm.2 with hw | ⟨hlt, hno⟩
        · exact Or.inl (Nat.add_le_add_right hw 1)
        · exact Or.inr ⟨Nat.add_lt_add_right hlt 1, hno⟩
    have hw := (runnerWinsLSGMatch_iff _ _).mp (hσ (q.prependRound hmove he) hpc hpm)
    rw [TBPlay.prependRound_len, runnerMoves_add_two] at hw
    rw [runnerWinsLSGMatch_iff]
    exact Nat.le_of_add_le_add_right hw
  · rintro ⟨v₁, hmove, hwin_all⟩
    classical
    rw [hasWinningStrategyLSG_iff]
    let σ_sub : ∀ e ∈ edgeSet G, RunnerStrategy (delEdgeDigraph G e) v₁ :=
      fun e he => ((hasWinningStrategyLSG_iff _ _ _).mp (hwin_all e he)).choose
    refine ⟨buildStrategy hmove σ_sub, fun p hc hm => ?_⟩
    rw [isLSGMatch_iff] at hm
    rw [runnerWinsLSGMatch_iff]
    by_cases hlen0 : p.len = 0
    · exfalso
      have hlast := p.last_eq_initState_of_len_zero hlen0
      rcases hm.2 with hw | ⟨_, hno⟩
      · simp [hlen0] at hw
      · exact hno (by
          rw [hlast, initState_edges, initState_pos, hasOutgoing_iff]
          exact ⟨v₁, hmove⟩)
    · have h1_le : 1 ≤ p.len := Nat.pos_of_ne_zero hlen0
      have hpos1 : (p.get 1 h1_le).pos = v₁ := by
        have hc0 := (TBPlay.consistentWith_iff _ _).mp hc 0 h1_le Even.zero
        have hpre0 : (p.takePrefix 0 (Nat.zero_le _)).len = 0 := by simp
        rw [buildStrategy_move_zero hmove σ_sub _ hpre0] at hc0
        exact hc0
      have hstep0 := p.step_valid_get 0 h1_le
      simp only [Even.zero, ↓reduceIte, TBPlay.get_zero, initState_edges] at hstep0
      by_cases hlen1 : p.len = 1
      · exfalso
        have hlast_eq : p.last = p.get 1 h1_le := (p.get_eq_last h1_le hlen1.symm).symm
        have hlast_pos : p.last.pos = v₁ := by rw [hlast_eq, hpos1]
        have hlast_edges : p.last.edges = edgeSet G := by rw [hlast_eq, hstep0.1]
        rcases hm.2 with hw | ⟨_, hno⟩
        · rw [hlen1, runnerMoves_one] at hw
          omega
        · obtain ⟨σ₁, hσ₁⟩ := (hasWinningStrategyLSG_iff _ _ _).mp (hwin_all (v₀, v₁) hmove)
          have hno' : ¬ HasOutgoing (edgeSet (delEdgeDigraph G (v₀, v₁))) v₁ := by
            rw [edgeSet_delEdgeDigraph]
            intro hout
            exact hno (by rw [hlast_edges, hlast_pos]; exact hout.mono Set.sdiff_subset)
          have hm₁ : IsLSGMatch (TBPlay.singleton (delEdgeDigraph G (v₀, v₁)) v₁) b :=
            (isLSGMatch_iff _ _).mpr ⟨fun k hk => by simp at hk,
              Or.inr ⟨by simp; omega, by simpa using hno'⟩⟩
          have hw₁ := (runnerWinsLSGMatch_iff _ _).mp
            (hσ₁ _ (TBPlay.singleton_consistentWith σ₁) hm₁)
          simp only [TBPlay.singleton_len, runnerMoves_zero] at hw₁
          omega
      · have hlen2 : 2 ≤ p.len := by omega
        have hstep1 := p.step_valid_get 1 hlen2
        have hneven1 : ¬ Even (1 : ℕ) := by decide
        simp only [hneven1, ↓reduceIte, hstep0.1] at hstep1
        rcases hstep1.2 with ⟨e, he, hdel⟩
        have hqc := dropRound_consistentWith_buildStrategy hmove σ_sub p hc hlen2 hpos1 e he hdel
        set q := p.dropRound hlen2 hpos1 e hdel
        have hqlen : q.len = p.len - 2 := p.dropRound_len hlen2 hpos1 e hdel
        have hqm : IsLSGMatch q b := by
          rw [isLSGMatch_iff]
          constructor
          · intro k hk
            rw [hqlen] at hk
            have hlt := hm.1 (k + 2) (by omega)
            rw [runnerMoves_add_two] at hlt
            omega
          · rw [p.dropRound_last_pos hlen2 hpos1 e hdel,
              p.dropRound_last_edges hlen2 hpos1 e hdel]
            have hrm : runnerMoves q.len + 1 = runnerMoves p.len := by
              rw [hqlen, ← runnerMoves_add_two]
              congr 1; omega
            rcases hm.2 with hw | ⟨hlt, hno⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, hno⟩
        have hqw := (runnerWinsLSGMatch_iff _ _).mp
          (((hasWinningStrategyLSG_iff _ _ _).mp (hwin_all e he)).choose_spec q hqc hqm)
        have hrm : runnerMoves q.len + 1 = runnerMoves p.len := by
          rw [hqlen, ← runnerMoves_add_two]
          congr 1; omega
        omega

/-! ### Proposition 2.4 (`prop:reachabilityWin`) and Proposition 2.5 (`prop:livenessWin`) -/

/-- Proposition 2.4 (`prop:reachabilityWin`, citing van Benthem 2005):
Let `G = (V, E)` be a finite directed graph with `|E| = k`. Runner has a winning strategy in the
turn-based reachability sabotage game `(G, v₀, v_g)` if and only if `M(s⁰), v₀ ⊨ ρ_k`. -/
theorem prop_reachabilityWin {V : Type*} [Finite V] (G : Digraph V) (v₀ v_g : V) (k : ℕ)
    (hk : (edgeSet G).ncard = k) :
    HasWinningStrategyRSG G v₀ v_g ↔
      (rho k).Sat (gameStateModel (initState G v₀) v_g) v₀ := by
  induction k generalizing G v₀ with
  | zero =>
    have hempty : edgeSet G = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hk
    rw [hasWinningStrategyRSG_iff_step, rho_zero, SMLFormula.sat_atom, gameStateModel_val_goal]
    simp [hempty]
  | succ n ih =>
    rw [hasWinningStrategyRSG_iff_step, rho_succ, SMLFormula.sat_or_iff, SMLFormula.sat_atom,
      gameStateModel_val_goal, SMLFormula.sat_diamond_iff]
    refine or_congr_right (exists_congr fun v₁ => ?_)
    simp only [gameStateModel_rel, initState_edges, SMLFormula.sat_sabotageBox_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro (rfl | hall)
      · intro e _
        exact rho_sat_of_goal _ v₁ (by simp) n
      · intro e he
        have hcard : (edgeSet (delEdgeDigraph G e)).ncard = n := by
          rw [edgeSet_delEdgeDigraph]
          have h := Set.ncard_sdiff_singleton_add_one he (Set.toFinite (edgeSet G))
          omega
        have hsat := (ih (delEdgeDigraph G e) v₁ hcard).mp (hall e he)
        exact (rho_sat_congr (by simp) (by simp) n v₁).mp hsat
    · intro hall
      right
      intro e he
      have hcard : (edgeSet (delEdgeDigraph G e)).ncard = n := by
        rw [edgeSet_delEdgeDigraph]
        have h := Set.ncard_sdiff_singleton_add_one he (Set.toFinite (edgeSet G))
        omega
      refine (ih (delEdgeDigraph G e) v₁ hcard).mpr ?_
      exact (rho_sat_congr (by simp) (by simp) n v₁).mpr (hall e he)

/-- Proposition 2.5 (`prop:livenessWin`, Appendix Proposition 2.5):
Let `G = (V, E)` be a directed graph and `b ≥ 1`. Runner has a winning strategy in the turn-based
liveness sabotage game `(G, v₀, b)` if and only if `M((E, v₀)), v₀ ⊨ γ_b`. -/
theorem prop_livenessWin {V : Type*} (G : Digraph V) (v₀ : V) {b : ℕ} (hb : 1 ≤ b) :
    HasWinningStrategyLSG G v₀ b ↔
      (gamma b).Sat (livenessStateModel (initState G v₀)) v₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction m generalizing G v₀ with
  | zero =>
    rw [Nat.zero_add, hasWinningStrategyLSG_one_iff, gamma_one, SMLFormula.sat_diamond_iff,
      hasOutgoing_iff]
    simp
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, hasWinningStrategyLSG_succ_iff G v₀ hk,
      gamma_succ hk, SMLFormula.sat_diamond_iff]
    simp only [livenessStateModel_rel, initState_edges, SMLFormula.sat_sabotageBox_iff]
    refine exists_congr fun v₁ => and_congr_right fun _ => forall_congr' fun e =>
      imp_congr_right fun _ => ?_
    rw [ih (delEdgeDigraph G e) v₁ hk]
    exact gamma_sat_congr (by simp) (k + 1) v₁

/-! ### Counterexample: Literal `n ≥ b` reading of Definition 2.3(2) vs Proposition 2.5 -/

/-- The three-vertex, two-edge loopless directed path `0 → 1 → 2` on `Fin 3`. -/
def pathTwoGraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Adjacency characterization of `pathTwoGraph`. -/
theorem pathTwoGraph_adj_iff (u v : Fin 3) :
    pathTwoGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  rw [pathTwoGraph]

/-- Formalization Note witness for Definition 2.3(2) vs Proposition 2.5:
On the loopless directed path `0 → 1 → 2` (`pathTwoGraph`), under the literal transition-count
reading `n ≥ b` of Definition 2.3(2), runner has a winning strategy for `b = 2` (at `n = 0`
vertex `0` has outgoing edge `(0, 1)`, at `n = 1` vertex `1` still has outgoing edge `(1, 2)`,
and at `n = 2` the condition `n ≥ 2` holds), whereas `M((E, 0)), 0 ⊭ γ₂` (after runner moves
`0 → 1`, demon deletes `(1, 2)`, preventing a second runner move). -/
theorem literal_lsg_discrepancy_at_two :
    HasWinningStrategyLiteralLSG pathTwoGraph 0 2 ∧
      ¬ (gamma 2).Sat (livenessStateModel (initState pathTwoGraph 0)) 0 ∧
      ¬ HasWinningStrategyLSG pathTwoGraph 0 2 := by
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ edgeSet pathTwoGraph := by
    rw [mem_edgeSet, pathTwoGraph_adj_iff]
    exact Or.inl ⟨rfl, rfl⟩
  have h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ edgeSet pathTwoGraph := by
    rw [mem_edgeSet, pathTwoGraph_adj_iff]
    exact Or.inr ⟨rfl, rfl⟩
  have hnot_gamma : ¬ (gamma 2).Sat (livenessStateModel (initState pathTwoGraph 0)) 0 := by
    have hgamma2 : gamma 2 = SMLFormula.diamond (SMLFormula.sabotageBox (gamma 1)) :=
      gamma_succ (n := 1) le_rfl
    rw [hgamma2, SMLFormula.sat_diamond_iff]
    rintro ⟨u, hu, hbox⟩
    rw [livenessStateModel_rel, initState_edges, mem_edgeSet, pathTwoGraph_adj_iff] at hu
    have hu1 : u = 1 := by
      rcases hu with ⟨_, rfl⟩ | ⟨h01_eq, _⟩
      · rfl
      · dsimp only at h01_eq
        exact absurd h01_eq (by decide)
    subst hu1
    rw [SMLFormula.sat_sabotageBox_iff] at hbox
    have hsat1 := hbox (1, 2) (by simpa using h12)
    rw [gamma_one, SMLFormula.sat_diamond_iff] at hsat1
    rcases hsat1 with ⟨w, hw, _⟩
    simp only [SabotageModel.deleteEdge_rel, livenessStateModel_rel, initState_edges,
      Set.mem_sdiff, Set.mem_singleton_iff, mem_edgeSet, pathTwoGraph_adj_iff] at hw
    rcases hw.1 with ⟨h10, _⟩ | ⟨_, rfl⟩
    · exact absurd h10 (by decide)
    · exact hw.2 rfl
  have hnot_lsg : ¬ HasWinningStrategyLSG pathTwoGraph 0 2 := by
    rw [prop_livenessWin pathTwoGraph 0 (by decide)]
    exact hnot_gamma
  refine ⟨?_, hnot_gamma, hnot_lsg⟩
  rw [hasWinningStrategyLiteralLSG_iff]
  obtain ⟨σ⟩ := nonempty_runnerStrategy pathTwoGraph 0
  refine ⟨σ, fun p _ hm => ?_⟩
  rw [isLiteralLSGMatch_iff] at hm
  rcases hm.2 with hw | ⟨hlt, hno⟩
  · exact hw
  · exfalso
    have hlen_le : p.len = 0 ∨ p.len = 1 := by omega
    rcases hlen_le with h0 | h1
    · have hlast := p.last_eq_initState_of_len_zero h0
      exact hno (by
        rw [hlast, initState_edges, initState_pos, hasOutgoing_iff]
        exact ⟨1, h01⟩)
    · have h1_le : 1 ≤ p.len := by omega
      have hstep0 := p.step_valid_get 0 h1_le
      simp only [Even.zero, ↓reduceIte, TBPlay.get_zero, initState_edges, initState_pos] at hstep0
      have hlast1 : p.last = p.get 1 h1_le := (p.get_eq_last h1_le h1.symm).symm
      have hedges1 : p.last.edges = edgeSet pathTwoGraph := by rw [hlast1, hstep0.1]
      have hpos1 : p.last.pos = 1 := by
        have hmem := hstep0.2
        rw [mem_edgeSet, pathTwoGraph_adj_iff] at hmem
        rw [hlast1]
        rcases hmem with ⟨_, h⟩ | ⟨h01_eq, _⟩
        · exact h
        · dsimp only at h01_eq
          exact absurd h01_eq (by decide)
      exact hno (by rw [hedges1, hpos1, hasOutgoing_iff]; exact ⟨2, h12⟩)

end Papers.arxiv_2604_03872
