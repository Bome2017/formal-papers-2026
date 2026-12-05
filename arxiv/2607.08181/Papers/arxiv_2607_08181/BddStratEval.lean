module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2607_08181.NNF
public import Papers.arxiv_2607_08181.UnfoldMu

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Lattice.Order

/-!
# Bounded-Visit Parity Strategies and Unfolding Soundness for `NNF`

Establishes the semantic and finite-unfolding soundness of abstract bounded-visit parity-game
strategies (`BddStrat`) over a well-named closed `NNF` formula `φ₀`: if Player 0 (resp. Player 1)
possesses a strategy whose finite plays visit every losing fixpoint priority `d < 2 * k` at most
`N` times between visits to strictly smaller priorities, then starting from any state projecting
to `(i, φ₀)` we have `i ∈ NNF.semClosed w φ₀` and `i ∈ NNF.semClosed w (φ₀.unfold n)` (resp.
membership fails for both) for every `n ≥ N + 1`.

## Main definitions

* `Subf`: finite subtype of syntactic subformulas of an `NNF` formula `φ₀`.
* `binderOp`, `binderBody`, `subfPrio`: unique binder lookup and min-priority assignment for a
  well-named closed `NNF` formula.
* `BddStrat`: abstract bounded-visit strategy witness for Player 0 (`false`) or Player 1 (`true`).

## Main results

* `bddStrat_eval₀`: a Player 0 `BddStrat` with visit bound `N` certifies both true `NNF.semClosed`
  membership and `NNF.unfold n` membership for all `n ≥ N + 1`.
* `bddStrat_eval₁`: exact dual for Player 1 certifying non-membership in both `NNF.semClosed` and
  `NNF.unfold n` for all `n ≥ N + 1`.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u

variable {α : Type u}

/-! ### Subformula Subtype, Binder Lookup, and Priorities -/

/-- Finite subtype of syntactic subformulas of an `NNF α ℕ` formula `φ₀`. -/
abbrev Subf (φ₀ : NNF α ℕ) : Type u :=
  {ψ : NNF α ℕ // ψ ∈ φ₀.subformulas}

theorem finite_subf (φ₀ : NNF α ℕ) : Finite (Subf φ₀) := by
  classical
  refine Finite.of_injective
    (fun x : Subf φ₀ ↦ (⟨φ₀.subformulas.idxOf x.1, List.idxOf_lt_length_iff.mpr x.2⟩ :
      Fin φ₀.subformulas.length)) fun x y hxy ↦ ?_
  have hval : φ₀.subformulas.idxOf x.1 = φ₀.subformulas.idxOf y.1 := congrArg Fin.val hxy
  have hx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr x.2)
  have hy := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr y.2)
  exact Subtype.ext (hx.symm.trans (by simp [hval, hy]))

/-- Neutral top priority `2 * k` strictly above all `k` binder priorities `0, ..., 2 * k - 1`. -/
def topPrio (k : ℕ) : Fin (2 * k + 1) :=
  ⟨2 * k, Nat.lt_succ_self (2 * k)⟩

@[simp]
theorem topPrio_val (k : ℕ) : (topPrio k).1 = 2 * k := by rw [topPrio]

@[simp]
theorem min_topPrio_right {k : ℕ} (p : Fin (2 * k + 1)) : min p (topPrio k) = p := by
  apply Fin.ext
  change min p.1 (2 * k) = p.1
  exact min_eq_left (Nat.le_of_lt_succ p.2)

@[simp]
theorem min_topPrio_left {k : ℕ} (p : Fin (2 * k + 1)) : min (topPrio k) p = p := by
  apply Fin.ext
  change min (2 * k) p.1 = p.1
  exact min_eq_right (Nat.le_of_lt_succ p.2)

/-- Unique fixpoint operator bound at index `X < k` in a well-named closed `NNF` formula `φ₀`. -/
noncomputable def binderOp {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (X : ℕ) : FixpointOp :=
  if hX : X < k then
    Classical.choose (NNF.exists_binder_of_wellNamed hwn₀ (Nat.zero_le X) hX)
  else .mu

/-- Unique binder body for index `X < k` in a well-named closed `NNF` formula `φ₀`. -/
noncomputable def binderBody {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (X : ℕ) : Subf φ₀ :=
  if hX : X < k then
    let h1 := Classical.choose_spec (NNF.exists_binder_of_wellNamed hwn₀ (Nat.zero_le X) hX)
    ⟨Classical.choose h1,
      NNF.subformulas_trans NNF.mem_subformulas_fp (Classical.choose_spec h1)⟩
  else ⟨φ₀, NNF.self_mem_subformulas φ₀⟩

theorem binder_fp_mem {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    {X : ℕ} (hX : X < k) :
    .fp (binderOp hwn₀ X) X (binderBody hwn₀ X).1 ∈ φ₀.subformulas := by
  simp only [binderOp, binderBody, hX, ↓reduceDIte]
  exact Classical.choose_spec
    (Classical.choose_spec (NNF.exists_binder_of_wellNamed hwn₀ (Nat.zero_le X) hX))

theorem binder_eq_of_mem {k : ℕ} {φ₀ ψ : NNF α ℕ} {σ : FixpointOp} {X : ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (hmem : .fp σ X ψ ∈ φ₀.subformulas) :
    X < k ∧ binderOp hwn₀ X = σ ∧ (binderBody hwn₀ X).1 = ψ := by
  have hlt : X < k :=
    (NNF.fp_mem_subformulas_range (fun _ hy ↦ False.elim hy) hwn₀ hmem).2
  have hu := NNF.binder_unique_of_wellNamed (fun _ hy ↦ False.elim hy) hwn₀
    (binder_fp_mem hwn₀ hlt) hmem
  exact ⟨hlt, hu.1, hu.2⟩

/-- Min-priority assigned to each subformula `q : Subf φ₀`: `2 * X + 1` for `μ`-variables,
`2 * X` for `ν`-variables, and `2 * k` for all non-variable subformulas. -/
noncomputable def subfPrio {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (q : Subf φ₀) : Fin (2 * k + 1) :=
  match q.1 with
  | .var X =>
    if hX : X < k then
      match binderOp hwn₀ X with
      | .mu => ⟨2 * X + 1, by omega⟩
      | .nu => ⟨2 * X, by omega⟩
    else topPrio k
  | _ => topPrio k

theorem subfPrio_le_two_mul {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (q : Subf φ₀) : (subfPrio hwn₀ q).1 ≤ 2 * k :=
  Nat.le_of_lt_succ (subfPrio hwn₀ q).2

theorem subfPrio_var_mu {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    {q : Subf φ₀} {X : ℕ} (hq : q.1 = .var X) (hX : X < k) (hop : binderOp hwn₀ X = .mu) :
    (subfPrio hwn₀ q).1 = 2 * X + 1 := by
  rcases q with ⟨ψ, hψ⟩
  dsimp only at hq
  subst hq
  simp [subfPrio, hX, hop]

theorem subfPrio_var_nu {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    {q : Subf φ₀} {X : ℕ} (hq : q.1 = .var X) (hX : X < k) (hop : binderOp hwn₀ X = .nu) :
    (subfPrio hwn₀ q).1 = 2 * X := by
  rcases q with ⟨ψ, hψ⟩
  dsimp only at hq
  subst hq
  simp [subfPrio, hX, hop]

theorem subfPrio_nonvar {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    {q : Subf φ₀} (h : ∀ X, q.1 ≠ .var X) : (subfPrio hwn₀ q).1 = 2 * k := by
  rcases q with ⟨ψ, hψ⟩
  cases ψ with
  | var X => exact False.elim (h X rfl)
  | bot | top | atom _ | natom _ | or _ _ | and _ _ | next _ | fp _ _ _ =>
    simp [subfPrio]

/-! ### Abstract Bounded-Visit Strategy Witness -/

/-- Abstract bounded-visit parity-game strategy witness for player `p` (`false` = P0 / Even,
`true` = P1 / Odd) over word `w` and well-named closed `NNF` formula `φ₀` with uniform losing-
priority visit bound `N`. -/
structure BddStrat (w : ωSequence α) {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (p : Bool) (N : ℕ) where
  /-- Internal strategy state type. -/
  St : Type u
  /-- Word position tracked by a strategy state. -/
  pos : St → ℕ
  /-- Syntactic subformula of `φ₀` tracked by a strategy state. -/
  subf : St → Subf φ₀
  /-- Transition relation of the strategy, stored as a set of state pairs. -/
  edges : Set (St × St)
  /-- Player 0 strategies avoid `.bot` states. -/
  no_bot : ∀ s, p = false → (subf s).1 ≠ .bot
  /-- Player 1 strategies avoid `.top` states. -/
  no_top : ∀ s, p = true → (subf s).1 ≠ .top
  /-- Atomic proposition check at `.atom` states. -/
  atom_ok : ∀ s a, (subf s).1 = .atom a → if p then w (pos s) ≠ a else w (pos s) = a
  /-- Negated atomic proposition check at `.natom` states. -/
  natom_ok : ∀ s a, (subf s).1 = .natom a → if p then w (pos s) = a else w (pos s) ≠ a
  /-- Local transition condition at disjunction states. -/
  or_step : ∀ s ψ₁ ψ₂, (subf s).1 = .or ψ₁ ψ₂ →
    if p then
      (∃ s₁, (s, s₁) ∈ edges ∧ pos s₁ = pos s ∧ (subf s₁).1 = ψ₁) ∧
      (∃ s₂, (s, s₂) ∈ edges ∧ pos s₂ = pos s ∧ (subf s₂).1 = ψ₂)
    else
      ∃ s', (s, s') ∈ edges ∧ pos s' = pos s ∧ ((subf s').1 = ψ₁ ∨ (subf s').1 = ψ₂)
  /-- Local transition condition at conjunction states. -/
  and_step : ∀ s ψ₁ ψ₂, (subf s).1 = .and ψ₁ ψ₂ →
    if p then
      ∃ s', (s, s') ∈ edges ∧ pos s' = pos s ∧ ((subf s').1 = ψ₁ ∨ (subf s').1 = ψ₂)
    else
      (∃ s₁, (s, s₁) ∈ edges ∧ pos s₁ = pos s ∧ (subf s₁).1 = ψ₁) ∧
      (∃ s₂, (s, s₂) ∈ edges ∧ pos s₂ = pos s ∧ (subf s₂).1 = ψ₂)
  /-- Local transition condition at next-step states. -/
  next_step : ∀ s ψ, (subf s).1 = .next ψ →
    ∃ s', (s, s') ∈ edges ∧ pos s' = pos s + 1 ∧ (subf s').1 = ψ
  /-- Local transition condition at fixpoint entry states. -/
  fp_step : ∀ s σ X ψ, (subf s).1 = .fp σ X ψ →
    ∃ s', (s, s') ∈ edges ∧ pos s' = pos s ∧ (subf s').1 = ψ
  /-- Local transition condition at fixpoint variable states. -/
  var_step : ∀ s X, (subf s).1 = .var X →
    ∃ s', (s, s') ∈ edges ∧ pos s' = pos s ∧ (subf s').1 = (binderBody hwn₀ X).1
  /-- Uniform bound `N` on visits to any losing priority `d < 2 * k` without seeing `< d`. -/
  bdd_visits : ∀ (d : ℕ), d < 2 * k → d % 2 ≠ (if p then 1 else 0) →
    ∀ (m : ℕ) (γ : Fin (m + 1) → St),
      (∀ i : Fin m, (γ i.castSucc, γ i.succ) ∈ edges) →
      (∀ i : Fin (m + 1), d ≤ (subfPrio hwn₀ (subf (γ i))).1) →
      ∀ S : Finset (Fin (m + 1)),
        (∀ i ∈ S, (subfPrio hwn₀ (subf (γ i))).1 = d) → S.card ≤ N

namespace BddStrat

/-- One-step transition predicate `(s, s') ∈ B.edges`. -/
abbrev step {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ} {hwn₀ : NNF.WellNamed ∅ 0 k φ₀}
    {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N) (s s' : B.St) : Prop :=
  (s, s') ∈ B.edges

/-- `ReachGE B lo s t` holds if `t` is reachable from `s` by a finite `B.step`-path whose
non-final vertices all have priority `≥ 2 * lo`. -/
def ReachGE {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ} {hwn₀ : NNF.WellNamed ∅ 0 k φ₀}
    {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N) (lo : ℕ) (s t : B.St) : Prop :=
  ∃ (m : ℕ) (γ : Fin (m + 1) → B.St),
    γ 0 = s ∧ γ (Fin.last m) = t ∧
    (∀ i : Fin m, B.step (γ i.castSucc) (γ i.succ)) ∧
    (∀ i : Fin m, 2 * lo ≤ (subfPrio hwn₀ (B.subf (γ i.castSucc))).1)

private lemma reachGE_refl {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    (lo : ℕ) (s : B.St) : ReachGE B lo s s :=
  ⟨0, fun _ ↦ s, rfl, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

private lemma reachGE_mono {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {lo₁ lo₂ : ℕ} (hle : lo₁ ≤ lo₂) {s t : B.St} (h : ReachGE B lo₂ s t) :
    ReachGE B lo₁ s t := by
  obtain ⟨m, γ, h0, hm, hstep, hprio⟩ := h
  exact ⟨m, γ, h0, hm, hstep, fun i ↦ le_trans (by omega) (hprio i)⟩

private lemma reachGE_step_cons {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {lo : ℕ} {s s' t : B.St} (hst : B.step s s')
    (hpr : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1) (hr : ReachGE B lo s' t) :
    ReachGE B lo s t := by
  obtain ⟨m, γ, h0, hm, hstep, hprio⟩ := hr
  let γ' : Fin (m + 2) → B.St := Fin.cons s γ
  refine ⟨m + 1, γ', rfl, by simpa [γ'] using hm, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.cases ?_ ?_ i
    · simpa [γ', h0] using hst
    · intro j; simpa [γ'] using hstep j
  · refine Fin.cases ?_ ?_ i
    · simpa [γ'] using hpr
    · intro j; simpa [γ'] using hprio j

private lemma reachGE_trans {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {lo : ℕ} {s t u : B.St} (h1 : ReachGE B lo s t)
    (ht : 2 * lo ≤ (subfPrio hwn₀ (B.subf t)).1) (h2 : ReachGE B lo t u) :
    ReachGE B lo s u := by
  obtain ⟨m, γ, h0, hm, hstep, hprio⟩ := h1
  induction m generalizing s with
  | zero =>
    have heq : s = t := h0.symm.trans hm
    subst heq; exact h2
  | succ m ih =>
    have hst : B.step s (γ 1) := by simpa [h0] using hstep 0
    have hpr : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by simpa [h0] using hprio 0
    have hrest : ReachGE B lo (γ 1) u :=
      ih (fun i ↦ γ i.succ) rfl (by simpa using hm)
        (fun i ↦ hstep i.succ) (fun i ↦ hprio i.succ)
    exact reachGE_step_cons B hst hpr hrest

/-- Every finite `B.step`-path starting at `s` whose vertices all have priority `≥ d` visits
priority `d` at most `r` times. -/
def MaxVisits {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ} {hwn₀ : NNF.WellNamed ∅ 0 k φ₀}
    {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N) (d : ℕ) (s : B.St) (r : ℕ) : Prop :=
  ∀ (m : ℕ) (γ : Fin (m + 1) → B.St),
    γ 0 = s →
    (∀ i : Fin m, B.step (γ i.castSucc) (γ i.succ)) →
    (∀ i : Fin (m + 1), d ≤ (subfPrio hwn₀ (B.subf (γ i))).1) →
    ∀ S : Finset (Fin (m + 1)),
      (∀ i ∈ S, (subfPrio hwn₀ (B.subf (γ i))).1 = d) → S.card ≤ r

private lemma maxVisits_of_bdd {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {d : ℕ} (hd : d < 2 * k) (hbad : d % 2 ≠ if p then 1 else 0) (s : B.St) :
    MaxVisits B d s N :=
  fun m γ _ hstep hge S hS ↦ B.bdd_visits d hd hbad m γ hstep hge S hS

private lemma maxVisits_step_of_ge {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {d r : ℕ} {s s' : B.St} (hst : B.step s s')
    (hs : d ≤ (subfPrio hwn₀ (B.subf s)).1) (hmv : MaxVisits B d s r) :
    MaxVisits B d s' r := by
  intro m γ h0 hstep hge S hS
  let γ' : Fin (m + 2) → B.St := Fin.cons s γ
  have hstep' : ∀ i : Fin (m + 1), B.step (γ' i.castSucc) (γ' i.succ) := fun i ↦
    Fin.cases (by simpa [γ', h0] using hst) (fun j ↦ by simpa [γ'] using hstep j) i
  have hge' : ∀ i : Fin (m + 2), d ≤ (subfPrio hwn₀ (B.subf (γ' i))).1 := fun i ↦
    Fin.cases (by simpa [γ'] using hs) (fun j ↦ by simpa [γ'] using hge j) i
  have hbound := hmv (m + 1) γ' rfl hstep' hge' (S.image Fin.succ) fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hS i hi
  rwa [Finset.card_image_of_injective S (Fin.succ_injective _)] at hbound

private lemma maxVisits_step_of_eq {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {d r : ℕ} {s s' : B.St} (hst : B.step s s')
    (hs : (subfPrio hwn₀ (B.subf s)).1 = d) (hmv : MaxVisits B d s (r + 1)) :
    MaxVisits B d s' r := by
  intro m γ h0 hstep hge S hS
  let γ' : Fin (m + 2) → B.St := Fin.cons s γ
  have hstep' : ∀ i : Fin (m + 1), B.step (γ' i.castSucc) (γ' i.succ) := fun i ↦
    Fin.cases (by simpa [γ', h0] using hst) (fun j ↦ by simpa [γ'] using hstep j) i
  have hge' : ∀ i : Fin (m + 2), d ≤ (subfPrio hwn₀ (B.subf (γ' i))).1 := fun i ↦
    Fin.cases (by dsimp only [γ']; rw [Fin.cons_zero, hs]) (fun j ↦ by simpa [γ'] using hge j) i
  have h0_not : (0 : Fin (m + 2)) ∉ S.image Fin.succ := by simp
  have hbound := hmv (m + 1) γ' rfl hstep' hge' (insert 0 (S.image Fin.succ)) fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · simpa [γ'] using hs
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
      exact hS i hi
  rw [Finset.card_insert_of_notMem h0_not,
    Finset.card_image_of_injective S (Fin.succ_injective _)] at hbound
  omega

private lemma maxVisits_reachGE {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {d lo r : ℕ} (hdlo : d ≤ 2 * lo) {s t : B.St}
    (hr : ReachGE B lo s t) (hmv : MaxVisits B d s r) : MaxVisits B d t r := by
  obtain ⟨m, γ, h0, hm, hstep, hprio⟩ := hr
  induction m generalizing s with
  | zero =>
    have heq : s = t := h0.symm.trans hm
    subst heq; exact hmv
  | succ m ih =>
    have hst : B.step s (γ 1) := by simpa [h0] using hstep 0
    have hpr : d ≤ (subfPrio hwn₀ (B.subf s)).1 := le_trans hdlo (by simpa [h0] using hprio 0)
    have hmv1 := maxVisits_step_of_ge B hst hpr hmv
    exact ih hmv1 (fun i ↦ γ i.succ) rfl (by simpa using hm)
      (fun i ↦ hstep i.succ) (fun i ↦ hprio i.succ)

private lemma not_maxVisits_zero_of_eq {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} {N : ℕ} (B : BddStrat w hwn₀ p N)
    {d : ℕ} {s : B.St} (hs : (subfPrio hwn₀ (B.subf s)).1 = d)
    (hmv : MaxVisits B d s 0) : False := by
  have h := hmv 0 (fun _ ↦ s) rfl (fun i ↦ Fin.elim0 i) (fun _ ↦ le_of_eq hs.symm)
    ({0} : Finset (Fin 1)) (fun _ _ ↦ hs)
  simp at h

/-! ### Monotonicity of Iterated Substitution in Iteration Count -/

private lemma sem_iterSubst_mu_mono (w : ωSequence α) (env : ℕ → Set ℕ) (X : ℕ)
    {ψ : NNF α ℕ} (hψ : ψ.IsFixpointFree) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      NNF.sem w env (NNF.iterSubst r₁ X ψ .bot) ⊆ NNF.sem w env (NNF.iterSubst r₂ X ψ .bot) := by
  have hstep : ∀ r : ℕ,
      NNF.sem w env (NNF.iterSubst r X ψ .bot) ⊆
        NNF.sem w env (NNF.iterSubst (r + 1) X ψ .bot) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      conv_lhs => rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ hψ]
      conv_rhs => rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ hψ]
      refine NNF.sem_mono w (fun Y ↦ ?_) ψ
      by_cases hYX : Y = X
      · subst hYX; rw [updateEnv_self, updateEnv_self]; exact ih
      · rw [updateEnv_of_ne _ _ hYX, updateEnv_of_ne _ _ hYX]
  intro r₁ r₂ hle
  induction r₂ with
  | zero =>
    have h1 : r₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst h1; exact Set.Subset.rfl
  | succ r₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hstep r₂)

private lemma sem_iterSubst_nu_anti (w : ωSequence α) (env : ℕ → Set ℕ) (X : ℕ)
    {ψ : NNF α ℕ} (hψ : ψ.IsFixpointFree) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      NNF.sem w env (NNF.iterSubst r₂ X ψ .top) ⊆ NNF.sem w env (NNF.iterSubst r₁ X ψ .top) := by
  have hstep : ∀ r : ℕ,
      NNF.sem w env (NNF.iterSubst (r + 1) X ψ .top) ⊆
        NNF.sem w env (NNF.iterSubst r X ψ .top) := by
    intro r
    induction r with
    | zero => rw [NNF.iterSubst_zero, NNF.sem_top]; exact Set.subset_univ _
    | succ r ih =>
      conv_lhs => rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ hψ]
      conv_rhs => rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ hψ]
      refine NNF.sem_mono w (fun Y ↦ ?_) ψ
      by_cases hYX : Y = X
      · subst hYX; rw [updateEnv_self, updateEnv_self]; exact ih
      · rw [updateEnv_of_ne _ _ hYX, updateEnv_of_ne _ _ hYX]
  intro r₁ r₂ hle
  induction r₂ with
  | zero =>
    have h1 : r₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst h1; exact Set.Subset.rfl
  | succ r₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · exact (hstep r₂).trans (ih (Nat.lt_succ_iff.mp hlt))

private lemma next_step_reachGE {w : ωSequence α} {k N : ℕ} {φ₀ ψ₁ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} (B : BddStrat w hwn₀ p N)
    {scope : Set ℕ} {lo hi : ℕ} (hwn : NNF.WellNamed scope lo hi (.next ψ₁))
    (hhi : hi ≤ k) (hmem : .next ψ₁ ∈ φ₀.subformulas)
    {s : B.St} (hs : (B.subf s).1 = .next ψ₁) :
    NNF.WellNamed scope lo hi ψ₁ ∧ ψ₁ ∈ φ₀.subformulas ∧
      ∃ s' : B.St, B.pos s' = B.pos s + 1 ∧ (B.subf s').1 = ψ₁ ∧
        ∀ t, ReachGE B lo s' t → ReachGE B lo s t := by
  obtain ⟨s', hst, hpos', hs'⟩ := B.next_step s ψ₁ hs
  have hwn' := NNF.wellNamed_next_iff.mp hwn
  have hle_lo : lo ≤ hi := NNF.wellNamed_le hwn'
  have hpr_s : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by
    rw [subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hs] at h; cases h)]; omega
  exact ⟨hwn', NNF.subformulas_trans NNF.mem_subformulas_next hmem,
    s', hpos', hs', fun _ ht ↦ reachGE_step_cons B hst hpr_s ht⟩

private lemma fp_or_var_step_body {w : ωSequence α} {k N : ℕ} {φ₀ body : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {p : Bool} (B : BddStrat w hwn₀ p N)
    {σ : FixpointOp} {lo : ℕ} (hlo_lt : lo < k) (hop_eq : binderOp hwn₀ lo = σ)
    (hbody_eq : (binderBody hwn₀ lo).1 = body) {s' : B.St}
    (hcase : (B.subf s').1 = .fp σ lo body ∨ (B.subf s').1 = .var lo) :
    ∃ s'' : B.St, B.step s' s'' ∧ B.pos s'' = B.pos s' ∧ (B.subf s'').1 = body ∧
      2 * lo ≤ (subfPrio hwn₀ (B.subf s')).1 := by
  rcases hcase with hfp | hvar
  · obtain ⟨s'', hst, hpos'', hs''⟩ := B.fp_step s' σ lo body hfp
    have hpr : 2 * lo ≤ (subfPrio hwn₀ (B.subf s')).1 := by
      rw [subfPrio_nonvar hwn₀ (fun Z h ↦ by rw [hfp] at h; cases h)]; omega
    exact ⟨s'', hst, hpos'', hs'', hpr⟩
  · obtain ⟨s'', hst, hpos'', hs''⟩ := B.var_step s' lo hvar
    rw [hbody_eq] at hs''
    have hpr : 2 * lo ≤ (subfPrio hwn₀ (B.subf s')).1 := by
      cases σ with
      | mu => rw [subfPrio_var_mu hwn₀ hvar hlo_lt hop_eq]; omega
      | nu => rw [subfPrio_var_nu hwn₀ hvar hlo_lt hop_eq]
    exact ⟨s'', hst, hpos'', hs'', hpr⟩

/-! ### Player 0 Soundness (`bddStrat_eval₀`) -/

private lemma bddStrat_eval₀_aux {w : ωSequence α} {k N n : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (B : BddStrat w hwn₀ false N) (hn : N + 1 ≤ n) :
    ∀ (ψ : NNF α ℕ) (scope : Set ℕ) (lo hi : ℕ),
      NNF.WellNamed scope lo hi ψ → hi ≤ k → ψ ∈ φ₀.subformulas →
      ∀ (env : ℕ → Set ℕ) (s : B.St),
        (B.subf s).1 = ψ →
        (∀ Y ∈ scope, ∀ s' : B.St, ReachGE B lo s s' → (B.subf s').1 = .var Y →
          B.pos s' ∈ env Y) →
        B.pos s ∈ NNF.sem w env ψ ∧ B.pos s ∈ NNF.sem w env (ψ.unfold n) := by
  intro ψ
  induction ψ with
  | bot =>
    intro _ _ _ _ _ _ _ s hs _
    exact False.elim (B.no_bot s rfl hs)
  | top =>
    intro _ _ _ _ _ _ _ _ _ _
    simp
  | atom a =>
    intro _ _ _ _ _ _ _ s hs _
    have h := B.atom_ok s a hs
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa using h
  | natom a =>
    intro _ _ _ _ _ _ _ s hs _
    have h := B.natom_ok s a hs
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa using h
  | var X =>
    intro scope lo hi hwn _ _ env s hs henv
    have hXsc := (NNF.wellNamed_var_iff.mp hwn).2
    simpa using henv X hXsc s (reachGE_refl B lo s) hs
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨mid, h1, h2, hwn1, hwn2⟩ := NNF.wellNamed_or_iff.mp hwn
    have hor := B.or_step s ψ₁ ψ₂ hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hor
    obtain ⟨s', hst, hpos', hsub'⟩ := hor
    have hpr_s : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by
      rw [subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hs] at h; cases h)]; omega
    simp only [NNF.unfold_or, NNF.sem_or, Set.mem_union]
    rcases hsub' with hs1 | hs2
    · have hih := ih1 scope lo mid hwn1 (le_trans h2 hhi)
        (NNF.subformulas_trans NNF.mem_subformulas_or_left hmem) env s' hs1
        (fun Y hY t ht hvt ↦ henv Y hY t (reachGE_step_cons B hst hpr_s ht) hvt)
      rw [hpos'] at hih
      exact ⟨Or.inl hih.1, Or.inl hih.2⟩
    · have hih := ih2 scope mid hi hwn2 hhi
        (NNF.subformulas_trans NNF.mem_subformulas_or_right hmem) env s' hs2
        (fun Y hY t ht hvt ↦
          henv Y hY t (reachGE_step_cons B hst hpr_s (reachGE_mono B h1 ht)) hvt)
      rw [hpos'] at hih
      exact ⟨Or.inr hih.1, Or.inr hih.2⟩
  | and ψ₁ ψ₂ ih1 ih2 =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨mid, h1, h2, hwn1, hwn2⟩ := NNF.wellNamed_and_iff.mp hwn
    have hand := B.and_step s ψ₁ ψ₂ hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hand
    obtain ⟨⟨s₁, hst1, hpos1, hs1⟩, ⟨s₂, hst2, hpos2, hs2⟩⟩ := hand
    have hpr_s : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by
      rw [subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hs] at h; cases h)]; omega
    have hih1 := ih1 scope lo mid hwn1 (le_trans h2 hhi)
      (NNF.subformulas_trans NNF.mem_subformulas_and_left hmem) env s₁ hs1
      (fun Y hY t ht hvt ↦ henv Y hY t (reachGE_step_cons B hst1 hpr_s ht) hvt)
    have hih2 := ih2 scope mid hi hwn2 hhi
      (NNF.subformulas_trans NNF.mem_subformulas_and_right hmem) env s₂ hs2
      (fun Y hY t ht hvt ↦
        henv Y hY t (reachGE_step_cons B hst2 hpr_s (reachGE_mono B h1 ht)) hvt)
    rw [hpos1] at hih1
    rw [hpos2] at hih2
    simp only [NNF.unfold_and, NNF.sem_and, Set.mem_inter_iff]
    exact ⟨⟨hih1.1, hih2.1⟩, ⟨hih1.2, hih2.2⟩⟩
  | next ψ₁ ih =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨hwn', hmem', s', hpos', hs', hreach⟩ := next_step_reachGE B hwn hhi hmem hs
    have hih := ih scope lo hi hwn' hhi hmem' env s' hs'
      (fun Y hY t ht hvt ↦ henv Y hY t (hreach t ht) hvt)
    rw [hpos'] at hih
    simp only [NNF.unfold_next, NNF.sem_next]
    exact ⟨hih.1, hih.2⟩
  | fp σ X body ih =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨hX, hlt, hwn_body⟩ := NNF.wellNamed_fp_iff.mp hwn
    subst X
    have hmem_body : body ∈ φ₀.subformulas :=
      NNF.subformulas_trans NNF.mem_subformulas_fp hmem
    obtain ⟨hlo_lt, hop_eq, hbody_eq⟩ := binder_eq_of_mem hwn₀ hmem
    -- Helper: from any `s'` with `ReachGE B lo s s'` and `subf s' ∈ {.fp σ lo body, .var lo}`,
    -- stepping once gives `s''` with `subf s'' = body` and `ReachGE B lo s s''`.
    have hstep_body : ∀ s' : B.St, ReachGE B lo s s' →
        ((B.subf s').1 = .fp σ lo body ∨ (B.subf s').1 = .var lo) →
        ∃ s'' : B.St, B.step s' s'' ∧ B.pos s'' = B.pos s' ∧ (B.subf s'').1 = body ∧
          2 * lo ≤ (subfPrio hwn₀ (B.subf s')).1 :=
      fun _ _ hcase ↦ fp_or_var_step_body B hlo_lt hop_eq hbody_eq hcase
    cases σ with
    | nu =>
      -- Greatest fixpoint `ν lo. body`: build post-fixpoint `S_nu` and induct for `unfold`.
      let S_nu : Set ℕ := {j : ℕ | ∃ s' : B.St, ReachGE B lo s s' ∧ B.pos s' = j ∧
        ((B.subf s').1 = .fp .nu lo body ∨ (B.subf s').1 = .var lo)}
      have hpost : S_nu ⊆ NNF.sem w (updateEnv env lo S_nu) body := by
        rintro j ⟨s', hr', rfl, hcase⟩
        obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' hcase
        have hr'' : ReachGE B lo s s'' :=
          reachGE_trans B hr' hpr' (reachGE_step_cons B hst hpr' (reachGE_refl B lo s''))
        have hih := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
          (updateEnv env lo S_nu) s'' hs'' fun Y hY t ht hvt ↦ by
            have hrt : ReachGE B lo s t :=
              reachGE_trans B hr' hpr'
                (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
            rcases hY with rfl | hYsc
            · simp only [updateEnv_self]
              exact ⟨t, hrt, rfl, Or.inr hvt⟩
            · by_cases hYlo : Y = lo
              · subst hYlo; simp only [updateEnv_self]; exact ⟨t, hrt, rfl, Or.inr hvt⟩
              · rw [updateEnv_of_ne _ _ hYlo]
                exact henv Y hYsc t hrt hvt
        rw [hpos''] at hih
        exact hih.1
      have hsem : B.pos s ∈ NNF.sem w env (.fp .nu lo body) := by
        have hsub : S_nu ⊆ NNF.sem w env (.fp .nu lo body) := by
          rw [NNF.sem_fp_nu]
          exact le_sSup hpost
        exact hsub ⟨s, reachGE_refl B lo s, rfl, Or.inl hs⟩
      have hunf_all : ∀ r : ℕ, ∀ s' : B.St, ReachGE B lo s s' →
          ((B.subf s').1 = .fp .nu lo body ∨ (B.subf s').1 = .var lo) →
          B.pos s' ∈ NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .top) := by
        intro r
        induction r with
        | zero => intro _ _ _; simp
        | succ r ihr =>
          intro s' hr' hcase
          rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (NNF.isFixpointFree_unfold n body)]
          obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' hcase
          have hih := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
            (updateEnv env lo (NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .top)))
            s'' hs'' fun Y hY t ht hvt ↦ by
              have hrt : ReachGE B lo s t :=
                reachGE_trans B hr' hpr'
                  (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
              rcases hY with rfl | hYsc
              · simp only [updateEnv_self]
                exact ihr t hrt (Or.inr hvt)
              · by_cases hYlo : Y = lo
                · subst hYlo; simp only [updateEnv_self]; exact ihr t hrt (Or.inr hvt)
                · rw [updateEnv_of_ne _ _ hYlo]
                  exact henv Y hYsc t hrt hvt
          rw [hpos''] at hih
          exact hih.2
      exact ⟨hsem, by simpa [NNF.unfold_fp] using hunf_all n s (reachGE_refl B lo s) (Or.inl hs)⟩
    | mu =>
      -- Least fixpoint `μ lo. body`: induct on `r` = max remaining visits to priority `2 * lo + 1`.
      have hstep_var : ∀ (r : ℕ) (s' : B.St), ReachGE B lo s s' → (B.subf s').1 = .var lo →
          MaxVisits B (2 * lo + 1) s' r →
          B.pos s' ∈ NNF.sem w env (.fp .mu lo body) ∧
          B.pos s' ∈ NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .bot) := by
        intro r
        induction r with
        | zero =>
          intro s' _ hvar hmv
          exact False.elim (not_maxVisits_zero_of_eq B
            (subfPrio_var_mu hwn₀ hvar hlo_lt hop_eq) hmv)
        | succ r ihr =>
          intro s' hr' hvar hmv
          obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' (Or.inr hvar)
          have hmv'' : MaxVisits B (2 * lo + 1) s'' r :=
            maxVisits_step_of_eq B hst (subfPrio_var_mu hwn₀ hvar hlo_lt hop_eq) hmv
          have hih_sem := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
            (updateEnv env lo (NNF.sem w env (.fp .mu lo body))) s'' hs'' fun Y hY t ht hvt ↦ by
              have hrt : ReachGE B lo s t :=
                reachGE_trans B hr' hpr'
                  (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
              have hmv_t : MaxVisits B (2 * lo + 1) t r :=
                maxVisits_reachGE B (by omega) ht hmv''
              rcases hY with rfl | hYsc
              · simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).1
              · by_cases hYlo : Y = lo
                · subst hYlo; simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).1
                · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
          have hih_unf := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
            (updateEnv env lo (NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .bot)))
            s'' hs'' fun Y hY t ht hvt ↦ by
              have hrt : ReachGE B lo s t :=
                reachGE_trans B hr' hpr'
                  (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
              have hmv_t : MaxVisits B (2 * lo + 1) t r :=
                maxVisits_reachGE B (by omega) ht hmv''
              rcases hY with rfl | hYsc
              · simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).2
              · by_cases hYlo : Y = lo
                · subst hYlo; simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).2
                · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
          rw [hpos''] at hih_sem hih_unf
          rw [NNF.sem_fp_unfold w env .mu lo body,
            NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (NNF.isFixpointFree_unfold n body)]
          exact ⟨hih_sem.1, hih_unf.2⟩
      -- Apply one `fp_step` from `s` with `r = N` (`MaxVisits B (2 * lo + 1) s N`!).
      have hmv_s : MaxVisits B (2 * lo + 1) s N :=
        maxVisits_of_bdd B (by omega) (by simp) s
      obtain ⟨s'', hst, hpos'', hs'', hpr⟩ := hstep_body s (reachGE_refl B lo s) (Or.inl hs)
      have hmv'' : MaxVisits B (2 * lo + 1) s'' N :=
        maxVisits_step_of_ge B hst (by
          rw [subfPrio_nonvar hwn₀ (fun Z h ↦ by rw [hs] at h; cases h)]; omega) hmv_s
      have hih_sem := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
        (updateEnv env lo (NNF.sem w env (.fp .mu lo body))) s'' hs'' fun Y hY t ht hvt ↦ by
          have hrt : ReachGE B lo s t :=
            reachGE_step_cons B hst hpr (reachGE_mono B (Nat.le_succ lo) ht)
          have hmv_t : MaxVisits B (2 * lo + 1) t N := maxVisits_reachGE B (by omega) ht hmv''
          rcases hY with rfl | hYsc
          · simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).1
          · by_cases hYlo : Y = lo
            · subst hYlo; simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).1
            · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
      have hih_unf := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
        (updateEnv env lo (NNF.sem w env (NNF.iterSubst N lo (body.unfold n) .bot)))
        s'' hs'' fun Y hY t ht hvt ↦ by
          have hrt : ReachGE B lo s t :=
            reachGE_step_cons B hst hpr (reachGE_mono B (Nat.le_succ lo) ht)
          have hmv_t : MaxVisits B (2 * lo + 1) t N := maxVisits_reachGE B (by omega) ht hmv''
          rcases hY with rfl | hYsc
          · simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).2
          · by_cases hYlo : Y = lo
            · subst hYlo; simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).2
            · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
      rw [hpos''] at hih_sem hih_unf
      have hmem_sem : B.pos s ∈ NNF.sem w env (.fp .mu lo body) := by
        rw [NNF.sem_fp_unfold w env .mu lo body]; exact hih_sem.1
      have hmem_N1 : B.pos s ∈ NNF.sem w env (NNF.iterSubst (N + 1) lo (body.unfold n) .bot) := by
        rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (NNF.isFixpointFree_unfold n body)]
        exact hih_unf.2
      have hmem_n : B.pos s ∈ NNF.sem w env ((NNF.fp .mu lo body).unfold n) := by
        simp only [NNF.unfold_fp, NNF.initFormula_mu]
        exact sem_iterSubst_mu_mono w env lo (NNF.isFixpointFree_unfold n body) hn hmem_N1
      exact ⟨hmem_sem, hmem_n⟩

/-- **Player 0 Bounded-Visit Evaluation Soundness**: from any state `s` of a Player 0 `BddStrat`
with `(B.subf s).1 = φ₀`, `B.pos s` lies in both `NNF.semClosed w φ₀` and
`NNF.semClosed w (φ₀.unfold n)` for every `n ≥ N + 1`. -/
theorem eval₀ {w : ωSequence α} {k N n : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (B : BddStrat w hwn₀ false N) (hn : N + 1 ≤ n)
    {s : B.St} (hs : (B.subf s).1 = φ₀) :
    B.pos s ∈ NNF.semClosed w φ₀ ∧ B.pos s ∈ NNF.semClosed w (φ₀.unfold n) := by
  rw [NNF.semClosed_eq, NNF.semClosed_eq]
  exact bddStrat_eval₀_aux B hn φ₀ ∅ 0 k hwn₀ (le_refl k) (NNF.self_mem_subformulas φ₀)
    (fun _ ↦ ∅) s hs (fun _ hY ↦ False.elim hY)

/-! ### Player 1 Soundness (`bddStrat_eval₁`, exact dual) -/

private lemma bddStrat_eval₁_aux {w : ωSequence α} {k N n : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (B : BddStrat w hwn₀ true N) (hn : N + 1 ≤ n) :
    ∀ (ψ : NNF α ℕ) (scope : Set ℕ) (lo hi : ℕ),
      NNF.WellNamed scope lo hi ψ → hi ≤ k → ψ ∈ φ₀.subformulas →
      ∀ (env : ℕ → Set ℕ) (s : B.St),
        (B.subf s).1 = ψ →
        (∀ Y ∈ scope, ∀ s' : B.St, ReachGE B lo s s' → (B.subf s').1 = .var Y →
          B.pos s' ∉ env Y) →
        B.pos s ∉ NNF.sem w env ψ ∧ B.pos s ∉ NNF.sem w env (ψ.unfold n) := by
  intro ψ
  induction ψ with
  | bot =>
    intro _ _ _ _ _ _ _ _ _ _
    simp
  | top =>
    intro _ _ _ _ _ _ _ s hs _
    exact False.elim (B.no_top s rfl hs)
  | atom a =>
    intro _ _ _ _ _ _ _ s hs _
    have h := B.atom_ok s a hs
    simp only [↓reduceIte] at h
    simpa using h
  | natom a =>
    intro _ _ _ _ _ _ _ s hs _
    have h := B.natom_ok s a hs
    simp only [↓reduceIte] at h
    simpa using not_not.mpr h
  | var X =>
    intro scope lo hi hwn _ _ env s hs henv
    have hXsc := (NNF.wellNamed_var_iff.mp hwn).2
    simpa using henv X hXsc s (reachGE_refl B lo s) hs
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨mid, h1, h2, hwn1, hwn2⟩ := NNF.wellNamed_or_iff.mp hwn
    have hor := B.or_step s ψ₁ ψ₂ hs
    simp only [↓reduceIte] at hor
    obtain ⟨⟨s₁, hst1, hpos1, hs1⟩, ⟨s₂, hst2, hpos2, hs2⟩⟩ := hor
    have hpr_s : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by
      rw [subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hs] at h; cases h)]; omega
    have hih1 := ih1 scope lo mid hwn1 (le_trans h2 hhi)
      (NNF.subformulas_trans NNF.mem_subformulas_or_left hmem) env s₁ hs1
      (fun Y hY t ht hvt ↦ henv Y hY t (reachGE_step_cons B hst1 hpr_s ht) hvt)
    have hih2 := ih2 scope mid hi hwn2 hhi
      (NNF.subformulas_trans NNF.mem_subformulas_or_right hmem) env s₂ hs2
      (fun Y hY t ht hvt ↦
        henv Y hY t (reachGE_step_cons B hst2 hpr_s (reachGE_mono B h1 ht)) hvt)
    rw [hpos1] at hih1
    rw [hpos2] at hih2
    simp only [NNF.unfold_or, NNF.sem_or, Set.mem_union]
    exact ⟨fun h ↦ h.elim hih1.1 hih2.1, fun h ↦ h.elim hih1.2 hih2.2⟩
  | and ψ₁ ψ₂ ih1 ih2 =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨mid, h1, h2, hwn1, hwn2⟩ := NNF.wellNamed_and_iff.mp hwn
    have hand := B.and_step s ψ₁ ψ₂ hs
    simp only [↓reduceIte] at hand
    obtain ⟨s', hst, hpos', hsub'⟩ := hand
    have hpr_s : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by
      rw [subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hs] at h; cases h)]; omega
    simp only [NNF.unfold_and, NNF.sem_and, Set.mem_inter_iff]
    rcases hsub' with hs1 | hs2
    · have hih := ih1 scope lo mid hwn1 (le_trans h2 hhi)
        (NNF.subformulas_trans NNF.mem_subformulas_and_left hmem) env s' hs1
        (fun Y hY t ht hvt ↦ henv Y hY t (reachGE_step_cons B hst hpr_s ht) hvt)
      rw [hpos'] at hih
      exact ⟨fun h ↦ hih.1 h.1, fun h ↦ hih.2 h.1⟩
    · have hih := ih2 scope mid hi hwn2 hhi
        (NNF.subformulas_trans NNF.mem_subformulas_and_right hmem) env s' hs2
        (fun Y hY t ht hvt ↦
          henv Y hY t (reachGE_step_cons B hst hpr_s (reachGE_mono B h1 ht)) hvt)
      rw [hpos'] at hih
      exact ⟨fun h ↦ hih.1 h.2, fun h ↦ hih.2 h.2⟩
  | next ψ₁ ih =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨hwn', hmem', s', hpos', hs', hreach⟩ := next_step_reachGE B hwn hhi hmem hs
    have hih := ih scope lo hi hwn' hhi hmem' env s' hs'
      (fun Y hY t ht hvt ↦ henv Y hY t (hreach t ht) hvt)
    rw [hpos'] at hih
    simp only [NNF.unfold_next, NNF.sem_next]
    exact ⟨hih.1, hih.2⟩
  | fp σ X body ih =>
    intro scope lo hi hwn hhi hmem env s hs henv
    obtain ⟨hX, hlt, hwn_body⟩ := NNF.wellNamed_fp_iff.mp hwn
    subst X
    have hmem_body : body ∈ φ₀.subformulas :=
      NNF.subformulas_trans NNF.mem_subformulas_fp hmem
    obtain ⟨hlo_lt, hop_eq, hbody_eq⟩ := binder_eq_of_mem hwn₀ hmem
    have hstep_body : ∀ s' : B.St, ReachGE B lo s s' →
        ((B.subf s').1 = .fp σ lo body ∨ (B.subf s').1 = .var lo) →
        ∃ s'' : B.St, B.step s' s'' ∧ B.pos s'' = B.pos s' ∧ (B.subf s'').1 = body ∧
          2 * lo ≤ (subfPrio hwn₀ (B.subf s')).1 :=
      fun _ _ hcase ↦ fp_or_var_step_body B hlo_lt hop_eq hbody_eq hcase
    cases σ with
    | mu =>
      -- Least fixpoint `μ lo. body`: build pre-fixpoint `T_muᶜ` for `sem`, and induct for `unfold`.
      let T_mu : Set ℕ := {j : ℕ | ∃ s' : B.St, ReachGE B lo s s' ∧ B.pos s' = j ∧
        ((B.subf s').1 = .fp .mu lo body ∨ (B.subf s').1 = .var lo)}
      have hpre : NNF.sem w (updateEnv env lo T_muᶜ) body ⊆ T_muᶜ := by
        rintro j hj ⟨s', hr', rfl, hcase⟩
        obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' hcase
        have hih := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
          (updateEnv env lo T_muᶜ) s'' hs'' fun Y hY t ht hvt ↦ by
            have hrt : ReachGE B lo s t :=
              reachGE_trans B hr' hpr'
                (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
            rcases hY with rfl | hYsc
            · simp only [updateEnv_self, Set.mem_compl_iff, not_not]
              exact ⟨t, hrt, rfl, Or.inr hvt⟩
            · by_cases hYlo : Y = lo
              · subst hYlo
                simp only [updateEnv_self, Set.mem_compl_iff, not_not]
                exact ⟨t, hrt, rfl, Or.inr hvt⟩
              · rw [updateEnv_of_ne _ _ hYlo]
                exact henv Y hYsc t hrt hvt
        rw [hpos''] at hih
        exact hih.1 hj
      have hsem : B.pos s ∉ NNF.sem w env (.fp .mu lo body) := by
        have hsub : NNF.sem w env (.fp .mu lo body) ⊆ T_muᶜ := by
          rw [NNF.sem_fp_mu]
          exact sInf_le hpre
        intro hmem_inf
        exact hsub hmem_inf ⟨s, reachGE_refl B lo s, rfl, Or.inl hs⟩
      have hunf_all : ∀ r : ℕ, ∀ s' : B.St, ReachGE B lo s s' →
          ((B.subf s').1 = .fp .mu lo body ∨ (B.subf s').1 = .var lo) →
          B.pos s' ∉ NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .bot) := by
        intro r
        induction r with
        | zero => intro _ _ _; simp
        | succ r ihr =>
          intro s' hr' hcase
          rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (NNF.isFixpointFree_unfold n body)]
          obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' hcase
          have hih := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
            (updateEnv env lo (NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .bot)))
            s'' hs'' fun Y hY t ht hvt ↦ by
              have hrt : ReachGE B lo s t :=
                reachGE_trans B hr' hpr'
                  (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
              rcases hY with rfl | hYsc
              · simp only [updateEnv_self]
                exact ihr t hrt (Or.inr hvt)
              · by_cases hYlo : Y = lo
                · subst hYlo; simp only [updateEnv_self]; exact ihr t hrt (Or.inr hvt)
                · rw [updateEnv_of_ne _ _ hYlo]
                  exact henv Y hYsc t hrt hvt
          rw [hpos''] at hih
          exact hih.2
      exact ⟨hsem, by simpa [NNF.unfold_fp] using hunf_all n s (reachGE_refl B lo s) (Or.inl hs)⟩
    | nu =>
      -- Greatest fixpoint `ν lo. body`: induct on `r` = max remaining visits to priority `2 * lo`.
      have hstep_var : ∀ (r : ℕ) (s' : B.St), ReachGE B lo s s' → (B.subf s').1 = .var lo →
          MaxVisits B (2 * lo) s' r →
          B.pos s' ∉ NNF.sem w env (.fp .nu lo body) ∧
          B.pos s' ∉ NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .top) := by
        intro r
        induction r with
        | zero =>
          intro s' _ hvar hmv
          exact False.elim (not_maxVisits_zero_of_eq B
            (subfPrio_var_nu hwn₀ hvar hlo_lt hop_eq) hmv)
        | succ r ihr =>
          intro s' hr' hvar hmv
          obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' (Or.inr hvar)
          have hmv'' : MaxVisits B (2 * lo) s'' r :=
            maxVisits_step_of_eq B hst (subfPrio_var_nu hwn₀ hvar hlo_lt hop_eq) hmv
          have hih_sem := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
            (updateEnv env lo (NNF.sem w env (.fp .nu lo body))) s'' hs'' fun Y hY t ht hvt ↦ by
              have hrt : ReachGE B lo s t :=
                reachGE_trans B hr' hpr'
                  (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
              have hmv_t : MaxVisits B (2 * lo) t r :=
                maxVisits_reachGE B (by omega) ht hmv''
              rcases hY with rfl | hYsc
              · simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).1
              · by_cases hYlo : Y = lo
                · subst hYlo; simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).1
                · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
          have hih_unf := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
            (updateEnv env lo (NNF.sem w env (NNF.iterSubst r lo (body.unfold n) .top)))
            s'' hs'' fun Y hY t ht hvt ↦ by
              have hrt : ReachGE B lo s t :=
                reachGE_trans B hr' hpr'
                  (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
              have hmv_t : MaxVisits B (2 * lo) t r :=
                maxVisits_reachGE B (by omega) ht hmv''
              rcases hY with rfl | hYsc
              · simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).2
              · by_cases hYlo : Y = lo
                · subst hYlo; simp only [updateEnv_self]; exact (ihr t hrt hvt hmv_t).2
                · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
          rw [hpos''] at hih_sem hih_unf
          rw [NNF.sem_fp_unfold w env .nu lo body,
            NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (NNF.isFixpointFree_unfold n body)]
          exact ⟨hih_sem.1, hih_unf.2⟩
      have hmv_s : MaxVisits B (2 * lo) s N :=
        maxVisits_of_bdd B (by omega) (by simp) s
      obtain ⟨s'', hst, hpos'', hs'', hpr⟩ := hstep_body s (reachGE_refl B lo s) (Or.inl hs)
      have hmv'' : MaxVisits B (2 * lo) s'' N :=
        maxVisits_step_of_ge B hst hpr hmv_s
      have hih_sem := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
        (updateEnv env lo (NNF.sem w env (.fp .nu lo body))) s'' hs'' fun Y hY t ht hvt ↦ by
          have hrt : ReachGE B lo s t :=
            reachGE_step_cons B hst hpr (reachGE_mono B (Nat.le_succ lo) ht)
          have hmv_t : MaxVisits B (2 * lo) t N := maxVisits_reachGE B (by omega) ht hmv''
          rcases hY with rfl | hYsc
          · simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).1
          · by_cases hYlo : Y = lo
            · subst hYlo; simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).1
            · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
      have hih_unf := ih (insert lo scope) (lo + 1) hi hwn_body hhi hmem_body
        (updateEnv env lo (NNF.sem w env (NNF.iterSubst N lo (body.unfold n) .top)))
        s'' hs'' fun Y hY t ht hvt ↦ by
          have hrt : ReachGE B lo s t :=
            reachGE_step_cons B hst hpr (reachGE_mono B (Nat.le_succ lo) ht)
          have hmv_t : MaxVisits B (2 * lo) t N := maxVisits_reachGE B (by omega) ht hmv''
          rcases hY with rfl | hYsc
          · simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).2
          · by_cases hYlo : Y = lo
            · subst hYlo; simp only [updateEnv_self]; exact (hstep_var N t hrt hvt hmv_t).2
            · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
      rw [hpos''] at hih_sem hih_unf
      have hmem_sem : B.pos s ∉ NNF.sem w env (.fp .nu lo body) := by
        rw [NNF.sem_fp_unfold w env .nu lo body]; exact hih_sem.1
      have hmem_N1 : B.pos s ∉ NNF.sem w env (NNF.iterSubst (N + 1) lo (body.unfold n) .top) := by
        rw [NNF.sem_iterSubst_succ_of_isFixpointFree _ _ _ _ _ (NNF.isFixpointFree_unfold n body)]
        exact hih_unf.2
      have hmem_n : B.pos s ∉ NNF.sem w env ((NNF.fp .nu lo body).unfold n) := by
        simp only [NNF.unfold_fp, NNF.initFormula_nu]
        exact fun hmem ↦
          hmem_N1 (sem_iterSubst_nu_anti w env lo (NNF.isFixpointFree_unfold n body) hn hmem)
      exact ⟨hmem_sem, hmem_n⟩

/-- **Player 1 Bounded-Visit Evaluation Soundness**: from any state `s` of a Player 1 `BddStrat`
with `(B.subf s).1 = φ₀`, `B.pos s` lies in neither `NNF.semClosed w φ₀` nor
`NNF.semClosed w (φ₀.unfold n)` for every `n ≥ N + 1`. -/
theorem eval₁ {w : ωSequence α} {k N n : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (B : BddStrat w hwn₀ true N) (hn : N + 1 ≤ n)
    {s : B.St} (hs : (B.subf s).1 = φ₀) :
    B.pos s ∉ NNF.semClosed w φ₀ ∧ B.pos s ∉ NNF.semClosed w (φ₀.unfold n) := by
  rw [NNF.semClosed_eq, NNF.semClosed_eq]
  exact bddStrat_eval₁_aux B hn φ₀ ∅ 0 k hwn₀ (le_refl k) (NNF.self_mem_subformulas φ₀)
    (fun _ ↦ ∅) s hs (fun _ hY ↦ False.elim hY)

end BddStrat

namespace BddStrat

private lemma bddStrat_eval₀_unfoldMu_aux {w : ωSequence α} {k N n : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (B : BddStrat w hwn₀ false N) (hn : N + 1 ≤ n) :
    ∀ (ψ : NNF α ℕ) (scope : Set ℕ) (lo hi : ℕ),
      (∀ Y ∈ scope, Y < lo) → NNF.WellNamed scope lo hi ψ → hi ≤ k → ψ ∈ φ₀.subformulas →
      ∀ (env : ℕ → Set ℕ) (s : B.St),
        (B.subf s).1 = ψ →
        (∀ Y ∈ scope, ∀ s' : B.St, ReachGE B lo s s' → (B.subf s').1 = .var Y →
          B.pos s' ∈ env Y) →
        B.pos s ∈ NNF.sem w env (ψ.unfoldMu n) := by
  intro ψ
  induction ψ with
  | bot => intro _ _ _ _ _ _ _ _ s hs _; exact False.elim (B.no_bot s rfl hs)
  | top => intro _ _ _ _ _ _ _ _ _ _ _; simp
  | atom a =>
    intro _ _ _ _ _ _ _ _ s hs _
    have h := B.atom_ok s a hs
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa using h
  | natom a =>
    intro _ _ _ _ _ _ _ _ s hs _
    have h := B.natom_ok s a hs
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa using h
  | var X =>
    intro scope lo hi _ hwn _ _ env s hs henv
    have hXsc := (NNF.wellNamed_var_iff.mp hwn).2
    simpa using henv X hXsc s (reachGE_refl B lo s) hs
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro scope lo hi hsc hwn hhi hmem env s hs henv
    obtain ⟨mid, h1, h2, hwn1, hwn2⟩ := NNF.wellNamed_or_iff.mp hwn
    have hor := B.or_step s ψ₁ ψ₂ hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hor
    obtain ⟨s', hst, hpos', hsub'⟩ := hor
    have hpr_s : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by
      rw [subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hs] at h; cases h)]; omega
    simp only [NNF.unfoldMu_or, NNF.sem_or, Set.mem_union]
    rcases hsub' with hs1 | hs2
    · left
      have hih := ih1 scope lo mid hsc hwn1 (le_trans h2 hhi)
        (NNF.subformulas_trans NNF.mem_subformulas_or_left hmem) env s' hs1
        (fun Y hY t ht hvt ↦ henv Y hY t (reachGE_step_cons B hst hpr_s ht) hvt)
      rwa [hpos'] at hih
    · right
      have hih := ih2 scope mid hi (fun Y hY ↦ lt_of_lt_of_le (hsc Y hY) h1) hwn2 hhi
        (NNF.subformulas_trans NNF.mem_subformulas_or_right hmem) env s' hs2
        (fun Y hY t ht hvt ↦
          henv Y hY t (reachGE_step_cons B hst hpr_s (reachGE_mono B h1 ht)) hvt)
      rwa [hpos'] at hih
  | and ψ₁ ψ₂ ih1 ih2 =>
    intro scope lo hi hsc hwn hhi hmem env s hs henv
    obtain ⟨mid, h1, h2, hwn1, hwn2⟩ := NNF.wellNamed_and_iff.mp hwn
    have hand := B.and_step s ψ₁ ψ₂ hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hand
    obtain ⟨⟨s₁, hst1, hpos1, hs1⟩, ⟨s₂, hst2, hpos2, hs2⟩⟩ := hand
    have hpr_s : 2 * lo ≤ (subfPrio hwn₀ (B.subf s)).1 := by
      rw [subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hs] at h; cases h)]; omega
    have hih1 := ih1 scope lo mid hsc hwn1 (le_trans h2 hhi)
      (NNF.subformulas_trans NNF.mem_subformulas_and_left hmem) env s₁ hs1
      (fun Y hY t ht hvt ↦ henv Y hY t (reachGE_step_cons B hst1 hpr_s ht) hvt)
    have hih2 := ih2 scope mid hi (fun Y hY ↦ lt_of_lt_of_le (hsc Y hY) h1) hwn2 hhi
      (NNF.subformulas_trans NNF.mem_subformulas_and_right hmem) env s₂ hs2
      (fun Y hY t ht hvt ↦
        henv Y hY t (reachGE_step_cons B hst2 hpr_s (reachGE_mono B h1 ht)) hvt)
    rw [hpos1] at hih1
    rw [hpos2] at hih2
    simp only [NNF.unfoldMu_and, NNF.sem_and, Set.mem_inter_iff]
    exact ⟨hih1, hih2⟩
  | next ψ₁ ih =>
    intro scope lo hi hsc hwn hhi hmem env s hs henv
    obtain ⟨hwn', hmem', s', hpos', hs', hreach⟩ := next_step_reachGE B hwn hhi hmem hs
    have hih := ih scope lo hi hsc hwn' hhi hmem' env s' hs'
      (fun Y hY t ht hvt ↦ henv Y hY t (hreach t ht) hvt)
    rw [hpos'] at hih
    simp only [NNF.unfoldMu_next, NNF.sem_next]
    exact hih
  | fp σ X body ih =>
    intro scope lo hi hsc hwn hhi hmem env s hs henv
    obtain ⟨hX, hlt, hwn_body⟩ := NNF.wellNamed_fp_iff.mp hwn
    subst X
    have hsc' : ∀ Y ∈ insert lo scope, Y < lo + 1 := by
      intro Y hY
      rcases hY with rfl | hY
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hsc Y hY)
    obtain ⟨hlo_lt, hop_eq, hbody_eq⟩ := binder_eq_of_mem hwn₀ hmem
    have hmem_body : body ∈ φ₀.subformulas :=
      NNF.subformulas_trans NNF.mem_subformulas_fp hmem
    have hstep_body : ∀ s' : B.St, ReachGE B lo s s' →
        ((B.subf s').1 = .fp σ lo body ∨ (B.subf s').1 = .var lo) →
        ∃ s'', B.step s' s'' ∧ B.pos s'' = B.pos s' ∧ (B.subf s'').1 = body ∧
          2 * lo ≤ (subfPrio hwn₀ (B.subf s')).1 :=
      fun _ _ hcase ↦ fp_or_var_step_body B hlo_lt hop_eq hbody_eq hcase
    cases σ with
    | nu =>
      let S_nu : Set ℕ := {j : ℕ | ∃ s' : B.St, ReachGE B lo s s' ∧ B.pos s' = j ∧
        ((B.subf s').1 = .fp .nu lo body ∨ (B.subf s').1 = .var lo)}
      have hpost : S_nu ⊆ NNF.sem w (updateEnv env lo S_nu) (body.unfoldMu n) := by
        rintro j ⟨s', hr', rfl, hcase⟩
        obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' hcase
        have hih := ih (insert lo scope) (lo + 1) hi hsc' hwn_body hhi hmem_body
          (updateEnv env lo S_nu) s'' hs'' fun Y hY t ht hvt ↦ by
            have hrt : ReachGE B lo s t :=
              reachGE_trans B hr' hpr'
                (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
            rcases hY with rfl | hYsc
            · simp only [updateEnv_self]; exact ⟨t, hrt, rfl, Or.inr hvt⟩
            · by_cases hYlo : Y = lo
              · subst hYlo; simp only [updateEnv_self]; exact ⟨t, hrt, rfl, Or.inr hvt⟩
              · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
        rwa [hpos''] at hih
      have hsub : S_nu ⊆ NNF.sem w env ((NNF.fp .nu lo body).unfoldMu n) := by
        rw [NNF.unfoldMu_fp_nu, NNF.sem_fp_nu]
        exact le_sSup hpost
      exact hsub ⟨s, reachGE_refl B lo s, rfl, Or.inl hs⟩
    | mu =>
      have havoid : Disjoint ((body.unfoldMu n).freeVars \ {lo}) (body.unfoldMu n).boundVars := by
        rw [Set.disjoint_left]
        intro Z ⟨hZf, _⟩ hZb
        have h1 : Z ∈ insert lo scope :=
          NNF.freeVars_subset_scope_of_wellNamed hwn_body (NNF.freeVars_unfoldMu_subset n body hZf)
        have h2 : lo + 1 ≤ Z :=
          (NNF.boundVars_mem_Ico_of_wellNamed hwn_body (NNF.boundVars_unfoldMu_subset n body hZb)).1
        have hltZ : Z < lo + 1 := hsc' Z h1
        omega
      have hstep_var : ∀ (r : ℕ) (s' : B.St), ReachGE B lo s s' → (B.subf s').1 = .var lo →
          MaxVisits B (2 * lo + 1) s' r →
          B.pos s' ∈ NNF.sem w env (NNF.iterSubst r lo (body.unfoldMu n) .bot) := by
        intro r
        induction r with
        | zero =>
          intro s' _ hvar hmv
          exact False.elim (not_maxVisits_zero_of_eq B
            (subfPrio_var_mu hwn₀ hvar hlo_lt hop_eq) hmv)
        | succ r ihr =>
          intro s' hr' hvar hmv
          obtain ⟨s'', hst, hpos'', hs'', hpr'⟩ := hstep_body s' hr' (Or.inr hvar)
          have hmv'' : MaxVisits B (2 * lo + 1) s'' r :=
            maxVisits_step_of_eq B hst (subfPrio_var_mu hwn₀ hvar hlo_lt hop_eq) hmv
          have hih := ih (insert lo scope) (lo + 1) hi hsc' hwn_body hhi hmem_body
            (updateEnv env lo (NNF.sem w env (NNF.iterSubst r lo (body.unfoldMu n) .bot)))
            s'' hs'' fun Y hY t ht hvt ↦ by
              have hrt : ReachGE B lo s t :=
                reachGE_trans B hr' hpr'
                  (reachGE_step_cons B hst hpr' (reachGE_mono B (Nat.le_succ lo) ht))
              have hmv_t : MaxVisits B (2 * lo + 1) t r :=
                maxVisits_reachGE B (by omega) ht hmv''
              rcases hY with rfl | hYsc
              · simp only [updateEnv_self]; exact ihr t hrt hvt hmv_t
              · by_cases hYlo : Y = lo
                · subst hYlo; simp only [updateEnv_self]; exact ihr t hrt hvt hmv_t
                · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
          rw [hpos''] at hih
          rw [NNF.sem_iterSubst_succ_of_avoid w env r lo havoid]
          exact hih
      have hmv_s : MaxVisits B (2 * lo + 1) s N :=
        maxVisits_of_bdd B (by omega) (by simp) s
      obtain ⟨s'', hst, hpos'', hs'', hpr⟩ := hstep_body s (reachGE_refl B lo s) (Or.inl hs)
      have hmv'' : MaxVisits B (2 * lo + 1) s'' N :=
        maxVisits_step_of_ge B hst (by
          rw [subfPrio_nonvar hwn₀ (fun Z h ↦ by rw [hs] at h; cases h)]; omega) hmv_s
      have hih := ih (insert lo scope) (lo + 1) hi hsc' hwn_body hhi hmem_body
        (updateEnv env lo (NNF.sem w env (NNF.iterSubst N lo (body.unfoldMu n) .bot)))
        s'' hs'' fun Y hY t ht hvt ↦ by
          have hrt : ReachGE B lo s t :=
            reachGE_step_cons B hst hpr (reachGE_mono B (Nat.le_succ lo) ht)
          have hmv_t : MaxVisits B (2 * lo + 1) t N := maxVisits_reachGE B (by omega) ht hmv''
          rcases hY with rfl | hYsc
          · simp only [updateEnv_self]; exact hstep_var N t hrt hvt hmv_t
          · by_cases hYlo : Y = lo
            · subst hYlo; simp only [updateEnv_self]; exact hstep_var N t hrt hvt hmv_t
            · rw [updateEnv_of_ne _ _ hYlo]; exact henv Y hYsc t hrt hvt
      rw [hpos''] at hih
      have hmem_N1 : B.pos s ∈ NNF.sem w env (NNF.iterSubst (N + 1) lo (body.unfoldMu n) .bot) := by
        rw [NNF.sem_iterSubst_succ_of_avoid w env N lo havoid]
        exact hih
      simp only [NNF.unfoldMu_fp_mu]
      exact NNF.sem_iterSubst_mu_mono_of_avoid w env lo havoid hn hmem_N1

/-- **Player 0 Bounded-Visit `μ`-Unfolding Soundness**: from any state `s` of a Player 0
`BddStrat` with `(B.subf s).1 = φ₀`, `B.pos s ∈ NNF.semClosed w (φ₀.unfoldMu n)` for all
`n ≥ N + 1`. -/
theorem eval₀_unfoldMu {w : ωSequence α} {k N n : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (B : BddStrat w hwn₀ false N) (hn : N + 1 ≤ n)
    {s : B.St} (hs : (B.subf s).1 = φ₀) :
    B.pos s ∈ NNF.semClosed w (φ₀.unfoldMu n) := by
  rw [NNF.semClosed_eq]
  exact bddStrat_eval₀_unfoldMu_aux B hn φ₀ ∅ 0 k (fun _ h ↦ False.elim h) hwn₀ (le_refl k)
    (NNF.self_mem_subformulas φ₀) (fun _ ↦ ∅) s hs (fun _ hY ↦ False.elim hY)

end BddStrat

end Papers.arxiv_2607_08181
