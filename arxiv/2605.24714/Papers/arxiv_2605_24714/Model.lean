module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zanni, Mohamad Assaad, Touraj
   Soleymani, "Age of Information Optimization for Status Updates in Integrated Sensing and
   Communication Systems", arXiv:2605.24714 (v1), https://arxiv.org/abs/2605.24714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# ISAC Status-Updating System Model, Parameters, and Reachable AoI State Space

This module formalizes the discrete-time integrated sensing and communication (ISAC) status-updating
system model, the three ISAC operating modes (`sense`, `comm`, `joint`), the standing parameter
ordering assumptions, the admissible discount-factor regime, the reachable two-dimensional Age of
Information (AoI) state space `𝒮 = {(α^m, α^b) ∈ ℕ² : 1 ≤ α^b ≤ α^m}`, the stochastic AoI
transition rules, the one-step stage cost, and intended-domain numerical parameter witnesses.

## Main declarations

* `Papers.arxiv_2605_24714.ISACAction`: the three single-source operating modes (`sense`, `comm`,
  `joint`) with finite enumeration (`Fintype`) and discrete measurable structure.
* `Papers.arxiv_2605_24714.ISACParams`, `Papers.arxiv_2605_24714.IsOrderedISAC`,
  `Papers.arxiv_2605_24714.IsAdmissibleGamma`: system parameters
  `(c₀, c₁, c₂, lam₀, lam₁, lam₂, γ)`, standing ordering assumptions `0 ≤ c₀ ≤ c₁ ≤ c₂` and
  `0 < lam₂ ≤ lam₀ ≤ lam₁ < 1` with `0 < γ < 1`, and the admissible discount-factor regime
  `γ ≤ lam₂ / (lam₀ * lam₁ + lam₂ * (1 - lam₁))`.
* `Papers.arxiv_2605_24714.IsReachableState`, `Papers.arxiv_2605_24714.ReachableState`:
  the reachable triangular AoI state space `𝒮 = {(α^m, α^b) ∈ ℕ² : 1 ≤ α^b ≤ α^m}` with
  coordinatewise partial order.
* `Papers.arxiv_2605_24714.postActionAoI`, `Papers.arxiv_2605_24714.stepAoI`,
  `Papers.arxiv_2605_24714.stepState`, `Papers.arxiv_2605_24714.succState`,
  `Papers.arxiv_2605_24714.failState`: post-action AoI updates, one-step AoI evolution, and
  reachability preservation.
* `Papers.arxiv_2605_24714.stageCost`: one-step stage cost `g((α^m, α^b), u) = α^m + c_u`.
* `Papers.arxiv_2605_24714.sec51Params`, `Papers.arxiv_2605_24714.sec52Class1Params`,
  `Papers.arxiv_2605_24714.sec52Class2Params`: concrete intended-domain parameter witnesses.

## Source correspondence

* `Journal.tex` (`arXiv:2605.24714v1`):
  * Section 2.1: `ISACAction`, `ISACParams`, `IsOrderedISAC`.
  * Section 2.2: `postActionAoI`, `stepAoI`.
  * Section 2.3: `stageCost`.
  * Assumption 1:
    `IsAdmissibleGamma`.
  * Section 3.1: `IsReachableState`, `ReachableState`,
    `stepState`, `succState`, `failState`.
  * Section 5.1 & Section 5.2: `sec51Params`, `sec52Class1Params`, `sec52Class2Params`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_24714

/-! ### ISAC Operating Modes and System Parameters -/

/-- Operating modes available to the ISAC base station at each slot:
`sense` (`u = 0`), `comm` (`u = 1`), and `joint` (`u = 2`). -/
inductive ISACAction : Type
  | sense : ISACAction
  | comm : ISACAction
  | joint : ISACAction
  deriving DecidableEq, Repr

namespace ISACAction

/-- Finite enumeration of the three ISAC operating modes. -/
instance instFintype : Fintype ISACAction where
  elems := {.sense, .comm, .joint}
  complete := by rintro (_ | _ | _) <;> simp

/-- Nonemptiness of `ISACAction`. -/
instance instNonempty : Nonempty ISACAction := ⟨.sense⟩

/-- Discrete measurable space on `ISACAction`. -/
instance instMeasurableSpace : MeasurableSpace ISACAction := ⊤

/-- Singleton measurability on `ISACAction`. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass ISACAction :=
  ⟨fun _ ↦ trivial⟩

/-- Canonical `Fin 3` encoding (`sense ↦ 0`, `comm ↦ 1`, `joint ↦ 2`). -/
def toCode : ISACAction → Fin 3
  | .sense => 0
  | .comm => 1
  | .joint => 2

/-- Inverse `Fin 3` decoding (`0 ↦ sense`, `1 ↦ comm`, `2 ↦ joint`). -/
def ofCode : Fin 3 → ISACAction
  | ⟨0, _⟩ => .sense
  | ⟨1, _⟩ => .comm
  | ⟨2, _⟩ => .joint

@[simp, grind =]
theorem toCode_sense : toCode .sense = 0 := rfl

@[simp, grind =]
theorem toCode_comm : toCode .comm = 1 := rfl

@[simp, grind =]
theorem toCode_joint : toCode .joint = 2 := rfl

@[simp, grind =]
theorem ofCode_toCode (u : ISACAction) : ofCode (toCode u) = u := by
  cases u <;> rfl

@[simp, grind =]
theorem toCode_ofCode (i : Fin 3) : toCode (ofCode i) = i := by
  fin_cases i <;> rfl

/-- Equivalence between `ISACAction` and `Fin 3`. -/
def codeEquiv : ISACAction ≃ Fin 3 where
  toFun := toCode
  invFun := ofCode
  left_inv := ofCode_toCode
  right_inv := toCode_ofCode

end ISACAction

/-- Physical and economic parameters of a single process-monitor ISAC system:
action costs `(c₀, c₁, c₂)`, channel success probabilities `(lam₀, lam₁, lam₂)`,
and discount factor `γ`. -/
@[ext]
structure ISACParams : Type where
  /-- Operational cost `c₀` of pure sensing (`sense`). -/
  c₀ : ℝ
  /-- Operational cost `c₁` of pure communication (`comm`). -/
  c₁ : ℝ
  /-- Operational cost `c₂` of joint sensing and communication (`joint`). -/
  c₂ : ℝ
  /-- Success probability `lam₀` of pure sensing (`sense`). -/
  lam₀ : ℝ
  /-- Success probability `lam₁` of pure communication (`comm`). -/
  lam₁ : ℝ
  /-- Success probability `lam₂` of joint sensing and communication (`joint`). -/
  lam₂ : ℝ
  /-- Infinite-horizon discount factor `γ`. -/
  γ : ℝ

/-- Standing parameter ordering and regularity assumptions:
`0 ≤ c₀ ≤ c₁ ≤ c₂`, `0 < lam₂ ≤ lam₀ ≤ lam₁ < 1`, and `0 < γ < 1`. -/
def IsOrderedISAC (p : ISACParams) : Prop :=
  0 ≤ p.c₀ ∧ p.c₀ ≤ p.c₁ ∧ p.c₁ ≤ p.c₂ ∧
    0 < p.lam₂ ∧ p.lam₂ ≤ p.lam₀ ∧ p.lam₀ ≤ p.lam₁ ∧ p.lam₁ < 1 ∧
    0 < p.γ ∧ p.γ < 1

/-- Equational unfolding of `IsOrderedISAC`. -/
theorem isOrderedISAC_def (p : ISACParams) :
    IsOrderedISAC p ↔
      0 ≤ p.c₀ ∧ p.c₀ ≤ p.c₁ ∧ p.c₁ ≤ p.c₂ ∧
        0 < p.lam₂ ∧ p.lam₂ ≤ p.lam₀ ∧ p.lam₀ ≤ p.lam₁ ∧ p.lam₁ < 1 ∧
        0 < p.γ ∧ p.γ < 1 := Iff.rfl

namespace ISACParams

/-- Action operational cost `c_u` for `u ∈ {sense, comm, joint}`. -/
def actionCost (p : ISACParams) : ISACAction → ℝ
  | .sense => p.c₀
  | .comm => p.c₁
  | .joint => p.c₂

/-- Action success probability `lam_u` for `u ∈ {sense, comm, joint}`. -/
def actionProb (p : ISACParams) : ISACAction → ℝ
  | .sense => p.lam₀
  | .comm => p.lam₁
  | .joint => p.lam₂

@[simp, grind =]
theorem actionCost_sense (p : ISACParams) : p.actionCost .sense = p.c₀ := rfl

@[simp, grind =]
theorem actionCost_comm (p : ISACParams) : p.actionCost .comm = p.c₁ := rfl

@[simp, grind =]
theorem actionCost_joint (p : ISACParams) : p.actionCost .joint = p.c₂ := rfl

@[simp, grind =]
theorem actionProb_sense (p : ISACParams) : p.actionProb .sense = p.lam₀ := rfl

@[simp, grind =]
theorem actionProb_comm (p : ISACParams) : p.actionProb .comm = p.lam₁ := rfl

@[simp, grind =]
theorem actionProb_joint (p : ISACParams) : p.actionProb .joint = p.lam₂ := rfl

end ISACParams

namespace IsOrderedISAC

variable {p : ISACParams}

/-- Nonnegativity of `c₀`. -/
theorem c₀_nonneg (hp : IsOrderedISAC p) : 0 ≤ p.c₀ := hp.1

/-- Ordering `c₀ ≤ c₁`. -/
theorem c₀_le_c₁ (hp : IsOrderedISAC p) : p.c₀ ≤ p.c₁ := hp.2.1

/-- Ordering `c₁ ≤ c₂`. -/
theorem c₁_le_c₂ (hp : IsOrderedISAC p) : p.c₁ ≤ p.c₂ := hp.2.2.1

/-- Ordering `c₀ ≤ c₂`. -/
theorem c₀_le_c₂ (hp : IsOrderedISAC p) : p.c₀ ≤ p.c₂ := hp.c₀_le_c₁.trans hp.c₁_le_c₂

/-- Nonnegativity of `c₁`. -/
theorem c₁_nonneg (hp : IsOrderedISAC p) : 0 ≤ p.c₁ := hp.c₀_nonneg.trans hp.c₀_le_c₁

/-- Nonnegativity of `c₂`. -/
theorem c₂_nonneg (hp : IsOrderedISAC p) : 0 ≤ p.c₂ := hp.c₁_nonneg.trans hp.c₁_le_c₂

/-- Strict positivity of `lam₂`. -/
theorem lam₂_pos (hp : IsOrderedISAC p) : 0 < p.lam₂ := hp.2.2.2.1

/-- Ordering `lam₂ ≤ lam₀`. -/
theorem lam₂_le_lam₀ (hp : IsOrderedISAC p) : p.lam₂ ≤ p.lam₀ := hp.2.2.2.2.1

/-- Ordering `lam₀ ≤ lam₁`. -/
theorem lam₀_le_lam₁ (hp : IsOrderedISAC p) : p.lam₀ ≤ p.lam₁ := hp.2.2.2.2.2.1

/-- Ordering `lam₂ ≤ lam₁`. -/
theorem lam₂_le_lam₁ (hp : IsOrderedISAC p) : p.lam₂ ≤ p.lam₁ :=
  hp.lam₂_le_lam₀.trans hp.lam₀_le_lam₁

/-- Upper bound `lam₁ < 1`. -/
theorem lam₁_lt_one (hp : IsOrderedISAC p) : p.lam₁ < 1 := hp.2.2.2.2.2.2.1

/-- Strict positivity of `lam₀`. -/
theorem lam₀_pos (hp : IsOrderedISAC p) : 0 < p.lam₀ := hp.lam₂_pos.trans_le hp.lam₂_le_lam₀

/-- Strict positivity of `lam₁`. -/
theorem lam₁_pos (hp : IsOrderedISAC p) : 0 < p.lam₁ := hp.lam₀_pos.trans_le hp.lam₀_le_lam₁

/-- Upper bound `lam₀ < 1`. -/
theorem lam₀_lt_one (hp : IsOrderedISAC p) : p.lam₀ < 1 := hp.lam₀_le_lam₁.trans_lt hp.lam₁_lt_one

/-- Upper bound `lam₂ < 1`. -/
theorem lam₂_lt_one (hp : IsOrderedISAC p) : p.lam₂ < 1 := hp.lam₂_le_lam₁.trans_lt hp.lam₁_lt_one

/-- Strict positivity of `γ`. -/
theorem γ_pos (hp : IsOrderedISAC p) : 0 < p.γ := hp.2.2.2.2.2.2.2.1

/-- Upper bound `γ < 1`. -/
theorem γ_lt_one (hp : IsOrderedISAC p) : p.γ < 1 := hp.2.2.2.2.2.2.2.2

/-- Strict positivity of `1 - γ`. -/
theorem one_sub_γ_pos (hp : IsOrderedISAC p) : 0 < 1 - p.γ := sub_pos.mpr hp.γ_lt_one

/-- Nonnegativity of `p.actionCost u`. -/
theorem actionCost_nonneg (hp : IsOrderedISAC p) (u : ISACAction) : 0 ≤ p.actionCost u := by
  cases u
  · exact hp.c₀_nonneg
  · exact hp.c₁_nonneg
  · exact hp.c₂_nonneg

/-- Upper bound `p.actionCost u ≤ p.c₂`. -/
theorem actionCost_le_c₂ (hp : IsOrderedISAC p) (u : ISACAction) : p.actionCost u ≤ p.c₂ := by
  cases u
  · exact hp.c₀_le_c₂
  · exact hp.c₁_le_c₂
  · exact le_rfl

/-- Lower bound `p.c₀ ≤ p.actionCost u`. -/
theorem c₀_le_actionCost (hp : IsOrderedISAC p) (u : ISACAction) : p.c₀ ≤ p.actionCost u := by
  cases u
  · exact le_rfl
  · exact hp.c₀_le_c₁
  · exact hp.c₀_le_c₂

/-- Strict positivity of `p.actionProb u`. -/
theorem actionProb_pos (hp : IsOrderedISAC p) (u : ISACAction) : 0 < p.actionProb u := by
  cases u
  · exact hp.lam₀_pos
  · exact hp.lam₁_pos
  · exact hp.lam₂_pos

/-- Nonnegativity of `p.actionProb u`. -/
theorem actionProb_nonneg (hp : IsOrderedISAC p) (u : ISACAction) : 0 ≤ p.actionProb u :=
  (hp.actionProb_pos u).le

/-- Upper bound `p.actionProb u < 1`. -/
theorem actionProb_lt_one (hp : IsOrderedISAC p) (u : ISACAction) : p.actionProb u < 1 := by
  cases u
  · exact hp.lam₀_lt_one
  · exact hp.lam₁_lt_one
  · exact hp.lam₂_lt_one

/-- Upper bound `p.actionProb u ≤ 1`. -/
theorem actionProb_le_one (hp : IsOrderedISAC p) (u : ISACAction) : p.actionProb u ≤ 1 :=
  (hp.actionProb_lt_one u).le

/-- Nonnegativity of `1 - p.actionProb u`. -/
theorem one_sub_actionProb_nonneg (hp : IsOrderedISAC p) (u : ISACAction) :
    0 ≤ 1 - p.actionProb u :=
  sub_nonneg.mpr (hp.actionProb_le_one u)

/-- Ordering `p.actionProb u ≤ p.lam₁`. -/
theorem actionProb_le_lam₁ (hp : IsOrderedISAC p) (u : ISACAction) : p.actionProb u ≤ p.lam₁ := by
  cases u
  · exact hp.lam₀_le_lam₁
  · exact le_rfl
  · exact hp.lam₂_le_lam₁

/-- Ordering `p.lam₂ ≤ p.actionProb u`. -/
theorem lam₂_le_actionProb (hp : IsOrderedISAC p) (u : ISACAction) : p.lam₂ ≤ p.actionProb u := by
  cases u
  · exact hp.lam₂_le_lam₀
  · exact hp.lam₂_le_lam₁
  · exact le_rfl

end IsOrderedISAC

/-- Admissible discount-factor regime:
`γ ≤ lam₂ / (lam₀ * lam₁ + lam₂ * (1 - lam₁))`. -/
def IsAdmissibleGamma (p : ISACParams) : Prop :=
  p.γ ≤ p.lam₂ / (p.lam₀ * p.lam₁ + p.lam₂ * (1 - p.lam₁))

/-- Equational unfolding of `IsAdmissibleGamma`. -/
theorem isAdmissibleGamma_def (p : ISACParams) :
    IsAdmissibleGamma p ↔ p.γ ≤ p.lam₂ / (p.lam₀ * p.lam₁ + p.lam₂ * (1 - p.lam₁)) := Iff.rfl

/-- Under `IsOrderedISAC p`, `p.lam₀ * p.lam₁ + p.lam₂ * (1 - p.lam₁) > 0`. -/
theorem IsOrderedISAC.admissibleDenom_pos {p : ISACParams} (hp : IsOrderedISAC p) :
    0 < p.lam₀ * p.lam₁ + p.lam₂ * (1 - p.lam₁) := by
  have h1 : 0 < p.lam₀ * p.lam₁ := mul_pos hp.lam₀_pos hp.lam₁_pos
  have h2 : 0 ≤ p.lam₂ * (1 - p.lam₁) :=
    mul_nonneg hp.lam₂_pos.le (sub_nonneg.mpr hp.lam₁_lt_one.le)
  linarith

/-- Key algebraic inequality implied by `IsAdmissibleGamma p`:
`(p.lam₀ - p.lam₂) / (1 - p.γ) ≤ p.lam₀ / (1 - p.γ + p.γ * p.lam₁)`. -/
theorem IsAdmissibleGamma.div_le_div {p : ISACParams} (hp : IsOrderedISAC p)
    (hγ : IsAdmissibleGamma p) :
    (p.lam₀ - p.lam₂) / (1 - p.γ) ≤ p.lam₀ / (1 - p.γ + p.γ * p.lam₁) := by
  have hd1 : 0 < 1 - p.γ := hp.one_sub_γ_pos
  have hd2 : 0 < 1 - p.γ + p.γ * p.lam₁ :=
    add_pos hd1 (mul_pos hp.γ_pos hp.lam₁_pos)
  have hden : 0 < p.lam₀ * p.lam₁ + p.lam₂ * (1 - p.lam₁) := hp.admissibleDenom_pos
  have hmul : p.γ * (p.lam₀ * p.lam₁ + p.lam₂ * (1 - p.lam₁)) ≤ p.lam₂ :=
    (le_div_iff₀ hden).mp hγ
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-! ### Reachable Two-Dimensional AoI State Space and Dynamics -/

/-- Reachability predicate on `ℕ × ℕ`: `1 ≤ α^b ≤ α^m`. -/
def IsReachableState (s : ℕ × ℕ) : Prop :=
  1 ≤ s.2 ∧ s.2 ≤ s.1

/-- Equational unfolding of `IsReachableState`. -/
theorem isReachableState_def (s : ℕ × ℕ) :
    IsReachableState s ↔ 1 ≤ s.2 ∧ s.2 ≤ s.1 := Iff.rfl

/-- Reachable two-dimensional AoI state space `𝒮 = {(α^m, α^b) ∈ ℕ² : 1 ≤ α^b ≤ α^m}`. -/
abbrev ReachableState : Type := { s : ℕ × ℕ // IsReachableState s }

namespace ReachableState

/-- Monitor AoI `α^m`. -/
def αm (s : ReachableState) : ℕ := s.1.1

/-- Base station AoI `α^b`. -/
def αb (s : ReachableState) : ℕ := s.1.2

@[simp, grind =]
theorem αm_mk (s : ℕ × ℕ) (hs : IsReachableState s) :
    αm ⟨s, hs⟩ = s.1 := rfl

@[simp, grind =]
theorem αb_mk (s : ℕ × ℕ) (hs : IsReachableState s) :
    αb ⟨s, hs⟩ = s.2 := rfl

/-- Base station AoI satisfies `1 ≤ s.αb`. -/
theorem one_le_αb (s : ReachableState) : 1 ≤ s.αb := s.2.1

/-- Monitor AoI satisfies `s.αb ≤ s.αm`. -/
theorem αb_le_αm (s : ReachableState) : s.αb ≤ s.αm := s.2.2

/-- Monitor AoI satisfies `1 ≤ s.αm`. -/
theorem one_le_αm (s : ReachableState) : 1 ≤ s.αm := s.one_le_αb.trans s.αb_le_αm

/-- Construct a `ReachableState` from `(m, b)` with `1 ≤ b` and `b ≤ m`. -/
def mkState (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) : ReachableState :=
  ⟨(m, b), hb, hbm⟩

@[simp, grind =]
theorem αm_mkState (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    (mkState m b hb hbm).αm = m := rfl

@[simp, grind =]
theorem αb_mkState (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    (mkState m b hb hbm).αb = b := rfl

/-- Initial state `S₀ = (1, 1)`. -/
def init : ReachableState := mkState 1 1 le_rfl le_rfl

@[simp, grind =]
theorem αm_init : init.αm = 1 := rfl

@[simp, grind =]
theorem αb_init : init.αb = 1 := rfl

/-- Extensionality for `ReachableState` in terms of `αm` and `αb`. -/
@[ext]
theorem ext {s t : ReachableState} (hm : s.αm = t.αm) (hb : s.αb = t.αb) : s = t := by
  rcases s with ⟨⟨sm, sb⟩, hs⟩
  rcases t with ⟨⟨tm, tb⟩, ht⟩
  change sm = tm at hm
  change sb = tb at hb
  subst hm hb
  rfl

/-- Discrete measurable space on `ReachableState`. -/
instance instMeasurableSpace : MeasurableSpace ReachableState := ⊤

/-- Singleton measurability on `ReachableState`. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass ReachableState :=
  ⟨fun _ ↦ trivial⟩

/-- Countability of `ReachableState`. -/
instance instCountable : Countable ReachableState :=
  Subtype.countable

/-- Coordinatewise partial order on `ReachableState`: `s ≤ t ↔ s.αm ≤ t.αm ∧ s.αb ≤ t.αb`. -/
instance instPartialOrder : PartialOrder ReachableState where
  le s t := s.αm ≤ t.αm ∧ s.αb ≤ t.αb
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hst htu := ⟨hst.1.trans htu.1, hst.2.trans htu.2⟩
  le_antisymm _ _ hst hts := ext (le_antisymm hst.1 hts.1) (le_antisymm hst.2 hts.2)

/-- Coordinatewise characterization of `≤` on `ReachableState`. -/
theorem le_def {s t : ReachableState} : s ≤ t ↔ s.αm ≤ t.αm ∧ s.αb ≤ t.αb := Iff.rfl

end ReachableState

/-- Post-action AoI `(AoI^m_{k+}, AoI^b_{k+})` immediately after action `u` and channel outcome
`succ : Bool`, before the slot-end `+1` increment. -/
def postActionAoI (s : ℕ × ℕ) (u : ISACAction) (succ : Bool) : ℕ × ℕ :=
  if succ then
    match u with
    | .sense => (s.1, 0)
    | .comm => (s.2, s.2)
    | .joint => (s.2, 0)
  else
    s

/-- Equational unfolding of `postActionAoI`. -/
theorem postActionAoI_def (s : ℕ × ℕ) (u : ISACAction) (succ : Bool) :
    postActionAoI s u succ =
      if succ then
        match u with
        | .sense => (s.1, 0)
        | .comm => (s.2, s.2)
        | .joint => (s.2, 0)
      else
        s := rfl

@[simp, grind =]
theorem postActionAoI_sense_true (s : ℕ × ℕ) :
    postActionAoI s .sense true = (s.1, 0) := rfl

@[simp, grind =]
theorem postActionAoI_comm_true (s : ℕ × ℕ) :
    postActionAoI s .comm true = (s.2, s.2) := rfl

@[simp, grind =]
theorem postActionAoI_joint_true (s : ℕ × ℕ) :
    postActionAoI s .joint true = (s.2, 0) := rfl

@[simp, grind =]
theorem postActionAoI_false (s : ℕ × ℕ) (u : ISACAction) :
    postActionAoI s u false = s := rfl

/-- One-step AoI evolution `(α^m_{k+1}, α^b_{k+1}) = (AoI^m_{k+} + 1, AoI^b_{k+} + 1)`. -/
def stepAoI (s : ℕ × ℕ) (u : ISACAction) (succ : Bool) : ℕ × ℕ :=
  let p := postActionAoI s u succ
  (p.1 + 1, p.2 + 1)

/-- Equational unfolding of `stepAoI`. -/
theorem stepAoI_def (s : ℕ × ℕ) (u : ISACAction) (succ : Bool) :
    stepAoI s u succ = ((postActionAoI s u succ).1 + 1, (postActionAoI s u succ).2 + 1) := rfl

@[simp, grind =]
theorem stepAoI_sense_true (s : ℕ × ℕ) :
    stepAoI s .sense true = (s.1 + 1, 1) := rfl

@[simp, grind =]
theorem stepAoI_comm_true (s : ℕ × ℕ) :
    stepAoI s .comm true = (s.2 + 1, s.2 + 1) := rfl

@[simp, grind =]
theorem stepAoI_joint_true (s : ℕ × ℕ) :
    stepAoI s .joint true = (s.2 + 1, 1) := rfl

@[simp, grind =]
theorem stepAoI_false (s : ℕ × ℕ) (u : ISACAction) :
    stepAoI s u false = (s.1 + 1, s.2 + 1) := rfl

/-- Forward invariance of `IsReachableState` under `stepAoI`. -/
theorem isReachableState_stepAoI {s : ℕ × ℕ} (hs : IsReachableState s) (u : ISACAction)
    (succ : Bool) : IsReachableState (stepAoI s u succ) := by
  rcases hs with ⟨hb, hbm⟩
  cases succ
  · simp only [stepAoI_false, isReachableState_def]
    omega
  · cases u <;> simp only [stepAoI_sense_true, stepAoI_comm_true, stepAoI_joint_true,
      isReachableState_def] <;> omega

/-- One-step transition on `ReachableState` under action `u` and outcome `succ`. -/
def stepState (s : ReachableState) (u : ISACAction) (succ : Bool) : ReachableState :=
  ⟨stepAoI s.1 u succ, isReachableState_stepAoI s.2 u succ⟩

/-- Equational unfolding of `stepState`. -/
theorem stepState_def (s : ReachableState) (u : ISACAction) (succ : Bool) :
    stepState s u succ = ⟨stepAoI s.1 u succ, isReachableState_stepAoI s.2 u succ⟩ := rfl

@[simp, grind =]
theorem αm_stepState (s : ReachableState) (u : ISACAction) (succ : Bool) :
    (stepState s u succ).αm = (stepAoI s.1 u succ).1 := rfl

@[simp, grind =]
theorem αb_stepState (s : ReachableState) (u : ISACAction) (succ : Bool) :
    (stepState s u succ).αb = (stepAoI s.1 u succ).2 := rfl

/-- Arrival state `s'_u` upon successful execution of action `u` from `s`. -/
def succState (s : ReachableState) (u : ISACAction) : ReachableState :=
  stepState s u true

/-- Arrival state `s^{+1} = (α^m + 1, α^b + 1)` upon failure of any action from `s`. -/
def failState (s : ReachableState) : ReachableState :=
  stepState s .sense false

@[simp, grind =]
theorem stepState_true (s : ReachableState) (u : ISACAction) :
    stepState s u true = succState s u := rfl

@[simp, grind =]
theorem stepState_false (s : ReachableState) (u : ISACAction) :
    stepState s u false = failState s := by
  ext <;> rfl

@[simp, grind =]
theorem αm_succState_sense (s : ReachableState) :
    (succState s .sense).αm = s.αm + 1 := rfl

@[simp, grind =]
theorem αb_succState_sense (s : ReachableState) :
    (succState s .sense).αb = 1 := rfl

@[simp, grind =]
theorem αm_succState_comm (s : ReachableState) :
    (succState s .comm).αm = s.αb + 1 := rfl

@[simp, grind =]
theorem αb_succState_comm (s : ReachableState) :
    (succState s .comm).αb = s.αb + 1 := rfl

@[simp, grind =]
theorem αm_succState_joint (s : ReachableState) :
    (succState s .joint).αm = s.αb + 1 := rfl

@[simp, grind =]
theorem αb_succState_joint (s : ReachableState) :
    (succState s .joint).αb = 1 := rfl

@[simp, grind =]
theorem αm_failState (s : ReachableState) :
    (failState s).αm = s.αm + 1 := rfl

@[simp, grind =]
theorem αb_failState (s : ReachableState) :
    (failState s).αb = s.αb + 1 := rfl

/-- Monotonicity of `stepState s u succ` in `s` for fixed `u` and `succ`. -/
theorem stepState_mono {s t : ReachableState} (hst : s ≤ t) (u : ISACAction) (succ : Bool) :
    stepState s u succ ≤ stepState t u succ := by
  rw [ReachableState.le_def] at hst ⊢
  rcases hst with ⟨hm, hb⟩
  cases succ
  · exact ⟨by simp [hm], by simp [hb]⟩
  · cases u
    · exact ⟨by simp [hm], by simp⟩
    · exact ⟨by simp [hb], by simp [hb]⟩
    · exact ⟨by simp [hb], by simp⟩

/-- Successful execution yields a coordinatewise smaller state than failure: `s'_u ≤ s^{+1}`. -/
theorem succState_le_failState (s : ReachableState) (u : ISACAction) :
    succState s u ≤ failState s := by
  rw [ReachableState.le_def]
  cases u
  · exact ⟨le_rfl, Nat.le_add_left 1 s.αb⟩
  · exact ⟨Nat.add_le_add_right s.αb_le_αm 1, le_rfl⟩
  · exact ⟨Nat.add_le_add_right s.αb_le_αm 1, Nat.le_add_left 1 s.αb⟩

/-- Monotonicity of `succState s u` in `s`. -/
theorem succState_mono {s t : ReachableState} (hst : s ≤ t) (u : ISACAction) :
    succState s u ≤ succState t u :=
  stepState_mono hst u true

/-- Monotonicity of `failState s` in `s`. -/
theorem failState_mono {s t : ReachableState} (hst : s ≤ t) :
    failState s ≤ failState t :=
  stepState_mono hst .sense false

/-! ### Stage Cost -/

/-- One-step stage cost `g((α^m, α^b), u) = α^m + c_u`. -/
def stageCost (p : ISACParams) (s : ReachableState) (u : ISACAction) : ℝ :=
  (s.αm : ℝ) + p.actionCost u

/-- Equational unfolding of `stageCost`. -/
theorem stageCost_def (p : ISACParams) (s : ReachableState) (u : ISACAction) :
    stageCost p s u = (s.αm : ℝ) + p.actionCost u := rfl

@[simp, grind =]
theorem stageCost_apply (p : ISACParams) (s : ReachableState) (u : ISACAction) :
    stageCost p s u = (s.αm : ℝ) + p.actionCost u := rfl

/-- Nonnegativity of `stageCost` under `IsOrderedISAC p`. -/
theorem stageCost_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState)
    (u : ISACAction) : 0 ≤ stageCost p s u :=
  add_nonneg (Nat.cast_nonneg _) (hp.actionCost_nonneg u)

/-- Upper bound `stageCost p s u ≤ s.αm + p.c₂`. -/
theorem stageCost_le {p : ISACParams} (hp : IsOrderedISAC p) (s : ReachableState)
    (u : ISACAction) : stageCost p s u ≤ (s.αm : ℝ) + p.c₂ := by
  rw [stageCost_apply]
  exact add_le_add le_rfl (hp.actionCost_le_c₂ u)

/-- Monotonicity of `stageCost p s u` in `s` for fixed `u`. -/
theorem stageCost_mono (p : ISACParams) {s t : ReachableState} (hst : s ≤ t) (u : ISACAction) :
    stageCost p s u ≤ stageCost p t u := by
  rw [stageCost_apply, stageCost_apply]
  exact add_le_add (Nat.cast_le.mpr hst.1) le_rfl

/-! ### Intended-Domain Numerical Witnesses (Section 5) -/

/-- Parameter tuple from the single-source numerical study (`A = 50`, `γ = 0.85`,
`lam₀ = 0.75`, `lam₁ = 0.95`, `lam₂ = 0.65`, `c₀ = 5`, `c₁ = 5.5`, `c₂ = 6`). -/
noncomputable def sec51Params : ISACParams where
  c₀ := 5
  c₁ := 11 / 2
  c₂ := 6
  lam₀ := 3 / 4
  lam₁ := 19 / 20
  lam₂ := 13 / 20
  γ := 17 / 20

/-- The Section 5.1 numerical instance satisfies `IsOrderedISAC`. -/
theorem isOrderedISAC_sec51Params : IsOrderedISAC sec51Params := by
  rw [isOrderedISAC_def]
  norm_num [sec51Params]

/-- The Section 5.1 numerical instance satisfies `IsAdmissibleGamma`
(`17 / 20 ≤ 130 / 149`). -/
theorem isAdmissibleGamma_sec51Params : IsAdmissibleGamma sec51Params := by
  rw [isAdmissibleGamma_def]
  norm_num [sec51Params]

/-- Class 1 parameter tuple from the multi-source numerical study
(`lam₀ = 0.95`, `lam₁ = 0.98`, `lam₂ = 0.90`, `c₀ = c₁ = c₂ = 7`, `γ = 0.5`). -/
noncomputable def sec52Class1Params : ISACParams where
  c₀ := 7
  c₁ := 7
  c₂ := 7
  lam₀ := 19 / 20
  lam₁ := 49 / 50
  lam₂ := 9 / 10
  γ := 1 / 2

/-- Class 2 parameter tuple from the multi-source numerical study
(`lam₀ = 0.60`, `lam₁ = 0.80`, `lam₂ = 0.55`, `c₀ = c₁ = c₂ = 5`, `γ = 0.5`). -/
noncomputable def sec52Class2Params : ISACParams where
  c₀ := 5
  c₁ := 5
  c₂ := 5
  lam₀ := 3 / 5
  lam₁ := 4 / 5
  lam₂ := 11 / 20
  γ := 1 / 2

/-- Both Section 5.2 parameter classes satisfy `IsOrderedISAC`. -/
theorem isOrderedISAC_sec52Classes :
    IsOrderedISAC sec52Class1Params ∧ IsOrderedISAC sec52Class2Params := by
  rw [isOrderedISAC_def, isOrderedISAC_def]
  constructor <;> norm_num [sec52Class1Params, sec52Class2Params]

end Papers.arxiv_2605_24714
