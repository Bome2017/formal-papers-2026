module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.Games
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounded-Depth Width Games (Section 4)

This module formalizes Section 4 of `lipics-itcs-2026-81`:
* `(w, h)`-winning strategies (`IsWinningStrategy`) and `Theorem 20`: every CNF formula not
  admitting a Resolution refutation of width `≤ w` and depth `≤ h` has a `(w, h)`-winning strategy.
* `Proposition 21`: extracting a uniform Adversary strategy from a `(w, h)`-winning strategy.
* `Definition 22`: game distance `Δ_{A, Step}` (`GameReachable`, `gameDistance`) with triangle
  inequality and step-monotonicity.
* `Proposition 23`: bounding distance in the parity-lifted game `(φ ∘ ⊕_k, ℬ^{⊕_k})`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

/-! ### `(w, h)`-Winning Strategies and Theorem 20 -/

section WinningStrategy

variable {V : Type*}

/-- A set `ℋ` of pairs `(ρ, i)` is a **`(w, h)`-winning strategy** for CNF formula `φ`. -/
structure IsWinningStrategy [Fintype V] [DecidableEq V] (φ : CNF V) (w h : ℕ)
    (ℋ : Set ((V → Option Bool) × ℕ)) : Prop where
  empty_mem : (emptyAssign, 0) ∈ ℋ
  bound_and_valid : ∀ ⦃ρ i⦄, (ρ, i) ∈ ℋ →
    assignCard ρ ≤ w ∧ i ≤ h ∧ ∀ c ∈ φ, ¬ Clause.FalsifiedBy ρ c
  closed : ∀ ⦃ρ ρ' i⦄, (ρ, i) ∈ ℋ → SubAssign ρ' ρ → (ρ', i) ∈ ℋ
  extend : ∀ ⦃ρ i⦄, (ρ, i) ∈ ℋ → assignCard ρ < w → i < h →
    ∀ x : V, ρ x = none → ∃ b : Bool, (Function.update ρ x (some b), i + 1) ∈ ℋ

private theorem clause_width_le_assignCard_of_falsifiedBy [Fintype V] [DecidableEq V]
    {ρ : V → Option Bool} {c : Clause V} (hf : Clause.FalsifiedBy ρ c) :
    c.width ≤ assignCard ρ := by
  have hinj : Function.Injective (fun l : { l // l ∈ c.toFinset } => l.1.1) := by
    intro ⟨⟨v₁, b₁⟩, h₁⟩ ⟨⟨v₂, b₂⟩, h₂⟩ heq
    dsimp only at heq
    subst heq
    have hf₁ := hf (v₁, b₁) (List.mem_toFinset.1 h₁)
    have hf₂ := hf (v₁, b₂) (List.mem_toFinset.1 h₂)
    rw [hf₁] at hf₂
    have hbeq : b₁ = b₂ := by
      have := Option.some.inj hf₂
      cases b₁ <;> cases b₂ <;> simp_all
    subst hbeq
    rfl
  have himg : (c.toFinset.attach.image fun l => l.1.1) ⊆ assignDom ρ := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hv
    rcases hv with ⟨⟨v', b⟩, hmem, rfl⟩
    have hfv := hf (v', b) (List.mem_toFinset.1 hmem)
    rw [mem_assignDom_iff, hfv]
    rfl
  calc c.width = c.toFinset.card := rfl
    _ = c.toFinset.attach.card := (Finset.card_attach).symm
    _ = (c.toFinset.attach.image fun l => l.1.1).card := by
        rw [Finset.card_image_of_injective _ hinj]
    _ ≤ (assignDom ρ).card := Finset.card_le_card himg
    _ = assignCard ρ := rfl

private theorem resProof_width_le_of_nil [DecidableEq V] {φ : CNF V} {w h : ℕ}
    (hnil : [] ∈ φ) : ResProof.RefutableInWidthDepth φ w h := by
  let p : ResProof φ := ⟨1, fun _ => [], fun _ => none, fun _ => hnil⟩
  refine ⟨p, ⟨Nat.zero_lt_one, rfl⟩, ?_, ?_⟩
  · rw [ResProof.width_le_iff]
    intro _
    exact Nat.zero_le w
  · rw [p.depth_eq_nodeDepth Nat.zero_lt_one]
    change p.nodeDepth (0 : Fin p.size).1 ≤ h
    rw [p.nodeDepth_axiom rfl]
    exact Nat.zero_le h

private noncomputable def oneStepWidthCNF [DecidableEq V] (φ : CNF V) (w : ℕ) : CNF V :=
  φ.filter (fun c => decide (c.width ≤ w)) ++
    φ.flatMap fun c₁ => φ.flatMap fun c₂ => c₁.filterMap fun l =>
      if l.2 = true ∧ (l.1, false) ∈ c₂ ∧ c₁.width ≤ w ∧ c₂.width ≤ w ∧
          (c₁.resolvent c₂ l.1).width ≤ w
      then some (c₁.resolvent c₂ l.1) else none

private theorem mem_oneStepWidthCNF_of_mem [DecidableEq V] {φ : CNF V} {w : ℕ}
    {c : Clause V} (hc : c ∈ φ) (hw : c.width ≤ w) :
    c ∈ oneStepWidthCNF φ w := by
  refine List.mem_append_left _ (List.mem_filter.2 ⟨hc, decide_eq_true hw⟩)

private theorem mem_oneStepWidthCNF_of_resolvent [DecidableEq V] {φ : CNF V} {w : ℕ}
    {c₁ c₂ : Clause V} {v : V} (h₁ : c₁ ∈ φ) (h₂ : c₂ ∈ φ)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
    (hw₁ : c₁.width ≤ w) (hw₂ : c₂.width ≤ w) (hwr : (c₁.resolvent c₂ v).width ≤ w) :
    c₁.resolvent c₂ v ∈ oneStepWidthCNF φ w := by
  refine List.mem_append_right _
    (List.mem_flatMap.2 ⟨c₁, h₁, List.mem_flatMap.2 ⟨c₂, h₂, ?_⟩⟩)
  refine List.mem_filterMap.2 ⟨(v, true), hv₁, ?_⟩
  simp only [hv₂, hw₁, hw₂, hwr, and_self, ↓reduceIte]

private theorem falsifiedBy_update_resolve [Fintype V] [DecidableEq V] {φ : CNF V} {w : ℕ}
    {ρ : V → Option Bool} (hcard : assignCard ρ < w)
    (hvalid : ∀ c ∈ oneStepWidthCNF φ w, ¬ Clause.FalsifiedBy ρ c)
    {x : V} (hx : ρ x = none) :
    (∀ c ∈ φ, ¬ Clause.FalsifiedBy (Function.update ρ x (some false)) c) ∨
    (∀ c ∈ φ, ¬ Clause.FalsifiedBy (Function.update ρ x (some true)) c) := by
  by_contra hboth
  simp only [not_or, not_forall, Classical.not_not] at hboth
  rcases hboth with ⟨⟨c₀, hc₀, hf₀⟩, ⟨c₁, hc₁, hf₁⟩⟩
  have hcard₀ : assignCard (Function.update ρ x (some false)) ≤ w := by
    rw [assignCard_update_none hx false]; omega
  have hcard₁ : assignCard (Function.update ρ x (some true)) ≤ w := by
    rw [assignCard_update_none hx true]; omega
  have hw₀ : c₀.width ≤ w := (clause_width_le_assignCard_of_falsifiedBy hf₀).trans hcard₀
  have hw₁ : c₁.width ≤ w := (clause_width_le_assignCard_of_falsifiedBy hf₁).trans hcard₁
  have hnf₀ : ¬ Clause.FalsifiedBy ρ c₀ := hvalid c₀ (mem_oneStepWidthCNF_of_mem hc₀ hw₀)
  have hnf₁ : ¬ Clause.FalsifiedBy ρ c₁ := hvalid c₁ (mem_oneStepWidthCNF_of_mem hc₁ hw₁)
  have hx₀ : (x, true) ∈ c₀ := by
    simp only [Clause.FalsifiedBy, not_forall] at hnf₀
    obtain ⟨⟨y, b⟩, hyb, hne⟩ := hnf₀
    by_cases hyx : y = x
    · subst hyx
      have hupd := hf₀ (y, b) hyb
      simp only [Function.update_self, Option.some.injEq] at hupd
      have hb : b = true := by cases b <;> simp at hupd; rfl
      subst hb; exact hyb
    · have hupd := hf₀ (y, b) hyb
      rw [Function.update_of_ne hyx] at hupd
      exact absurd hupd hne
  have hx₁ : (x, false) ∈ c₁ := by
    simp only [Clause.FalsifiedBy, not_forall] at hnf₁
    obtain ⟨⟨y, b⟩, hyb, hne⟩ := hnf₁
    by_cases hyx : y = x
    · subst hyx
      have hupd := hf₁ (y, b) hyb
      simp only [Function.update_self, Option.some.injEq] at hupd
      have hb : b = false := by cases b <;> simp at hupd; rfl
      subst hb; exact hyb
    · have hupd := hf₁ (y, b) hyb
      rw [Function.update_of_ne hyx] at hupd
      exact absurd hupd hne
  have hfal_res : Clause.FalsifiedBy ρ (c₀.resolvent c₁ x) := by
    intro ⟨y, b⟩ hyb
    rw [Clause.resolvent, List.mem_append, List.mem_filter, List.mem_filter] at hyb
    rcases hyb with ⟨hy₀, hne₀⟩ | ⟨hy₁, hne₁⟩
    · by_cases hyx : y = x
      · subst hyx
        have hupd := hf₀ (y, b) hy₀
        simp only [Function.update_self, Option.some.injEq] at hupd
        have hb : b = true := by cases b <;> simp at hupd; rfl
        subst hb
        simp at hne₀
      · have hupd := hf₀ (y, b) hy₀
        rwa [Function.update_of_ne hyx] at hupd
    · by_cases hyx : y = x
      · subst hyx
        have hupd := hf₁ (y, b) hy₁
        simp only [Function.update_self, Option.some.injEq] at hupd
        have hb : b = false := by cases b <;> simp at hupd; rfl
        subst hb
        simp at hne₁
      · have hupd := hf₁ (y, b) hy₁
        rwa [Function.update_of_ne hyx] at hupd
  have hwr : (c₀.resolvent c₁ x).width ≤ w :=
    (clause_width_le_assignCard_of_falsifiedBy hfal_res).trans (Nat.le_of_lt hcard)
  exact hvalid (c₀.resolvent c₁ x)
    (mem_oneStepWidthCNF_of_resolvent hc₀ hc₁ hx₀ hx₁ hw₀ hw₁ hwr) hfal_res

private noncomputable def expandAxiomData [DecidableEq V] {φ : CNF V} {w : ℕ}
    (c : Clause V) (hc : c ∈ oneStepWidthCNF φ w) (hnot : c ∉ φ) :
    { data : Clause V × Clause V × V //
      data.1 ∈ φ ∧ data.2.1 ∈ φ ∧ (data.2.2, true) ∈ data.1 ∧ (data.2.2, false) ∈ data.2.1 ∧
      data.1.width ≤ w ∧ data.2.1.width ≤ w ∧ c = data.1.resolvent data.2.1 data.2.2 } :=
  Classical.indefiniteDescription _ (by
    simp only [oneStepWidthCNF, List.mem_append, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap, List.mem_filterMap] at hc
    rcases hc with ⟨hφ, _⟩ | ⟨c₁, hc₁, c₂, hc₂, l, hl, hif⟩
    · exact absurd hφ hnot
    · split_ifs at hif with hcond
      rcases l with ⟨v, b⟩
      dsimp at hcond
      obtain ⟨rfl, hv2, hw1, hw2, _⟩ := hcond
      exact ⟨(c₁, c₂, v), hc₁, hc₂, hl, hv2, hw1, hw2, (Option.some.inj hif).symm⟩)

private theorem oneStepWidthCNF_eliminable [DecidableEq V] {φ : CNF V} {w h : ℕ}
    (href : ResProof.RefutableInWidthDepth (oneStepWidthCNF φ w) w h) :
    ResProof.RefutableInWidthDepth φ w (h + 1) := by
  classical
  rcases href with ⟨q, ⟨hq_pos, hq_nil⟩, hq_w, hq_d⟩
  have hax0 : ∃ c ∈ φ, c.width ≤ w := by
    have hpar0 : q.parents ⟨0, hq_pos⟩ = none := by
      cases hp : q.parents ⟨0, hq_pos⟩ with
      | none => rfl
      | some trip =>
        rcases trip with ⟨i₁, _, _⟩
        have hv := q.valid ⟨0, hq_pos⟩
        rw [hp] at hv
        exact absurd hv.1 (Nat.not_lt_zero _)
    have hv0 := q.valid ⟨0, hq_pos⟩
    rw [hpar0] at hv0
    simp only [oneStepWidthCNF, List.mem_append, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap, List.mem_filterMap] at hv0
    rcases hv0 with ⟨hc, hw⟩ | ⟨c₁, hc₁, _, _, _, _, hif⟩
    · exact ⟨q.clause ⟨0, hq_pos⟩, hc, hw⟩
    · split_ifs at hif with hcond
      exact ⟨c₁, hc₁, hcond.2.2.1⟩
  let ax0 := Classical.choose hax0
  have hax0_mem : ax0 ∈ φ := (Classical.choose_spec hax0).1
  have hax0_w : ax0.width ≤ w := (Classical.choose_spec hax0).2
  let slotClause : Fin (3 * q.size) → Clause V := fun i =>
    let j : Fin q.size := ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    let r := i.1 % 3
    if r < 2 then
      match q.parents j with
      | none =>
        if h : q.clause j ∈ oneStepWidthCNF φ w ∧ q.clause j ∉ φ then
          if r = 0 then (expandAxiomData (q.clause j) h.1 h.2).1.1
          else (expandAxiomData (q.clause j) h.1 h.2).1.2.1
        else ax0
      | some _ => ax0
    else q.clause j
  let slotParents : Fin (3 * q.size) → Option (Fin (3 * q.size) × Fin (3 * q.size) × V) := fun i =>
    let j : Fin q.size := ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    if i.1 % 3 < 2 then none
    else
      match q.parents j with
      | none =>
        if h : q.clause j ∈ oneStepWidthCNF φ w ∧ q.clause j ∉ φ then
          some (⟨3 * j.1, by omega⟩, ⟨3 * j.1 + 1, by omega⟩,
            (expandAxiomData (q.clause j) h.1 h.2).1.2.2)
        else none
      | some (i₁, i₂, v) =>
        some (⟨3 * i₁.1 + 2, by omega⟩, ⟨3 * i₂.1 + 2, by omega⟩, v)
  have hslot_lt2 : ∀ (i : Fin (3 * q.size)), i.1 % 3 < 2 →
      slotParents i = none ∧ (slotClause i ∈ φ ∧ (slotClause i).width ≤ w) := by
    intro i hr
    dsimp only [slotParents, slotClause]
    simp only [hr, ↓reduceIte, true_and]
    cases q.parents ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ with
    | some _ => exact ⟨hax0_mem, hax0_w⟩
    | none =>
      dsimp only
      by_cases hex : q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∈ oneStepWidthCNF φ w ∧
          q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∉ φ
      · rw [dite_eq_left hex]
        have hd := (expandAxiomData _ hex.1 hex.2).2
        by_cases hr0 : i.1 % 3 = 0
        · simp only [hr0, ↓reduceIte]; exact ⟨hd.1, hd.2.2.2.2.1⟩
        · simp only [hr0, ↓reduceIte]; exact ⟨hd.2.1, hd.2.2.2.2.2.1⟩
      · rw [dite_eq_right hex]
        exact ⟨hax0_mem, hax0_w⟩
  have hslot_ge2 : ∀ (i : Fin (3 * q.size)), ¬ i.1 % 3 < 2 →
      slotClause i = q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ := by
    intro i hr
    dsimp only [slotClause]
    simp only [hr, ↓reduceIte]
  let p : ResProof φ :=
    { size := 3 * q.size
      clause := slotClause
      parents := slotParents
      valid := fun i => by
        by_cases hr : i.1 % 3 < 2
        · obtain ⟨hsp, hmem_w⟩ := hslot_lt2 i hr
          rw [hsp]
          exact hmem_w.1
        · have hr2 : i.1 % 3 = 2 := by omega
          have hcl := hslot_ge2 i hr
          dsimp only [slotParents]
          simp only [hr, ↓reduceIte]
          cases hpar : q.parents ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ with
          | none =>
            dsimp only
            have hvj :
                q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∈ oneStepWidthCNF φ w := by
              have hv := q.valid ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩; rwa [hpar] at hv
            by_cases hmem : q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∈ φ
            · have hex :
                  ¬ (q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∈ oneStepWidthCNF φ w ∧
                    q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∉ φ) := fun h => h.2 hmem
              rw [dite_eq_right hex]
              dsimp only
              rw [hcl]
              exact hmem
            · have hex :
                  q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∈ oneStepWidthCNF φ w ∧
                    q.clause ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∉ φ := ⟨hvj, hmem⟩
              rw [dite_eq_left hex]
              dsimp only
              let d := expandAxiomData _ hvj hmem
              have hd := d.2
              have hdiv0 : (3 * (i.1 / 3)) / 3 = i.1 / 3 := by omega
              have hmod0 : (3 * (i.1 / 3)) % 3 = 0 := by omega
              have hdiv1 : (3 * (i.1 / 3) + 1) / 3 = i.1 / 3 := by omega
              have hmod1 : (3 * (i.1 / 3) + 1) % 3 = 1 := by omega
              have hcl0 : slotClause ⟨3 * (i.1 / 3), by omega⟩ = d.1.1 := by
                dsimp only [slotClause]
                simp only [show (3 * (i.1 / 3)) % 3 < 2 by omega, ↓reduceIte]
                have hdiv0_fin : (⟨(3 * (i.1 / 3)) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ :
                    Fin q.size) = ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ := Fin.ext hdiv0
                simp only [hdiv0_fin, hpar]
                rw [dite_eq_left hex, ite_eq_left hmod0]
                have hexp : ∀ (j₁ : Fin q.size), j₁ = ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ →
                    ∀ h₁ n₁, (expandAxiomData (φ := φ) (w :=
                      w) (q.clause j₁) h₁ n₁).1.1 = d.1.1 := by
                  rintro _ rfl _ _; rfl
                exact hexp _ hdiv0_fin _ _
              have hcl1 : slotClause ⟨3 * (i.1 / 3) + 1, by omega⟩ = d.1.2.1 := by
                dsimp only [slotClause]
                simp only [show (3 * (i.1 / 3) + 1) % 3 < 2 by omega, ↓reduceIte]
                have hdiv1_fin : (⟨(3 * (i.1 / 3) + 1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ :
                    Fin q.size) = ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ := Fin.ext hdiv1
                simp only [hdiv1_fin, hpar]
                rw [dite_eq_left hex, ite_eq_right (by rw [hmod1]; decide)]
                have hexp : ∀ (j₁ : Fin q.size), j₁ = ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ →
                    ∀ h₁ n₁, (expandAxiomData (φ := φ) (w :=
                      w) (q.clause j₁) h₁ n₁).1.2.1 = d.1.2.1 := by
                  rintro _ rfl _ _; rfl
                exact hexp _ hdiv1_fin _ _
              refine ⟨by omega, by omega, ?_, ?_, ?_⟩
              · rw [hcl0]; exact hd.2.2.1
              · rw [hcl1]; exact hd.2.2.2.1
              · rw [hcl, hcl0, hcl1]; exact hd.2.2.2.2.2.2
          | some trip =>
            rcases trip with ⟨i₁, i₂, v⟩
            dsimp only
            have hv := q.valid ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
            rw [hpar] at hv
            dsimp only at hv
            have hcl1 : slotClause ⟨3 * i₁.1 + 2, by omega⟩ = q.clause i₁ := by
              rw [hslot_ge2 _ (by dsimp only; omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            have hcl2 : slotClause ⟨3 * i₂.1 + 2, by omega⟩ = q.clause i₂ := by
              rw [hslot_ge2 _ (by dsimp only; omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            refine ⟨by omega, by omega, ?_, ?_, ?_⟩
            · rw [hcl1]; exact hv.2.2.1
            · rw [hcl2]; exact hv.2.2.2.1
            · rw [hcl, hcl1, hcl2]; exact hv.2.2.2.2 }
  have hp_w : p.width ≤ w := by
    rw [ResProof.width_le_iff]
    intro i
    by_cases hr : i.1 % 3 < 2
    · exact (hslot_lt2 i hr).2.2
    · change (slotClause i).width ≤ w
      rw [hslot_ge2 i hr]
      exact le_trans (q.clause_width_le_width _) hq_w
  have hnd : ∀ j : ℕ, ∀ hj : j < q.size, p.nodeDepth (3 * j + 2) ≤ q.nodeDepth j + 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hdivj : (3 * j + 2) / 3 = j := by omega
      let idx : Fin p.size := ⟨3 * j + 2, by change 3 * j + 2 < 3 * q.size; omega⟩
      have hfin : (⟨(3 * j + 2) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin q.size) = ⟨j, hj⟩ :=
        Fin.ext hdivj
      cases hpar : q.parents ⟨j, hj⟩ with
      | none =>
        rw [q.nodeDepth_axiom hpar]
        by_cases hmem : q.clause ⟨j, hj⟩ ∈ φ
        · have hp_par : p.parents idx = none := by
            change slotParents ⟨3 * j + 2, _⟩ = none
            dsimp only [slotParents]
            have hex : ¬ (q.clause ⟨j, hj⟩ ∈ oneStepWidthCNF φ w ∧ q.clause ⟨j, hj⟩ ∉ φ) :=
              fun h => h.2 hmem
            simp only [show ¬ (3 * j + 2) % 3 < 2 by omega, ↓reduceIte, hfin, hpar]
            exact dite_eq_right hex
          rw [p.nodeDepth_axiom hp_par]; omega
        · have hidx0_lt : 3 * j < p.size := by change 3 * j < 3 * q.size; omega
          have hidx1_lt : 3 * j + 1 < p.size := by change 3 * j + 1 < 3 * q.size; omega
          have h30 : 3 * j < 3 * q.size := by omega
          have h31 : 3 * j + 1 < 3 * q.size := by omega
          have hp_par0 : p.parents ⟨3 * j, hidx0_lt⟩ = none :=
            (hslot_lt2 ⟨3 * j, h30⟩ (by dsimp only; omega)).1
          have hp_par1 : p.parents ⟨3 * j + 1, hidx1_lt⟩ = none :=
            (hslot_lt2 ⟨3 * j + 1, h31⟩ (by dsimp only; omega)).1
          have hvj : q.clause ⟨j, hj⟩ ∈ oneStepWidthCNF φ w := by
            have hv := q.valid ⟨j, hj⟩; rwa [hpar] at hv
          let d := expandAxiomData (q.clause ⟨j, hj⟩) hvj hmem
          have hex : q.clause ⟨j, hj⟩ ∈ oneStepWidthCNF φ w ∧ q.clause ⟨j, hj⟩ ∉ φ := ⟨hvj, hmem⟩
          have hp_par2 : p.parents idx =
              some (⟨3 * j, hidx0_lt⟩, ⟨3 * j + 1, hidx1_lt⟩, d.1.2.2) := by
            change slotParents ⟨3 * j + 2, _⟩ = _
            dsimp only [slotParents]
            simp only [show ¬ (3 * j + 2) % 3 < 2 by omega, ↓reduceIte, hfin, hpar]
            rw [dite_eq_left hex]
            have hexp : ∀ (j₁ : Fin q.size), j₁ = ⟨j, hj⟩ →
                ∀ h₁ n₁, (expandAxiomData (φ := φ) (w :=
                  w) (q.clause j₁) h₁ n₁).1.2.2 = d.1.2.2 := by
              rintro _ rfl _ _; rfl
            congr 1
            refine Prod.ext (Fin.ext (by simp [hdivj])) (Prod.ext (Fin.ext (by simp [hdivj])) ?_)
            exact hexp _ hfin _ _
          change p.nodeDepth idx.1 ≤ _
          rw [p.nodeDepth_resolve hp_par2, p.nodeDepth_axiom hp_par0, p.nodeDepth_axiom hp_par1]
          omega
      | some trip =>
        rcases trip with ⟨i₁, i₂, v⟩
        have hv := q.valid ⟨j, hj⟩
        rw [hpar] at hv
        have hi₁_lt : 3 * i₁.1 + 2 < p.size := by change 3 * i₁.1 + 2 < 3 * q.size; omega
        have hi₂_lt : 3 * i₂.1 + 2 < p.size := by change 3 * i₂.1 + 2 < 3 * q.size; omega
        have hp_par : p.parents idx =
            some (⟨3 * i₁.1 + 2, hi₁_lt⟩, ⟨3 * i₂.1 + 2, hi₂_lt⟩, v) := by
          change slotParents ⟨3 * j + 2, _⟩ = _
          dsimp only [slotParents]
          simp only [show ¬ (3 * j + 2) % 3 < 2 by omega, ↓reduceIte, hfin, hpar]
        change p.nodeDepth idx.1 ≤ _
        rw [p.nodeDepth_resolve hp_par, q.nodeDepth_resolve hpar]
        dsimp only
        have ih1 := ih i₁.1 hv.1 i₁.2
        have ih2 := ih i₂.1 hv.2.1 i₂.2
        omega
  have hp_pos : 0 < p.size := by change 0 < 3 * q.size; omega
  have hp_ref : p.IsRefutation := by
    refine ⟨hp_pos, ?_⟩
    change slotClause ⟨3 * q.size - 1, _⟩ = []
    rw [hslot_ge2 _ (by dsimp only; omega)]
    have hfin : (⟨(3 * q.size - 1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin q.size) =
        ⟨q.size - 1, Nat.sub_lt hq_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin]
    exact hq_nil
  have hp_dep : p.depth ≤ h + 1 := by
    rw [p.depth_eq_nodeDepth hp_pos]
    have heq : p.size - 1 = 3 * (q.size - 1) + 2 := by change 3 * q.size - 1 = _; omega
    rw [heq]
    have hqd : q.nodeDepth (q.size - 1) ≤ h := by
      rwa [← q.depth_eq_nodeDepth hq_pos]
    exact (hnd (q.size - 1) (Nat.sub_lt hq_pos Nat.zero_lt_one)).trans (Nat.succ_le_succ hqd)
  exact ⟨p, hp_ref, hp_w, hp_dep⟩

/-- **Theorem 20**: if a CNF formula `φ` admits no Resolution refutation of width at most `w`
and depth at most `h`, then there exists a `(w, h)`-winning strategy for `φ`. -/
theorem theorem20_winning_strategy_of_not_refutable [Fintype V] [DecidableEq V]
    {φ : CNF V} {w h : ℕ} (hnot : ¬ ResProof.RefutableInWidthDepth φ w h) :
    ∃ ℋ : Set ((V → Option Bool) × ℕ), IsWinningStrategy φ w h ℋ := by
  induction h generalizing φ with
  | zero =>
    refine ⟨{(emptyAssign, 0)}, ?_⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rintro ρ i hmem
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨by simp, le_rfl, fun c hc hf => ?_⟩
      have hcnil : c = [] := by
        cases c with
        | nil => rfl
        | cons l ls =>
          have hmem := hf l List.mem_cons_self
          rw [emptyAssign_apply] at hmem
          cases hmem
      subst hcnil
      exact hnot (resProof_width_le_of_nil hc)
    · rintro ρ ρ' i hmem hsub
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem ⊢
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨SubAssign.antisymm hsub (emptyAssign_subAssign _), rfl⟩
    · rintro ρ i hmem _ hi
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      omega
  | succ h ih =>
    let φ' := oneStepWidthCNF φ w
    have hnot' : ¬ ResProof.RefutableInWidthDepth φ' w h := fun href =>
      hnot (oneStepWidthCNF_eliminable href)
    obtain ⟨ℋ', hℋ'⟩ := ih hnot'
    let Γ : Set ((V → Option Bool) × ℕ) :=
      { p | p.2 = h + 1 ∧ ∃ ρ x b, (ρ, h) ∈ ℋ' ∧ assignCard ρ < w ∧ ρ x = none ∧
        p.1 = Function.update ρ x (some b) ∧ ∀ c ∈ φ, ¬ Clause.FalsifiedBy p.1 c }
    let Γ' : Set ((V → Option Bool) × ℕ) :=
      { p | p.2 = h + 1 ∧ ∃ σ, SubAssign p.1 σ ∧ (σ, h + 1) ∈ Γ }
    let ℋ := ℋ' ∪ Γ'
    refine ⟨ℋ, ?_⟩
    refine ⟨Or.inl hℋ'.empty_mem, ?_, ?_, ?_⟩
    · rintro ρ i (h1 | h2)
      · obtain ⟨hcw, hih, hval⟩ := hℋ'.bound_and_valid h1
        refine ⟨hcw, Nat.le_succ_of_le hih, fun c hc hf => ?_⟩
        have hcw_c : c.width ≤ w := (clause_width_le_assignCard_of_falsifiedBy hf).trans hcw
        exact hval c (mem_oneStepWidthCNF_of_mem hc hcw_c) hf
      · rcases h2 with ⟨rfl, σ, hsub, _, ρ₀, x, b, hρ₀, hc₀, hx₀, rfl, hvalσ⟩
        have hcardσ : assignCard (Function.update ρ₀ x (some b)) ≤ w := by
          rw [assignCard_update_none hx₀ b]; omega
        refine ⟨(subAssign_card_le hsub).trans hcardσ, le_rfl, fun c hc hf =>
          hvalσ c hc (falsifiedBy_mono hsub hf)⟩
    · rintro ρ ρ' i (h1 | h2) hsub
      · exact Or.inl (hℋ'.closed h1 hsub)
      · rcases h2 with ⟨rfl, σ, hsubσ, hσΓ⟩
        exact Or.inr ⟨rfl, σ, hsub.trans hsubσ, hσΓ⟩
    · rintro ρ i hmem hcw hih x hx
      rcases hmem with h1 | h2
      · obtain ⟨_, hil, hval⟩ := hℋ'.bound_and_valid h1
        by_cases hlt : i < h
        · obtain ⟨b, hb⟩ := hℋ'.extend h1 hcw hlt x hx
          exact ⟨b, Or.inl hb⟩
        · have hieq : i = h := by omega
          subst hieq
          rcases falsifiedBy_update_resolve hcw hval hx with hf | ht
          · refine ⟨false, Or.inr ⟨rfl, _, SubAssign.refl _, rfl, ρ, x, false, h1, hcw, hx,
              rfl, hf⟩⟩
          · refine ⟨true, Or.inr ⟨rfl, _, SubAssign.refl _, rfl, ρ, x, true, h1, hcw, hx,
              rfl, ht⟩⟩
      · rcases h2 with ⟨rfl, _⟩
        omega

/-- Proper set `ℬ` extracted from a `(w, h)`-winning strategy `ℋ`. -/
@[expose] def winningProperSet (ℋ : Set ((V → Option Bool) × ℕ)) : Set (V → Option Bool) :=
  { ρ | ∃ i, (ρ, i) ∈ ℋ }

theorem winningProperSet_proper [Fintype V] [DecidableEq V] {φ : CNF V} {w h : ℕ}
    {ℋ : Set ((V → Option Bool) × ℕ)} (hwin : IsWinningStrategy φ w h ℋ) :
    ProperSet φ (winningProperSet ℋ) where
  closed _ _ hρ hsub := let ⟨i, hi⟩ := hρ; ⟨i, hwin.closed hi hsub⟩
  no_falsify _ hρ c hc := let ⟨_, hi⟩ := hρ; (hwin.bound_and_valid hi).2.2 c hc

/-- Uniform Adversary strategy extracted from a `(w, h)`-winning strategy `ℋ`: picks a Boolean
extension keeping `j` as small as possible (`Nat.find`). -/
@[expose] noncomputable def winningAdversary [Fintype V] [DecidableEq V]
    (φ : CNF V) (w h : ℕ) (ℋ : Set ((V → Option Bool) × ℕ))
    (hwin : IsWinningStrategy φ w h ℋ) : AdversaryStrategy V :=
  fun ρ x =>
    @dite _ (∃ j, j < h ∧ (ρ, j) ∈ ℋ ∧ assignCard ρ < w ∧ ρ x = none)
      (Classical.propDecidable _)
      (fun hex =>
        have hj := @Nat.find_spec _ (Classical.decPred _) hex
        Classical.choose (hwin.extend hj.2.1 hj.2.2.1 hj.1 x hj.2.2.2))
      (fun _ => false)

private theorem winningAdversary_step_mem [Fintype V] [DecidableEq V]
    {φ : CNF V} {w h : ℕ} {ℋ : Set ((V → Option Bool) × ℕ)}
    (hwin : IsWinningStrategy φ w h ℋ) {ρ : V → Option Bool} {x : V}
    (hex : ∃ j, j < h ∧ (ρ, j) ∈ ℋ ∧ assignCard ρ < w ∧ ρ x = none) :
    (Function.update ρ x (some (winningAdversary φ w h ℋ hwin ρ x)),
      @Nat.find _ (Classical.decPred _) hex + 1) ∈ ℋ := by
  classical
  dsimp only [winningAdversary]
  simp only [hex, ↓reduceDIte]
  let hj := @Nat.find_spec _ (Classical.decPred _) hex
  exact Classical.choose_spec (hwin.extend hj.2.1 hj.2.2.1 hj.1 x hj.2.2.2)

/-- **Proposition 21**: starting from any `(ρ₀, i₀) ∈ ℋ`, `winningAdversary` earns at least
`min (w - |ρ₀|) (h - i₀)` coins in `(φ, winningProperSet ℋ)`. -/
theorem proposition21_adversary_of_winning_strategy [Fintype V] [DecidableEq V]
    {φ : CNF V} {w h : ℕ} {ℋ : Set ((V → Option Bool) × ℕ)}
    (hwin : IsWinningStrategy φ w h ℋ) {ρ₀ : V → Option Bool} {i₀ : ℕ} (hmem : (ρ₀, i₀) ∈ ℋ) :
    AdversaryEarnsAtLeast (winningProperSet ℋ) (winningAdversary φ w h ℋ hwin)
      (min (w - assignCard ρ₀) (h - i₀)) ρ₀ := by
  classical
  have hgen : ∀ (m : ℕ) (ρ : V → Option Bool) (i : ℕ),
      (ρ, i) ∈ ℋ → m ≤ w - assignCard ρ → m ≤ h - i →
      AdversaryEarnsAtLeast (winningProperSet ℋ) (winningAdversary φ w h ℋ hwin) m ρ := by
    intro m
    induction m with
    | zero => intro ρ i hρ _ _; exact ⟨i, hρ⟩
    | succ m ih =>
      intro ρ i hρ hw hi
      have hcard_lt : assignCard ρ < w := by omega
      have hbv := hwin.bound_and_valid hρ
      have hi_lt : i < h := by omega
      refine ⟨⟨i, hρ⟩, fun x hx => ?_⟩
      have hex : ∃ j, j < h ∧ (ρ, j) ∈ ℋ ∧ assignCard ρ < w ∧ ρ x = none :=
        ⟨i, hi_lt, hρ, hcard_lt, hx⟩
      let j := @Nat.find _ (Classical.decPred _) hex
      have hj_le : j ≤ i :=
        @Nat.find_min' _ (Classical.decPred _) hex _ ⟨hi_lt, hρ, hcard_lt, hx⟩
      have hstep_mem := winningAdversary_step_mem hwin hex
      refine ih _ (j + 1) hstep_mem ?_ ?_
      · rw [assignCard_update_none hx]; omega
      · omega
  exact hgen (min (w - assignCard ρ₀) (h - i₀)) ρ₀ i₀ hmem (min_le_left _ _) (min_le_right _ _)

end WinningStrategy

/-! ### Game Distance (`Definition 22`) and `Proposition 23` -/

section GameDistance

variable {V : Type*}

/-- Reachability in at most `k` strategy steps (interleaved with arbitrary restrictions) within
proper set `A` for step relation `Step`. -/
inductive GameReachable (A : Set (V → Option Bool)) (Step : (V → Option Bool) → (V → Option Bool) →
  Prop) :
    ℕ → (V → Option Bool) → (V → Option Bool) → Prop
  | refl {ρ} : ρ ∈ A → GameReachable A Step 0 ρ ρ
  | restrict {k ρ₁ ρ₂ ρ₃} : GameReachable A Step k ρ₁ ρ₂ → SubAssign ρ₃ ρ₂ → ρ₃ ∈ A →
      GameReachable A Step k ρ₁ ρ₃
  | step {k ρ₁ ρ₂ ρ₃} : GameReachable A Step k ρ₁ ρ₂ → Step ρ₂ ρ₃ → ρ₃ ∈ A →
      GameReachable A Step (k + 1) ρ₁ ρ₃

theorem gameReachable_mem_left {A : Set (V → Option Bool)}
    {Step : (V → Option Bool) → (V → Option Bool) → Prop} {k : ℕ}
    {ρ₁ ρ₂ : V → Option Bool} (h : GameReachable A Step k ρ₁ ρ₂) : ρ₁ ∈ A := by
  induction h with
  | refl hρ => exact hρ
  | restrict _ _ _ ih => exact ih
  | step _ _ _ ih => exact ih

theorem gameReachable_mem_right {A : Set (V → Option Bool)}
    {Step : (V → Option Bool) → (V → Option Bool) → Prop} {k : ℕ}
    {ρ₁ ρ₂ : V → Option Bool} (h : GameReachable A Step k ρ₁ ρ₂) : ρ₂ ∈ A := by
  cases h with
  | refl hρ => exact hρ
  | restrict _ _ hρ => exact hρ
  | step _ _ hρ => exact hρ

theorem gameReachable_trans {A : Set (V → Option Bool)}
    {Step : (V → Option Bool) → (V → Option Bool) → Prop} {k₁ k₂ : ℕ}
    {ρ₁ ρ₂ ρ₃ : V → Option Bool} (h₁ : GameReachable A Step k₁ ρ₁ ρ₂)
    (h₂ : GameReachable A Step k₂ ρ₂ ρ₃) :
    GameReachable A Step (k₁ + k₂) ρ₁ ρ₃ := by
  induction h₂ with
  | refl _ => exact h₁
  | restrict _ hsub hρ ih => exact GameReachable.restrict (ih h₁) hsub hρ
  | step _ hst hρ ih => exact GameReachable.step (ih h₁) hst hρ

theorem gameReachable_mono_step {A : Set (V → Option Bool)}
    {Step₁ Step₂ : (V → Option Bool) → (V → Option Bool) → Prop}
    (hmono : ∀ ρ₁ ρ₂, Step₁ ρ₁ ρ₂ → Step₂ ρ₁ ρ₂) {k : ℕ} {ρ₁ ρ₂ : V → Option Bool}
    (h : GameReachable A Step₁ k ρ₁ ρ₂) :
    GameReachable A Step₂ k ρ₁ ρ₂ := by
  induction h with
  | refl hρ => exact GameReachable.refl hρ
  | restrict _ hsub hρ ih => exact GameReachable.restrict ih hsub hρ
  | step _ hst hρ ih => exact GameReachable.step ih (hmono _ _ hst) hρ

/-- **Definition 22**: Game distance `Δ_{A, Step}(σ, σ')` in `WithTop ℕ` (`ℕ∞`). -/
@[expose] noncomputable def gameDistance (A : Set (V → Option Bool))
    (Step : (V → Option Bool) → (V → Option Bool) → Prop)
    (σ σ' : V → Option Bool) : WithTop ℕ := by
  classical
  exact if h : ∃ k, GameReachable A Step k σ σ' then (Nat.find h : WithTop ℕ) else ⊤

theorem gameDistance_le_of_reachable {A : Set (V → Option Bool)}
    {Step : (V → Option Bool) → (V → Option Bool) → Prop} {k : ℕ} {σ σ' : V → Option Bool}
    (h : GameReachable A Step k σ σ') :
    gameDistance A Step σ σ' ≤ (k : WithTop ℕ) := by
  classical
  have hex : ∃ m, GameReachable A Step m σ σ' := ⟨k, h⟩
  dsimp only [gameDistance]
  simp only [hex, ↓reduceDIte]
  exact WithTop.coe_le_coe.2 (Nat.find_min' hex h)

theorem gameDistance_self {A : Set (V → Option Bool)}
    {Step : (V → Option Bool) → (V → Option Bool) → Prop} {σ : V → Option Bool} (hσ : σ ∈ A) :
    gameDistance A Step σ σ = 0 := by
  have h0 := gameDistance_le_of_reachable (GameReachable.refl (Step := Step) hσ)
  exact le_antisymm h0 (bot_le : (0 : WithTop ℕ) ≤ _)

theorem reachable_of_gameDistance_le_nat {A : Set (V → Option Bool)}
    {Step : (V → Option Bool) → (V → Option Bool) → Prop} {k : ℕ} {σ σ' : V → Option Bool}
    (hd : gameDistance A Step σ σ' ≤ (k : WithTop ℕ)) :
    ∃ m ≤ k, GameReachable A Step m σ σ' := by
  classical
  by_cases hex : ∃ m, GameReachable A Step m σ σ'
  · dsimp only [gameDistance] at hd
    simp only [hex, ↓reduceDIte] at hd
    exact ⟨Nat.find hex, WithTop.coe_le_coe.1 hd, Nat.find_spec hex⟩
  · dsimp only [gameDistance] at hd
    rw [dite_eq_right_iff.2 (fun h => False.elim (hex h))] at hd
    exact absurd hd (not_le_of_gt (WithTop.coe_lt_top k))

theorem gameDistance_triangle {A : Set (V → Option Bool)}
    {Step : (V → Option Bool) → (V → Option Bool) → Prop} (σ₁ σ₂ σ₃ : V → Option Bool) :
    gameDistance A Step σ₁ σ₃ ≤ gameDistance A Step σ₁ σ₂ + gameDistance A Step σ₂ σ₃ := by
  classical
  by_cases h₁ : ∃ k, GameReachable A Step k σ₁ σ₂
  · by_cases h₂ : ∃ k, GameReachable A Step k σ₂ σ₃
    · dsimp only [gameDistance]
      simp only [h₁, h₂, ↓reduceDIte]
      have h13 := gameReachable_trans (Nat.find_spec h₁) (Nat.find_spec h₂)
      have hhex : ∃ k, GameReachable A Step k σ₁ σ₃ := ⟨_, h13⟩
      simp only [hhex, ↓reduceDIte]
      exact mod_cast Nat.find_min' hhex h13
    · dsimp only [gameDistance]
      rw [dite_eq_right_iff.2 (fun h => False.elim (h₂ h))]
      simp
  · dsimp only [gameDistance]
    rw [dite_eq_right_iff.2 (fun h => False.elim (h₁ h))]
    simp

theorem gameDistance_mono_step {A : Set (V → Option Bool)}
    {Step₁ Step₂ : (V → Option Bool) → (V → Option Bool) → Prop}
    (hmono : ∀ ρ₁ ρ₂, Step₁ ρ₁ ρ₂ → Step₂ ρ₁ ρ₂) (σ σ' : V → Option Bool) :
    gameDistance A Step₂ σ σ' ≤ gameDistance A Step₁ σ σ' := by
  classical
  by_cases h₁ : ∃ k, GameReachable A Step₁ k σ σ'
  · dsimp only [gameDistance]
    simp only [h₁, ↓reduceDIte]
    have hr := gameReachable_mono_step hmono (Nat.find_spec h₁)
    have h₂ : ∃ k, GameReachable A Step₂ k σ σ' := ⟨_, hr⟩
    simp only [h₂, ↓reduceDIte]
    exact WithTop.coe_le_coe.2 (Nat.find_min' h₂ hr)
  · dsimp only [gameDistance]
    rw [dite_eq_right_iff.2 (fun h => False.elim (h₁ h))]
    exact le_top

private theorem parityInduced_none_of_coord_none_wd {k : ℕ} {ρ : (V × Fin k) → Option Bool}
    {y : V} {j : Fin k} (hj : ρ (y, j) = none) : parityInduced k ρ y = none :=
  parityInduced_eq_none fun hall => by
    have hsome := hall j
    rw [hj] at hsome
    cases hsome

private theorem parityInduced_congr_block {k : ℕ} {ρ₁ ρ₂ : (V × Fin k) → Option Bool} {y : V}
    (h : ∀ j : Fin k, ρ₁ (y, j) = ρ₂ (y, j)) :
    parityInduced k ρ₁ y = parityInduced k ρ₂ y := by
  cases hpi : parityInduced k ρ₂ y with
  | none =>
    refine parityInduced_eq_none fun hall => ?_
    have hs := parityInduced_eq_some.2 ⟨fun i => (h i) ▸ hall i, rfl⟩
    rw [hpi] at hs
    cases hs
  | some b =>
    obtain ⟨h2, rfl⟩ := parityInduced_eq_some.1 hpi
    refine parityInduced_eq_some.2 ⟨fun i => (h i).symm ▸ h2 i,
      congrArg (parityGadget k) (funext fun i => ?_)⟩
    rw [← Option.some_inj, Option.some_get, Option.some_get, h i]

/-- **Proposition 23 (Part 1)**: if `(tilde σ₀, j) ∈ ℋ` and `Δ(σ₀, σ) ≤ m`, then there exists
`j' ≤ j + m` such that `(tilde σ, j') ∈ ℋ`. -/
theorem proposition23_part1 [Fintype V] [DecidableEq V]
    {φ : CNF V} {w h k : ℕ} {ℋ : Set ((V → Option Bool) × ℕ)}
    (hwin : IsWinningStrategy φ w h ℋ) {σ₀ σ : (V × Fin k) → Option Bool} {j m : ℕ}
    (hj : (parityInduced k σ₀, j) ∈ ℋ)
    (hdist : gameDistance (parityLiftProper (winningProperSet ℋ) k)
      (parityLiftStep (winningAdversary φ w h ℋ hwin) k) σ₀ σ ≤ (m : WithTop ℕ)) :
    ∃ j' ≤ j + m, (parityInduced k σ, j') ∈ ℋ := by
  classical
  obtain ⟨d, hd_le, hreach⟩ := reachable_of_gameDistance_le_nat hdist
  have hgen : ∀ {d' : ℕ} {σ₀' σ' : (V × Fin k) → Option Bool},
      GameReachable (parityLiftProper (winningProperSet ℋ) k)
        (parityLiftStep (winningAdversary φ w h ℋ hwin) k) d' σ₀' σ' →
      ∀ {j' : ℕ}, (parityInduced k σ₀', j') ∈ ℋ →
      ∃ j'' ≤ j' + d', (parityInduced k σ', j'') ∈ ℋ := by
    intro d' σ₀' σ' hr
    induction hr with
    | refl _ => intro j' hj'; exact ⟨j', le_rfl, hj'⟩
    | restrict _ hsub _ ih =>
      intro j' hj'
      obtain ⟨j'', hj'', hmem'⟩ := ih hj'
      exact ⟨j'', hj'', hwin.closed hmem' (parityInduced_mono hsub)⟩
    | @step m' ρ₁ ρ₂ ρ₃ _ hstep hmem₃ ih =>
      intro j₁ hj₁
      obtain ⟨j', hj', hmem₂⟩ := ih hj₁
      rcases hstep with ⟨x, b, hxnone, rfl, hstar | ⟨hfull, htilde⟩⟩
      · have htilde_eq : parityInduced k (Function.update ρ₂ x (some b)) =
            parityInduced k ρ₂ := by
          rcases hstar with ⟨j₀, hj₀_ne, hj₀_none⟩
          funext y
          by_cases hy : y = x.1
          · subst hy
            have hj₀_upd : Function.update ρ₂ x (some b) (x.1, j₀) = none := by
              rw [Function.update_of_ne (fun heq => hj₀_ne (congrArg Prod.snd heq))]
              exact hj₀_none
            rw [parityInduced_none_of_coord_none_wd hj₀_upd,
              parityInduced_none_of_coord_none_wd hj₀_none]
          · exact parityInduced_congr_block fun j =>
              Function.update_of_ne (fun heq => hy (congrArg Prod.fst heq)) _ _
        rw [htilde_eq]
        exact ⟨j', by omega, hmem₂⟩
      · rcases hmem₃ with ⟨j₃, hj₃⟩
        have hbv₃ := hwin.bound_and_valid hj₃
        have hbv₂ := hwin.bound_and_valid hmem₂
        have hx1_none : parityInduced k ρ₂ x.1 = none :=
          parityInduced_none_of_coord_none_wd hxnone
        have htilde_upd : parityInduced k (Function.update ρ₂ x (some b)) =
            Function.update (parityInduced k ρ₂) x.1
              (some (winningAdversary φ w h ℋ hwin (parityInduced k ρ₂) x.1)) := by
          funext y
          by_cases hy : y = x.1
          · subst hy; rw [Function.update_self]; exact htilde
          · rw [Function.update_of_ne hy]
            exact parityInduced_congr_block fun j =>
              Function.update_of_ne (fun heq => hy (congrArg Prod.fst heq)) _ _
        have hcard_lt : assignCard (parityInduced k ρ₂) < w := by
          have hc3 : assignCard (parityInduced k (Function.update ρ₂ x (some b))) =
              assignCard (parityInduced k ρ₂) + 1 := by
            rw [htilde_upd, assignCard_update_none hx1_none]
          omega
        by_cases hj_lt : j' < h
        · have hex : ∃ j₀, j₀ < h ∧ (parityInduced k ρ₂, j₀) ∈ ℋ ∧
              assignCard (parityInduced k ρ₂) < w ∧ (parityInduced k ρ₂) x.1 = none :=
            ⟨j', hj_lt, hmem₂, hcard_lt, hx1_none⟩
          let j₀ := @Nat.find _ (Classical.decPred _) hex
          have hj₀_le : j₀ ≤ j' :=
            @Nat.find_min' _ (Classical.decPred _) hex _ ⟨hj_lt, hmem₂, hcard_lt, hx1_none⟩
          have hext := winningAdversary_step_mem hwin hex
          rw [htilde_upd]
          exact ⟨j₀ + 1, by omega, hext⟩
        · have hj'_eq : j' = h := by omega
          exact ⟨j₃, by omega, hj₃⟩
  obtain ⟨j', hj', hmem'⟩ := hgen hreach hj
  exact ⟨j', le_trans hj' (Nat.add_le_add_left hd_le j), hmem'⟩

/-- **Proposition 23 (Part 2)**: if `Δ(ε, σ) ≤ h - w` with `w ≤ h` and `1 ≤ k`, then lifting
`winningAdversary` from `σ` gives a linearly described Delayer strategy winning `k * w - |σ|`
white coins while paying at most `w` black coins. -/
theorem proposition23_part2 [Fintype V] [DecidableEq V]
    {φ : CNF V} {w h k : ℕ} (hk : 1 ≤ k) (hwh : w ≤ h) {ℋ : Set ((V → Option Bool) × ℕ)}
    (hwin : IsWinningStrategy φ w h ℋ) {σ : (V × Fin k) → Option Bool}
    (hdist : gameDistance (parityLiftProper (winningProperSet ℋ) k)
      (parityLiftStep (winningAdversary φ w h ℋ hwin) k) emptyAssign σ ≤
        ((h - w : ℕ) : WithTop ℕ)) :
    (lemma19LinearDesc (winningAdversary φ w h ℋ hwin) σ).IsWinningFrom
      (parityLiftProper (winningProperSet ℋ) k) σ (k * w - assignCard σ) w := by
  have hj0 : (parityInduced k (emptyAssign : (V × Fin k) → Option Bool), 0) ∈ ℋ := by
    rw [parityInduced_empty hk]; exact hwin.empty_mem
  obtain ⟨j', hj', hmem'⟩ := proposition23_part1 hwin hj0 hdist
  have hadv := proposition21_adversary_of_winning_strategy hwin hmem'
  have hbv := hwin.bound_and_valid hmem'
  have hmin : min (w - assignCard (parityInduced k σ)) (h - j') =
      w - assignCard (parityInduced k σ) := min_eq_left (by omega)
  rw [hmin] at hadv
  have hlem19 := lemma19_parity_lift_delayer hk hadv
  have hweq : (w - assignCard (parityInduced k σ)) + assignCard (parityInduced k σ) = w :=
    Nat.sub_add_cancel hbv.1
  rw [hweq] at hlem19
  refine ⟨hlem19.1, fun L τ hagr hw hok => ?_⟩
  obtain ⟨hmem_fin, hb_fin⟩ := hlem19.2 L τ hagr hw hok
  exact ⟨hmem_fin, le_trans hb_fin (Nat.sub_le _ _)⟩

end GameDistance

end Papers.lipics_itcs_2026_81
