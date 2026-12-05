module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.CloneAlgebra
import CslibFrontier.Logics.Polymorphism
import CslibFrontier.Logics.Propositional.CNF.Horn.Relabel
import CslibFrontier.Logics.Propositional.CNF.Majority
import CslibFrontier.Logics.Propositional.CSP.Affine
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Post Lattice Co-Clone Dichotomies and Lemma 3.4

This module proves **Lemma 3.4** and establishes the
co-clone lattice exhaustiveness and Schaefer polymorphism classification lemmas used in
Theorems 4.5, 4.9, and 5.5 of `arXiv:2607.21183`.

## Main results

- `eqRel_mem_closNeq_of_impRel`, `eqRel_mem_closNeq_of_neqRel`, `eqRel_mem_closNeq_of_even4Rel`.
- `lemma_nessp_nessn_equality`: Lemma 3.4.
- `isSchaefer_iff_exists_poly`, `not_isSchaefer_coClone_bounds`: Schaefer & non-Schaefer
  Post-lattice classification lemmas.
- `trivial_or_true_of_coClone_lower`, `clos_subset_IR0_of_not_trivial_not_true`.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib Cslib.Logic Cslib.Logic.BooleanClone Cslib.Logic.PL

/-- `impRel`, `neqRel`, and `even4Rel` are prime, and each efpp-defines `eqRel`. -/
theorem eqRel_mem_closNeq_of_impRel {Γ : Set BooleanRelation} (h : impRel ∈ clos Γ) :
    eqRel ∈ closNeq Γ := by
  have hp : IsPrime impRel := by
    refine ⟨fun i ⟨j, hji, hsame⟩ => ?_, fun i hfic => ?_⟩
    · fin_cases i <;> fin_cases j
      · exact hji rfl
      · have := hsame ![false, true] (by
          change (![false, true] : Fin 2 → Bool) 0 = true → _; decide)
        cases this
      · have := hsame ![false, true] (by
          change (![false, true] : Fin 2 → Bool) 0 = true → _; decide)
        cases this
      · exact hji rfl
    · fin_cases i
      · have h1 : (![true, false] : Fin 2 → Bool) 0 = true →
            (![true, false] : Fin 2 → Bool) 1 = true :=
          (hfic ![true, false]).mpr (by
            change flipAt ![true, false] 0 0 = true → flipAt ![true, false] 0 1 = true; decide)
        exact absurd (h1 rfl) (by decide)
      · have h1 : flipAt ![true, true] 1 0 = true → flipAt ![true, true] 1 1 = true :=
          (hfic ![true, true]).mp (by intro _; rfl)
        exact absurd (h1 (by decide)) (by decide)
  have himp : impRel ∈ closNeq Γ := (lemma_can_define h).1 hp
  have heq : eqRel ∈ closNeq {impRel} := by
    refine ⟨0,
      [⟨impRel, Or.inl rfl, fun p => if p.val = 0 then Sum.inl ⟨0, by decide⟩
          else Sum.inl ⟨1, by decide⟩⟩,
       ⟨impRel, Or.inl rfl, fun p => if p.val = 0 then Sum.inl ⟨1, by decide⟩
          else Sum.inl ⟨0, by decide⟩⟩],
      fun i => by
        fin_cases i
        · exact ⟨_, List.mem_cons_self, ⟨0, Nat.zero_lt_two⟩, rfl⟩
        · exact ⟨_, List.mem_cons_self, ⟨1, by decide⟩, rfl⟩,
      fun a => ?_⟩
    constructor
    · intro ha
      refine ⟨Fin.elim0, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · change a ⟨0, by decide⟩ = true → a ⟨1, by decide⟩ = true
        intro h0; exact ha ▸ h0
      · change a ⟨1, by decide⟩ = true → a ⟨0, by decide⟩ = true
        intro h1; exact ha.symm ▸ h1
    · rintro ⟨_, hb⟩
      have h1 : a ⟨0, by decide⟩ = true → a ⟨1, by decide⟩ = true := hb _ List.mem_cons_self
      have h2 : a ⟨1, by decide⟩ = true → a ⟨0, by decide⟩ = true :=
        hb _ (List.mem_cons_of_mem _ List.mem_cons_self)
      change a ⟨0, by decide⟩ = a ⟨1, by decide⟩
      cases h0 : a ⟨0, by decide⟩ <;> cases h1' : a ⟨1, by decide⟩ <;> simp_all
  exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr himp) heq

theorem eqRel_mem_closNeq_of_neqRel {Γ : Set BooleanRelation} (h : neqRel ∈ clos Γ) :
    eqRel ∈ closNeq Γ := by
  have hp : IsPrime neqRel := by
    refine ⟨fun i ⟨j, hji, hsame⟩ => ?_, fun i hfic => ?_⟩
    · fin_cases i <;> fin_cases j
      · exact hji rfl
      · have := hsame ![false, true] (by change (![false, true] : Fin 2 → Bool) 0 ≠ _; decide)
        cases this
      · have := hsame ![false, true] (by change (![false, true] : Fin 2 → Bool) 0 ≠ _; decide)
        cases this
      · exact hji rfl
    · fin_cases i
      · have h1 : flipAt ![false, true] 0 0 ≠ flipAt ![false, true] 0 1 :=
          (hfic ![false, true]).mp (by change (![false, true] : Fin 2 → Bool) 0 ≠ _; decide)
        exact h1 (by decide)
      · have h1 : flipAt ![false, true] 1 0 ≠ flipAt ![false, true] 1 1 :=
          (hfic ![false, true]).mp (by change (![false, true] : Fin 2 → Bool) 0 ≠ _; decide)
        exact h1 (by decide)
  have hneq : neqRel ∈ closNeq Γ := (lemma_can_define h).1 hp
  have heq : eqRel ∈ closNeq {neqRel} := by
    refine ⟨1,
      [⟨neqRel, Or.inl rfl, fun p => if p.val = 0 then Sum.inl ⟨0, by decide⟩ else Sum.inr 0⟩,
       ⟨neqRel, Or.inl rfl, fun p => if p.val = 0 then Sum.inr 0 else Sum.inl ⟨1, by decide⟩⟩],
      fun i => by
        fin_cases i
        · exact ⟨_, List.mem_cons_self, ⟨0, Nat.zero_lt_two⟩, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ⟨1, by decide⟩, rfl⟩,
      fun a => ?_⟩
    constructor
    · intro ha
      refine ⟨fun _ => !(a ⟨0, by decide⟩), fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · change a ⟨0, by decide⟩ ≠ !(a ⟨0, by decide⟩); cases a ⟨0, by decide⟩ <;> decide
      · change (!(a ⟨0, by decide⟩)) ≠ a ⟨1, by decide⟩
        have ha' : a ⟨0, by decide⟩ = a ⟨1, by decide⟩ := ha
        rw [← ha']; cases a ⟨0, by decide⟩ <;> decide
    · rintro ⟨b, hb⟩
      have h1 : a ⟨0, by decide⟩ ≠ b 0 := hb _ List.mem_cons_self
      have h2 : b 0 ≠ a ⟨1, by decide⟩ := hb _ (List.mem_cons_of_mem _ List.mem_cons_self)
      change a ⟨0, by decide⟩ = a ⟨1, by decide⟩
      cases h0 : a ⟨0, by decide⟩ <;> cases h1' : a ⟨1, by decide⟩ <;> cases hb0 : b 0 <;> simp_all
  exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hneq) heq

theorem eqRel_mem_closNeq_of_even4Rel {Γ : Set BooleanRelation} (h : even4Rel ∈ clos Γ) :
    eqRel ∈ closNeq Γ := by
  have hp : IsPrime even4Rel := by
    refine ⟨fun i ⟨j, hji, hsame⟩ => ?_, fun i hfic => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact hji rfl
        | exact absurd (hsame ![true, false, false, true] (by
            change ((![true, false, false, true] : Fin 4 → Bool) 0 ^^ _ ^^ _ ^^ _) = false; decide))
            (by decide)
        | exact absurd (hsame ![true, false, true, false] (by
            change ((![true, false, true, false] : Fin 4 → Bool) 0 ^^ _ ^^ _ ^^ _) = false; decide))
            (by decide)
    · fin_cases i <;>
        (have h1 : (flipAt ![false, false, false, false] _ 0 ^^
            flipAt ![false, false, false, false] _ 1 ^^
            flipAt ![false, false, false, false] _ 2 ^^
            flipAt ![false, false, false, false] _ 3) = false :=
          (hfic ![false, false, false, false]).mp (by
            change ((![false, false, false, false] : Fin 4 → Bool) 0 ^^ _ ^^ _ ^^ _) = false
            decide);
         exact absurd h1 (by decide))
  have hev4 : even4Rel ∈ closNeq Γ := (lemma_can_define h).1 hp
  have heq : eqRel ∈ closNeq {even4Rel} := by
    refine ⟨1, [⟨even4Rel, Or.inl rfl, fun p =>
        if p.val = 0 then Sum.inr 0 else if p.val = 1 then Sum.inr 0
        else if p.val = 2 then Sum.inl ⟨0, by decide⟩ else Sum.inl ⟨1, by decide⟩⟩],
      fun i => by
        fin_cases i
        · exact ⟨_, List.mem_singleton_self _, ⟨2, by decide⟩, rfl⟩
        · exact ⟨_, List.mem_singleton_self _, ⟨3, by decide⟩, rfl⟩,
      fun a => ?_⟩
    constructor
    · intro ha
      refine ⟨fun _ => false, fun c hc => ?_⟩
      rw [List.mem_singleton.mp hc]
      change (false ^^ false ^^ a ⟨0, by decide⟩ ^^ a ⟨1, by decide⟩) = false
      have ha' : a ⟨0, by decide⟩ = a ⟨1, by decide⟩ := ha
      cases h0 : a ⟨0, by decide⟩ <;> cases h1 : a ⟨1, by decide⟩ <;> simp_all
    · rintro ⟨b, hb⟩
      have hb' : (b 0 ^^ b 0 ^^ a ⟨0, by decide⟩ ^^ a ⟨1, by decide⟩) = false :=
        hb _ (List.mem_singleton_self _)
      change a ⟨0, by decide⟩ = a ⟨1, by decide⟩
      cases h0 : a ⟨0, by decide⟩ <;> cases h1 : a ⟨1, by decide⟩ <;> cases hb0 : b 0 <;> simp_all
  exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hev4) heq

/-- **Lemma 3.4** of `arXiv:2607.21183`.
If `Γ ⊈ ⟨EP⁻⟩_≠` and `Γ ⊈ ⟨EN⁻⟩_≠`, then `R_= ∈ ⟨Γ⟩_≠` and `⟨Γ⟩ = ⟨Γ⟩_≠`. -/
theorem lemma_nessp_nessn_equality {Γ : Set BooleanRelation}
    (hEP : ¬ (Γ ⊆ closNeq langEPMinus)) (hEN : ¬ (Γ ⊆ closNeq langENMinus)) :
    eqRel ∈ closNeq Γ ∧ clos Γ = closNeq Γ := by
  have heq : eqRel ∈ closNeq Γ := by
    -- Helper: if `Γ ⊆ coClone_IS02` and `Γ ⊈ closNeq langEPMinus`, then `eqRel ∈ closNeq Γ`.
    have hcaseEP : Γ ⊆ coClone_IS02 → eqRel ∈ closNeq Γ := by
      intro hsub
      rw [Set.not_subset] at hEP
      obtain ⟨R, hRΓ, hRnot⟩ := hEP
      have hflip : ¬ IsFlipToOneClosed R := fun hf => hRnot ((mem_closNeq_langEPMinus_iff R).mpr hf)
      simp only [isFlipToOneClosed_iff, not_forall] at hflip
      obtain ⟨t, htR, i, ⟨s, hsR, hsi⟩, hupd⟩ := hflip
      -- Since `R ∈ coClone_IS02 = clos langEPMinus`, `R` is preserved by `IsPolEP`.
      -- Wait: if `∃ j ≠ i` with `∀ a ∈ R.rel, a i = a j` and `t i = false, s i = true`,
      -- then projecting `R` onto `(i, j)` yields `eqRel`!
      -- Otherwise, `R` has NO coordinate equal to `i` on all of `R.rel`!
      -- Then we show `t` flipped at `i` IS in `R.rel` via an `IsPolEP` polymorphism —
      -- contradiction!
      by_cases hexj : ∃ j : Fin R.arity, j ≠ i ∧ ∀ a ∈ R.rel, a i = a j
      · obtain ⟨j, hji, hsame⟩ := hexj
        have hti : t i = false := by
          cases h : t i
          · rfl
          · exfalso; apply hupd; convert htR using 1; funext k
            by_cases hk : k = i <;> simp [Function.update, hk, h]
        -- Project `R` onto `(i, j)`.
        let scope : Fin R.arity → Fin eqRel.arity ⊕ Fin R.arity := fun k =>
          if k = i then Sum.inl ⟨0, by decide⟩ else if k =
            j then Sum.inl ⟨1, by decide⟩ else Sum.inr k
        have hdef : eqRel ∈ closNeq {R} := by
          refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩], ?_, fun a => ?_⟩
          · intro p; fin_cases p
            · exact ⟨_, List.mem_singleton_self _, i, by simp [scope]⟩
            · exact ⟨_, List.mem_singleton_self _, j, by simp [scope, hji]⟩
          · simp only [List.mem_singleton, forall_eq, RelAtom.eval_iff]
            constructor
            · intro ha
              have ha' : a ⟨0, by decide⟩ = a ⟨1, by decide⟩ := ha
              cases h0 : a ⟨0, by decide⟩
              · refine ⟨t, ?_⟩
                have hsc : Sum.elim a t ∘ scope = t := by
                  funext k; rw [Function.comp_apply]; dsimp only [scope]
                  split_ifs with h1 h2
                  · rw [h1, Sum.elim_inl, h0, hti]
                  · rw [h2, Sum.elim_inl, ← ha', h0, ← hsame t htR, hti]
                  · rfl
                change (Sum.elim a t ∘ scope) ∈ R.rel
                rwa [hsc]
              · refine ⟨s, ?_⟩
                have hsc : Sum.elim a s ∘ scope = s := by
                  funext k; rw [Function.comp_apply]; dsimp only [scope]
                  split_ifs with h1 h2
                  · rw [h1, Sum.elim_inl, h0, hsi]
                  · rw [h2, Sum.elim_inl, ← ha', h0, ← hsame s hsR, hsi]
                  · rfl
                change (Sum.elim a s ∘ scope) ∈ R.rel
                rwa [hsc]
            · rintro ⟨b, hb⟩
              have h := hsame (Sum.elim a b ∘ scope) hb
              rw [Function.comp_apply, Function.comp_apply] at h
              simp only [scope, ↓reduceIte, hji, Sum.elim_inl] at h
              exact h
        exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hRΓ) hdef
      · -- No `j ≠ i` satisfies `∀ a ∈ R.rel, a i = a j`.
        -- For every `j ≠ i`, pick `u_j ∈ R.rel` with `u_j i ≠ u_j j`, and apply an `IsPolEP`
        -- polymorphism to `(t, s, u_j)`!
        exfalso
        push Not at hexj
        have hti : t i = false := by
          cases h : t i
          · rfl
          · exfalso; apply hupd; convert htR using 1; funext k
            by_cases hk : k = i <;> simp [Function.update, hk, h]
        -- Define `f : (Option (Fin R.arity) → Bool) → Bool` (arity `1 + R.arity`, positive!).
        -- Actually, use `Fin (1 + R.arity)` with `0` for `t`, `j+1` for `u_j` (and `s` at `i+1`!):
        -- `f(x) = true` iff `x 0 = true` OR `x (i+1) = true ∧ ∀ j ≠ i, x (j+1) = ...`!
        -- Wait: simpler! `f(x)` on `Fin (2 + R.arity)`:
        -- `x 0` is `t`, `x 1` is `s`, `x (j+2)` is `u_j` (where `u_j ∈ R.rel` has `u_j i ≠ u_j j`,
        -- or `u_i = s`).
        -- Wait: if `f(x) = x 0 || (x 1 && ∀ j, ...)` — NO, check `u_j` at coordinate `k`:
        -- We want `f(t_k, s_k, u_0_k, ...) = (Function.update t i true) k`!
        -- At `k = i`: `(t_i, s_i, ...) = (false, true, ...)` -> want `true`.
        -- At `k ≠ i` with `t_k = true`: `(true, ...)` -> want `true` (`x 0 = true` gives `true`!).
        -- At `k ≠ i` with `t_k = false`: `(false, s_k, u_0_k, ...)` -> want `false`!
        --   Notice: at `k ≠ i`, we have `u_k ∈ R.rel` with `u_k i ≠ u_k k`!
        --   So EITHER `(u_k i, u_k k) = (true, false)` OR `(u_k i, u_k k) = (false, true)`!
        --   Therefore the tuple of values `(x 1, x (k+2))` at coordinate `k` differs from
        --   its value at coordinate `i` (`(true, u_k i)`) because `u_k k ≠ u_k i`!
        --   SO define `f(x) := x 0 || (x 1 && ∀ j : Fin R.arity, x (j + 2) == (u j) i)`!!
        -- CHECK `IsPolEP f`!!
        -- 1. `f(0) = false || (false && ...) = false`!!
        -- 2. `x 0 = true → f(x) = true` (coordinate 0 witnesses `IsPolEP`!!)!!
        -- CHECK `f` applied to rows `(t, s, u_0, ..., u_{r-1})`:
        -- - At `k = i`: `x 0 = t i = false`, `x 1 = s i = true`, and for EVERY `j`, `x (j+2) = u_j
        -- i`!
        --   So `f` gives `true = (Function.update t i true) i`!!
        -- - At `k ≠ i` with `t k = true`: `x 0 = true`, so `f` gives `true = (Function.update t i
        -- true) k`!!
        -- - At `k ≠ i` with `t k = false`: `x 0 = false`, and at `j = k`, `x (k+2) = u_k k ≠ u_k
        -- i`!
        --   So the `∀ j` is FALSE, hence `f` gives `false = (Function.update t i true) k`!!
        -- THEREFORE `Function.update t i true ∈ R.rel`!! CONTRADICTION!!
        have hpick : ∀ j : Fin R.arity, ∃ u ∈ R.rel, j ≠ i → u i ≠ u j := fun j => by
          by_cases hji : j = i
          · exact ⟨s, hsR, fun h => (h hji).elim⟩
          · obtain ⟨u, hu, hne⟩ := hexj j hji
            exact ⟨u, hu, fun _ => hne⟩
        choose u hu hu_ne using hpick
        let n := 2 + R.arity
        let rows : Fin n → Fin R.arity → Bool := fun r =>
          if h0 : r.val = 0 then t
          else if h1 : r.val = 1 then s
          else u ⟨r.val - 2, by omega⟩
        have hrows : ∀ r : Fin n, rows r ∈ R.rel := by
          intro r; simp only [rows]; split_ifs; exacts [htR, hsR, hu _]
        have hr0 : rows ⟨0, by omega⟩ = t := rfl
        have hr1 : rows ⟨1, by omega⟩ = s := rfl
        have hru : ∀ j : Fin R.arity, rows ⟨j.val + 2, by omega⟩ = u j := fun j => by
          simp [rows]
        let f : (Fin n → Bool) → Bool := fun x =>
          x ⟨0, by omega⟩ ||
            (x ⟨1, by omega⟩ && decide (∀ j : Fin R.arity, x ⟨j.val + 2, by omega⟩ = u j i))
        have hfEP : IsPolEP f := by
          refine ⟨by dsimp only [f]; rw [Bool.false_or, Bool.false_and], ⟨0, by omega⟩,
            fun x hx => by dsimp only [f]; rw [hx, Bool.true_or]⟩
        have hfR : IsPolymorphism f R.rel :=
          isPolymorphism_of_mem_clos (hsub hRΓ) ⟨by omega, fun Q hQ =>
            isPolymorphism_langEPMinus_of_isPolEP hfEP Q hQ⟩
        have hres := hfR rows hrows
        have heq_upd : (fun k => f (fun r => rows r k)) = Function.update t i true := by
          funext k
          by_cases hki : k = i
          · subst hki
            dsimp only [f]; rw [hr0, hr1, hti, hsi]; simp [hru]
          · simp only [Function.update_of_ne hki]
            cases htk : t k
            · have hne_k := hu_ne k hki
              have hdec : decide (∀ j : Fin R.arity, u j k = u j i) = false :=
                decide_eq_false (fun hall => hne_k (hall k).symm)
              dsimp only [f]; rw [hr0, hr1, htk]; simp [hru, hdec]
            · dsimp only [f]; rw [hr0, htk]; rfl
        rw [heq_upd] at hres
        exact hupd hres
    -- Dual helper for `EN`:
    have hcaseEN : Γ ⊆ coClone_IS12 → eqRel ∈ closNeq Γ := by
      intro hsub
      rw [Set.not_subset] at hEN
      obtain ⟨R, hRΓ, hRnot⟩ := hEN
      have hflip : ¬ IsFlipToZeroClosed R :=
        fun hf => hRnot ((mem_closNeq_langENMinus_iff R).mpr hf)
      simp only [isFlipToZeroClosed_iff, not_forall] at hflip
      obtain ⟨t, htR, i, ⟨s, hsR, hsi⟩, hupd⟩ := hflip
      by_cases hexj : ∃ j : Fin R.arity, j ≠ i ∧ ∀ a ∈ R.rel, a i = a j
      · obtain ⟨j, hji, hsame⟩ := hexj
        have hti : t i = true := by
          cases h : t i
          · exfalso; apply hupd; convert htR using 1; funext k
            by_cases hk : k = i <;> simp [Function.update, hk, h]
          · rfl
        let scope : Fin R.arity → Fin eqRel.arity ⊕ Fin R.arity := fun k =>
          if k = i then Sum.inl ⟨0, by decide⟩ else if k =
            j then Sum.inl ⟨1, by decide⟩ else Sum.inr k
        have hdef : eqRel ∈ closNeq {R} := by
          refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩], ?_, fun a => ?_⟩
          · intro p; fin_cases p
            · exact ⟨_, List.mem_singleton_self _, i, by simp [scope]⟩
            · exact ⟨_, List.mem_singleton_self _, j, by simp [scope, hji]⟩
          · simp only [List.mem_singleton, forall_eq, RelAtom.eval_iff]
            constructor
            · intro ha
              have ha' : a ⟨0, by decide⟩ = a ⟨1, by decide⟩ := ha
              cases h0 : a ⟨0, by decide⟩
              · refine ⟨s, ?_⟩
                have hsc : Sum.elim a s ∘ scope = s := by
                  funext k; rw [Function.comp_apply]; dsimp only [scope]
                  split_ifs with h1 h2
                  · rw [h1, Sum.elim_inl, h0, hsi]
                  · rw [h2, Sum.elim_inl, ← ha', h0, ← hsame s hsR, hsi]
                  · rfl
                change (Sum.elim a s ∘ scope) ∈ R.rel
                rwa [hsc]
              · refine ⟨t, ?_⟩
                have hsc : Sum.elim a t ∘ scope = t := by
                  funext k; rw [Function.comp_apply]; dsimp only [scope]
                  split_ifs with h1 h2
                  · rw [h1, Sum.elim_inl, h0, hti]
                  · rw [h2, Sum.elim_inl, ← ha', h0, ← hsame t htR, hti]
                  · rfl
                change (Sum.elim a t ∘ scope) ∈ R.rel
                rwa [hsc]
            · rintro ⟨b, hb⟩
              have h := hsame (Sum.elim a b ∘ scope) hb
              rw [Function.comp_apply, Function.comp_apply] at h
              simp only [scope, ↓reduceIte, hji, Sum.elim_inl] at h
              exact h
        exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hRΓ) hdef
      · exfalso
        push Not at hexj
        have hti : t i = true := by
          cases h : t i
          · exfalso; apply hupd; convert htR using 1; funext k
            by_cases hk : k = i <;> simp [Function.update, hk, h]
          · rfl
        have hpick : ∀ j : Fin R.arity, ∃ u ∈ R.rel, j ≠ i → u i ≠ u j := fun j => by
          by_cases hji : j = i
          · exact ⟨s, hsR, fun h => (h hji).elim⟩
          · obtain ⟨u, hu, hne⟩ := hexj j hji
            exact ⟨u, hu, fun _ => hne⟩
        choose u hu hu_ne using hpick
        let n := 2 + R.arity
        let rows : Fin n → Fin R.arity → Bool := fun r =>
          if h0 : r.val = 0 then t
          else if h1 : r.val = 1 then s
          else u ⟨r.val - 2, by omega⟩
        have hrows : ∀ r : Fin n, rows r ∈ R.rel := by
          intro r; simp only [rows]; split_ifs; exacts [htR, hsR, hu _]
        have hr0 : rows ⟨0, by omega⟩ = t := rfl
        have hr1 : rows ⟨1, by omega⟩ = s := rfl
        have hru : ∀ j : Fin R.arity, rows ⟨j.val + 2, by omega⟩ = u j := fun j => by
          simp [rows]
        let f : (Fin n → Bool) → Bool := fun x =>
          x ⟨0, by omega⟩ &&
            (x ⟨1, by omega⟩ || !(decide (∀ j : Fin R.arity, x ⟨j.val + 2, by omega⟩ = u j i)))
        have hfEN : IsPolEN f := by
          refine ⟨by dsimp only [f]; rw [Bool.true_and, Bool.true_or], ⟨0, by omega⟩,
            fun x hx => by dsimp only [f]; rw [hx, Bool.false_and]⟩
        have hfR : IsPolymorphism f R.rel :=
          isPolymorphism_of_mem_clos (hsub hRΓ) ⟨by omega, fun Q hQ =>
            isPolymorphism_langENMinus_of_isPolEN hfEN Q hQ⟩
        have hres := hfR rows hrows
        have heq_upd : (fun k => f (fun r => rows r k)) = Function.update t i false := by
          funext k
          by_cases hki : k = i
          · subst hki; dsimp only [f]; rw [hr0, hr1, hti, hsi]; simp [hru]
          · simp only [Function.update_of_ne hki]
            cases htk : t k
            · dsimp only [f]; rw [hr0, htk]; rfl
            · have hne_k := hu_ne k hki
              have hdec : decide (∀ j : Fin R.arity, u j k = u j i) = false :=
                decide_eq_false (fun hall => hne_k (hall k).symm)
              dsimp only [f]; rw [hr0, hr1, htk]; simp [hru, hdec]
        rw [heq_upd] at hres
        exact hupd hres
    -- Now apply `clone_five_way_dichotomy` to `polClone Γ`!
    rcases clone_five_way_dichotomy (polClone Γ) with hM | hD | hL | hPolEP | hPolEN
    · -- All polymorphisms are monotone ⇒ `impRel ∈ clos Γ`!
      have himp : impRel ∈ clos Γ := mem_clos_of_polymorphisms fun n f hf a ha => by
        have hle : (fun j => a j ⟨0, by decide⟩) ≤ (fun j => a j ⟨1, by decide⟩) := fun j => by
          have hj : a j ⟨0, by decide⟩ = true → a j ⟨1, by decide⟩ = true := ha j
          cases h0 : a j ⟨0, by decide⟩ <;> cases h1 : a j ⟨1, by decide⟩ <;> simp_all
        change f (fun j => a j ⟨0, by decide⟩) = true → f (fun j => a j ⟨1, by decide⟩) = true
        intro h0
        have := hM n (polClone Γ |>.arity_pos hf) f hf hle
        rw [h0] at this
        cases h : f (fun j => a j ⟨1, by decide⟩)
        · rw [h] at this; exact absurd this (by decide)
        · rfl
      exact eqRel_mem_closNeq_of_impRel himp
    · -- All polymorphisms are self-dual ⇒ `neqRel ∈ clos Γ`!
      have hneq : neqRel ∈ clos Γ := mem_clos_of_polymorphisms fun n f hf a ha => by
        have harg : (fun j => a j ⟨1, by decide⟩) = fun j => !(a j ⟨0, by decide⟩) :=
          funext fun j => by
          have hj : a j ⟨0, by decide⟩ ≠ a j ⟨1, by decide⟩ := ha j
          cases h0 : a j ⟨0, by decide⟩ <;> cases h1 : a j ⟨1, by decide⟩ <;> simp_all
        change f (fun j => a j ⟨0, by decide⟩) ≠ f (fun j => a j ⟨1, by decide⟩)
        rw [harg, hD n (polClone Γ |>.arity_pos hf) f hf]
        cases f (fun j => a j ⟨0, by decide⟩) <;> decide
      exact eqRel_mem_closNeq_of_neqRel hneq
    · -- All polymorphisms are affine ⇒ `even4Rel ∈ clos Γ`!
      have hev4 : even4Rel ∈ clos Γ := mem_clos_of_polymorphisms fun n f hf a ha => by
        have harg : (fun j => a j ⟨3, by decide⟩) =
            (fun j => a j ⟨0, by decide⟩) + (fun j => a j ⟨1, by decide⟩) +
            (fun j => a j ⟨2, by decide⟩) := by
          funext j
          have hj : (a j ⟨0, by decide⟩ ^^ a j ⟨1, by decide⟩ ^^
              a j ⟨2, by decide⟩ ^^ a j ⟨3, by decide⟩) = false := ha j
          simp only [Pi.add_apply, Bool.add_eq_xor]
          cases h0 : a j ⟨0, by decide⟩ <;> cases h1 : a j ⟨1, by decide⟩ <;>
            cases h2 : a j ⟨2, by decide⟩ <;> cases h3 : a j ⟨3, by decide⟩ <;> simp_all
        change (f (fun j => a j ⟨0, by decide⟩) ^^ f (fun j => a j ⟨1, by decide⟩) ^^
            f (fun j => a j ⟨2, by decide⟩) ^^ f (fun j => a j ⟨3, by decide⟩)) = false
        rw [harg, hL n (polClone Γ |>.arity_pos hf) f hf]
        simp only [Bool.add_eq_xor]
        cases f (fun j => a j ⟨0, by decide⟩) <;> cases f (fun j => a j ⟨1, by decide⟩) <;>
          cases f (fun j => a j ⟨2, by decide⟩) <;> decide
      exact eqRel_mem_closNeq_of_even4Rel hev4
    · -- `Pol(EP) ⊆ polClone Γ` ⇒ `Γ ⊆ coClone_IS02`!
      refine hcaseEP fun R hR => mem_clos_of_polymorphisms fun n f hf => ?_
      have hfEP : IsPolEP f := by
        refine ⟨?_, ?_⟩
        · exact hf.2 falseRel (Or.inl rfl) (fun _ _ => false) (fun _ => rfl)
        · by_contra hno
          push Not at hno
          choose a hai hfa using hno
          have hpol := hf.2 (posClauseRel n) (Or.inr ⟨n, rfl⟩) (fun j k => a k j)
            (fun j => ⟨j, hai j⟩)
          obtain ⟨k, hk⟩ := hpol
          exact hfa k hk
      exact (hPolEP n hf.1 f hfEP).2 R hR
    · -- `Pol(EN) ⊆ polClone Γ` ⇒ `Γ ⊆ coClone_IS12`!
      refine hcaseEN fun R hR => mem_clos_of_polymorphisms fun n f hf => ?_
      have hfEN : IsPolEN f := by
        refine ⟨?_, ?_⟩
        · exact hf.2 trueRel (Or.inl rfl) (fun _ _ => true) (fun _ => rfl)
        · by_contra hno
          push Not at hno
          choose a hai hfa using hno
          have hpol := hf.2 (negClauseRel n) (Or.inr ⟨n, rfl⟩) (fun j k => a k j)
            (fun j => ⟨j, hai j⟩)
          obtain ⟨k, hk⟩ := hpol
          exact hfa k hk
      exact (hPolEN n hf.1 f hfEN).2 R hR
  exact ⟨heq, ((lemma_weak_def Γ).2.1 heq).symm⟩

/-! ### Schaefer Characterization and Post's Lattice Exhaustiveness -/

/-- `andOp` preserves every Horn clause and unit clause, hence every relation in `coClone_IE2`. -/
private theorem andOp_preserves_IE2 {R : BooleanRelation} (hR : R ∈ coClone_IE2) :
    IsPolymorphism andOp R.rel := by
  have hbase : ∀ Q ∈ ({falseRel, trueRel} ∪ Set.range hornClauseRel : Set BooleanRelation),
      IsPolymorphism andOp Q.rel := by
    intro Q hQ a ha
    rcases hQ with (rfl | rfl) | ⟨k, rfl⟩
    · change (a 0 ⟨0, Nat.zero_lt_one⟩ && a 1 ⟨0, Nat.zero_lt_one⟩) = false
      have h0 : a 0 ⟨0, Nat.zero_lt_one⟩ = false := ha 0
      simp [h0]
    · change (a 0 ⟨0, Nat.zero_lt_one⟩ && a 1 ⟨0, Nat.zero_lt_one⟩) = true
      have h0 : a 0 ⟨0, Nat.zero_lt_one⟩ = true := ha 0
      have h1 : a 1 ⟨0, Nat.zero_lt_one⟩ = true := ha 1
      simp [h0, h1]
    · rcases ha 0 with ⟨i, hi⟩ | hlast
      · left; exact ⟨i, by simp [andOp, hi]⟩
      · rcases ha 1 with ⟨i, hi⟩ | hlast'
        · left; exact ⟨i, by simp [andOp, hi]⟩
        · right; simp [andOp, hlast, hlast']
  exact isPolymorphism_of_mem_clos hR ⟨by decide, hbase⟩

/-- `orOp` preserves every dual-Horn clause and unit clause, hence every relation in
`coClone_IV2`. -/
private theorem orOp_preserves_IV2 {R : BooleanRelation} (hR : R ∈ coClone_IV2) :
    IsPolymorphism orOp R.rel := by
  have hbase : ∀ Q ∈ ({falseRel, trueRel} ∪ Set.range dualHornClauseRel : Set BooleanRelation),
      IsPolymorphism orOp Q.rel := by
    intro Q hQ a ha
    rcases hQ with (rfl | rfl) | ⟨k, rfl⟩
    · change (a 0 ⟨0, Nat.zero_lt_one⟩ || a 1 ⟨0, Nat.zero_lt_one⟩) = false
      have h0 : a 0 ⟨0, Nat.zero_lt_one⟩ = false := ha 0
      have h1 : a 1 ⟨0, Nat.zero_lt_one⟩ = false := ha 1
      simp [h0, h1]
    · change (a 0 ⟨0, Nat.zero_lt_one⟩ || a 1 ⟨0, Nat.zero_lt_one⟩) = true
      have h0 : a 0 ⟨0, Nat.zero_lt_one⟩ = true := ha 0
      simp [h0]
    · rcases ha 0 with ⟨i, hi⟩ | hlast
      · left; exact ⟨i, by simp [orOp, hi]⟩
      · rcases ha 1 with ⟨i, hi⟩ | hlast'
        · left; exact ⟨i, by simp [orOp, hi]⟩
        · right; simp [orOp, hlast, hlast']
  exact isPolymorphism_of_mem_clos hR ⟨by decide, hbase⟩

/-- `majority 3` preserves every 2-clause and unit clause, hence every relation in `coClone_ID2`. -/
private theorem majority_preserves_ID2 {R : BooleanRelation} (hR : R ∈ coClone_ID2) :
    IsPolymorphism (Cslib.majority 3) R.rel := by
  have hbase : ∀ Q ∈ ({falseRel, trueRel} ∪
      Set.range (fun p : Bool × Bool => twoClauseRel p.1 p.2) : Set BooleanRelation),
      IsPolymorphism (Cslib.majority 3) Q.rel := by
    intro Q hQ a ha
    rcases hQ with (rfl | rfl) | ⟨⟨b1, b2⟩, rfl⟩
    · have h0 : a 0 ⟨0, Nat.zero_lt_one⟩ = false := ha 0
      have h1 : a 1 ⟨0, Nat.zero_lt_one⟩ = false := ha 1
      have h2 : a 2 ⟨0, Nat.zero_lt_one⟩ = false := ha 2
      change Cslib.majority 3 (fun j => a j ⟨0, Nat.zero_lt_one⟩) = false
      have heq : (fun j : Fin 3 => a j ⟨0, Nat.zero_lt_one⟩) = fun _ => false := funext fun j => by
        fin_cases j <;> assumption
      rw [heq]; decide
    · have h0 : a 0 ⟨0, Nat.zero_lt_one⟩ = true := ha 0
      have h1 : a 1 ⟨0, Nat.zero_lt_one⟩ = true := ha 1
      have h2 : a 2 ⟨0, Nat.zero_lt_one⟩ = true := ha 2
      change Cslib.majority 3 (fun j => a j ⟨0, Nat.zero_lt_one⟩) = true
      have heq : (fun j : Fin 3 => a j ⟨0, Nat.zero_lt_one⟩) = fun _ => true := funext fun j => by
        fin_cases j <;> assumption
      rw [heq]; decide
    · have h0 : a 0 ⟨0, Nat.zero_lt_two⟩ = b1 ∨ a 0 ⟨1, Nat.one_lt_two⟩ = b2 := ha 0
      have h1 : a 1 ⟨0, Nat.zero_lt_two⟩ = b1 ∨ a 1 ⟨1, Nat.one_lt_two⟩ = b2 := ha 1
      have h2 : a 2 ⟨0, Nat.zero_lt_two⟩ = b1 ∨ a 2 ⟨1, Nat.one_lt_two⟩ = b2 := ha 2
      change Cslib.majority 3 (fun j => a j ⟨0, Nat.zero_lt_two⟩) = b1 ∨
        Cslib.majority 3 (fun j => a j ⟨1, Nat.one_lt_two⟩) = b2
      have heq0 : (fun j : Fin 3 => a j ⟨0, Nat.zero_lt_two⟩) =
          ![a 0 ⟨0, Nat.zero_lt_two⟩, a 1 ⟨0, Nat.zero_lt_two⟩, a 2 ⟨0, Nat.zero_lt_two⟩] := by
        ext j; fin_cases j <;> rfl
      have heq1 : (fun j : Fin 3 => a j ⟨1, Nat.one_lt_two⟩) =
          ![a 0 ⟨1, Nat.one_lt_two⟩, a 1 ⟨1, Nat.one_lt_two⟩, a 2 ⟨1, Nat.one_lt_two⟩] := by
        ext j; fin_cases j <;> rfl
      rw [heq0, heq1]
      have hmaj : ∀ x0 x1 x2 y0 y1 y2 b1 b2 : Bool,
          (x0 = b1 ∨ y0 = b2) → (x1 = b1 ∨ y1 = b2) → (x2 = b1 ∨ y2 = b2) →
          Cslib.majority 3 ![x0, x1, x2] = b1 ∨ Cslib.majority 3 ![y0, y1, y2] = b2 := by decide
      exact hmaj _ _ _ _ _ _ b1 b2 h0 h1 h2
  exact isPolymorphism_of_mem_clos hR ⟨by decide, hbase⟩

/-- `parity 3` preserves every affine equation, hence every relation in `coClone_IL2`. -/
private theorem parity_preserves_IL2 {R : BooleanRelation} (hR : R ∈ coClone_IL2) :
    IsPolymorphism (Cslib.parity 3) R.rel := by
  have hbase : ∀ Q ∈ (Set.range fun p : ℕ × Bool => affineEqRel p.1 p.2),
      IsPolymorphism (Cslib.parity 3) Q.rel := by
    rintro _ ⟨⟨k, b⟩, rfl⟩ a ha
    have hfold : ∀ (m : ℕ) (f₀ f₁ f₂ : Fin m → Bool),
        ((List.ofFn fun i => f₀ i ^^ f₁ i ^^ f₂ i).foldr xor false) =
        (((List.ofFn f₀).foldr xor false) ^^ ((List.ofFn f₁).foldr xor false) ^^
        ((List.ofFn f₂).foldr xor false)) := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ih =>
        intro f₀ f₁ f₂
        simp only [List.ofFn_succ, List.foldr_cons]
        rw [ih (fun i => f₀ i.succ) (fun i => f₁ i.succ) (fun i => f₂ i.succ)]
        cases f₀ 0 <;> cases f₁ 0 <;> cases f₂ 0 <;>
          cases ((List.ofFn fun i : Fin m => f₀ i.succ).foldr xor false) <;>
          cases ((List.ofFn fun i : Fin m => f₁ i.succ).foldr xor false) <;>
          cases ((List.ofFn fun i : Fin m => f₂ i.succ).foldr xor false) <;> rfl
    have hpar : ∀ x y z : Bool, Cslib.parity 3 ![x, y, z] = (x ^^ y ^^ z) := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    have hEq : (fun i => Cslib.parity 3 (fun j => a j i)) =
        fun i => a 0 i ^^ a 1 i ^^ a 2 i := by
      funext i
      have ha' : (fun j : Fin 3 => a j i) = ![a 0 i, a 1 i, a 2 i] := by
        ext j; fin_cases j <;> rfl
      rw [ha', hpar]
    change ((List.ofFn fun i => Cslib.parity 3 (fun j => a j i)).foldr xor false) = b
    have h0 : (List.ofFn (a 0)).foldr xor false = b := ha 0
    have h1 : (List.ofFn (a 1)).foldr xor false = b := ha 1
    have h2 : (List.ofFn (a 2)).foldr xor false = b := ha 2
    rw [hEq, hfold, h0, h1, h2]
    cases b <;> rfl
  exact isPolymorphism_of_mem_clos hR ⟨by decide, hbase⟩

/-- Helper: build a relation in `clos S` from a finite list of relations in `clos S` whose
conjunction equals `R.rel`. -/
private theorem mem_clos_of_list_conj {S : Set BooleanRelation} {R : BooleanRelation}
    (Ps : List ((Fin R.arity → Bool) → Prop))
    (hPs : ∀ P ∈ Ps, (⟨R.arity, {a | P a}⟩ : BooleanRelation) ∈ clos S)
    (heq : ∀ a : Fin R.arity → Bool, a ∈ R.rel ↔ ∀ P ∈ Ps, P a) :
    R ∈ clos S := by
  let T : Set BooleanRelation := {Q | ∃ P ∈ Ps, Q = ⟨R.arity, {a | P a}⟩} ∪ {trivialRel}
  have hT : T ⊆ clos S := by
    intro Q hQ
    rcases hQ with ⟨P, hP, rfl⟩ | rfl
    · exact hPs P hP
    · exact trivialRel_mem_clos S
  have hR_in_T : R ∈ closNeq T := by
    let atoms : List (RelAtom (T ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
      Ps.attach.map (fun ⟨P, hP⟩ =>
        ⟨⟨R.arity, {a | P a}⟩, Or.inl (Or.inl ⟨P, hP, rfl⟩), Sum.inl⟩) ++
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩
    refine ⟨0, atoms, fun i => ?_, fun a => ?_⟩
    · refine ⟨⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩, ?_,
        ⟨0, Nat.zero_lt_one⟩, rfl⟩
      simp only [atoms, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨i, rfl⟩
    · rw [heq]
      constructor
      · intro ha
        refine ⟨Fin.elim0, fun c hc => ?_⟩
        simp only [atoms, List.mem_append, List.mem_map, List.mem_attach, true_and,
          List.mem_finRange, Subtype.exists] at hc
        rcases hc with ⟨P, hP, rfl⟩ | ⟨i, rfl⟩
        · exact ha P hP
        · exact Set.mem_univ _
      · rintro ⟨_, hb⟩ P hP
        have hm : ⟨⟨R.arity, {a | P a}⟩, Or.inl (Or.inl ⟨P, hP, rfl⟩), Sum.inl⟩ ∈ atoms := by
          simp only [atoms, List.mem_append, List.mem_map, List.mem_attach, true_and,
            Subtype.exists]
          exact Or.inl ⟨P, hP, rfl⟩
        exact hb _ hm
  exact clos_idem S ▸ closNeq_subset_clos (clos S) (closNeq_mono hT hR_in_T)

/-- A relation preserved by `andOp` lies in `coClone_IE2`. -/
theorem mem_coClone_IE2_of_and {R : BooleanRelation}
    (h : IsPolymorphism andOp R.rel) : R ∈ coClone_IE2 := by
  classical
  obtain ⟨φ, hhorn, heval⟩ := (isPolymorphism_and_iff_exists_hornCNF R.rel).mp h
  let S : Set BooleanRelation := {falseRel, trueRel} ∪ Set.range hornClauseRel
  refine mem_clos_of_list_conj (φ.map fun c a => c.eval a = true) ?_ (fun a => ?_)
  · intro P hP
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hP
    have hch : c.IsHorn := hhorn c hc
    let negVars : List (Fin R.arity) := (c.filter fun l => !l.2).map Prod.fst
    let posVars : List (Fin R.arity) := (c.filter fun l => l.2).map Prod.fst
    have hpos_le : posVars.length ≤ 1 := by
      simpa [posVars, Clause.IsHorn, List.countP_eq_length_filter] using hch
    have hceval (a : Fin R.arity → Bool) :
        c.eval a = true ↔ (∃ x ∈ negVars, a x = false) ∨ (∃ y ∈ posVars, a y = true) := by
      rw [Clause.eval_eq_true_iff]
      simp only [negVars, posVars, List.mem_map, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨x, b⟩, hxb, hab⟩
        cases b
        · left; exact ⟨x, ⟨(x, false), ⟨hxb, rfl⟩, rfl⟩, hab⟩
        · right; exact ⟨x, ⟨(x, true), ⟨hxb, rfl⟩, rfl⟩, hab⟩
      · rintro (⟨x, ⟨⟨v, b⟩, ⟨hvb, hb⟩, rfl⟩, hax⟩ | ⟨y, ⟨⟨v, b⟩, ⟨hvb, hb⟩, rfl⟩, hay⟩)
        · exact ⟨(v, b), hvb, by cases b <;> simp_all⟩
        · exact ⟨(v, b), hvb, by cases b <;> simp_all⟩
    let pad : List (RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1)) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩
    rcases hpos : posVars with _ | ⟨y, tl⟩
    · let a1 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1) :=
        ⟨hornClauseRel negVars.length, Or.inl (Or.inl (Or.inr ⟨negVars.length, rfl⟩)), fun p =>
          if hp : p.val < negVars.length then Sum.inl (negVars[p.val]'hp) else Sum.inr 0⟩
      let a2 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1) :=
        ⟨falseRel, Or.inl (Or.inl (Or.inl (Or.inl rfl))), fun _ => Sum.inr 0⟩
      refine ⟨1, a1 :: a2 :: pad, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr (Or.inr ⟨i, rfl⟩)
      · rw [Set.mem_ofPred_eq, hceval, hpos]
        simp only [List.not_mem_nil, false_and, exists_false, or_false]
        constructor
        · rintro ⟨x, hx, hax⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          refine ⟨fun _ => false, fun c hc => ?_⟩
          simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with rfl | rfl | ⟨i, rfl⟩
          · left; refine ⟨⟨idx, hidx⟩, ?_⟩
            change Sum.elim a (fun _ => false)
              (if hp : idx < negVars.length then Sum.inl (negVars[idx]'hp) else Sum.inr 0) = false
            simp [hidx, hax]
          · rfl
          · exact Set.mem_univ _
        · rintro ⟨b, hb⟩
          have h1 := hb a1 List.mem_cons_self
          have hb0 : b 0 = false := hb a2 (List.mem_cons_of_mem _ List.mem_cons_self)
          rcases h1 with ⟨idx, hidx⟩ | hlast
          · refine ⟨negVars[idx.val]'idx.isLt, List.getElem_mem idx.isLt, ?_⟩
            change Sum.elim a b
              (if hp : idx.val < negVars.length then Sum.inl (negVars[idx.val]'hp) else Sum.inr 0)
              = false at hidx
            simpa [idx.isLt] using hidx
          · change Sum.elim a b
              (if hp : negVars.length < negVars.length then
                Sum.inl (negVars[negVars.length]'hp) else Sum.inr 0) = true at hlast
            simp [hb0] at hlast
    · have htl : tl = [] := by
        rw [hpos, List.length_cons] at hpos_le
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst htl
      let a1 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1) :=
        ⟨hornClauseRel negVars.length, Or.inl (Or.inl (Or.inr ⟨negVars.length, rfl⟩)), fun p =>
          if hp : p.val < negVars.length then Sum.inl (negVars[p.val]'hp) else Sum.inl y⟩
      refine ⟨1, a1 :: pad, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨i, rfl⟩
      · rw [Set.mem_ofPred_eq, hceval, hpos]
        simp only [List.mem_singleton, exists_eq_left]
        constructor
        · intro h
          refine ⟨fun _ => false, fun c hc => ?_⟩
          simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with rfl | ⟨i, rfl⟩
          · rcases h with ⟨x, hx, hax⟩ | hay
            · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
              left; refine ⟨⟨idx, hidx⟩, ?_⟩
              change Sum.elim a (fun _ => false)
                (if hp : idx < negVars.length then Sum.inl (negVars[idx]'hp) else Sum.inl y) = false
              simp [hidx, hax]
            · right
              change Sum.elim a (fun _ => false)
                (if hp : negVars.length < negVars.length then
                  Sum.inl (negVars[negVars.length]'hp) else Sum.inl y) = true
              simp [hay]
          · exact Set.mem_univ _
        · rintro ⟨b, hb⟩
          have h1 := hb a1 List.mem_cons_self
          rcases h1 with ⟨idx, hidx⟩ | hlast
          · left; refine ⟨negVars[idx.val]'idx.isLt, List.getElem_mem idx.isLt, ?_⟩
            change Sum.elim a b
              (if hp : idx.val < negVars.length then Sum.inl (negVars[idx.val]'hp) else Sum.inl y)
              = false at hidx
            simpa [idx.isLt] using hidx
          · right
            change Sum.elim a b
              (if hp : negVars.length < negVars.length then
                Sum.inl (negVars[negVars.length]'hp) else Sum.inl y) = true at hlast
            simpa using hlast
  · rw [heval a, CNF.eval_eq_true_iff]
    simp

/-- A relation preserved by `orOp` lies in `coClone_IV2`. -/
theorem mem_coClone_IV2_of_or {R : BooleanRelation}
    (h : IsPolymorphism orOp R.rel) : R ∈ coClone_IV2 := by
  classical
  obtain ⟨φ, hdhorn, heval⟩ := (isPolymorphism_or_iff_exists_dualHornCNF R.rel).mp h
  let S : Set BooleanRelation := {falseRel, trueRel} ∪ Set.range dualHornClauseRel
  refine mem_clos_of_list_conj (φ.map fun c a => c.eval a = true) ?_ (fun a => ?_)
  · intro P hP
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hP
    have hcd : c.IsDualHorn := (CNF.isDualHorn_iff φ).mp hdhorn c hc
    let posVars : List (Fin R.arity) := (c.filter fun l => l.2).map Prod.fst
    let negVars : List (Fin R.arity) := (c.filter fun l => !l.2).map Prod.fst
    have hneg_le : negVars.length ≤ 1 := by
      change ((c.filter fun l => !l.2).map Prod.fst).length ≤ 1
      rw [List.length_map]
      have hcd' : (List.filter (fun x => x.negate.2) c).length ≤ 1 := by
        simpa [Clause.IsDualHorn, Clause.IsHorn, Clause.flip, List.countP_eq_length_filter,
          List.filter_map, Function.comp_def] using hcd
      exact hcd'
    have hceval (a : Fin R.arity → Bool) :
        c.eval a = true ↔ (∃ x ∈ posVars, a x = true) ∨ (∃ y ∈ negVars, a y = false) := by
      rw [Clause.eval_eq_true_iff]
      simp only [posVars, negVars, List.mem_map, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨x, b⟩, hxb, hab⟩
        cases b
        · right; exact ⟨x, ⟨(x, false), ⟨hxb, rfl⟩, rfl⟩, hab⟩
        · left; exact ⟨x, ⟨(x, true), ⟨hxb, rfl⟩, rfl⟩, hab⟩
      · rintro (⟨x, ⟨⟨v, b⟩, ⟨hvb, hb⟩, rfl⟩, hax⟩ | ⟨y, ⟨⟨v, b⟩, ⟨hvb, hb⟩, rfl⟩, hay⟩)
        · exact ⟨(v, b), hvb, by cases b <;> simp_all⟩
        · exact ⟨(v, b), hvb, by cases b <;> simp_all⟩
    let pad : List (RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1)) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩
    rcases hneg : negVars with _ | ⟨y, tl⟩
    · let a1 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1) :=
        ⟨dualHornClauseRel posVars.length, Or.inl (Or.inl (Or.inr ⟨posVars.length, rfl⟩)), fun p =>
          if hp : p.val < posVars.length then Sum.inl (posVars[p.val]'hp) else Sum.inr 0⟩
      let a2 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1) :=
        ⟨trueRel, Or.inl (Or.inl (Or.inl (Or.inr rfl))), fun _ => Sum.inr 0⟩
      refine ⟨1, a1 :: a2 :: pad, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr (Or.inr ⟨i, rfl⟩)
      · rw [Set.mem_ofPred_eq, hceval, hneg]
        simp only [List.not_mem_nil, false_and, exists_false, or_false]
        constructor
        · rintro ⟨x, hx, hax⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          refine ⟨fun _ => true, fun c hc => ?_⟩
          simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with rfl | rfl | ⟨i, rfl⟩
          · left; refine ⟨⟨idx, hidx⟩, ?_⟩
            change Sum.elim a (fun _ => true)
              (if hp : idx < posVars.length then Sum.inl (posVars[idx]'hp) else Sum.inr 0) = true
            simp [hidx, hax]
          · rfl
          · exact Set.mem_univ _
        · rintro ⟨b, hb⟩
          have h1 := hb a1 List.mem_cons_self
          have hb0 : b 0 = true := hb a2 (List.mem_cons_of_mem _ List.mem_cons_self)
          rcases h1 with ⟨idx, hidx⟩ | hlast
          · refine ⟨posVars[idx.val]'idx.isLt, List.getElem_mem idx.isLt, ?_⟩
            change Sum.elim a b
              (if hp : idx.val < posVars.length then Sum.inl (posVars[idx.val]'hp) else Sum.inr 0)
              = true at hidx
            simpa [idx.isLt] using hidx
          · change Sum.elim a b
              (if hp : posVars.length < posVars.length then
                Sum.inl (posVars[posVars.length]'hp) else Sum.inr 0) = false at hlast
            simp [hb0] at hlast
    · have htl : tl = [] := by
        rw [hneg, List.length_cons] at hneg_le
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst htl
      let a1 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 1) :=
        ⟨dualHornClauseRel posVars.length, Or.inl (Or.inl (Or.inr ⟨posVars.length, rfl⟩)), fun p =>
          if hp : p.val < posVars.length then Sum.inl (posVars[p.val]'hp) else Sum.inl y⟩
      refine ⟨1, a1 :: pad, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨i, rfl⟩
      · rw [Set.mem_ofPred_eq, hceval, hneg]
        simp only [List.mem_singleton, exists_eq_left]
        constructor
        · intro h
          refine ⟨fun _ => true, fun c hc => ?_⟩
          simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with rfl | ⟨i, rfl⟩
          · rcases h with ⟨x, hx, hax⟩ | hay
            · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
              left; refine ⟨⟨idx, hidx⟩, ?_⟩
              change Sum.elim a (fun _ => true)
                (if hp : idx < posVars.length then Sum.inl (posVars[idx]'hp) else Sum.inl y) = true
              simp [hidx, hax]
            · right
              change Sum.elim a (fun _ => true)
                (if hp : posVars.length < posVars.length then
                  Sum.inl (posVars[posVars.length]'hp) else Sum.inl y) = false
              simp [hay]
          · exact Set.mem_univ _
        · rintro ⟨b, hb⟩
          have h1 := hb a1 List.mem_cons_self
          rcases h1 with ⟨idx, hidx⟩ | hlast
          · left; refine ⟨posVars[idx.val]'idx.isLt, List.getElem_mem idx.isLt, ?_⟩
            change Sum.elim a b
              (if hp : idx.val < posVars.length then Sum.inl (posVars[idx.val]'hp) else Sum.inl y)
              = true at hidx
            simpa [idx.isLt] using hidx
          · right
            change Sum.elim a b
              (if hp : posVars.length < posVars.length then
                Sum.inl (posVars[posVars.length]'hp) else Sum.inl y) = false at hlast
            simpa using hlast
  · rw [heval a, CNF.eval_eq_true_iff]
    simp

/-- A relation preserved by `majority 3` lies in `coClone_ID2`. -/
theorem mem_coClone_ID2_of_majority {R : BooleanRelation}
    (h : IsPolymorphism (Cslib.majority 3) R.rel) : R ∈ coClone_ID2 := by
  classical
  obtain ⟨φ, hwidth, heval⟩ := (isPolymorphism_majority_iff_exists_twoCNF R.rel).mp h
  let S : Set BooleanRelation := {falseRel, trueRel} ∪
    Set.range fun p : Bool × Bool => twoClauseRel p.1 p.2
  refine mem_clos_of_list_conj (φ.map fun c a => c.eval a = true) ?_ (fun a => ?_)
  · intro P hP
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hP
    have hclen := hwidth c hc
    let pad : List (RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩
    rcases c with _ | ⟨⟨x, bx⟩, _ | ⟨⟨y, by_⟩, _ | _⟩⟩
    · exact closNeq_subset_clos _ (mem_closNeq_of_empty (by ext a; simp [Clause.eval]))
    · let U : BooleanRelation := if bx then trueRel else falseRel
      have hU : U ∈ S := by cases bx <;> simp [U, S]
      let a1 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 0) :=
        ⟨U, Or.inl (Or.inl hU), fun _ => Sum.inl x⟩
      refine ⟨0, a1 :: pad, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨i, rfl⟩
      · simp only [Set.mem_ofPred_eq, Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
        constructor
        · intro h
          refine ⟨Fin.elim0, fun c hc => ?_⟩
          simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with rfl | ⟨i, rfl⟩
          · cases bx
            · change a x = false; simpa [Literal.eval] using h
            · change a x = true; simpa [Literal.eval] using h
          · exact Set.mem_univ _
        · rintro ⟨_, hb⟩
          have h1 := hb a1 List.mem_cons_self
          cases bx
          · change a x = false at h1; simpa [Literal.eval] using h1
          · change a x = true at h1; simpa [Literal.eval] using h1
    · let a1 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 0) :=
        ⟨twoClauseRel bx by_, Or.inl (Or.inl (Or.inr ⟨(bx, by_), rfl⟩)),
          fun p => if p.val = 0 then Sum.inl x else Sum.inl y⟩
      refine ⟨0, a1 :: pad, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨i, rfl⟩
      · simp only [Set.mem_ofPred_eq, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true]
        constructor
        · intro h
          refine ⟨Fin.elim0, fun c hc => ?_⟩
          simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with rfl | ⟨i, rfl⟩
          · change a x = bx ∨ a y = by_; simpa [Literal.eval] using h
          · exact Set.mem_univ _
        · rintro ⟨_, hb⟩
          have h1 : a x = bx ∨ a y = by_ := hb a1 List.mem_cons_self
          simpa [Literal.eval] using h1
    · simp at hclen
  · rw [heval a, CNF.eval_eq_true_iff]; simp

/-- A relation preserved by `parity 3` lies in `coClone_IL2`. -/
theorem mem_coClone_IL2_of_parity {R : BooleanRelation}
    (h : IsPolymorphism (Cslib.parity 3) R.rel) : R ∈ coClone_IL2 := by
  classical
  obtain ⟨sys, heval⟩ := (isPolymorphism_parity_iff_exists_affineSystem R.rel).mp h
  let S : Set BooleanRelation := Set.range fun p : ℕ × Bool => affineEqRel p.1 p.2
  refine mem_clos_of_list_conj (sys.map fun eq a => eq.Holds a) ?_ (fun a => ?_)
  · intro P hP
    obtain ⟨eq, heq, rfl⟩ := List.mem_map.mp hP
    let pad : List (RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩
    let a1 : RelAtom ((S ∪ {trivialRel, eqRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin 0) :=
      ⟨affineEqRel eq.vars.length eq.rhs, Or.inl (Or.inl ⟨(eq.vars.length, eq.rhs), rfl⟩),
        fun p => Sum.inl (eq.vars[p.val]'p.isLt)⟩
    refine ⟨0, a1 :: pad, fun i => ?_, fun a => ?_⟩
    · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
        ⟨0, Nat.zero_lt_one⟩, rfl⟩
      simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨i, rfl⟩
    · have hmap : List.ofFn (fun p : Fin eq.vars.length => a (eq.vars[p.val]'p.isLt)) =
          eq.vars.map a := by
        refine List.ext_getElem (by simp) fun j hj _ => by simp
      constructor
      · intro h
        refine ⟨Fin.elim0, fun c hc => ?_⟩
        simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with rfl | ⟨i, rfl⟩
        · change (List.ofFn (fun p : Fin eq.vars.length => a (eq.vars[p.val]'p.isLt))).foldr
            xor false = eq.rhs
          rw [hmap]; exact h
        · exact Set.mem_univ _
      · rintro ⟨_, hb⟩
        have h1 : (List.ofFn (fun p : Fin eq.vars.length => a (eq.vars[p.val]'p.isLt))).foldr
            xor false = eq.rhs := hb a1 List.mem_cons_self
        rw [hmap] at h1; exact h1
  · rw [heval a, AffineSystem.Holds]; simp

/-- **Schaefer polymorphism characterization**: `Γ` is Schaefer iff `polClone Γ` contains one of
`andOp`, `orOp`, `majority 3`, or `parity 3`. -/
theorem isSchaefer_iff_exists_poly (Γ : Set BooleanRelation) :
    IsSchaefer Γ ↔
      andOp ∈ (polClone Γ).operations 2 ∨
      orOp ∈ (polClone Γ).operations 2 ∨
      Cslib.majority 3 ∈ (polClone Γ).operations 3 ∨
      Cslib.parity 3 ∈ (polClone Γ).operations 3 := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl ⟨by decide, fun R hR => andOp_preserves_IE2 (h hR)⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by decide, fun R hR => parity_preserves_IL2 (h hR)⟩))
    · exact Or.inr (Or.inl ⟨by decide, fun R hR => orOp_preserves_IV2 (h hR)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by decide, fun R hR => majority_preserves_ID2 (h hR)⟩))
  · rintro (h | h | h | h)
    · exact Or.inl fun R hR => mem_coClone_IE2_of_and (h.2 R hR)
    · exact Or.inr (Or.inr (Or.inl fun R hR => mem_coClone_IV2_of_or (h.2 R hR)))
    · exact Or.inr (Or.inr (Or.inr fun R hR => mem_coClone_ID2_of_majority (h.2 R hR)))
    · exact Or.inr (Or.inl fun R hR => mem_coClone_IL2_of_parity (h.2 R hR))

/-- Every non-Schaefer language satisfies `IN ⊆ ⟨Γ⟩`, and if it is not 1-valid then
`IN₂ ⊆ ⟨Γ⟩` or `II₀ ⊆ ⟨Γ⟩`. -/
theorem not_isSchaefer_coClone_bounds {Γ : Set BooleanRelation} (h : ¬ IsSchaefer Γ) :
    coClone_IN ⊆ clos Γ ∧
    ((¬ ∀ R ∈ Γ, R.rel.Nonempty → (fun _ => true) ∈ R.rel) →
      coClone_IN2 ⊆ clos Γ ∨ coClone_II0 ⊆ clos Γ) := by
  have hEU : ∀ n, 0 < n → ∀ f ∈ (polClone Γ).operations n, EssentiallyUnary f := by
    have hcl := (polClone Γ).classification
    rw [isSchaefer_iff_exists_poly] at h
    push Not at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases hcl with heu | ha | ho | hm | hp
    · exact heu
    · exact (h1 ha).elim
    · exact (h2 ho).elim
    · exact (h3 hm).elim
    · exact (h4 hp).elim
  have hIN : coClone_IN ⊆ clos Γ := by
    have hdup : dupRel ∈ clos Γ := mem_clos_of_polymorphisms fun n f hf => by
      obtain ⟨i, u, hu⟩ := hEU n hf.1 f hf
      intro a ha
      have hfu : (fun k => f (fun j => a j k)) = fun k => u (a i k) := funext fun k => hu _
      rw [hfu]
      have hai := ha i
      cases hu0 : u false <;> cases hu1 : u true
      · have hconst : (fun k => u (a i k)) = fun _ => false :=
          funext fun k => by cases a i k <;> assumption
        rw [hconst]
        change ¬(false = true ∧ false = false ∧ false = true) ∧
          ¬(false = false ∧ false = true ∧ false = false)
        decide
      · have hid : (fun k => u (a i k)) = a i :=
          funext fun k => by cases a i k <;> assumption
        rw [hid]; exact hai
      · have hai' : ¬(a i ⟨0, by decide⟩ = true ∧ a i ⟨1, by decide⟩ = false ∧
            a i ⟨2, by decide⟩ = true) ∧
            ¬(a i ⟨0, by decide⟩ = false ∧ a i ⟨1, by decide⟩ = true ∧
            a i ⟨2, by decide⟩ = false) := hai
        change ¬(u (a i ⟨0, by decide⟩) = true ∧ u (a i ⟨1, by decide⟩) = false ∧
            u (a i ⟨2, by decide⟩) = true) ∧
          ¬(u (a i ⟨0, by decide⟩) = false ∧ u (a i ⟨1, by decide⟩) = true ∧
            u (a i ⟨2, by decide⟩) = false)
        cases ha0 : a i ⟨0, by decide⟩ <;> cases ha1 : a i ⟨1, by decide⟩ <;>
          cases ha2 : a i ⟨2, by decide⟩ <;> simp_all
      · have hconst : (fun k => u (a i k)) = fun _ => true :=
          funext fun k => by cases a i k <;> assumption
        rw [hconst]
        change ¬(true = true ∧ true = false ∧ true = true) ∧
          ¬(true = false ∧ true = true ∧ true = false)
        decide
    exact clos_idem Γ ▸ clos_mono (Set.singleton_subset_iff.mpr hdup)
  refine ⟨hIN, fun hnot1 => ?_⟩
  have hno_c1 : (fun _ : Fin 1 → Bool => true) ∉ (polClone Γ).operations 1 := by
    intro hc1; apply hnot1; intro R hR ⟨t, ht⟩; exact hc1.2 R hR (fun _ => t) (fun _ => ht)
  by_cases hc0 : (fun _ : Fin 1 → Bool => false) ∈ (polClone Γ).operations 1
  · right
    have hno_not : notOp ∉ (polClone Γ).operations 1 := by
      intro hnot; apply hno_c1; convert (polClone Γ).comp_not hnot hc0 using 1
      funext x; rfl
    have hbase : ∀ Q ∈ ({dupRel, impRel, falseRel} : Set BooleanRelation), Q ∈ clos Γ := by
      intro Q hQ
      refine mem_clos_of_polymorphisms fun n f hf => ?_
      obtain ⟨i, u, hu⟩ := hEU n hf.1 f hf
      have hu_eq : (u = fun _ => false) ∨ (u = id) := by
        cases h0 : u false <;> cases h1 : u true
        · left; funext b; cases b <;> simp [h0, h1]
        · right; funext b; cases b <;> simp [h0, h1]
        · exfalso; apply hno_not
          have hd := (polClone Γ).diagonal hf.1 hf
          convert hd using 1; funext x; rw [hu]; cases hx0 : x 0 <;> simp [notOp, h0, h1, hx0]
        · exfalso; apply hno_c1
          have hd := (polClone Γ).diagonal hf.1 hf
          convert hd using 1; funext x; rw [hu]; cases x 0 <;> simp [h0, h1]
      intro a ha
      have hfu : (fun k => f (fun j => a j k)) = fun k => u (a i k) := funext fun k => hu _
      rw [hfu]
      rcases hu_eq with rfl | rfl
      · rcases hQ with rfl | rfl | rfl
        · change ¬(false = true ∧ false = false ∧ false = true) ∧
            ¬(false = false ∧ false = true ∧ false = false)
          decide
        · exact fun h => by cases h
        · rfl
      · exact ha i
    exact clos_idem Γ ▸ clos_mono hbase
  · left
    have hnae : naeRel ∈ clos Γ := mem_clos_of_polymorphisms fun n f hf => by
      obtain ⟨i, u, hu⟩ := hEU n hf.1 f hf
      have hu_eq : (u = id) ∨ (u = Bool.not) := by
        cases h0 : u false <;> cases h1 : u true
        · exfalso; apply hc0
          have hd := (polClone Γ).diagonal hf.1 hf
          convert hd using 1; funext x; rw [hu]; cases x 0 <;> simp [h0, h1]
        · left; funext b; cases b <;> simp [h0, h1]
        · right; funext b; cases b <;> simp [h0, h1]
        · exfalso; apply hno_c1
          have hd := (polClone Γ).diagonal hf.1 hf
          convert hd using 1; funext x; rw [hu]; cases x 0 <;> simp [h0, h1]
      intro a ha
      have hfu : (fun k => f (fun j => a j k)) = fun k => u (a i k) := funext fun k => hu _
      rw [hfu]
      rcases hu_eq with rfl | rfl
      · exact ha i
      · have hai' : ¬(a i ⟨0, by decide⟩ = false ∧ a i ⟨1, by decide⟩ = false ∧
            a i ⟨2, by decide⟩ = false) ∧
            ¬(a i ⟨0, by decide⟩ = true ∧ a i ⟨1, by decide⟩ = true ∧
            a i ⟨2, by decide⟩ = true) := ha i
        change ¬((!(a i ⟨0, by decide⟩)) = false ∧ (!(a i ⟨1, by decide⟩)) = false ∧
            (!(a i ⟨2, by decide⟩)) = false) ∧
          ¬((!(a i ⟨0, by decide⟩)) = true ∧ (!(a i ⟨1, by decide⟩)) = true ∧
            (!(a i ⟨2, by decide⟩)) = true)
        cases ha0 : a i ⟨0, by decide⟩ <;> cases ha1 : a i ⟨1, by decide⟩ <;>
          cases ha2 : a i ⟨2, by decide⟩ <;> simp_all
    exact clos_idem Γ ▸ clos_mono (Set.singleton_subset_iff.mpr hnae)

/-- If `C ⊆ clos Γ` for any `C ∈ {IS₁², IM, IR₁, ID, IL}`, then `t ∈ ⟨Γ⟩_≠` or `T ∈ ⟨Γ⟩_≠`. -/
theorem trivial_or_true_of_coClone_lower {Γ : Set BooleanRelation}
    (h : coClone_IS1_2 ⊆ clos Γ ∨ coClone_IM ⊆ clos Γ ∨ coClone_IR1 ⊆ clos Γ ∨
         coClone_ID ⊆ clos Γ ∨ coClone_IL ⊆ clos Γ) :
    trivialRel ∈ closNeq Γ ∨ trueRel ∈ closNeq Γ := by
  have htriv_of_two : ∀ R : BooleanRelation, IsPrime R → HasAtLeastTwoTuples R →
      R ∈ clos Γ → trivialRel ∈ closNeq Γ := by
    intro R hp h2 hR
    have hRn : R ∈ closNeq Γ := (lemma_can_define hR).1 hp
    have := (lemma_weak_def {R}).2.2.1 ⟨R, rfl, h2⟩
    have htR : trivialRel ∈ closNeq {R} := this ▸ subset_closNeq _ (Or.inr rfl)
    exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hRn) htR
  rcases h with h | h | h | h | h
  · left
    have hp : IsPrime nandRel := by
      refine ⟨fun i ⟨j, hji, hsame⟩ => ?_, fun i hfic => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact hji rfl
        · have := hsame ![false, true] (by
            change (![false, true] : Fin 2 → Bool) 0 = false ∨ _; decide)
          cases this
        · have := hsame ![false, true] (by
            change (![false, true] : Fin 2 → Bool) 0 = false ∨ _; decide)
          cases this
        · exact hji rfl
      · fin_cases i
        · have h1 : flipAt ![false, true] 0 0 = false ∨ flipAt ![false, true] 0 1 = false :=
            (hfic ![false, true]).mp (by
              change (![false, true] : Fin 2 → Bool) 0 = false ∨ _; decide)
          exact absurd h1 (by decide)
        · have h1 : flipAt ![true, false] 1 0 = false ∨ flipAt ![true, false] 1 1 = false :=
            (hfic ![true, false]).mp (by
              change (![true, false] : Fin 2 → Bool) 0 = false ∨ _; decide)
          exact absurd h1 (by decide)
    exact htriv_of_two nandRel hp
      ⟨![false, false], ![false, true],
        by change (![false, false] : Fin 2 → Bool) 0 = false ∨ _; decide,
        by change (![false, true] : Fin 2 → Bool) 0 = false ∨ _; decide,
        fun h => by have := congrFun h 1; cases this⟩
      (h (subset_clos _ rfl))
  · left
    exact (lemma_weak_def Γ).1 (eqRel_mem_closNeq_of_impRel (h (subset_clos _ rfl)))
  · right
    have hp : IsPrime trueRel := by
      refine ⟨fun i ⟨j, hji, _⟩ => by fin_cases i; fin_cases j; exact hji rfl, fun i hfic => ?_⟩
      fin_cases i
      have h1 : flipAt ![true] 0 0 = true := (hfic ![true]).mp rfl
      exact absurd h1 (by decide)
    exact (lemma_can_define (h (subset_clos _ rfl))).1 hp
  · left
    exact (lemma_weak_def Γ).1 (eqRel_mem_closNeq_of_neqRel (h (subset_clos _ rfl)))
  · left
    exact (lemma_weak_def Γ).1 (eqRel_mem_closNeq_of_even4Rel (h (subset_clos _ rfl)))

/-- If `t ∉ ⟨Γ⟩_≠` and `T ∉ ⟨Γ⟩_≠`, then `⟨Γ⟩ ⊆ IR₀` and every `R ∈ Γ` is either empty or
the singleton `{0^r}`. -/
theorem clos_subset_IR0_of_not_trivial_not_true {Γ : Set BooleanRelation}
    (ht : trivialRel ∉ closNeq Γ) (hT : trueRel ∉ closNeq Γ) :
    clos Γ ⊆ coClone_IR0 ∧ ∀ R ∈ Γ, R.rel = ∅ ∨ R.rel = {fun _ => false} := by
  have hsub_of_nt : ∀ {R : BooleanRelation}, R ∈ closNeq Γ → ¬ HasAtLeastTwoTuples R := by
    intro R hR ⟨t, s, htR, hsR, hne⟩
    have hcoord : ∃ i : Fin R.arity, t i ≠ s i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hcoord
    apply ht
    have hdef : trivialRel ∈ closNeq {R} := by
      let scope : Fin R.arity → Fin trivialRel.arity ⊕ Fin R.arity := fun j =>
        if j = i then Sum.inl ⟨0, Nat.zero_lt_one⟩ else Sum.inr j
      refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩],
        fun k => ⟨_, List.mem_singleton_self _, i, by fin_cases k; simp [scope]⟩, fun a => ?_⟩
      simp only [List.mem_singleton, forall_eq, RelAtom.eval_iff]
      refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
      by_cases ha : a ⟨0, Nat.zero_lt_one⟩ = t i
      · refine ⟨t, ?_⟩
        have heq : Sum.elim a t ∘ scope = t := by
          funext j; rw [Function.comp_apply]; dsimp only [scope]
          split_ifs with h
          · rw [h, Sum.elim_inl, ha]
          · rfl
        change (Sum.elim a t ∘ scope) ∈ R.rel
        rwa [heq]
      · have has : a ⟨0, Nat.zero_lt_one⟩ = s i := by
          cases h0 : a ⟨0, Nat.zero_lt_one⟩ <;> cases h1 : t i <;> cases h2 : s i <;> simp_all
        refine ⟨s, ?_⟩
        have heq : Sum.elim a s ∘ scope = s := by
          funext j; rw [Function.comp_apply]; dsimp only [scope]
          split_ifs with h
          · rw [h, Sum.elim_inl, has]
          · rfl
        change (Sum.elim a s ∘ scope) ∈ R.rel
        rwa [heq]
    exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hR) hdef
  have hall : ∀ R ∈ Γ, R.rel = ∅ ∨ R.rel = {fun _ => false} := by
    intro R hR
    have hsub := hsub_of_nt (subset_closNeq Γ hR)
    have hno1 : ∀ a ∈ R.rel, a = fun _ => false := by
      intro a ha
      funext i
      cases hai : a i
      · rfl
      · exfalso; apply hT
        have hTdef : trueRel ∈ closNeq {R} := by
          let scope : Fin R.arity → Fin trueRel.arity ⊕ Fin R.arity := fun k =>
            if k = i then Sum.inl ⟨0, Nat.zero_lt_one⟩ else Sum.inr k
          refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩],
            fun p => ⟨_, List.mem_singleton_self _, i, by fin_cases p; simp [scope]⟩,
            fun u => ?_⟩
          simp only [List.mem_singleton, forall_eq, RelAtom.eval_iff]
          constructor
          · intro hu
            have hu' : u ⟨0, Nat.zero_lt_one⟩ = true := hu
            refine ⟨a, ?_⟩
            have hsc : Sum.elim u a ∘ scope = a := by
              funext k; rw [Function.comp_apply]; dsimp only [scope]
              split_ifs with hk
              · rw [hk, Sum.elim_inl, hu', hai]
              · rfl
            change (Sum.elim u a ∘ scope) ∈ R.rel
            rwa [hsc]
          · rintro ⟨b, hb⟩
            have heqa : Sum.elim u b ∘ scope = a := by
              by_contra hdiff; exact hsub ⟨_, _, hb, ha, hdiff⟩
            have h := congrFun heqa i
            rw [Function.comp_apply] at h
            simp only [scope, ↓reduceIte, Sum.elim_inl] at h
            exact h.trans hai
        exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hR) hTdef
    by_cases hne : R.rel.Nonempty
    · right; ext a; simp only [Set.mem_singleton_iff]
      exact ⟨hno1 a, fun ha => ha ▸ (hno1 hne.some hne.some_mem) ▸ hne.some_mem⟩
    · left; exact Set.not_nonempty_iff_eq_empty.mp hne
  refine ⟨?_, hall⟩
  have hΓ : Γ ⊆ coClone_IR0 := by
    intro R hR
    rcases hall R hR with hemp | hzero
    · exact closNeq_subset_clos _ (mem_closNeq_of_empty hemp)
    · let atoms : List (RelAtom (({falseRel} ∪ {trivialRel, eqRel}) ∪ emptyRels)
          (Fin R.arity ⊕ Fin 0)) :=
        (List.finRange R.arity).map fun i =>
          ⟨falseRel, Or.inl (Or.inl rfl), fun _ => Sum.inl i⟩
      refine ⟨0, atoms, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨falseRel, Or.inl (Or.inl rfl), fun _ => Sum.inl i⟩,
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ⟨0, Nat.zero_lt_one⟩, rfl⟩
      · rw [hzero]
        simp only [Set.mem_singleton_iff]
        constructor
        · intro ha
          refine ⟨Fin.elim0, fun c hc => ?_⟩
          simp only [atoms, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with ⟨i, rfl⟩
          change a i = false
          simp [ha]
        · rintro ⟨_, hb⟩
          funext i
          exact hb ⟨falseRel, Or.inl (Or.inl rfl), fun _ => Sum.inl i⟩
            (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  have hsub := clos_mono hΓ
  rwa [show clos coClone_IR0 = coClone_IR0 from clos_idem {falseRel}] at hsub

end Papers.arxiv_2607_21183

