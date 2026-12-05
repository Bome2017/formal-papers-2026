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

public import Papers.lipics_itcs_2026_81.ResXor
public import Papers.lipics_itcs_2026_81.BussThapen
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Buss–Thapen Depth-vs-Width Lower Bound (`Theorem 14` & `Corollary 15`)

This module formalizes the lower bound half of `Theorem 14` (`bussThapen_depth_ge_of_width_lt`) and
the asymptotic CNF family of `Corollary 15` (`corollary15_family`) from Section 2.6 of
`lipics-itcs-2026-81`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

/-! ### Depth-vs-Width Lower Bound (`Theorem 14` Lower Bound) -/

section LowerBound

theorem btDigit_eq_of_lt {d : ℕ} (hd : 0 < d) {c α₁ α₂ : ℕ}
    (h₁ : α₁ < d ^ c) (h₂ : α₂ < d ^ c)
    (heq : ∀ s : Fin c, btDigit d hd α₁ s.1 = btDigit d hd α₂ s.1) : α₁ = α₂ := by
  induction c generalizing α₁ α₂ with
  | zero => simp at h₁ h₂; omega
  | succ c ih =>
    have h0 := congrArg Fin.val (heq ⟨0, Nat.succ_pos c⟩)
    simp only [btDigit_val, pow_zero, Nat.div_one] at h0
    have hd₁ : α₁ / d < d ^ c := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])
    have hd₂ : α₂ / d < d ^ c := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])
    have hdiv : α₁ / d = α₂ / d := ih hd₁ hd₂ fun s => by
      have hs := congrArg Fin.val (heq s.succ)
      apply Fin.ext
      simpa [btDigit_val, pow_succ', Nat.div_div_eq_div_mul] using hs
    calc α₁ = d * (α₁ / d) + α₁ % d := (Nat.div_add_mod α₁ d).symm
      _ = d * (α₂ / d) + α₂ % d := by rw [hdiv, h0]
      _ = α₂ := Nat.div_add_mod α₂ d

private def btXVars {k c d : ℕ} (cl : Clause (BTVar k c d)) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun r => ∃ s a b, (BTVar.x r s a, b) ∈ cl

private def btPVars {k c d : ℕ} (cl : Clause (BTVar k c d)) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun r => ∃ t b, (BTVar.p r t, b) ∈ cl

private theorem btXVars_add_btPVars_le_width {k c d : ℕ} (cl : Clause (BTVar k c d)) :
    (btXVars cl).card + (btPVars cl).card ≤ cl.width := by
  classical
  let varNode : BTVar k c d → Fin (2 ^ k) × Bool := fun
    | .x r _ _ => (r, false)
    | .p r _ => (r, true)
  let S := (cl.toFinset.image Prod.fst).image varNode
  have hx_sub : btXVars cl ×ˢ ({false} : Finset Bool) ⊆ S := by
    intro ⟨r, b⟩ hr
    simp only [Finset.mem_product, Finset.mem_singleton, btXVars, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨⟨s, a, b', hmem⟩, rfl⟩
    exact Finset.mem_image.2 ⟨.x r s a,
      Finset.mem_image.2 ⟨(.x r s a, b'), List.mem_toFinset.2 hmem, rfl⟩, rfl⟩
  have hp_sub : btPVars cl ×ˢ ({true} : Finset Bool) ⊆ S := by
    intro ⟨r, b⟩ hr
    simp only [Finset.mem_product, Finset.mem_singleton, btPVars, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨⟨t, b', hmem⟩, rfl⟩
    exact Finset.mem_image.2 ⟨.p r t,
      Finset.mem_image.2 ⟨(.p r t, b'), List.mem_toFinset.2 hmem, rfl⟩, rfl⟩
  have hdisj : Disjoint (btXVars cl ×ˢ ({false} : Finset Bool))
      (btPVars cl ×ˢ ({true} : Finset Bool)) :=
    Finset.disjoint_left.2 fun ⟨r, b⟩ h1 h2 => by
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      rw [h1.2] at h2
      cases h2.2
  have hunion := Finset.union_subset hx_sub hp_sub
  have hcard : (btXVars cl).card + (btPVars cl).card ≤ S.card := by
    calc (btXVars cl).card + (btPVars cl).card
        = (btXVars cl ×ˢ ({false} : Finset Bool)).card +
            (btPVars cl ×ˢ ({true} : Finset Bool)).card := by simp
      _ = (btXVars cl ×ˢ ({false} : Finset Bool) ∪ btPVars cl ×ˢ ({true} : Finset Bool)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S.card := Finset.card_le_card hunion
  exact hcard.trans (Finset.card_image_le.trans Finset.card_image_le)

private def evalBT {k c d : ℕ} (hd : 0 < d) (val : Fin (2 ^ k) → Option (Fin (d ^ c)))
    (ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))) : BTVar k c d → Option Bool
  | .x r s a => (val r).map fun α => decide (a = btDigit d hd α.1 s.1)
  | .p r t => (ptr r).map fun r' => btBit r'.1 t.1

private def btFalsifies {k c d : ℕ} (hd : 0 < d) (val : Fin (2 ^ k) → Option (Fin (d ^ c)))
    (ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))) (cl : Clause (BTVar k c d)) : Prop :=
  ∀ l ∈ cl, evalBT hd val ptr l.1 = some (!l.2)

private def btTight {k c d : ℕ} (val : Fin (2 ^ k) → Option (Fin (d ^ c)))
    (ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))) (cl : Clause (BTVar k c d)) : Prop :=
  (∀ r, (ptr r).isSome ↔ r ∈ btPVars cl) ∧
  (∀ r, (val r).isSome ↔ r ∈ btXVars cl ∨ r ∈ btPVars cl ∨ ∃ u ∈ btPVars cl, ptr u = some r)

private def btWalkInv {k c d : ℕ} (val : Fin (2 ^ k) → Option (Fin (d ^ c)))
    (ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))) (t : ℕ) : Prop :=
  (∀ r α, val r = some α → r.1 = 0 → α.1 = 0) ∧
  (∀ r r', ptr r = some r' → ∃ α : Fin (d ^ c), val r = some α ∧
    (α.1 + 1 < d ^ c → r'.1 ≠ 0 ∧ ∃ hlt : α.1 + 1 < d ^ c, val r' = some ⟨α.1 + 1, hlt⟩) ∧
    (α.1 = d ^ c - 1 → r' = r)) ∧
  (∀ r α, val r = some α → α.1 ≤ t)

private theorem btWalkInv_mono_t {k c d : ℕ} {val : Fin (2 ^ k) → Option (Fin (d ^ c))}
    {ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))} {t t' : ℕ} (ht : t ≤ t')
    (h : btWalkInv val ptr t) : btWalkInv val ptr t' :=
  ⟨h.1, h.2.1, fun r α hα => (h.2.2 r α hα).trans ht⟩

private theorem restrict_tight_inv {k c d : ℕ} (hd : 0 < d)
    {val : Fin (2 ^ k) → Option (Fin (d ^ c))} {ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))}
    {t : ℕ} {cl : Clause (BTVar k c d)} (hinv : btWalkInv val ptr t)
    (hfals : btFalsifies hd val ptr cl) :
    let ptr_r : Fin (2 ^ k) → Option (Fin (2 ^ k)) := fun r =>
      if r ∈ btPVars cl then ptr r else none
    let val_r : Fin (2 ^ k) → Option (Fin (d ^ c)) := fun r =>
      if r ∈ btXVars cl ∨ r ∈ btPVars cl ∨ ∃ u ∈ btPVars cl, ptr u = some r then val r else none
    btFalsifies hd val_r ptr_r cl ∧ btTight val_r ptr_r cl ∧ btWalkInv val_r ptr_r t := by
  classical
  intro ptr_r val_r
  have hptr_iff : ∀ u r, ptr_r u = some r ↔ u ∈ btPVars cl ∧ ptr u = some r := by
    intro u r
    dsimp only [ptr_r]
    split_ifs with hu
    · simp [hu]
    · simp [hu]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, b⟩ hv
    have hfv := hfals (v, b) hv
    cases v with
    | x r s a =>
      have hr : r ∈ btXVars cl := Finset.mem_filter.2 ⟨Finset.mem_univ _, s, a, b, hv⟩
      simpa [evalBT, val_r, hr] using hfv
    | p r t' =>
      have hr : r ∈ btPVars cl := Finset.mem_filter.2 ⟨Finset.mem_univ _, t', b, hv⟩
      simpa [evalBT, ptr_r, hr] using hfv
  · refine ⟨fun r => ?_, fun r => ?_⟩
    · dsimp only [ptr_r]
      split_ifs with hr
      · refine ⟨fun _ => hr, fun _ => ?_⟩
        by_contra hnone
        have hfalse : ¬ (ptr r).isSome := hnone
        rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hfalse
        obtain ⟨t', b, hmem⟩ := (Finset.mem_filter.1 hr).2
        have hf := hfals (.p r t', b) hmem
        simp [evalBT, hfalse] at hf
      · simp [hr]
    · dsimp only [val_r]
      split_ifs with hr
      · have hr' : r ∈ btXVars cl ∨ r ∈ btPVars cl ∨ ∃ u ∈ btPVars cl, ptr_r u = some r := by
          rcases hr with hx | hp | ⟨u, hu, hpu⟩
          · exact Or.inl hx
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr ⟨u, hu, (hptr_iff u r).2 ⟨hu, hpu⟩⟩)
        refine ⟨fun _ => hr', fun _ => ?_⟩
        rcases hr with hx | hp | ⟨u, _, hpu⟩
        · obtain ⟨s, a, b, hmem⟩ := (Finset.mem_filter.1 hx).2
          have hf := hfals (.x r s a, b) hmem
          by_contra hnone
          rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnone
          simp [evalBT, hnone] at hf
        · by_contra hnone
          rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnone
          obtain ⟨t', b, hmem⟩ := (Finset.mem_filter.1 hp).2
          have hf := hfals (.p r t', b) hmem
          cases hpr : ptr r with
          | none => simp [evalBT, hpr] at hf
          | some r' =>
            obtain ⟨α, hval, _⟩ := hinv.2.1 r r' hpr
            rw [hnone] at hval; cases hval
        · have hpu_some : (ptr u).isSome := by simp [hpu]
          cases hpu_eq : ptr u with
          | none => rw [hpu_eq] at hpu_some; cases hpu_some
          | some r' =>
            rw [hpu_eq] at hpu
            have hr'' : r' = r := Option.some.inj hpu
            subst hr''
            obtain ⟨α, hval_u, hnext, hmax⟩ := hinv.2.1 u r' hpu_eq
            by_cases hlt : α.1 + 1 < d ^ c
            · obtain ⟨_, _, hval_r'⟩ := hnext hlt
              simp [hval_r']
            · have heq : α.1 = d ^ c - 1 := by omega
              obtain rfl := hmax heq
              simp [hval_u]
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
        push Not at hr
        refine ⟨hr.1, hr.2.1, fun u hu hpu => ?_⟩
        exact hr.2.2 u hu ((hptr_iff u r).1 hpu).2
  · refine ⟨?_, ?_, ?_⟩
    · intro r α hα h0
      dsimp only [val_r] at hα
      split_ifs at hα with hr
      exact hinv.1 r α hα h0
    · intro r r' hpr
      dsimp only [ptr_r] at hpr
      split_ifs at hpr with hr
      obtain ⟨α, hval, hnext, hmax⟩ := hinv.2.1 r r' hpr
      have hvr : val_r r = some α := by simp [val_r, hr, hval]
      refine ⟨α, hvr, ?_, hmax⟩
      intro hlt
      obtain ⟨hnz, hlt', hval'⟩ := hnext hlt
      have hr' : val_r r' = some ⟨α.1 + 1, hlt'⟩ := by
        have hex : ∃ u ∈ btPVars cl, ptr u = some r' := ⟨r, hr, hpr⟩
        simp [val_r, hex, hval']
      exact ⟨hnz, hlt', hr'⟩
    · intro r α hα
      dsimp only [val_r] at hα
      split_ifs at hα with hr
      exact hinv.2.2 r α hα

private theorem dom_val_card_le {k c d : ℕ}
    {val : Fin (2 ^ k) → Option (Fin (d ^ c))}
    {ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))}
    {cl : Clause (BTVar k c d)} (ht : btTight val ptr cl) :
    (Finset.univ.filter fun r => (val r).isSome).card ≤ 2 * cl.width := by
  classical
  let P_img := (btPVars cl).attach.image fun u => (ptr u.1).get (by
    have := (ht.1 u.1).2 u.2; exact this)
  have hsub : Finset.univ.filter (fun r => (val r).isSome) ⊆ btXVars cl ∪ btPVars cl ∪ P_img := by
    intro r hr
    have hmem := (ht.2 r).1 (Finset.mem_filter.1 hr).2
    rcases hmem with hx | hp | ⟨u, hu, hpu⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨u, hu⟩, Finset.mem_attach _ _, ?_⟩)
      simp [hpu]
  have hP : P_img.card ≤ (btPVars cl).card :=
    (Finset.card_image_le).trans (by simp)
  have hxp := btXVars_add_btPVars_le_width cl
  have hcard : (Finset.univ.filter fun r => (val r).isSome).card ≤
      (btXVars cl).card + (btPVars cl).card + P_img.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private theorem no_start_trans_falsified {k c d : ℕ} (hk : 1 ≤ k) (hc : 2 ≤ c) (hd : 2 ≤ d)
    {val : Fin (2 ^ k) → Option (Fin (d ^ c))}
    {ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))} {t : ℕ}
    (hinv : btWalkInv val ptr t) {cl : Clause (BTVar k c d)}
    (hcl : cl ∈ bussThapenFormula k c d (by omega)) (hfals : btFalsifies (by omega) val ptr cl) :
    (∃ r : Fin (2 ^ k), cl = endClause k c d (by omega) r ∧
      val r = some ⟨d ^ c - 1, Nat.sub_lt (Nat.one_le_pow c d (by omega)) Nat.zero_lt_one⟩) := by
  have hd_pos : 0 < d := by omega
  rw [mem_bussThapenFormula_iff] at hcl
  rcases hcl with ⟨s, rfl⟩ | ⟨α, r, r', s, rfl⟩ | ⟨r, rfl⟩
  · have h := hfals (.x ⟨0, pow_pos (by decide) k⟩ s ⟨0, hd_pos⟩, true)
      ((mem_startClause_iff).2 rfl)
    simp only [evalBT, Option.map_eq_some_iff, Bool.not_true] at h
    rcases h with ⟨α, hval0, hdig⟩
    have h0 := hinv.1 ⟨0, _⟩ α hval0 rfl
    simp [h0] at hdig
  · have hα_lt : α.1 < d ^ c := lt_of_lt_of_le α.2 (Nat.sub_le _ _)
    have hr_val : val r = some ⟨α.1, hα_lt⟩ := by
      have hall : ∀ s' : Fin c,
          evalBT hd_pos val ptr (.x r s' (btDigit d hd_pos α.1 s'.1)) = some true := fun s' =>
        hfals _ (transClause_negCounter_mem hd_pos α r r' s s')
      have h0 := hall ⟨0, by omega⟩
      simp only [evalBT, Option.map_eq_some_iff, decide_eq_true_eq] at h0
      rcases h0 with ⟨β, hvalr, _⟩
      have hdigs : ∀ s' : Fin c, btDigit d hd_pos β.1 s'.1 = btDigit d hd_pos α.1 s'.1 :=
        fun s' => by
        have hs := hall s'
        simp only [evalBT, hvalr, Option.map_some, Option.some.injEq, decide_eq_true_eq] at hs
        exact hs.symm
      have heq : β.1 = α.1 := btDigit_eq_of_lt hd_pos β.2 hα_lt hdigs
      rw [hvalr]
      exact congrArg some (Fin.ext heq)
    have hr_ptr : ptr r = some r' := by
      have hall : ∀ j : Fin k,
          evalBT hd_pos val ptr (.p r j) = some (btBit r'.1 j.1) := fun j => by
        have hmem : (.p r j, !btBit r'.1 j.1) ∈ transClause k c d hd_pos α r r' s :=
          transClause_negPtr_mem hd_pos α r r' s j
        simpa using hfals _ hmem
      cases hpr : ptr r with
      | none =>
        have h := hall ⟨0, hk⟩
        simp [evalBT, hpr] at h
      | some u =>
        have hbits : ∀ j : Fin k, btBit u.1 j.1 = btBit r'.1 j.1 := fun j => by
          have h := hall j
          simpa [evalBT, hpr] using h
        exact congrArg some (Fin.ext (btBit_eq_of_lt u.2 r'.2 hbits))
    obtain ⟨α', hval', hnext, _⟩ := hinv.2.1 r r' hr_ptr
    rw [hr_val, Option.some.injEq] at hval'
    have hval_eq : α.1 = α'.1 := congrArg Fin.val hval'
    have hlt_dc : α'.1 + 1 < d ^ c := by rw [← hval_eq]; exact Nat.add_lt_of_lt_sub α.2
    obtain ⟨_, _, hval_r'⟩ := hnext hlt_dc
    have hsat := hfals (.x r' s (btDigit d hd_pos (α.1 + 1) s.1), true)
      (transClause_target_mem hd_pos α r r' s)
    simp [evalBT, hval_r', hval_eq] at hsat
  · have hall : ∀ s' : Fin c,
        evalBT hd_pos val ptr (.x r s' (btDigit d hd_pos (d ^ c - 1) s'.1)) = some true :=
      fun s' => hfals _ (by
        rw [endClause_eq_negCounter, mem_negCounter_iff]; exact ⟨s', rfl⟩)
    obtain ⟨β, hvalr, _⟩ := by
      have := hall ⟨0, by omega⟩
      simpa [evalBT, Option.map_eq_some_iff] using this
    have hdigs : ∀ s' : Fin c, btDigit d hd_pos β.1 s'.1 = btDigit d hd_pos (d ^ c - 1) s'.1 :=
      fun s' => by
        have := hall s'
        simp [evalBT, hvalr] at this
        exact this.symm
    have hmax_lt : d ^ c - 1 < d ^ c := Nat.sub_lt (Nat.one_le_pow c d hd_pos) Nat.zero_lt_one
    have heq : β.1 = d ^ c - 1 := btDigit_eq_of_lt hd_pos β.2 hmax_lt hdigs
    exact ⟨r, rfl, by rw [hvalr]; exact congrArg some (Fin.ext heq)⟩

private theorem btWalk_step {k c d : ℕ} (hk : 2 ≤ k) (hc : 2 ≤ c) (hd : 2 ≤ d)
    {val : Fin (2 ^ k) → Option (Fin (d ^ c))}
    {ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))} {t : ℕ}
    (hinv : btWalkInv val ptr t) {cl : Clause (BTVar k c d)}
    (htight : btTight val ptr cl) (hw : 2 * cl.width ≤ 2 ^ k - 2)
    (v : BTVar k c d) :
    ∃ (val' : Fin (2 ^ k) → Option (Fin (d ^ c)))
      (ptr' : Fin (2 ^ k) → Option (Fin (2 ^ k))) (t' : ℕ) (b : Bool),
      t' ≤ t + 1 ∧ btWalkInv val' ptr' t' ∧ evalBT (by omega) val' ptr' v = some b ∧
      (∀ w, w ∈ cl → evalBT (by omega) val' ptr' w.1 = evalBT (by omega) val ptr w.1) ∧
      (t' = t ∨ (t' = t + 1 ∧ t < d ^ c - 1 ∧ ∃ r j, v = .p r j)) := by
  classical
  have hd_pos : 0 < d := by omega
  have hdc_gt : 3 ≤ d ^ c - 1 := by
    have h1 : 2 ^ 2 ≤ d ^ c := Nat.pow_le_pow_left hd 2 |>.trans (Nat.pow_le_pow_right hd_pos hc)
    omega
  have hdc_pos : 1 < d ^ c := by omega
  have hzero_lt : (0 : ℕ) < d ^ c := by omega
  let z0 : Fin (d ^ c) := ⟨0, hzero_lt⟩
  cases v with
  | x r s a =>
    cases hvr : val r with
    | some α =>
      exact ⟨val, ptr, t, decide (a = btDigit d hd_pos α.1 s.1), Nat.le_succ t, hinv,
        by simp [evalBT, hvr], fun _ _ => rfl, Or.inl rfl⟩
    | none =>
      let val' := Function.update val r (some z0)
      have hinv' : btWalkInv val' ptr t := by
        refine ⟨?_, ?_, ?_⟩
        · intro u α hα hu0
          by_cases hur : u = r
          · subst hur
            simp only [val', Function.update_self, Option.some.injEq] at hα
            subst hα
            rfl
          · simp only [val', Function.update_of_ne hur] at hα
            exact hinv.1 u α hα hu0
        · intro u r' hpu
          have hur : u ≠ r := by
            intro heq; subst heq
            obtain ⟨α, hval_u, _⟩ := hinv.2.1 u r' hpu
            rw [hvr] at hval_u; cases hval_u
          have hr'r : r' ≠ r := by
            intro heq; subst heq
            obtain ⟨α, hval_u, hnext, hmax⟩ := hinv.2.1 u r' hpu
            by_cases hlt : α.1 + 1 < d ^ c
            · obtain ⟨_, _, hval'⟩ := hnext hlt
              rw [hvr] at hval'; cases hval'
            · have heq : α.1 = d ^ c - 1 := by omega
              rw [← hmax heq] at hval_u
              rw [hvr] at hval_u; cases hval_u
          obtain ⟨α, hval_u, hnext, hmax⟩ := hinv.2.1 u r' hpu
          refine ⟨α, by simp [val', hur, hval_u], ?_, hmax⟩
          intro hlt
          obtain ⟨hnz, hlt', hval'⟩ := hnext hlt
          exact ⟨hnz, hlt', by simp [val', hr'r, hval']⟩
        · intro u α hα
          by_cases hur : u = r
          · subst hur
            simp only [val', Function.update_self, Option.some.injEq] at hα
            subst hα
            exact Nat.zero_le t
          · simp only [val', Function.update_of_ne hur] at hα
            exact hinv.2.2 u α hα
      refine ⟨val', ptr, t, decide (a = btDigit d hd_pos 0 s.1), Nat.le_succ t, hinv',
        by simp [evalBT, val', z0], ?_, Or.inl rfl⟩
      rintro ⟨w, bw⟩ hwm
      cases w with
      | x rw' sw aw =>
        have hrne : rw' ≠ r := by
          intro heq; subst heq
          have hr_some : (val rw').isSome := (htight.2 rw').2 (Or.inl
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, sw, aw, bw, hwm⟩))
          simp [hvr] at hr_some
        simp [evalBT, val', hrne]
      | p _ _ => rfl
  | p r j =>
    cases hpr : ptr r with
    | some r' =>
      exact ⟨val, ptr, t, btBit r'.1 j.1, Nat.le_succ t, hinv, by simp [evalBT, hpr],
        fun _ _ => rfl, Or.inl rfl⟩
    | none =>
      let val₁ := if (val r).isSome then val else Function.update val r (some z0)
      have hval₁_inv : btWalkInv val₁ ptr t := by
        dsimp only [val₁]
        split_ifs with hsome
        · exact hinv
        · have hvr_none : val r = none := by
            cases hv : val r with
            | none => rfl
            | some _ => simp [hv] at hsome
          refine ⟨?_, ?_, ?_⟩
          · intro u α hα hu0
            by_cases hur : u = r
            · subst hur
              simp only [Function.update_self, Option.some.injEq] at hα
              subst hα; rfl
            · simp only [Function.update_of_ne hur] at hα; exact hinv.1 u α hα hu0
          · intro u r' hpu
            have hur : u ≠ r := fun heq => by
              subst heq
              obtain ⟨α, hval_u, _⟩ := hinv.2.1 u r' hpu
              rw [hvr_none] at hval_u; cases hval_u
            have hr'r : r' ≠ r := fun heq => by
              subst heq
              obtain ⟨α, hval_u, hnext, hmax⟩ := hinv.2.1 u r' hpu
              by_cases hlt : α.1 + 1 < d ^ c
              · obtain ⟨_, _, hval'⟩ := hnext hlt; rw [hvr_none] at hval'; cases hval'
              · rw [← hmax (by omega)] at hval_u; rw [hvr_none] at hval_u; cases hval_u
            obtain ⟨α, hval_u, hnext, hmax⟩ := hinv.2.1 u r' hpu
            refine ⟨α, by simp [hur, hval_u], ?_, hmax⟩
            intro hlt
            obtain ⟨hnz, hlt', hval'⟩ := hnext hlt
            exact ⟨hnz, hlt', by simp [hr'r, hval']⟩
          · intro u α hα
            by_cases hur : u = r
            · subst hur
              simp only [Function.update_self, Option.some.injEq] at hα
              subst hα; exact Nat.zero_le t
            · simp only [Function.update_of_ne hur] at hα; exact hinv.2.2 u α hα
      have hval₁_agr : ∀ w ∈ cl, evalBT hd_pos val₁ ptr w.1 = evalBT hd_pos val ptr w.1 := by
        rintro ⟨w, bw⟩ hwm
        cases w with
        | x rw' sw aw =>
          dsimp only [val₁]
          split_ifs with hsome
          · rfl
          · have hrne : rw' ≠ r := fun heq => by
              subst heq
              have hsome' : (val rw').isSome := (htight.2 rw').2 (Or.inl
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, sw, aw, bw, hwm⟩))
              exact hsome hsome'
            simp [evalBT, hrne]
        | p _ _ => rfl
      have hr_some₁ : (val₁ r).isSome := by
        dsimp only [val₁]; split_ifs with h <;> simp [h]
      cases hα_eq : val₁ r with
      | none => rw [hα_eq] at hr_some₁; cases hr_some₁
      | some α =>
        by_cases hmax : α.1 = d ^ c - 1
        · let ptr' := Function.update ptr r (some r)
          have hinv' : btWalkInv val₁ ptr' t := by
            refine ⟨hval₁_inv.1, ?_, hval₁_inv.2.2⟩
            intro u r'' hpu
            by_cases hur : u = r
            · subst hur
              simp only [ptr', Function.update_self] at hpu
              cases Option.some.inj hpu.symm
              exact ⟨α, hα_eq, fun h => absurd hmax (by omega), fun _ => rfl⟩
            · simp only [ptr', Function.update_of_ne hur] at hpu
              exact hval₁_inv.2.1 u r'' hpu
          refine ⟨val₁, ptr', t, btBit r.1 j.1, Nat.le_succ t, hinv', by simp [evalBT, ptr'], ?_,
            Or.inl rfl⟩
          rintro ⟨w, bw⟩ hwm
          cases w with
          | x _ _ _ => exact hval₁_agr (.x _ _ _, bw) hwm
          | p rp tp =>
            have hrne : rp ≠ r := fun heq => by
              subst heq
              have hr_p : (ptr rp).isSome := (htight.1 rp).2
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, tp, bw, hwm⟩)
              rw [hpr] at hr_p; cases hr_p
            rw [evalBT, evalBT]
            simp [ptr', hrne]
        · have hlt : α.1 + 1 < d ^ c := by omega
          let dom1 := Finset.univ.filter fun u : Fin (2 ^ k) => (val₁ u).isSome
          let avoided := insert (⟨0, pow_pos (by decide) k⟩ : Fin (2 ^ k)) dom1
          by_cases hfree : (Finset.univ \ avoided).Nonempty
          · obtain ⟨r', hr'mem⟩ := hfree
            have hr'ne0 : r' ≠ ⟨0, pow_pos (by decide) k⟩ := fun h =>
              (Finset.mem_sdiff.1 hr'mem).2 (h ▸ Finset.mem_insert_self _ _)
            have hr'_not_dom : (val₁ r').isSome = false := by
              by_contra hc
              rw [Bool.not_eq_false] at hc
              exact (Finset.mem_sdiff.1 hr'mem).2
                (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩))
            have hr'_none : val₁ r' = none := by
              cases hv : val₁ r' with
              | none => rfl
              | some _ => simp [hv] at hr'_not_dom
            have hr'ner : r' ≠ r := fun h => by
              subst h; rw [hr'_not_dom] at hr_some₁; cases hr_some₁
            let ptr' := Function.update ptr r (some r')
            let val' := Function.update val₁ r' (some ⟨α.1 + 1, hlt⟩)
            let t' := max t (α.1 + 1)
            have ht'_le : t' ≤ t + 1 := by
              have hle : α.1 ≤ t := hval₁_inv.2.2 r α hα_eq
              omega
            have hinv' : btWalkInv val' ptr' t' := by
              refine ⟨?_, ?_, ?_⟩
              · intro u α' hα' hu0
                have hne : u ≠ r' := fun h => by
                  subst h; exact hr'ne0 (Fin.ext hu0)
                simp only [val', Function.update_of_ne hne] at hα'
                exact hval₁_inv.1 u α' hα' hu0
              · intro u r'' hpu
                by_cases hur : u = r
                · subst hur
                  simp only [ptr', Function.update_self, Option.some.injEq] at hpu
                  subst hpu
                  refine ⟨α, by simp [val', hr'ner.symm, hα_eq], ?_, ?_⟩
                  · intro _; exact ⟨fun h => hr'ne0 (Fin.ext h), hlt, by simp [val']⟩
                  · intro hbad; exact absurd hbad hmax
                · simp only [ptr', Function.update_of_ne hur] at hpu
                  obtain ⟨α_u, hval_u, hnext_u, hmax_u⟩ := hval₁_inv.2.1 u r'' hpu
                  have hur' : u ≠ r' := fun heq => by
                    subst heq; rw [hr'_none] at hval_u; cases hval_u
                  have hr''r' : r'' ≠ r' := fun heq => by
                    subst heq
                    by_cases hltu : α_u.1 + 1 < d ^ c
                    · obtain ⟨_, _, hv''⟩ := hnext_u hltu
                      rw [hr'_none] at hv''; cases hv''
                    · rw [← hmax_u (by omega)] at hval_u
                      rw [hr'_none] at hval_u; cases hval_u
                  refine ⟨α_u, by simp [val', hur', hval_u], ?_, hmax_u⟩
                  intro hltu
                  obtain ⟨hnz, hltu', hv''⟩ := hnext_u hltu
                  exact ⟨hnz, hltu', by simp [val', hr''r', hv'']⟩
              · intro u α' hα'
                by_cases hur' : u = r'
                · subst hur'
                  simp only [val', Function.update_self, Option.some.injEq] at hα'
                  subst hα'
                  exact le_max_right _ _
                · simp only [val', Function.update_of_ne hur'] at hα'
                  exact (hval₁_inv.2.2 u α' hα').trans (le_max_left _ _)
            by_cases ht_inc : α.1 = t
            · have ht'_eq : t' = t + 1 := by dsimp [t']; omega
              have hlt_t : t < d ^ c - 1 := by omega
              refine ⟨val', ptr', t', btBit r'.1 j.1, ht'_le, hinv', by simp [evalBT, ptr'], ?_,
                Or.inr ⟨ht'_eq, hlt_t, r, j, rfl⟩⟩
              rintro ⟨w, bw⟩ hwm
              cases w with
              | x rw' sw aw =>
                have hrne : rw' ≠ r' := fun heq => by
                  subst heq
                  have hs1 : (val rw').isSome := (htight.2 rw').2 (Or.inl
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, sw, aw, bw, hwm⟩))
                  have hs2 : (val₁ rw').isSome := by
                    dsimp only [val₁]
                    split_ifs
                    · exact hs1
                    · rw [Function.update_apply]
                      split_ifs
                      · simp
                      · exact hs1
                  rw [hs2] at hr'_not_dom; cases hr'_not_dom
                simpa [evalBT, val', hrne] using hval₁_agr (.x rw' sw aw, bw) hwm
              | p rp tp =>
                have hrne : rp ≠ r := fun heq => by
                  subst heq
                  have hs := (htight.1 rp).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, tp, bw, hwm⟩)
                  rw [hpr] at hs; cases hs
                rw [evalBT, evalBT]
                simp [ptr', hrne]
            · have ht'_eq : t' = t := by
                have hle := hval₁_inv.2.2 r α hα_eq
                dsimp [t']; omega
              refine ⟨val', ptr', t', btBit r'.1 j.1, ht'_le, hinv', by simp [evalBT, ptr'], ?_,
                Or.inl ht'_eq⟩
              rintro ⟨w, bw⟩ hwm
              cases w with
              | x rw' sw aw =>
                have hrne : rw' ≠ r' := fun heq => by
                  subst heq
                  have hs1 : (val rw').isSome := (htight.2 rw').2 (Or.inl
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, sw, aw, bw, hwm⟩))
                  have hs2 : (val₁ rw').isSome := by
                    dsimp only [val₁]
                    split_ifs
                    · exact hs1
                    · rw [Function.update_apply]
                      split_ifs
                      · simp
                      · exact hs1
                  rw [hs2] at hr'_not_dom; cases hr'_not_dom
                simpa [evalBT, val', hrne] using hval₁_agr (.x rw' sw aw, bw) hwm
              | p rp tp =>
                have hrne : rp ≠ r := fun heq => by
                  subst heq
                  have hs := (htight.1 rp).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, tp, bw, hwm⟩)
                  rw [hpr] at hs; cases hs
                rw [evalBT, evalBT]
                simp [ptr', hrne]
          · have hav_full : avoided.card = 2 ^ k := by
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hfree
              exact le_antisymm ((Finset.card_le_univ avoided).trans_eq (Fintype.card_fin _))
                (by simpa using Finset.card_le_card hfree)
            have hdom_card : (Finset.univ.filter fun u => (val u).isSome).card ≤ 2 ^ k - 2 :=
              (dom_val_card_le htight).trans hw
            have hb4 : 4 ≤ 2 ^ k := by
              calc 4 = 2 ^ 2 := rfl
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
            have hval_r_none : val r = none := by
              by_contra hns
              have hsom : (val r).isSome = true := Option.isSome_iff_ne_none.2 hns
              have hdom1_eq : dom1 = Finset.univ.filter fun u => (val u).isSome := by
                ext u; dsimp [dom1, val₁]; simp [hsom]
              have hav_le : avoided.card ≤
                (Finset.univ.filter fun u => (val u).isSome).card + 1 := by
                rw [← hdom1_eq]; exact Finset.card_insert_le _ _
              omega
            have hpvars_ne : (btPVars cl).Nonempty := by
              by_contra hpe
              rw [Finset.not_nonempty_iff_eq_empty] at hpe
              have hsub0 : Finset.univ.filter (fun u => (val u).isSome) ⊆ btXVars cl := by
                intro u hu
                rcases (htight.2 u).1 (Finset.mem_filter.1 hu).2 with hx | hp | ⟨w, hw0, _⟩
                · exact hx
                · rw [hpe] at hp; simp at hp
                · rw [hpe] at hw0; simp at hw0
              have hxle := btXVars_add_btPVars_le_width cl
              have h2 : 2 * cl.width ≤ 2 ^ k - 2 := hw
              have h3 : (Finset.univ.filter fun u => (val u).isSome).card ≤ 2 ^ k / 2 - 1 := by
                have := (Finset.card_le_card hsub0).trans (by omega : (btXVars cl).card ≤ cl.width)
                omega
              have hdom1_le : dom1.card ≤
                (Finset.univ.filter fun u => (val u).isSome).card + 1 := by
                have : dom1 ⊆ insert r (Finset.univ.filter fun u => (val u).isSome) := by
                  intro u hu
                  simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, val₁] at hu
                  split_ifs at hu
                  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
                  · by_cases hur : u = r
                    · exact hur ▸ Finset.mem_insert_self _ _
                    · simp only [Function.update_of_ne hur] at hu
                      exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
                exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
              have hav_le : avoided.card ≤ dom1.card + 1 := Finset.card_insert_le _ _
              omega
            have hr0_not_dom : (val ⟨0, pow_pos (by decide) k⟩).isSome = false := by
              by_contra hz
              rw [Bool.not_eq_false] at hz
              have hz_dom1 : (⟨0, pow_pos (by decide) k⟩ : Fin (2 ^ k)) ∈ dom1 := by
                simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, val₁]
                split_ifs
                · exact hz
                · by_cases h0r : (⟨0, pow_pos (by decide) k⟩ : Fin (2 ^ k)) = r
                  · rw [h0r]; simp
                  · rw [Function.update_of_ne h0r]; exact hz
              have hav_eq : avoided = dom1 := Finset.insert_eq_of_mem hz_dom1
              have hdom1_le : dom1.card ≤
                (Finset.univ.filter fun u => (val u).isSome).card + 1 := by
                have : dom1 ⊆ insert r (Finset.univ.filter fun u => (val u).isSome) := by
                  intro u hu
                  simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, val₁] at hu
                  split_ifs at hu
                  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
                  · by_cases hur : u = r
                    · exact hur ▸ Finset.mem_insert_self _ _
                    · simp only [Function.update_of_ne hur] at hu
                      exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
                exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
              rw [hav_eq] at hav_full
              omega
            have hr_ne0 : r ≠ ⟨0, pow_pos (by decide) k⟩ := by
              intro heq
              have hdom1_sub : dom1 = insert r (Finset.univ.filter fun u => (val u).isSome) := by
                ext u
                simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  val₁, hval_r_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                by_cases hur : u = r <;> simp [hur]
              have hav_eq : avoided = dom1 :=
                Finset.insert_eq_of_mem (heq ▸ (hdom1_sub ▸ Finset.mem_insert_self _ _))
              have hle : dom1.card ≤ 2 ^ k - 1 := by
                rw [hdom1_sub]; exact (Finset.card_insert_le _ _).trans (by omega)
              rw [hav_eq] at hav_full
              omega
            have hdom_exact : (Finset.univ.filter fun u => (val u).isSome).card = 2 ^ k - 2 := by
              have h1 : dom1.card ≤ (Finset.univ.filter fun u => (val u).isSome).card + 1 := by
                have : dom1 ⊆ insert r (Finset.univ.filter fun u => (val u).isSome) := by
                  intro u hu
                  simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, val₁] at hu
                  split_ifs at hu
                  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
                  · by_cases hur : u = r
                    · exact hur ▸ Finset.mem_insert_self _ _
                    · simp only [Function.update_of_ne hur] at hu
                      exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
                exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
              have h2 : avoided.card ≤ dom1.card + 1 := Finset.card_insert_le _ _
              omega
            have hall_ptr_lt : ∀ u ∈ btPVars cl, ∃ α_u r_u,
                val u = some α_u ∧ ptr u = some r_u ∧ α_u.1 + 1 < d ^ c := by
              intro u hu
              have hsome := (htight.1 u).2 hu
              cases hpu : ptr u with
              | none => rw [hpu] at hsome; cases hsome
              | some r_u =>
                obtain ⟨α_u, hvu, hnext, hmax_u⟩ := hinv.2.1 u r_u hpu
                refine ⟨α_u, r_u, hvu, rfl, ?_⟩
                by_contra hnl
                have heq : α_u.1 = d ^ c - 1 := by omega
                have hself := hmax_u heq
                have hpu_self : ptr u = some u := by rw [hpu, hself]
                let P_img := ((btPVars cl).erase u).attach.image fun w =>
                  (ptr w.1).get ((htight.1 w.1).2 (Finset.mem_erase.1 w.2).2)
                have hsub' : Finset.univ.filter (fun w => (val w).isSome) ⊆
                    btXVars cl ∪ btPVars cl ∪ insert u P_img := by
                  intro w hw_mem
                  rcases (htight.2 w).1 (Finset.mem_filter.1 hw_mem).2 with hx | hp | ⟨x, hx, hpx⟩
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
                  · by_cases hxu : x = u
                    · subst hxu
                      rw [hpu_self, Option.some.injEq] at hpx
                      exact Finset.mem_union_left _ (Finset.mem_union_right _ (hpx ▸ hu))
                    · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
                      refine Finset.mem_image.2 ⟨⟨x, Finset.mem_erase.2 ⟨hxu, hx⟩⟩,
                        Finset.mem_attach _ _, ?_⟩
                      simp [hpx]
                have hP_card : P_img.card ≤ (btPVars cl).card - 1 := by
                  refine (Finset.card_image_le).trans ?_
                  rw [Finset.card_attach, Finset.card_erase_of_mem hu]
                have h1 : (Finset.univ.filter fun w => (val w).isSome).card ≤
                    (btXVars cl).card + (btPVars cl).card + (insert u P_img).card := by
                  refine (Finset.card_le_card hsub').trans ((Finset.card_union_le _ _).trans ?_)
                  exact Nat.add_le_add_right (Finset.card_union_le _ _) _
                have hxp := btXVars_add_btPVars_le_width cl
                have hu_mem : u ∈ btXVars cl ∪ btPVars cl := Finset.mem_union_right _ hu
                have hsub'' : Finset.univ.filter (fun w => (val w).isSome) ⊆
                    btXVars cl ∪ btPVars cl ∪ P_img := by
                  intro w hw_mem
                  rcases Finset.mem_union.1 (hsub' hw_mem) with h1' | h2'
                  · exact Finset.mem_union_left _ h1'
                  · rcases Finset.mem_insert.1 h2' with rfl | h2''
                    · exact Finset.mem_union_left _ hu_mem
                    · exact Finset.mem_union_right _ h2''
                have h_strict : (Finset.univ.filter fun w => (val w).isSome).card ≤
                    2 * cl.width - 1 := by
                  have hc1 := (Finset.card_le_card hsub'').trans
                    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
                      (Finset.card_union_le _ _) _))
                  have hpc : 1 ≤ (btPVars cl).card := Finset.card_pos.2 ⟨u, hu⟩
                  omega
                omega
            let valOf : btPVars cl → ℕ := fun u =>
              ((val u.1).get ((htight.2 u.1).2 (Or.inr (Or.inl u.2)))).1
            obtain ⟨u_ex, hu_ex⟩ := hpvars_ne
            obtain ⟨⟨u₀, hu₀⟩, _, hu₀_min⟩ :=
              Finset.exists_min_image Finset.univ valOf
                (Finset.univ_nonempty_iff.2 ⟨⟨u_ex, hu_ex⟩⟩)
            obtain ⟨α₀, r', hval_u₀, hptr_u₀, hlt_u₀⟩ := hall_ptr_lt u₀ hu₀
            obtain ⟨α₀', hval_u₀', hnext_u₀, _⟩ := hinv.2.1 u₀ r' hptr_u₀
            have hα₀_eq : α₀ = α₀' := Option.some.inj (hval_u₀.symm.trans hval_u₀')
            subst hα₀_eq
            obtain ⟨hnz_r', hlt_u₀', hval_r'⟩ := hnext_u₀ hlt_u₀
            have hu₀_le_t : α₀.1 ≤ t := hinv.2.2 u₀ α₀ hval_u₀
            have hno_in_u₀ : ∀ w, ptr w ≠ some u₀ := by
              intro w hpw
              have hw_p : w ∈ btPVars cl := (htight.1 w).1 (by simp [hpw])
              obtain ⟨α_w, r_w, hval_w, hptr_w, hlt_w⟩ := hall_ptr_lt w hw_p
              rw [hpw, Option.some.injEq] at hptr_w
              subst hptr_w
              obtain ⟨α_w', hval_w', hnext_w, _⟩ := hinv.2.1 w u₀ hpw
              have hαw_eq : α_w = α_w' := Option.some.inj (hval_w.symm.trans hval_w')
              subst hαw_eq
              obtain ⟨_, _, hval_u₀''⟩ := hnext_w hlt_w
              rw [hval_u₀, Option.some.injEq] at hval_u₀''
              have hmin := hu₀_min ⟨w, hw_p⟩ (Finset.mem_univ _)
              have heq1 : valOf ⟨u₀, hu₀⟩ = α₀.1 := by simp [valOf, hval_u₀]
              have heq2 : valOf ⟨w, hw_p⟩ = α_w.1 := by simp [valOf, hval_w]
              have heq3 : α₀.1 = α_w.1 + 1 := congrArg Fin.val hval_u₀''
              omega
            have hr'ner : r' ≠ r := fun heq => by
              subst heq; rw [hval_r'] at hval_r_none; cases hval_r_none
            let val' := Function.update val r (some α₀)
            let ptr' := Function.update ptr r (some r')
            have hinv' : btWalkInv val' ptr' t := by
              refine ⟨?_, ?_, ?_⟩
              · intro w α' hα' hw0
                by_cases hwr : w = r
                · subst hwr; exact absurd (Fin.ext hw0) hr_ne0
                · simp only [val', Function.update_of_ne hwr] at hα'
                  exact hinv.1 w α' hα' hw0
              · intro w r'' hpw
                by_cases hwr : w = r
                · subst hwr
                  simp only [ptr', Function.update_self, Option.some.injEq] at hpw
                  subst hpw
                  refine ⟨α₀, by simp [val'], ?_, fun hbad => absurd hbad (by omega)⟩
                  intro _
                  refine ⟨hnz_r', hlt_u₀', ?_⟩
                  dsimp only [val']
                  rw [Function.update_of_ne hr'ner]
                  exact hval_r'
                · simp only [ptr', Function.update_of_ne hwr] at hpw
                  obtain ⟨α_w, hval_w, hnext_w, hmax_w⟩ := hinv.2.1 w r'' hpw
                  have hwr' : w ≠ r := hwr
                  have hr''r : r'' ≠ r := fun heq => by
                    subst heq
                    by_cases hltw : α_w.1 + 1 < d ^ c
                    · obtain ⟨_, _, hvr⟩ := hnext_w hltw
                      rw [hval_r_none] at hvr; cases hvr
                    · rw [← hmax_w (by omega)] at hval_w
                      rw [hval_r_none] at hval_w; cases hval_w
                  refine ⟨α_w, by simp [val', hwr', hval_w], ?_, hmax_w⟩
                  intro hltw
                  obtain ⟨hnz, hltw', hvr''⟩ := hnext_w hltw
                  exact ⟨hnz, hltw', by simp [val', hr''r, hvr'']⟩
              · intro w α' hα'
                by_cases hwr : w = r
                · subst hwr
                  simp only [val', Function.update_self, Option.some.injEq] at hα'
                  subst hα'
                  exact hu₀_le_t
                · simp only [val', Function.update_of_ne hwr] at hα'
                  exact hinv.2.2 w α' hα'
            refine ⟨val', ptr', t, btBit r'.1 j.1, Nat.le_succ t, hinv', by simp [evalBT, ptr'], ?_,
              Or.inl rfl⟩
            rintro ⟨w, bw⟩ hwm
            cases w with
            | x rx sx ax =>
              have hne : rx ≠ r := fun heq => by
                subst heq
                have hs := (htight.2 rx).2 (Or.inl
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, sx, ax, bw, hwm⟩))
                rw [hval_r_none] at hs; cases hs
              simp [evalBT, val', hne]
            | p rp tp =>
              have hne : rp ≠ r := fun heq => by
                subst heq
                have hs := (htight.1 rp).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, tp, bw, hwm⟩)
                rw [hpr] at hs; cases hs
              simp [evalBT, ptr', hne]

/-- **Theorem 14 (lower bound)**: for `k ≥ 1`, `c ≥ 2`, `d ≥ 2`, every Resolution refutation
of `bussThapenFormula k c d` of width strictly less than `2 ^ k / 2` has depth at least `d ^ c`. -/
theorem bussThapen_depth_ge_of_width_lt {k c d : ℕ} (hk : 1 ≤ k) (hc : 2 ≤ c) (hd : 2 ≤ d)
    {p : ResProof (bussThapenFormula k c d (by omega))} (hp : p.IsRefutation)
    (hw : p.width < 2 ^ k / 2) : d ^ c ≤ p.depth := by
  have hd_pos : 0 < d := by omega
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hw0 : p.width = 0 := by omega
    obtain ⟨hpos, _⟩ := hp
    have hpar0 : p.parents ⟨0, hpos⟩ = none := by
      cases hp0 : p.parents ⟨0, hpos⟩ with
      | none => rfl
      | some trip =>
        rcases trip with ⟨i₁, _, _⟩
        have hv := p.valid ⟨0, hpos⟩
        rw [hp0] at hv
        exact absurd hv.1 (Nat.not_lt_zero _)
    have hax0 : p.clause ⟨0, hpos⟩ ∈ bussThapenFormula 1 c d hd_pos := by
      have hv := p.valid ⟨0, hpos⟩; rwa [hpar0] at hv
    have h1 := bussThapenFormula_width_pos (by omega) hd_pos hax0
    have h2 := p.clause_width_le_width ⟨0, hpos⟩
    omega
  · have hw_bound : ∀ i : Fin p.size, 2 * (p.clause i).width ≤ 2 ^ k - 2 := by
      intro i
      have hci := (p.clause_width_le_width i).trans_lt hw
      have hdiv : 2 ^ k = 2 * (2 ^ k / 2) := by
        have hk0 : k ≠ 0 := by omega
        rw [← Nat.pow_pred_mul (Nat.pos_of_ne_zero hk0)]
        omega
      omega
    have hmain : ∀ (m : ℕ) (i : Fin p.size), p.nodeDepth i.1 = m →
        ∀ (val : Fin (2 ^ k) → Option (Fin (d ^ c)))
          (ptr : Fin (2 ^ k) → Option (Fin (2 ^ k))) (t : ℕ),
          t ≤ d ^ c - 1 → btWalkInv val ptr t → btFalsifies hd_pos val ptr (p.clause i) →
          btTight val ptr (p.clause i) →
          d ^ c - 1 ≤ t + m ∧
            ((t = d ^ c - 1 → (btPVars (p.clause i)).Nonempty) → d ^ c ≤ t + m) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i hm val ptr t ht_le hinv hfals htight
        have hv := p.valid i
        cases hpar : p.parents i with
        | none =>
          rw [hpar] at hv
          obtain ⟨r, hr_end, hr_val⟩ := no_start_trans_falsified hk hc hd hinv hv hfals
          have hm0 : m = 0 := by rw [← hm, p.nodeDepth_axiom hpar]
          have ht_max : d ^ c - 1 ≤ t := hinv.2.2 r _ hr_val
          have hp_empty : ¬ (btPVars (p.clause i)).Nonempty := by
            intro ⟨u, hu⟩
            simp only [hr_end, endClause_eq_negCounter, btPVars, Finset.mem_filter,
              Finset.mem_univ, true_and, mem_negCounter_iff] at hu
            rcases hu with ⟨t', b, s, hs⟩
            cases hs
          refine ⟨by omega, fun hp_imp => ?_⟩
          exfalso
          exact hp_empty (hp_imp (by omega))
        | some trip =>
          rcases trip with ⟨i₁, i₂, v⟩
          rw [hpar] at hv
          rcases hv with ⟨hi₁, hi₂, hv₁, hv₂, hres⟩
          have hm_pos : p.nodeDepth i.1 = max (p.nodeDepth i₁.1) (p.nodeDepth i₂.1) + 1 :=
            p.nodeDepth_resolve hpar
          rw [hm] at hm_pos
          obtain ⟨val', ptr', t', bv, ht'_le, hinv', hev', hagr, ht_cases⟩ :=
            btWalk_step hk2 hc hd hinv htight (hw_bound i) v
          have hpick : ∃ (i_next : Fin p.size), i_next.1 < i.1 ∧
              btFalsifies hd_pos val' ptr' (p.clause i_next) ∧
              p.nodeDepth i_next.1 + 1 ≤ m ∧
              (v, !bv) ∈ p.clause i_next := by
            have hfal_res : btFalsifies hd_pos val' ptr' (p.clause i) := fun l hl => by
              rw [hagr l hl]; exact hfals l hl
            cases hbv : bv with
            | false =>
              refine ⟨i₁, hi₁, ?_, by omega, by simpa [hbv] using hv₁⟩
              intro l hl
              rcases eq_or_ne l (v, true) with rfl | hne
              · simpa [hbv] using hev'
              · exact hfal_res l (by rw [hres]; exact Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩))
            | true =>
              refine ⟨i₂, hi₂, ?_, by omega, by simpa [hbv] using hv₂⟩
              intro l hl
              rcases eq_or_ne l (v, false) with rfl | hne
              · simpa [hbv] using hev'
              · exact hfal_res l (by rw [hres]; exact Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩))
          obtain ⟨i_next, _, hfals_next, hdep_next, hv_in_next⟩ := hpick
          have hres_next := restrict_tight_inv hd_pos hinv' hfals_next
          rcases hres_next with ⟨hfals_r, htight_r, hinv_r⟩
          have ht'_bound : t' ≤ d ^ c - 1 := by
            rcases ht_cases with ht'_eq | ⟨ht'_eq, _, _⟩
            · exact ht'_eq ▸ ht_le
            · omega
          obtain ⟨ih1, ih2⟩ := ih (p.nodeDepth i_next.1) (by omega) i_next rfl _ _ t'
            ht'_bound hinv_r hfals_r htight_r
          refine ⟨by omega, fun hp_imp => ?_⟩
          rcases ht_cases with ht'_eq | ⟨ht'_eq, _, r, j, rfl⟩
          · by_cases hteq : t = d ^ c - 1
            · omega
            · omega
          · have hhasP : (btPVars (p.clause i_next)).Nonempty :=
              ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, !bv, hv_in_next⟩⟩
            have hih2 := ih2 (fun _ => hhasP)
            omega
    obtain ⟨hpos, hnil⟩ := hp
    let i₀ : Fin p.size := ⟨p.size - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
    have hdc_gt : 1 < d ^ c := by
      have : 2 ^ 2 ≤ d ^ c := (Nat.pow_le_pow_left hd 2).trans (Nat.pow_le_pow_right hd_pos hc)
      omega
    have hfals₀ : btFalsifies hd_pos (fun _ => none) (fun _ => none) (p.clause i₀) := by
      intro l hl; rw [hnil] at hl; simp at hl
    have htight₀ : btTight (fun _ : Fin (2 ^ k) => (none : Option (Fin (d ^ c))))
        (fun _ => none) (p.clause i₀) := by
      dsimp only [i₀]
      rw [hnil]
      exact ⟨fun r => by simp [btPVars], fun r => by simp [btXVars, btPVars]⟩
    have hinv₀ : btWalkInv (fun _ : Fin (2 ^ k) => (none : Option (Fin (d ^ c))))
        (fun _ => none) 0 :=
      ⟨fun _ _ h => absurd h (by simp), fun _ _ h => absurd h (by simp),
        fun _ _ h => absurd h (by simp)⟩
    have hres := (hmain (p.nodeDepth i₀.1) i₀ rfl _ _ 0 (Nat.zero_le _) hinv₀ hfals₀ htight₀).2
      (fun h => absurd h (by omega))
    rw [ResProof.depth_eq_nodeDepth hpos]
    simpa [i₀] using hres

end LowerBound

/-! ### Asymptotic Family (`Corollary 15`) -/

section Corollary15

/-- Embed a CNF over `α` into `Fin n` via an injection `f : α → Fin n`. -/
@[expose] def cnfEmbed {α : Type*} {n : ℕ} (f : α → Fin n) (φ : CNF α) : CNF (Fin n) :=
  φ.map (List.map fun l => (f l.1, l.2))

theorem cnfEmbed_width_le {α : Type*} [DecidableEq α] {n : ℕ} (f : α → Fin n) (φ : CNF α)
    {w : ℕ} (hw : ∀ c ∈ φ, c.width ≤ w) :
    ∀ c ∈ cnfEmbed f φ, c.width ≤ w := by
  intro c hc
  simp only [cnfEmbed, List.mem_map] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩
  have hsub : (c₀.map fun l => (f l.1, l.2)).toFinset ⊆
      c₀.toFinset.image (fun l => (f l.1, l.2)) := by
    intro l hl
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map] at hl ⊢
    exact hl
  rw [Clause.width]
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (hw c₀ hc₀))

private def resProofMap {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) {φ : CNF α} (p : ResProof φ) :
    ResProof (φ.map (List.map fun l => (f l.1, l.2))) where
  size := p.size
  clause := fun i => (p.clause i).map fun l => (f l.1, l.2)
  parents := fun i => match p.parents i with
    | none => none
    | some (i₁, i₂, v) => some (i₁, i₂, f v)
  valid := fun i => by
    have hv := p.valid i
    cases hpar : p.parents i with
    | none =>
      rw [hpar] at hv
      exact List.mem_map.2 ⟨p.clause i, hv, rfl⟩
    | some trip =>
      rcases trip with ⟨i₁, i₂, v⟩
      rw [hpar] at hv
      rcases hv with ⟨h1, h2, hm1, hm2, hres⟩
      refine ⟨h1, h2, List.mem_map.2 ⟨(v, true), hm1, rfl⟩,
        List.mem_map.2 ⟨(v, false), hm2, rfl⟩, ?_⟩
      rw [hres, Clause.resolvent, Clause.resolvent, List.map_append, List.filter_map,
        List.filter_map]
      congr 2 <;> congr 1 <;> ext l <;> rcases l with ⟨x, ⟨⟩⟩ <;> simp [hf.eq_iff]

private theorem resProofMap_width_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) {φ : CNF α} (p : ResProof φ) :
    (resProofMap f hf p).width ≤ p.width := by
  rw [ResProof.width_le_iff]
  intro i
  simp only [resProofMap]
  have hsub : ((p.clause i).map fun l => (f l.1, l.2)).toFinset ⊆
      (p.clause i).toFinset.image (fun l => (f l.1, l.2)) := by
    intro l hl
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map] at hl ⊢
    exact hl
  rw [Clause.width]
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (p.clause_width_le_width i))

private theorem list_map_filter_injOn {α : Type*} [DecidableEq α] {n : ℕ}
    (f : α → Fin n) (g_inv : Fin n → α)
    (hginj : ∀ x y : Fin n, (∃ a, f a = x) → (∃ a, f a = y) → (g_inv x = g_inv y ↔ x = y))
    (cl : List (Literal (Fin n))) (hcl : ∀ l ∈ cl, ∃ a, f a = l.1)
    (v : Fin n) (hv : ∃ a, f a = v) (b : Bool) :
    (cl.filter (· ≠ (v, b))).map (fun l => (g_inv l.1, l.2)) =
      (cl.map (fun l => (g_inv l.1, l.2))).filter (· ≠ (g_inv v, b)) := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
    have hl : ∃ a, f a = l.1 := hcl l List.mem_cons_self
    have hls : ∀ l' ∈ ls, ∃ a, f a = l'.1 := fun l' hl' => hcl l' (List.mem_cons_of_mem _ hl')
    have hiff : (g_inv l.1, l.2) = (g_inv v, b) ↔ l = (v, b) := by
      constructor
      · intro h
        have h1 : g_inv l.1 = g_inv v := congrArg Prod.fst h
        have h2 : l.2 = b := congrArg Prod.snd h
        exact Prod.ext ((hginj l.1 v hl hv).1 h1) h2
      · intro h; subst h; rfl
    by_cases hl' : l = (v, b)
    · have heq' : (g_inv l.1, l.2) = (g_inv v, b) := hiff.2 hl'
      have h1 : decide (l ≠ (v, b)) = false := decide_eq_false (not_not.2 hl')
      have h2 : decide ((g_inv l.1, l.2) ≠ (g_inv v, b)) = false :=
        decide_eq_false (not_not.2 heq')
      rw [List.filter_cons, List.map_cons, List.filter_cons, h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hls
    · have hne' : (g_inv l.1, l.2) ≠ (g_inv v, b) := fun h => hl' (hiff.1 h)
      have h1 : decide (l ≠ (v, b)) = true := decide_eq_true hl'
      have h2 : decide ((g_inv l.1, l.2) ≠ (g_inv v, b)) = true := decide_eq_true hne'
      rw [List.filter_cons, List.map_cons, List.filter_cons, h1, h2]
      simp only [↓reduceIte, List.map_cons]
      exact congrArg _ (ih hls)

private theorem resProofPullback {α : Type*} [DecidableEq α] {n : ℕ} (f : α → Fin n)
    (hf : Function.Injective f) (x₀ : α) {φ : CNF α} (q : ResProof (cnfEmbed f φ)) :
    ∃ p : ResProof φ, (q.IsRefutation → p.IsRefutation) ∧
      p.size = q.size ∧ p.width ≤ q.width ∧ p.depth = q.depth := by
  classical
  have hrange : ∀ j : ℕ, ∀ hj : j < q.size, ∀ l ∈ q.clause ⟨j, hj⟩, ∃ a : α, f a = l.1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj l hl
      have hv := q.valid ⟨j, hj⟩
      cases hpar : q.parents ⟨j, hj⟩ with
      | none =>
        rw [hpar] at hv
        simp only [cnfEmbed, List.mem_map] at hv
        rcases hv with ⟨c₀, _, heq⟩
        rw [← heq] at hl
        simp only [List.mem_map] at hl
        rcases hl with ⟨l₀, _, rfl⟩
        exact ⟨l₀.1, rfl⟩
      | some trip =>
        rcases trip with ⟨i₁, i₂, v⟩
        rw [hpar] at hv
        rcases hv with ⟨h1, h2, _, _, hres⟩
        rw [hres] at hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl₁, _⟩ | ⟨hl₂, _⟩
        · exact ih i₁.1 h1 i₁.2 l hl₁
        · exact ih i₂.1 h2 i₂.2 l hl₂
  let g_inv : Fin n → α := fun y =>
    if h : ∃ a, f a = y then Classical.choose h else x₀
  have hgf : ∀ a : α, g_inv (f a) = a := fun a => by
    dsimp only [g_inv]
    split_ifs with hex
    · exact hf (Classical.choose_spec hex)
    · exact absurd ⟨a, rfl⟩ hex
  have hginj : ∀ x y : Fin n, (∃ a, f a = x) → (∃ a, f a = y) →
      (g_inv x = g_inv y ↔ x = y) := by
    rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
    simp [hgf, hf.eq_iff]
  let p : ResProof φ :=
    { size := q.size
      clause := fun i => (q.clause i).map fun l => (g_inv l.1, l.2)
      parents := fun i => match q.parents i with
        | none => none
        | some (i₁, i₂, v) => some (i₁, i₂, g_inv v)
      valid := fun i => by
        have hv := q.valid i
        cases hpar : q.parents i with
        | none =>
          rw [hpar] at hv
          simp only [cnfEmbed, List.mem_map] at hv
          rcases hv with ⟨c₀, hc₀, heq⟩
          have hback : (q.clause i).map (fun l => (g_inv l.1, l.2)) = c₀ := by
            rw [← heq, List.map_map]
            have hid : (fun x : Literal α => (g_inv (f x.1), x.2)) = id := by
              funext ⟨x, b⟩; simp [hgf]
            change c₀.map (fun x : Literal α => (g_inv (f x.1), x.2)) = c₀
            rw [hid, List.map_id]
          rwa [hback]
        | some trip =>
          rcases trip with ⟨i₁, i₂, v⟩
          rw [hpar] at hv
          rcases hv with ⟨h1, h2, hm1, hm2, hres⟩
          have hv_ex : ∃ a, f a = v := hrange i₁.1 i₁.2 (v, true) hm1
          have hcl1 : ∀ l ∈ q.clause i₁, ∃ a, f a = l.1 := hrange i₁.1 i₁.2
          have hcl2 : ∀ l ∈ q.clause i₂, ∃ a, f a = l.1 := hrange i₂.1 i₂.2
          refine ⟨h1, h2, List.mem_map.2 ⟨(v, true), hm1, rfl⟩,
            List.mem_map.2 ⟨(v, false), hm2, rfl⟩, ?_⟩
          rw [hres, Clause.resolvent, Clause.resolvent, List.map_append]
          rw [list_map_filter_injOn f g_inv hginj (q.clause i₁) hcl1 v hv_ex true,
            list_map_filter_injOn f g_inv hginj (q.clause i₂) hcl2 v hv_ex false] }
  have hdep : ∀ j : ℕ, p.nodeDepth j = q.nodeDepth j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < q.size
      · have hv := q.valid ⟨j, hj⟩
        cases hpar : q.parents ⟨j, hj⟩ with
        | none =>
          have hp0 : p.parents ⟨j, hj⟩ = none := by simp [p, hpar]
          rw [p.nodeDepth_axiom hp0, q.nodeDepth_axiom hpar]
        | some trip =>
          rcases trip with ⟨i₁, i₂, v⟩
          rw [hpar] at hv
          have hp_res : p.parents ⟨j, hj⟩ = some (i₁, i₂, g_inv v) := by simp [p, hpar]
          rw [p.nodeDepth_resolve hp_res, q.nodeDepth_resolve hpar, ih i₁.1 hv.1, ih i₂.1 hv.2.1]
      · rw [p.nodeDepth_of_not_lt hj, q.nodeDepth_of_not_lt hj]
  refine ⟨p, ?_, rfl, ?_, ?_⟩
  · rintro ⟨hpos, hnil⟩
    exact ⟨hpos, by simp [p, hnil]⟩
  · rw [ResProof.width_le_iff]
    intro i
    have hsub : (p.clause i).toFinset ⊆
        (q.clause i).toFinset.image (fun l => (g_inv l.1, l.2)) := by
      intro l hl
      simp only [p, Finset.mem_image, List.mem_toFinset, List.mem_map] at hl ⊢
      exact hl
    rw [Clause.width]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le).trans (q.clause_width_le_width i))
  · by_cases hpos : 0 < q.size
    · rw [p.depth_eq_nodeDepth hpos, q.depth_eq_nodeDepth hpos]
      exact hdep _
    · rw [p.depth_eq_zero_of_not_pos hpos, q.depth_eq_zero_of_not_pos hpos]

/-- **Corollary 15**: For every `n ≥ 2`, there exists an explicit unsatisfiable CNF formula `Ψ`
over `Fin n` of size `≤ n ^ 4` and initial width `O(log n)` admitting a Resolution refutation
of size `≤ n ^ 4` and width `O(log n)`, such that every Resolution refutation of `Ψ` of width
`≤ n / (40 * (Nat.log 2 n + 1))` has depth `> n ^ 2 / (400 * (Nat.log 2 n + 1) ^ 2)`. -/
theorem corollary15_family (n : ℕ) (hn : 2 ≤ n) :
    ∃ Ψ : CNF (Fin n),
      Ψ.length ≤ n ^ 4 ∧
      (∀ cl ∈ Ψ, cl.width ≤ 4 * (Nat.log 2 n + 1)) ∧
      (∃ p : ResProof Ψ, p.IsRefutation ∧
        p.size ≤ n ^ 4 ∧
        p.width ≤ 5 * (Nat.log 2 n + 1)) ∧
      (∀ p : ResProof Ψ, p.IsRefutation →
        p.width ≤ n / (40 * (Nat.log 2 n + 1)) →
        n ^ 2 / (400 * (Nat.log 2 n + 1) ^ 2) < p.depth) := by
  have hn16 : 16 ≤ n ^ 4 := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
  by_cases hn40 : n < 40
  · let v0 : Fin n := ⟨0, by omega⟩
    let Ψ : CNF (Fin n) := [[(v0, true)], [(v0, false)]]
    refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
    · change 2 ≤ n ^ 4; omega
    · intro cl hcl
      rcases List.mem_cons.1 hcl with rfl | hcl
      · have h1 : Clause.width [(v0, true)] ≤ 1 := Clause.width_le_length [(v0, true)]
        omega
      · rcases List.mem_cons.1 hcl with rfl | hcl
        · have h1 : Clause.width [(v0, false)] ≤ 1 := Clause.width_le_length [(v0, false)]
          omega
        · simp at hcl
    · let p : ResProof Ψ :=
        { size := 3
          clause := fun i => match i.1 with | 0 => [(v0, true)] | 1 => [(v0, false)] | _ => []
          parents := fun i => match i.1 with | 0 => none | 1 => none | _ => some (0, 1, v0)
          valid := fun i => by
            fin_cases i
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · refine ⟨by decide, by decide, by simp, by simp, ?_⟩
              simp [Clause.resolvent] }
      have hp_sz : p.size ≤ n ^ 4 := by change 3 ≤ n ^ 4; omega
      refine ⟨p, ⟨by change 0 < 3; decide, rfl⟩, hp_sz, ?_⟩
      rw [ResProof.width_le_iff]
      intro i
      fin_cases i
      · have h1 : Clause.width [(v0, true)] ≤ 1 := Clause.width_le_length [(v0, true)]
        change Clause.width [(v0, true)] ≤ _; omega
      · have h1 : Clause.width [(v0, false)] ≤ 1 := Clause.width_le_length [(v0, false)]
        change Clause.width [(v0, false)] ≤ _; omega
      · simp [p]
    · intro q hq_ref hqw
      have hdiv0 : n / (40 * (Nat.log 2 n + 1)) = 0 := by
        have hpos : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
        have hlt : n < 40 * (Nat.log 2 n + 1) := by nlinarith
        exact Nat.div_eq_of_lt hlt
      have hqw0 : q.width = 0 := by omega
      have hpos := hq_ref.1
      have hpar0 : q.parents ⟨0, hpos⟩ = none := by
        cases hp0 : q.parents ⟨0, hpos⟩ with
        | none => rfl
        | some trip =>
          rcases trip with ⟨i₁, _, _⟩
          have hv := q.valid ⟨0, hpos⟩
          rw [hp0] at hv
          exact absurd hv.1 (Nat.not_lt_zero _)
      have hax0 : q.clause ⟨0, hpos⟩ ∈ Ψ := by
        have hv := q.valid ⟨0, hpos⟩
        rwa [hpar0] at hv
      have hw1 : 1 ≤ (q.clause ⟨0, hpos⟩).width := by
        rcases List.mem_cons.1 hax0 with h0 | h0
        · rw [h0, Clause.width]; simp
        · rcases List.mem_cons.1 h0 with h1 | h1
          · rw [h1, Clause.width]; simp
          · simp at h1
      have hle := q.clause_width_le_width ⟨0, hpos⟩
      omega
  · have hn_ge : 40 ≤ n := Nat.le_of_not_lt hn40
    let S_k := (Finset.range (n + 1)).filter fun k => 2 ≤ k ∧ 5 * 2 ^ k * k ≤ n
    have h2mem : 2 ∈ S_k := by
      simp only [S_k, Finset.mem_filter, Finset.mem_range]
      omega
    obtain ⟨k, hk_mem, hk_max⟩ := S_k.exists_max_image id ⟨2, h2mem⟩
    simp only [S_k, Finset.mem_filter, Finset.mem_range, id_eq] at hk_mem hk_max
    rcases hk_mem with ⟨_, hk2, hk_fit⟩
    have hsucc_gt : n < 5 * 2 ^ (k + 1) * (k + 1) := by
      by_contra hle
      rw [not_lt] at hle
      have hk1_lt : k + 1 < n + 1 := by
        have h2k : 2 ^ (k + 1) ≤ n := by
          have hmul : 2 ^ (k + 1) ≤ 5 * 2 ^ (k + 1) * (k + 1) := by
            calc 2 ^ (k + 1) = 1 * 2 ^ (k + 1) * 1 := by ring
              _ ≤ 5 * 2 ^ (k + 1) * (k + 1) := by gcongr <;> omega
          exact hmul.trans hle
        have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
        omega
      have := hk_max (k + 1) ⟨hk1_lt, by omega, hle⟩
      omega
    have hk_log : k ≤ Nat.log 2 n := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      have hmul : 2 ^ k ≤ 5 * 2 ^ k * k := by
        calc 2 ^ k = 1 * 2 ^ k * 1 := by ring
          _ ≤ 5 * 2 ^ k * k := by gcongr <;> omega
      exact hmul.trans hk_fit
    let c := 2 * k
    let d := 2
    have hc4 : 4 ≤ c := by dsimp [c]; omega
    have hcard_bt : Fintype.card (BTVar k c d) ≤ n := by
      rw [card_BTVar]
      have h1 : 2 ^ k * c * d + 2 ^ k * k = 5 * 2 ^ k * k := by
        dsimp [c, d]; ring
      exact h1 ▸ hk_fit
    let e_fin : BTVar k c d ≃ Fin (Fintype.card (BTVar k c d)) := Fintype.equivFin (BTVar k c d)
    let f_inj : BTVar k c d → Fin n := fun v => ⟨(e_fin v).1, lt_of_lt_of_le (e_fin v).2 hcard_bt⟩
    have hf_inj : Function.Injective f_inj := fun v₁ v₂ h => by
      apply e_fin.injective
      exact Fin.ext (congrArg (fun x : Fin n => x.1) h)
    let φ := bussThapenFormula k c d (by decide)
    have hpow4 : 6 * k * (2 ^ k) ^ 4 ≤ n ^ 4 := by
      have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      have h625 : 6 * k ≤ 625 * k ^ 4 := by nlinarith
      have hpow_le : (5 * 2 ^ k * k) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hk_fit 4
      calc 6 * k * (2 ^ k) ^ 4
          ≤ (625 * k ^ 4) * (2 ^ k) ^ 4 := Nat.mul_le_mul_right _ h625
        _ = (5 * 2 ^ k * k) ^ 4 := by ring
        _ ≤ n ^ 4 := hpow_le
    refine ⟨cnfEmbed f_inj φ, ?_, ?_, ?_, ?_⟩
    · simp only [cnfEmbed, List.length_map]
      have hlen : φ.length ≤ d ^ c * (2 ^ k) ^ 2 * c :=
        bussThapenFormula_length_le (k := k) (c := c) (d := d) (by omega) (by omega) le_rfl
      have hpow_eq : d ^ c * (2 ^ k) ^ 2 * c = 2 * k * (2 ^ k) ^ 4 := by
        dsimp [c, d]
        rw [mul_comm 2 k, pow_mul]
        ring
      have hle6 : 2 * k * (2 ^ k) ^ 4 ≤ 6 * k * (2 ^ k) ^ 4 := by gcongr; omega
      exact hlen.trans (hpow_eq ▸ hle6.trans hpow4)
    · refine cnfEmbed_width_le f_inj φ fun cl hcl => ?_
      refine (bussThapenFormula_width_le (by decide) hcl).trans ?_
      dsimp [c]; omega
    · obtain ⟨p, hp_ref, hp_size, hp_w⟩ := bussThapen_refutable (k := k) (c := c) (d := d)
        (by omega) (by omega) le_rfl
      let q := resProofMap f_inj hf_inj p
      refine ⟨q, ⟨hp_ref.1, by simp [q, resProofMap, hp_ref.2]⟩, ?_, ?_⟩
      · have hsz : q.size ≤ 3 * d ^ c * (2 ^ k) ^ 2 * c := hp_size
        have hpow_eq : 3 * d ^ c * (2 ^ k) ^ 2 * c = 6 * k * (2 ^ k) ^ 4 := by
          dsimp [c, d]
          rw [mul_comm 2 k, pow_mul]
          ring
        exact hsz.trans (hpow_eq ▸ hpow4)
      · refine (resProofMap_width_le f_inj hf_inj p).trans (hp_w.trans ?_)
        dsimp [c]; omega
    · intro q hq_ref hq_w
      let x₀ : BTVar k c d := .x ⟨0, Nat.two_pow_pos k⟩ ⟨0, by omega⟩ ⟨0, by decide⟩
      obtain ⟨p, hp_ref, _, hp_w, hp_dep⟩ := resProofPullback f_inj hf_inj x₀ q
      have hp_ref' : p.IsRefutation := hp_ref hq_ref
      have h2k_eq : 2 ^ k = 2 * (2 ^ k / 2) := by
        have hk0 : k ≠ 0 := by omega
        rw [← Nat.pow_pred_mul (Nat.pos_of_ne_zero hk0)]
        omega
      have hdiv_lt : n / (40 * (Nat.log 2 n + 1)) < 2 ^ k / 2 := by
        refine Nat.div_lt_of_lt_mul ?_
        have hhalf : 2 ≤ 2 ^ k / 2 := by
          have h4 : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
          omega
        have hstep1 : 5 * 2 ^ (k + 1) * (k + 1) = 20 * (k + 1) * (2 ^ k / 2) := by
          calc 5 * 2 ^ (k + 1) * (k + 1) = 10 * 2 ^ k * (k + 1) := by rw [pow_succ]; ring
            _ = 10 * (2 * (2 ^ k / 2)) * (k + 1) := by rw [← h2k_eq]
            _ = 20 * (k + 1) * (2 ^ k / 2) := by ring
        calc n < 5 * 2 ^ (k + 1) * (k + 1) := hsucc_gt
          _ = 20 * (k + 1) * (2 ^ k / 2) := hstep1
          _ ≤ 20 * (Nat.log 2 n + 1) * (2 ^ k / 2) := by gcongr
          _ < 40 * (Nat.log 2 n + 1) * (2 ^ k / 2) := by nlinarith
      have hpw_lt : p.width < 2 ^ k / 2 := lt_of_le_of_lt hp_w (lt_of_le_of_lt hq_w hdiv_lt)
      have hdep_lb : d ^ c ≤ p.depth :=
        bussThapen_depth_ge_of_width_lt (by omega) (by omega) le_rfl hp_ref' hpw_lt
      have hdc_eq : d ^ c = (2 ^ k) ^ 2 := by
        dsimp [c, d]; rw [mul_comm 2 k, pow_mul]
      have hn_lt_2k : n < 10 * 2 ^ k * (Nat.log 2 n + 1) := by
        calc n < 5 * 2 ^ (k + 1) * (k + 1) := hsucc_gt
          _ = 10 * 2 ^ k * (k + 1) := by rw [pow_succ]; ring
          _ ≤ 10 * 2 ^ k * (Nat.log 2 n + 1) := by gcongr
      have hn2_lt : n ^ 2 < 400 * (Nat.log 2 n + 1) ^ 2 * (2 ^ k) ^ 2 := by
        calc n ^ 2 < (10 * 2 ^ k * (Nat.log 2 n + 1)) ^ 2 :=
              Nat.pow_lt_pow_left hn_lt_2k (by decide)
          _ = 100 * (Nat.log 2 n + 1) ^ 2 * (2 ^ k) ^ 2 := by ring
          _ < 400 * (Nat.log 2 n + 1) ^ 2 * (2 ^ k) ^ 2 := by
              have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 * (2 ^ k) ^ 2 :=
                Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.two_pow_pos k))
              nlinarith
      have hdiv_dep : n ^ 2 / (400 * (Nat.log 2 n + 1) ^ 2) < (2 ^ k) ^ 2 :=
        Nat.div_lt_of_lt_mul (by linarith [hn2_lt])
      rw [hdc_eq] at hdep_lb
      omega

end Corollary15

end Papers.lipics_itcs_2026_81
