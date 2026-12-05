module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06269.EditOps
import Mathlib.Data.List.TakeDrop

/-!
# Computable Edit Distances and Lowrance–Wagner Characterization

This module proves the unified Wagner–Fischer / Lowrance–Wagner script characterization for all
three metrics in Table 1 (`lcs`, `lev`, `dl`), defines the computable word edit distance
`wordDist`, establishes its metric axioms, bi-Lipschitz equivalence across the Levenshtein
family, and exact left/right cancellation invariance of $d_{lcs}$.

## Main definitions

* `Papers.arxiv_2605_06269.dlDist`: computable unrestricted Damerau–Levenshtein distance.
* `Papers.arxiv_2605_06269.wordDist`: computable exact word edit distance for all three
  Table 1 metrics.

## Main results

* `Papers.arxiv_2605_06269.exists_unifiedScript_of_editSteps`: unified Wagner–Fischer and
  Lowrance–Wagner existence theorem.
* `Papers.arxiv_2605_06269.isLeast_wordDist`: operational characterization of `wordDist`.
* `Papers.arxiv_2605_06269.wordDist_equiv_lcs`: bi-Lipschitz equivalence across Table 1.
* `Papers.arxiv_2605_06269.wordDist_lcs_append_left`, `wordDist_lcs_append_right`: exact
  cancellation invariance of $d_{lcs}$.
-/

public section

namespace Papers.arxiv_2605_06269

open Cslib.Algorithms.Lean.EditDistance

/-! ### List-splitting helpers -/

section ListHelpers

variable {α : Type*}

private theorem append_eq_append_of_le {a b p q : List α} (h : a ++ b = p ++ q)
    (hle : a.length ≤ p.length) :
    ∃ r, p = a ++ r ∧ b = r ++ q := by
  refine ⟨p.drop a.length, ?_, ?_⟩
  · have hpre := congrArg (List.take a.length) h
    rw [List.take_left, List.take_append_of_le_length hle] at hpre
    calc p = List.take a.length p ++ List.drop a.length p := (List.take_append_drop _ _).symm
      _ = a ++ List.drop a.length p := by rw [← hpre]
  · have hdrop := congrArg (List.drop a.length) h
    rw [List.drop_left, List.drop_append_of_le_length hle] at hdrop
    exact hdrop

private theorem split_mid_one {v t p' q : List α} {b₁ c : α}
    (h : v ++ [b₁] ++ t = p' ++ c :: q) (hlt : p'.length < v.length) :
    ∃ vtail, v = p' ++ c :: vtail ∧ vtail ++ [b₁] ++ t = q := by
  have h1 : v ++ ([b₁] ++ t) = p' ++ (c :: q) := by simpa [List.append_assoc] using h
  obtain ⟨r, hv, hr⟩ := append_eq_append_of_le h1.symm (Nat.le_of_lt hlt)
  cases r with
  | nil =>
    have := congrArg List.length hv
    simp at this; omega
  | cons x vtail =>
    simp only [List.cons_append, List.cons.injEq] at hr
    rcases hr with ⟨rfl, hrest⟩
    exact ⟨vtail, hv, by simpa [List.append_assoc] using hrest.symm⟩

private theorem split_mid_eq {v t p' q : List α} {b₁ c : α}
    (h : v ++ [b₁] ++ t = p' ++ c :: q) (heq : p'.length = v.length) :
    v = p' ∧ b₁ = c ∧ t = q := by
  have h1 : v ++ (b₁ :: t) = p' ++ (c :: q) := by simpa [List.append_assoc] using h
  obtain ⟨hvp, hrest⟩ := List.append_inj h1 heq.symm
  simp only [List.cons.injEq] at hrest
  exact ⟨hvp, hrest.1, hrest.2⟩

end ListHelpers

/-! ### Lowrance–Wagner one-step perturbation lemma -/

section DLScriptPerturb

variable {B : Type*}

private theorem src_map_del (u : List B) : UnifiedScript.src (u.map UnifiedOp.del) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

private theorem tgt_map_del (u : List B) : UnifiedScript.tgt (u.map UnifiedOp.del) = [] := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

private theorem cost_map_del [DecidableEq B] (u : List B) :
    UnifiedScript.cost (u.map UnifiedOp.del) = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]; omega

private theorem src_map_ins (v : List B) : UnifiedScript.src (v.map UnifiedOp.ins) = [] := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [ih]

private theorem tgt_map_ins (v : List B) : UnifiedScript.tgt (v.map UnifiedOp.ins) = v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [ih]

private theorem cost_map_ins [DecidableEq B] (v : List B) :
    UnifiedScript.cost (v.map UnifiedOp.ins) = v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [ih]; omega

private theorem allowed_dl_all (s : UnifiedScript B) : UnifiedScript.Allowed .dl s := by
  intro o _
  cases o <;> simp [UnifiedOp.allowed_sub, UnifiedOp.allowed_cross]

private theorem peel_leading_dels (s : UnifiedScript B) (ht : UnifiedScript.tgt s ≠ []) :
    ∃ (u : List B) (o : UnifiedOp B) (s' : UnifiedScript B),
      s = u.map .del ++ o :: s' ∧ o.tgt ≠ [] := by
  induction s with
  | nil => exact absurd rfl ht
  | cons o s ih =>
    cases o with
    | del a =>
      simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_del, List.nil_append] at ht
      obtain ⟨u, o', s', hs, ho'⟩ := ih ht
      exact ⟨a :: u, o', s', by simp [hs], ho'⟩
    | ins b => exact ⟨[], .ins b, s, rfl, by simp⟩
    | sub a b => exact ⟨[], .sub a b, s, rfl, by simp⟩
    | cross a₁ u a₂ b₂ v b₁ =>
      exact ⟨[], .cross a₁ u a₂ b₂ v b₁, s, rfl, by simp⟩

variable [DecidableEq B]

private theorem unifiedScript_ins_tgt {d : EditMetric} (s : UnifiedScript B)
    (hs : UnifiedScript.Allowed d s) (p q : List B) (c : B) (ht : UnifiedScript.tgt s = p ++ q) :
    ∃ s' : UnifiedScript B, UnifiedScript.Allowed d s' ∧
      UnifiedScript.src s' = UnifiedScript.src s ∧
      UnifiedScript.tgt s' = p ++ [c] ++ q ∧
      UnifiedScript.cost s' ≤ UnifiedScript.cost s + 1 := by
  induction s generalizing p q with
  | nil =>
    simp only [UnifiedScript.tgt_nil, List.nil_eq, List.append_eq_nil_iff] at ht
    rcases ht with ⟨rfl, rfl⟩
    exact ⟨[.ins c], by intro o ho; simp only [List.mem_singleton] at ho; subst ho; trivial,
      rfl, rfl, by simp⟩
  | cons o s ih =>
    have ho : o.Allowed d := hs o List.mem_cons_self
    have hs' : UnifiedScript.Allowed d s := fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    simp only [UnifiedScript.tgt_cons] at ht
    by_cases hp : o.tgt.length ≤ p.length
    · obtain ⟨r, hr, hq⟩ := append_eq_append_of_le ht hp
      obtain ⟨s', hal, hsrc, htgt, hcost⟩ := ih hs' r q hq
      refine ⟨o :: s', ?_, by simp [hsrc], by simp [hr, htgt, List.append_assoc], by simp; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ho
      · exact hal x hx
    · by_cases hp0 : p = []
      · subst hp0
        refine ⟨.ins c :: o :: s, ?_, by simp, ?_, by simp; omega⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · trivial
          · exact hs x hx
        · rw [UnifiedScript.tgt_cons, UnifiedOp.tgt_ins, UnifiedScript.tgt_cons, ht]
          simp
      · cases o with
        | del a => simp at hp
        | ins b =>
          simp only [UnifiedOp.tgt_ins, List.length_singleton] at hp
          exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hp0
        | sub a b =>
          simp only [UnifiedOp.tgt_sub, List.length_singleton] at hp
          exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hp0
        | cross a₁ u a₂ b₂ v b₁ =>
          have hd : d = .dl := ho
          subst hd
          simp only [UnifiedOp.tgt_cross, List.length_cons, List.length_append] at hp
          cases p with
          | nil => exact absurd rfl hp0
          | cons p0 p' =>
            simp only [UnifiedOp.tgt_cross, List.cons_append, List.cons.injEq] at ht
            rcases ht with ⟨rfl, ht'⟩
            have hp' : p'.length ≤ v.length := by simp at hp; omega
            have h1 : v ++ ([b₁] ++ UnifiedScript.tgt s) = p' ++ q := by
              simpa [List.append_assoc] using ht'
            obtain ⟨vtail, hv, hq⟩ := append_eq_append_of_le h1.symm hp'
            let v' := p' ++ [c] ++ vtail
            refine ⟨.cross a₁ u a₂ b₂ v' b₁ :: s, allowed_dl_all _, by simp, ?_, ?_⟩
            · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_cross, v', List.cons_append,
                List.append_assoc]
              simpa [List.append_assoc] using congrArg (fun x ↦ b₂ :: (p' ++ c :: x)) hq.symm
            · have hvlen : v.length = p'.length + vtail.length := by
                rw [hv, List.length_append]
              simp only [UnifiedScript.cost_cons, UnifiedOp.cost_cross, v', List.length_append,
                List.length_singleton]
              omega

private theorem unifiedScript_del_tgt {d : EditMetric} (s : UnifiedScript B)
    (hs : UnifiedScript.Allowed d s) (p q : List B) (c : B)
    (ht : UnifiedScript.tgt s = p ++ [c] ++ q) :
    ∃ s' : UnifiedScript B, UnifiedScript.Allowed d s' ∧
      UnifiedScript.src s' = UnifiedScript.src s ∧
      UnifiedScript.tgt s' = p ++ q ∧
      UnifiedScript.cost s' ≤ UnifiedScript.cost s + 1 := by
  induction s generalizing p q with
  | nil => simp at ht
  | cons o s ih =>
    have ho : o.Allowed d := hs o List.mem_cons_self
    have hs' : UnifiedScript.Allowed d s := fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    simp only [UnifiedScript.tgt_cons] at ht
    by_cases hp : o.tgt.length ≤ p.length
    · have ht1 : o.tgt ++ UnifiedScript.tgt s = p ++ (c :: q) := by
        simpa [List.append_assoc] using ht
      obtain ⟨r, hr, hq⟩ := append_eq_append_of_le ht1 hp
      obtain ⟨s', hal, hsrc, htgt, hcost⟩ := ih hs' r q (by simpa [List.append_assoc] using hq)
      refine ⟨o :: s', ?_, by simp [hsrc], by simp [hr, htgt, List.append_assoc], by simp; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ho
      · exact hal x hx
    · cases o with
      | del a => simp at hp
      | ins b =>
        simp only [UnifiedOp.tgt_ins, List.length_singleton] at hp
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0
        simp only [UnifiedOp.tgt_ins, List.singleton_append, List.nil_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, hq⟩
        exact ⟨s, hs', by simp, by simpa using hq,
          by simp only [UnifiedScript.cost_cons, UnifiedOp.cost_ins]; omega⟩
      | sub a b =>
        simp only [UnifiedOp.tgt_sub, List.length_singleton] at hp
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0
        simp only [UnifiedOp.tgt_sub, List.singleton_append, List.nil_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, hq⟩
        refine ⟨.del a :: s, ?_, by simp, by simp [hq], ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · trivial
          · exact hs' x hx
        · simp only [UnifiedScript.cost_cons, UnifiedOp.cost_del, UnifiedOp.cost_sub]
          split_ifs <;> omega
      | cross a₁ u a₂ b₂ v b₁ =>
        have hd : d = .dl := ho
        subst hd
        simp only [UnifiedOp.tgt_cross, List.length_cons, List.length_append] at hp
        cases p with
        | nil =>
          simp only [UnifiedOp.tgt_cross, List.cons_append, List.nil_append, List.cons.injEq] at ht
          rcases ht with ⟨rfl, hq⟩
          let rep : UnifiedScript B := v.map .ins ++ [.sub a₁ b₁] ++ u.map .del ++ [.del a₂]
          refine ⟨rep ++ s, allowed_dl_all _, ?_, ?_, ?_⟩
          · simp [rep, UnifiedScript.src_append, src_map_ins, src_map_del]
          · simp only [rep, UnifiedScript.tgt_append, tgt_map_ins, tgt_map_del,
              UnifiedScript.tgt_cons, UnifiedScript.tgt_nil, UnifiedOp.tgt_sub,
              List.append_nil, List.nil_append, List.append_assoc]
            simpa [List.append_assoc] using hq
          · simp only [rep, UnifiedScript.cost_append, UnifiedScript.cost_cons,
              UnifiedScript.cost_nil, cost_map_ins, cost_map_del, UnifiedOp.cost_del,
              UnifiedOp.cost_sub, UnifiedOp.cost_cross]
            split_ifs <;> omega
        | cons p0 p' =>
          simp only [UnifiedOp.tgt_cross, List.cons_append, List.cons.injEq] at ht
          rcases ht with ⟨rfl, ht'⟩
          by_cases hlast : p'.length = v.length
          · obtain ⟨rfl, rfl, hq⟩ := split_mid_eq (by simpa [List.append_assoc] using ht') hlast
            let rep : UnifiedScript B := [.del a₁] ++ u.map .del ++ [.sub a₂ b₂] ++ v.map .ins
            refine ⟨rep ++ s, allowed_dl_all _, ?_, ?_, ?_⟩
            · simp [rep, UnifiedScript.src_append, src_map_ins, src_map_del]
            · simp only [rep, UnifiedScript.tgt_append, tgt_map_ins, tgt_map_del,
                UnifiedScript.tgt_cons, UnifiedScript.tgt_nil, UnifiedOp.tgt_del,
                UnifiedOp.tgt_sub, List.nil_append, List.append_nil, List.cons_append]
              rw [hq]
            · simp only [rep, UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_ins, cost_map_del, UnifiedOp.cost_del,
                UnifiedOp.cost_sub, UnifiedOp.cost_cross]
              split_ifs <;> omega
          · have hlt : p'.length < v.length := by simp at hp; omega
            obtain ⟨vtail, hv, hq⟩ := split_mid_one (by simpa [List.append_assoc] using ht') hlt
            let v' := p' ++ vtail
            refine ⟨.cross a₁ u a₂ b₂ v' b₁ :: s, allowed_dl_all _, by simp, ?_, ?_⟩
            · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_cross, v', List.cons_append,
                List.append_assoc]
              simpa [List.append_assoc] using congrArg (fun x ↦ b₂ :: (p' ++ x)) hq
            · have hvlen : v.length = p'.length + 1 + vtail.length := by
                rw [hv, List.length_append, List.length_cons]; omega
              simp only [UnifiedScript.cost_cons, UnifiedOp.cost_cross, v', List.length_append]
              omega

private theorem unifiedScript_sub_tgt {d : EditMetric} (hd : d ≠ .lcs) (s : UnifiedScript B)
    (hs : UnifiedScript.Allowed d s) (p q : List B) (c c' : B)
    (ht : UnifiedScript.tgt s = p ++ [c] ++ q) :
    ∃ s' : UnifiedScript B, UnifiedScript.Allowed d s' ∧
      UnifiedScript.src s' = UnifiedScript.src s ∧
      UnifiedScript.tgt s' = p ++ [c'] ++ q ∧
      UnifiedScript.cost s' ≤ UnifiedScript.cost s + 1 := by
  induction s generalizing p q with
  | nil => simp at ht
  | cons o s ih =>
    have ho : o.Allowed d := hs o List.mem_cons_self
    have hs' : UnifiedScript.Allowed d s := fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    simp only [UnifiedScript.tgt_cons] at ht
    by_cases hp : o.tgt.length ≤ p.length
    · have ht1 : o.tgt ++ UnifiedScript.tgt s = p ++ (c :: q) := by
        simpa [List.append_assoc] using ht
      obtain ⟨r, hr, hq⟩ := append_eq_append_of_le ht1 hp
      obtain ⟨s', hal, hsrc, htgt, hcost⟩ := ih hs' r q (by simpa [List.append_assoc] using hq)
      refine ⟨o :: s', ?_, by simp [hsrc], by simp [hr, htgt, List.append_assoc], by simp; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ho
      · exact hal x hx
    · cases o with
      | del a => simp at hp
      | ins b =>
        simp only [UnifiedOp.tgt_ins, List.length_singleton] at hp
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0
        simp only [UnifiedOp.tgt_ins, List.singleton_append, List.nil_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, hq⟩
        refine ⟨.ins c' :: s, ?_, by simp, by simp [hq],
          by simp⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · trivial
        · exact hs' x hx
      | sub a b =>
        simp only [UnifiedOp.tgt_sub, List.length_singleton] at hp
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0
        simp only [UnifiedOp.tgt_sub, List.singleton_append, List.nil_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, hq⟩
        refine ⟨.sub a c' :: s, ?_, by simp, by simp [hq], ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact fun h ↦ absurd h hd
          · exact hs' x hx
        · simp only [UnifiedScript.cost_cons, UnifiedOp.cost_sub]
          split_ifs <;> omega
      | cross a₁ u a₂ b₂ v b₁ =>
        have hdl : d = .dl := ho
        subst hdl
        simp only [UnifiedOp.tgt_cross, List.length_cons, List.length_append] at hp
        cases p with
        | nil =>
          simp only [UnifiedOp.tgt_cross, List.cons_append, List.nil_append, List.cons.injEq] at ht
          rcases ht with ⟨rfl, hq⟩
          refine ⟨.cross a₁ u a₂ c' v b₁ :: s, allowed_dl_all _, by simp, ?_, ?_⟩
          · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_cross, List.cons_append,
            List.nil_append]
            rw [hq]
          · simp only [UnifiedScript.cost_cons, UnifiedOp.cost_cross]
            split_ifs <;> omega
        | cons p0 p' =>
          simp only [UnifiedOp.tgt_cross, List.cons_append, List.cons.injEq] at ht
          rcases ht with ⟨rfl, ht'⟩
          by_cases hlast : p'.length = v.length
          · obtain ⟨rfl, rfl, hq⟩ := split_mid_eq (by simpa [List.append_assoc] using ht') hlast
            refine ⟨.cross a₁ u a₂ b₂ v c' :: s, allowed_dl_all _, by simp, ?_, ?_⟩
            · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_cross, List.cons_append,
              List.append_assoc]
              rw [hq]
            · simp only [UnifiedScript.cost_cons, UnifiedOp.cost_cross]
              split_ifs <;> omega
          · have hlt : p'.length < v.length := by simp at hp; omega
            obtain ⟨vtail, hv, hq⟩ := split_mid_one (by simpa [List.append_assoc] using ht') hlt
            let v' := p' ++ [c'] ++ vtail
            refine ⟨.cross a₁ u a₂ b₂ v' b₁ :: s, allowed_dl_all _, by simp, ?_, ?_⟩
            · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_cross, v', List.cons_append,
                List.append_assoc]
              simpa [List.append_assoc] using congrArg (fun x ↦ b₂ :: (p' ++ c' :: x)) hq
            · have hvlen : v.length = p'.length + 1 + vtail.length := by
                rw [hv, List.length_append, List.length_cons]; omega
              simp only [UnifiedScript.cost_cons, UnifiedOp.cost_cross, v', List.length_append,
                List.length_singleton]
              omega

private theorem dlScript_swap_tgt (s : UnifiedScript B) (p q : List B) (c₁ c₂ : B)
    (ht : UnifiedScript.tgt s = p ++ [c₁, c₂] ++ q) :
    ∃ s' : UnifiedScript B,
      UnifiedScript.src s' = UnifiedScript.src s ∧
      UnifiedScript.tgt s' = p ++ [c₂, c₁] ++ q ∧
      UnifiedScript.cost s' ≤ UnifiedScript.cost s + 1 := by
  induction s generalizing p q with
  | nil => simp at ht
  | cons o s ih =>
    simp only [UnifiedScript.tgt_cons] at ht
    by_cases hp : o.tgt.length ≤ p.length
    · have ht1 : o.tgt ++ UnifiedScript.tgt s = p ++ (c₁ :: c₂ :: q) := by
        simpa [List.append_assoc] using ht
      obtain ⟨r, hr, hq⟩ := append_eq_append_of_le ht1 hp
      obtain ⟨s', hsrc, htgt, hcost⟩ := ih r q (by simpa [List.append_assoc] using hq)
      refine ⟨o :: s', by simp [hsrc], by simp [hr, htgt, List.append_assoc], by simp; omega⟩
    · by_cases hboth : p.length + 2 ≤ o.tgt.length
      · cases o with
        | del a => simp at hboth
        | ins b => simp at hboth
        | sub a b => simp at hboth
        | cross a₁ u a₂ b₂ v b₁ =>
          simp only [UnifiedOp.tgt_cross, List.length_cons, List.length_append] at hboth
          cases p with
          | nil =>
            cases v with
            | nil =>
              simp only [UnifiedOp.tgt_cross, List.nil_append, List.cons_append,
                List.cons.injEq] at ht
              rcases ht with ⟨rfl, rfl, hq⟩
              let rep : UnifiedScript B := [.sub a₁ b₁] ++ u.map .del ++ [.sub a₂ b₂]
              refine ⟨rep ++ s, ?_, ?_, ?_⟩
              · simp [rep, UnifiedScript.src_append, src_map_del]
              · simp [rep, UnifiedScript.tgt_append, tgt_map_del, hq]
              · simp only [rep, UnifiedScript.cost_append, UnifiedScript.cost_cons,
                  UnifiedScript.cost_nil, cost_map_del, UnifiedOp.cost_sub, UnifiedOp.cost_cross]
                split_ifs <;> omega
            | cons v0 v' =>
              simp only [UnifiedOp.tgt_cross, List.cons_append, List.nil_append,
                List.cons.injEq] at ht
              rcases ht with ⟨rfl, rfl, hq⟩
              refine ⟨.ins v0 :: .cross a₁ u a₂ b₂ v' b₁ :: s, by simp, ?_, ?_⟩
              · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_ins, UnifiedOp.tgt_cross,
                  List.cons_append, List.nil_append]
                rw [hq]
              · simp only [UnifiedScript.cost_cons, UnifiedOp.cost_ins, UnifiedOp.cost_cross,
                  List.length_cons]
                omega
          | cons p0 p' =>
            simp only [UnifiedOp.tgt_cross, List.cons_append, List.cons.injEq] at ht
            rcases ht with ⟨rfl, ht'⟩
            have hp' : p'.length < v.length := by simp at hboth; omega
            obtain ⟨vtail, hv, hrest⟩ := split_mid_one (by simpa [List.append_assoc] using ht') hp'
            cases vtail with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hrest
              rcases hrest with ⟨rfl, hq⟩
              refine ⟨.cross a₁ u a₂ b₂ p' b₁ :: .ins c₁ :: s, by simp, ?_, ?_⟩
              · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_ins, UnifiedOp.tgt_cross,
                  List.cons_append, List.nil_append, List.append_assoc]
                rw [hq]
              · have hvlen : v.length = p'.length + 1 := by
                  rw [hv, List.length_append, List.length_singleton]
                simp only [UnifiedScript.cost_cons, UnifiedOp.cost_ins, UnifiedOp.cost_cross]
                omega
            | cons y vtail' =>
              simp only [List.cons_append, List.cons.injEq] at hrest
              rcases hrest with ⟨rfl, hq⟩
              let v' := p' ++ [y, c₁] ++ vtail'
              refine ⟨.cross a₁ u a₂ b₂ v' b₁ :: s, by simp, ?_, ?_⟩
              · simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_cross, v', List.cons_append,
                  List.append_assoc]
                simpa [List.append_assoc] using congrArg (fun x ↦ b₂ :: (p' ++ y :: c₁ :: x)) hq
              · have hvlen : v.length = p'.length + 2 + vtail'.length := by
                  rw [hv, List.length_append, List.length_cons, List.length_cons]; omega
                simp only [UnifiedScript.cost_cons, UnifiedOp.cost_cross, v', List.length_append,
                  List.length_cons, List.length_nil]
                omega
      · have hbd : o.tgt.length = p.length + 1 := by omega
        have hsplit : o.tgt ++ UnifiedScript.tgt s = (p ++ [c₁]) ++ (c₂ :: q) := by
          simpa [List.append_assoc] using ht
        obtain ⟨ho_tgt, hs_tgt⟩ := List.append_inj hsplit (by simp [hbd])
        obtain ⟨uDel, o₂, s₂, rfl, ho₂_ne⟩ := peel_leading_dels s (by simp [hs_tgt])
        simp only [UnifiedScript.tgt_append, tgt_map_del, List.nil_append,
          UnifiedScript.tgt_cons] at hs_tgt
        cases o with
        | del a => simp at hbd
        | ins b =>
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero
            (by simp only [UnifiedOp.tgt_ins, List.length_singleton] at hbd; omega)
          subst hp0
          simp only [UnifiedOp.tgt_ins, List.nil_append, List.cons.injEq, and_true] at ho_tgt
          subst ho_tgt
          cases o₂ with
          | del _ => exact absurd rfl ho₂_ne
          | ins b₂ =>
            simp only [UnifiedOp.tgt_ins, List.singleton_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            refine ⟨uDel.map .del ++ [.ins b₂, .ins b] ++ s₂, ?_, ?_, ?_⟩
            · simp [UnifiedScript.src_append, src_map_del]
            · simp [UnifiedScript.tgt_append, tgt_map_del, hq]
            · simp only [UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_del, UnifiedOp.cost_ins]
              omega
          | sub a₂ b₂ =>
            simp only [UnifiedOp.tgt_sub, List.singleton_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            refine ⟨uDel.map .del ++ [.sub a₂ b₂, .ins b] ++ s₂, ?_, ?_, ?_⟩
            · simp [UnifiedScript.src_append, src_map_del]
            · simp [UnifiedScript.tgt_append, tgt_map_del, hq]
            · simp only [UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_del, UnifiedOp.cost_ins, UnifiedOp.cost_sub]
              omega
          | cross a₁ u a₂ b₂ v b₁ =>
            simp only [UnifiedOp.tgt_cross, List.cons_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            refine ⟨uDel.map .del ++ [.cross a₁ u a₂ b₂ (b :: v) b₁] ++ s₂, ?_, ?_, ?_⟩
            · simp [UnifiedScript.src_append, src_map_del]
            · simp only [UnifiedScript.tgt_append, tgt_map_del, UnifiedScript.tgt_cons,
                UnifiedScript.tgt_nil, UnifiedOp.tgt_cross, List.nil_append, List.cons_append,
                List.append_nil]
              simpa [List.append_assoc] using congrArg (fun x ↦ b₂ :: b :: x) hq
            · simp only [UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_del, UnifiedOp.cost_ins, UnifiedOp.cost_cross,
                List.length_cons]
              omega
        | sub a₁ b₁ =>
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero
            (by simp only [UnifiedOp.tgt_sub, List.length_singleton] at hbd; omega)
          subst hp0
          simp only [UnifiedOp.tgt_sub, List.nil_append, List.cons.injEq, and_true] at ho_tgt
          subst ho_tgt
          cases o₂ with
          | del _ => exact absurd rfl ho₂_ne
          | ins b₂ =>
            simp only [UnifiedOp.tgt_ins, List.singleton_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            refine ⟨[.ins b₂, .sub a₁ b₁] ++ uDel.map .del ++ s₂, ?_, ?_, ?_⟩
            · simp [UnifiedScript.src_append, src_map_del]
            · simp [UnifiedScript.tgt_append, tgt_map_del, hq]
            · simp only [UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_del, UnifiedOp.cost_ins, UnifiedOp.cost_sub]
              omega
          | sub a₂ b₂ =>
            simp only [UnifiedOp.tgt_sub, List.singleton_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            refine ⟨.cross a₁ uDel a₂ b₂ [] b₁ :: s₂, ?_, ?_, ?_⟩
            · simp [UnifiedScript.src_append, src_map_del]
            · simp [hq]
            · simp only [UnifiedScript.cost_cons, UnifiedScript.cost_append, cost_map_del,
                UnifiedOp.cost_sub, UnifiedOp.cost_cross, List.length_nil]
              split_ifs <;> omega
          | cross a₂ u a₃ b₃ v b₂ =>
            simp only [UnifiedOp.tgt_cross, List.cons_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            let rep : UnifiedScript B :=
              [.ins b₃, .sub a₁ b₁] ++ uDel.map .del ++ v.map .ins ++
                [.sub a₂ b₂] ++ u.map .del ++ [.del a₃]
            refine ⟨rep ++ s₂, ?_, ?_, ?_⟩
            · simp [rep, UnifiedScript.src_append, src_map_del, src_map_ins]
            · simp only [rep, UnifiedScript.tgt_append, tgt_map_del, tgt_map_ins,
                UnifiedScript.tgt_cons, UnifiedScript.tgt_nil, UnifiedOp.tgt_sub,
                List.nil_append, List.append_nil, List.cons_append]
              simpa [List.append_assoc] using congrArg (fun x ↦ b₃ :: b₁ :: x) hq
            · simp only [rep, UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_del, cost_map_ins, UnifiedOp.cost_del,
                UnifiedOp.cost_ins, UnifiedOp.cost_sub, UnifiedOp.cost_cross]
              split_ifs <;> omega
        | cross a₁ u a₂ b₂ v b₁ =>
          have hlast : p = b₂ :: v ∧ b₁ = c₁ := by
            have heq : (b₂ :: v) ++ [b₁] = p ++ [c₁] := by
              simpa using ho_tgt
            have h := List.append_inj_right' heq rfl
            have h' := List.append_inj_left' heq rfl
            exact ⟨h'.symm, List.singleton_inj.mp h⟩
          rcases hlast with ⟨rfl, rfl⟩
          cases o₂ with
          | del _ => exact absurd rfl ho₂_ne
          | ins c₂' =>
            simp only [UnifiedOp.tgt_ins, List.singleton_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            refine ⟨.cross a₁ u a₂ b₂ (v ++ [c₂']) b₁ :: uDel.map .del ++ s₂, ?_, ?_, ?_⟩
            · simp [UnifiedScript.src_append, src_map_del]
            · simp only [UnifiedScript.tgt_append, tgt_map_del, UnifiedScript.tgt_cons,
                UnifiedOp.tgt_cross, List.nil_append, List.cons_append, List.append_assoc]
              rw [hq]
            · simp only [UnifiedScript.cost_append, UnifiedScript.cost_cons, cost_map_del,
                UnifiedOp.cost_ins, UnifiedOp.cost_cross, List.length_append,
                List.length_singleton]
              omega
          | sub a₃ b₃ =>
            simp only [UnifiedOp.tgt_sub, List.singleton_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            let rep : UnifiedScript B :=
              [.del a₁] ++ u.map .del ++ [.sub a₂ b₂] ++ v.map .ins ++
                uDel.map .del ++ [.sub a₃ b₃, .ins b₁]
            refine ⟨rep ++ s₂, ?_, ?_, ?_⟩
            · simp [rep, UnifiedScript.src_append, src_map_del, src_map_ins]
            · simp only [rep, UnifiedScript.tgt_append, tgt_map_del, tgt_map_ins,
                UnifiedScript.tgt_cons, UnifiedScript.tgt_nil, UnifiedOp.tgt_sub,
                List.nil_append, List.append_nil, List.cons_append]
              simpa [List.append_assoc] using congrArg (fun x ↦ b₂ :: (v ++ b₃ :: b₁ :: x)) hq
            · simp only [rep, UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_del, cost_map_ins, UnifiedOp.cost_del,
                UnifiedOp.cost_ins, UnifiedOp.cost_sub, UnifiedOp.cost_cross]
              split_ifs <;> omega
          | cross a₃ w a₄ b₄ z b₃ =>
            simp only [UnifiedOp.tgt_cross, List.cons_append, List.cons.injEq] at hs_tgt
            rcases hs_tgt with ⟨rfl, hq⟩
            let rep : UnifiedScript B :=
              [.del a₁] ++ u.map .del ++ [.sub a₂ b₂] ++ v.map .ins ++
                uDel.map .del ++ [.cross a₃ w a₄ b₄ (b₁ :: z) b₃]
            refine ⟨rep ++ s₂, ?_, ?_, ?_⟩
            · simp [rep, UnifiedScript.src_append, src_map_del, src_map_ins]
            · simp only [rep, UnifiedScript.tgt_append, tgt_map_del, tgt_map_ins,
                UnifiedScript.tgt_cons, UnifiedScript.tgt_nil, UnifiedOp.tgt_sub,
                UnifiedOp.tgt_cross, List.nil_append, List.append_nil, List.cons_append]
              simpa [List.append_assoc] using congrArg (fun x ↦ b₂ :: (v ++ b₄ :: b₁ :: x)) hq
            · simp only [rep, UnifiedScript.cost_append, UnifiedScript.cost_cons,
                UnifiedScript.cost_nil, cost_map_del, cost_map_ins, UnifiedOp.cost_del,
                UnifiedOp.cost_sub, UnifiedOp.cost_cross, List.length_cons]
              split_ifs <;> omega

private theorem unifiedScript_oneStep_tgt {d : EditMetric} {s : UnifiedScript B}
    (hs : UnifiedScript.Allowed d s) {y' : List B}
    (hstep : OneStepEdit d (UnifiedScript.tgt s) y') :
    ∃ s' : UnifiedScript B, UnifiedScript.Allowed d s' ∧
      UnifiedScript.src s' = UnifiedScript.src s ∧
      UnifiedScript.tgt s' = y' ∧
      UnifiedScript.cost s' ≤ UnifiedScript.cost s + 1 := by
  generalize hy : UnifiedScript.tgt s = y at hstep
  cases hstep with
  | ins d p q c =>
    exact unifiedScript_ins_tgt s hs p q c hy
  | del d p q c =>
    exact unifiedScript_del_tgt s hs p q c hy
  | sub d hd p q c c' =>
    exact unifiedScript_sub_tgt hd s hs p q c c' hy
  | swap p q c₁ c₂ =>
    obtain ⟨s', hsrc, htgt, hcost⟩ := dlScript_swap_tgt s p q c₁ c₂ hy
    exact ⟨s', allowed_dl_all _, hsrc, htgt, hcost⟩

/-- **Unified script existence theorem (Wagner–Fischer & Lowrance–Wagner)**: any `n`-step edit
rewrite sequence under metric `d ∈ {lcs, lev, dl}` admits an allowed `UnifiedScript` of cost at
most `n`. -/
theorem exists_unifiedScript_of_editSteps {d : EditMetric} {n : ℕ} {u v : List B}
    (h : EditSteps d n u v) :
    ∃ s : UnifiedScript B, UnifiedScript.Allowed d s ∧
      UnifiedScript.src s = u ∧ UnifiedScript.tgt s = v ∧ UnifiedScript.cost s ≤ n := by
  suffices ∀ {m : ℕ} {x y : List B}, EditSteps d m y x →
      ∃ s : UnifiedScript B, UnifiedScript.Allowed d s ∧
        UnifiedScript.src s = x ∧ UnifiedScript.tgt s = y ∧ UnifiedScript.cost s ≤ m by
    exact this h.symm
  intro m x y hrev
  induction hrev with
  | refl w =>
    exact ⟨UnifiedScript.idScript w, UnifiedScript.allowed_idScript d w,
      UnifiedScript.src_idScript w, UnifiedScript.tgt_idScript w,
      by rw [UnifiedScript.cost_idScript]⟩
  | step hs _ ih =>
    obtain ⟨s, hal, hsrc, htgt, hcost⟩ := ih
    obtain ⟨s', hal', hsrc', htgt', hcost'⟩ :=
      unifiedScript_oneStep_tgt hal (htgt ▸ hs.symm)
    exact ⟨s', hal', hsrc'.trans hsrc, htgt', by omega⟩

end DLScriptPerturb

/-! ### Computable exact edit distance for all three metrics -/

section ComputableWordDist

variable {B : Type*} [DecidableEq B]

/-- All ways to split a list `l` as `pre ++ [a] ++ suf`. -/
@[expose] def listSplits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listSplits xs).map fun (l, y, r) ↦ (x :: l, y, r)

private theorem mem_listSplits_iff {α : Type*} {xs pre suf : List α} {a : α} :
    (pre, a, suf) ∈ listSplits xs ↔ xs = pre ++ a :: suf := by
  induction xs generalizing pre with
  | nil =>
    simp only [listSplits, List.not_mem_nil, false_iff]
    intro h
    have := congrArg List.length h
    simp at this
  | cons x xs ih =>
    simp only [listSplits, List.mem_cons, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨l, y, r⟩, hmem, ⟨rfl, rfl, rfl⟩⟩)
      · rfl
      · rw [ih.mp hmem]; rfl
    · intro h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
      | cons p pre' =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨(pre', a, suf), ih.mpr h.2, by rw [h.1], rfl, rfl⟩

/-- Computable unrestricted Damerau–Levenshtein distance via Lowrance–Wagner block recursion. -/
@[expose] def dlDist : List B → List B → ℕ
  | [], v => v.length
  | u, [] => u.length
  | a :: u, b :: v =>
    let base := min (1 + dlDist u (b :: v))
      (min (1 + dlDist (a :: u) v) ((if a = b then 0 else 1) + dlDist u v))
    let crosses : List ℕ :=
      (listSplits u).attach.flatMap fun ⟨(uMid, a₂, uRest), hu⟩ ↦
        (listSplits v).attach.map fun ⟨(vMid, b₁, vRest), hv⟩ ↦
          have huLen : uRest.length < u.length := by
            have heq := mem_listSplits_iff.mp hu
            have := congrArg List.length heq
            simp only [List.length_append, List.length_cons] at this
            omega
          have hvLen : vRest.length < v.length := by
            have heq := mem_listSplits_iff.mp hv
            have := congrArg List.length heq
            simp only [List.length_append, List.length_cons] at this
            omega
          1 + uMid.length + vMid.length + (if a = b₁ then 0 else 1) +
            (if a₂ = b then 0 else 1) + dlDist uRest vRest
    crosses.foldl min base
termination_by u v => u.length + v.length

private theorem foldl_min_le_init (l : List ℕ) (init : ℕ) : l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (foldl_min_le_init ys _).trans (min_le_right _ _)
    · exact ih hx

private theorem foldl_min_eq_init_or_mem (l : List ℕ) (init : ℕ) :
    l.foldl min init = init ∨ ∃ x ∈ l, l.foldl min init = x := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    rcases ih (min init y) with heq | ⟨x, hx, heq⟩
    · by_cases hiy : init ≤ y
      · exact Or.inl (by rw [List.foldl_cons, heq, min_eq_left hiy])
      · exact Or.inr ⟨y, List.mem_cons_self, by rw [List.foldl_cons, heq, min_eq_right (by omega)]⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, by rw [List.foldl_cons, heq]⟩

private theorem dlDist_nil_left (v : List B) : dlDist [] v = v.length := by
  simp [dlDist]

private theorem dlDist_nil_right (u : List B) : dlDist u [] = u.length := by
  cases u <;> simp [dlDist]

private theorem dlDist_le_script (s : UnifiedScript B) :
    dlDist (UnifiedScript.src s) (UnifiedScript.tgt s) ≤ UnifiedScript.cost s := by
  suffices ∀ n (u v : List B), u.length + v.length ≤ n →
      ∀ s : UnifiedScript B, UnifiedScript.src s = u → UnifiedScript.tgt s = v →
        dlDist u v ≤ UnifiedScript.cost s by
    exact this ((UnifiedScript.src s).length + (UnifiedScript.tgt s).length) _ _ le_rfl s rfl rfl
  intro n
  induction n with
  | zero =>
    intro u v hlen s hsrc htgt
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu; subst hv
    simp [dlDist]
  | succ n ih =>
    intro u v hlen s hsrc htgt
    cases s with
    | nil =>
      simp only [UnifiedScript.src_nil] at hsrc
      simp only [UnifiedScript.tgt_nil] at htgt
      subst hsrc; subst htgt
      simp [dlDist]
    | cons o s' =>
      cases o with
      | del a =>
        simp only [UnifiedScript.src_cons, UnifiedOp.src_del, List.singleton_append] at hsrc
        simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_del, List.nil_append] at htgt
        subst hsrc
        have hrec := ih (UnifiedScript.src s') v (by simp at hlen; omega) s' rfl htgt
        cases v with
        | nil =>
          rw [dlDist_nil_right] at hrec ⊢
          simp only [List.length_cons, UnifiedScript.cost_cons, UnifiedOp.cost_del]
          omega
        | cons b v' =>
          rw [dlDist]
          calc _ ≤ min (1 + dlDist (UnifiedScript.src s') (b :: v'))
                (min (1 + dlDist (a :: UnifiedScript.src s') v')
                  ((if a = b then 0 else 1) + dlDist (UnifiedScript.src s') v')) :=
                foldl_min_le_init _ _
            _ ≤ 1 + dlDist (UnifiedScript.src s') (b :: v') := min_le_left _ _
            _ ≤ UnifiedScript.cost (.del a :: s') := by
                simp only [UnifiedScript.cost_cons, UnifiedOp.cost_del]; omega
      | ins b =>
        simp only [UnifiedScript.src_cons, UnifiedOp.src_ins, List.nil_append] at hsrc
        simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_ins, List.singleton_append] at htgt
        subst htgt
        have hrec := ih u (UnifiedScript.tgt s') (by simp at hlen; omega) s' hsrc rfl
        cases u with
        | nil =>
          rw [dlDist_nil_left] at hrec ⊢
          simp only [List.length_cons, UnifiedScript.cost_cons, UnifiedOp.cost_ins]
          omega
        | cons a u' =>
          rw [dlDist]
          calc _ ≤ min (1 + dlDist u' (b :: UnifiedScript.tgt s'))
                (min (1 + dlDist (a :: u') (UnifiedScript.tgt s'))
                  ((if a = b then 0 else 1) + dlDist u' (UnifiedScript.tgt s'))) :=
                foldl_min_le_init _ _
            _ ≤ 1 + dlDist (a :: u') (UnifiedScript.tgt s') :=
                (min_le_right _ _).trans (min_le_left _ _)
            _ ≤ UnifiedScript.cost (.ins b :: s') := by
                simp only [UnifiedScript.cost_cons, UnifiedOp.cost_ins]; omega
      | sub a b =>
        simp only [UnifiedScript.src_cons, UnifiedOp.src_sub, List.singleton_append] at hsrc
        simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_sub, List.singleton_append] at htgt
        subst hsrc; subst htgt
        have hrec := ih (UnifiedScript.src s') (UnifiedScript.tgt s')
          (by simp at hlen; omega) s' rfl rfl
        rw [dlDist]
        calc _ ≤ min (1 + dlDist (UnifiedScript.src s') (b :: UnifiedScript.tgt s'))
              (min (1 + dlDist (a :: UnifiedScript.src s') (UnifiedScript.tgt s'))
                ((if a = b then 0 else 1) +
                  dlDist (UnifiedScript.src s') (UnifiedScript.tgt s'))) :=
              foldl_min_le_init _ _
          _ ≤ (if a = b then 0 else 1) + dlDist (UnifiedScript.src s') (UnifiedScript.tgt s') :=
              (min_le_right _ _).trans (min_le_right _ _)
          _ ≤ UnifiedScript.cost (.sub a b :: s') := by
              simp only [UnifiedScript.cost_cons, UnifiedOp.cost_sub]; omega
      | cross a₁ uMid a₂ b₂ vMid b₁ =>
        simp only [UnifiedScript.src_cons, UnifiedOp.src_cross, List.cons_append,
          List.append_assoc] at hsrc
        simp only [UnifiedScript.tgt_cons, UnifiedOp.tgt_cross, List.cons_append,
          List.append_assoc] at htgt
        subst hsrc; subst htgt
        have hrec := ih (UnifiedScript.src s') (UnifiedScript.tgt s')
          (by simp at hlen; omega) s' rfl rfl
        rw [dlDist]
        have huMem : (uMid, a₂, UnifiedScript.src s') ∈
            listSplits (uMid ++ a₂ :: UnifiedScript.src s') := mem_listSplits_iff.mpr rfl
        have hvMem : (vMid, b₁, UnifiedScript.tgt s') ∈
            listSplits (vMid ++ b₁ :: UnifiedScript.tgt s') := mem_listSplits_iff.mpr rfl
        have hmem : 1 + uMid.length + vMid.length + (if a₁ = b₁ then 0 else 1) +
            (if a₂ = b₂ then 0 else 1) + dlDist (UnifiedScript.src s') (UnifiedScript.tgt s') ∈
            ((listSplits (uMid ++ a₂ :: UnifiedScript.src s')).attach.flatMap
              fun ⟨(uM, a₂', uR), _⟩ ↦
              (listSplits (vMid ++ b₁ :: UnifiedScript.tgt s')).attach.map
                fun ⟨(vM, b₁', vR), _⟩ ↦
                  1 + uM.length + vM.length + (if a₁ = b₁' then 0 else 1) +
                    (if a₂' = b₂ then 0 else 1) + dlDist uR vR) := by
          rw [List.mem_flatMap]
          refine ⟨⟨(uMid, a₂, UnifiedScript.src s'), huMem⟩, List.mem_attach _ _, ?_⟩
          rw [List.mem_map]
          exact ⟨⟨(vMid, b₁, UnifiedScript.tgt s'), hvMem⟩, List.mem_attach _ _, rfl⟩
        rw [UnifiedScript.cost_cons, UnifiedOp.cost_cross]
        exact (foldl_min_le_of_mem hmem).trans (by omega)

private theorem exists_dlScript_of_dlDist :
    ∀ u v : List B, ∃ s : UnifiedScript B,
      UnifiedScript.src s = u ∧ UnifiedScript.tgt s = v ∧ UnifiedScript.cost s = dlDist u v := by
  intro u v
  induction hlen : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    cases u with
    | nil =>
      refine ⟨v.map .ins, src_map_ins v, tgt_map_ins v, ?_⟩
      rw [cost_map_ins, dlDist_nil_left]
    | cons a u' =>
      cases v with
      | nil =>
        refine ⟨(a :: u').map .del, src_map_del _, tgt_map_del _, ?_⟩
        rw [cost_map_del, dlDist_nil_right]
      | cons b v' =>
        rw [dlDist]
        set base := min (1 + dlDist u' (b :: v'))
          (min (1 + dlDist (a :: u') v') ((if a = b then 0 else 1) + dlDist u' v'))
        set crosses : List ℕ :=
          (listSplits u').attach.flatMap fun ⟨(uMid, a₂, uRest), _⟩ ↦
            (listSplits v').attach.map fun ⟨(vMid, b₁, vRest), _⟩ ↦
              1 + uMid.length + vMid.length + (if a = b₁ then 0 else 1) +
                (if a₂ = b then 0 else 1) + dlDist uRest vRest
        rcases foldl_min_eq_init_or_mem crosses base with hbase | ⟨x, hx, hfold⟩
        · rw [hbase]
          by_cases h1 : 1 + dlDist u' (b :: v') ≤
              min (1 + dlDist (a :: u') v') ((if a = b then 0 else 1) + dlDist u' v')
          · obtain ⟨s, hsrc, htgt, hcost⟩ := ih (u'.length + (b :: v').length)
              (by simp only [List.length_cons] at hlen ⊢; omega) u' (b :: v') rfl
            refine ⟨.del a :: s, by simp [hsrc], by simp [htgt], ?_⟩
            simp only [UnifiedScript.cost_cons, UnifiedOp.cost_del, hcost, base, min_eq_left h1]
          · by_cases h2 : 1 + dlDist (a :: u') v' ≤ (if a = b then 0 else 1) + dlDist u' v'
            · obtain ⟨s, hsrc, htgt, hcost⟩ := ih ((a :: u').length + v'.length)
                (by simp only [List.length_cons] at hlen ⊢; omega) (a :: u') v' rfl
              refine ⟨.ins b :: s, by simp [hsrc], by simp [htgt], ?_⟩
              simp only [UnifiedScript.cost_cons, UnifiedOp.cost_ins, hcost, base]
              omega
            · obtain ⟨s, hsrc, htgt, hcost⟩ := ih (u'.length + v'.length)
                (by simp only [List.length_cons] at hlen ⊢; omega) u' v' rfl
              refine ⟨.sub a b :: s, by simp [hsrc],
                by simp [htgt], ?_⟩
              simp only [UnifiedScript.cost_cons, UnifiedOp.cost_sub, hcost, base]
              omega
        · rw [hfold]
          rw [List.mem_flatMap] at hx
          rcases hx with ⟨⟨⟨uMid, a₂, uRest⟩, hu⟩, _, hx⟩
          rw [List.mem_map] at hx
          rcases hx with ⟨⟨⟨vMid, b₁, vRest⟩, hv⟩, _, rfl⟩
          have huEq := mem_listSplits_iff.mp hu
          have hvEq := mem_listSplits_iff.mp hv
          have hlt : uRest.length + vRest.length < n := by
            have hlu := congrArg List.length huEq
            have hlv := congrArg List.length hvEq
            simp at hlu hlv hlen
            omega
          obtain ⟨s, hsrc, htgt, hcost⟩ := ih _ hlt uRest vRest rfl
          refine ⟨.cross a uMid a₂ b vMid b₁ :: s, ?_, ?_, ?_⟩
          · simp [hsrc, huEq]
          · simp [htgt, hvEq]
          · simp [hcost]

/-- Computable word edit distance for any metric `d ∈ {lcs, lev, dl}` in Table 1, reusing
`Cslib.Algorithms.Lean.EditDistance.editDist` for `lcs` (`Costs.indel`) and `lev` (`Costs.unit`)
and Lowrance–Wagner block recursion (`dlDist`) for `dl`. -/
@[expose] def wordDist (d : EditMetric) (u v : List B) : ℕ :=
  match d with
  | .lcs => editDist Costs.indel u v
  | .lev => editDist Costs.unit u v
  | .dl => dlDist u v

private def unifiedToEditScript : UnifiedScript B → EditScript B
  | [] => []
  | .del a :: s => .del a :: unifiedToEditScript s
  | .ins b :: s => .ins b :: unifiedToEditScript s
  | .sub a b :: s => .sub a b :: unifiedToEditScript s
  | .cross _ _ _ _ _ _ :: s => unifiedToEditScript s

private theorem unifiedToEditScript_spec {d : EditMetric} (hd : d ≠ .dl) {s : UnifiedScript B}
    (hs : UnifiedScript.Allowed d s) :
    (unifiedToEditScript s).src = UnifiedScript.src s ∧
      (unifiedToEditScript s).tgt = UnifiedScript.tgt s ∧
      (d = .lev → (unifiedToEditScript s).cost Costs.unit = UnifiedScript.cost s) ∧
      (d = .lcs → (unifiedToEditScript s).cost Costs.indel = UnifiedScript.cost s) := by
  induction s with
  | nil => simp [unifiedToEditScript]
  | cons o s ih =>
    have ho : o.Allowed d := hs o List.mem_cons_self
    have hs' : UnifiedScript.Allowed d s := fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2, h3, h4⟩ := ih hs'
    cases o with
    | del a =>
      refine ⟨by simp [unifiedToEditScript, EditOp.src, h1],
        by simp [unifiedToEditScript, EditOp.tgt, h2],
        fun h ↦ by simp [unifiedToEditScript, EditOp.cost, h3 h],
        fun h ↦ by simp [unifiedToEditScript, EditOp.cost, h4 h]⟩
    | ins b =>
      refine ⟨by simp [unifiedToEditScript, EditOp.src, h1],
        by simp [unifiedToEditScript, EditOp.tgt, h2],
        fun h ↦ by simp [unifiedToEditScript, EditOp.cost, h3 h],
        fun h ↦ by simp [unifiedToEditScript, EditOp.cost, h4 h]⟩
    | sub a b =>
      refine ⟨by simp [unifiedToEditScript, EditOp.src, h1],
        by simp [unifiedToEditScript, EditOp.tgt, h2],
        fun h ↦ by simp [unifiedToEditScript, EditOp.cost, h3 h],
        fun h ↦ ?_⟩
      have hab : a = b := ho h
      subst hab
      simp [unifiedToEditScript, EditOp.cost, h4 h]
    | cross _ _ _ _ _ _ => exact absurd ho hd

/-- `wordDist d u v` is the exact least cost of an allowed `UnifiedScript` from `u` to `v`. -/
theorem isLeast_wordDist_unifiedScript (d : EditMetric) (u v : List B) :
    IsLeast {c | ∃ s : UnifiedScript B, UnifiedScript.Allowed d s ∧
      UnifiedScript.src s = u ∧ UnifiedScript.tgt s = v ∧ UnifiedScript.cost s = c}
      (wordDist d u v) := by
  cases d with
  | lcs =>
    refine ⟨?_, ?_⟩
    · let s0 := EditScript.splitSubs (optScript Costs.indel u v)
      have hIsIndel := EditScript.isIndel_splitSubs (optScript Costs.indel u v)
      refine ⟨UnifiedScript.ofEditScript s0, UnifiedScript.allowed_ofEditScript_lcs hIsIndel, ?_,
        ?_, ?_⟩
      · rw [UnifiedScript.src_ofEditScript, EditScript.src_splitSubs, src_optScript]
      · rw [UnifiedScript.tgt_ofEditScript, EditScript.tgt_splitSubs, tgt_optScript]
      · rw [UnifiedScript.cost_ofEditScript_indel hIsIndel, EditScript.cost_indel_splitSubs,
          cost_optScript, wordDist]
    · rintro c ⟨s, hal, rfl, rfl, rfl⟩
      obtain ⟨h1, h2, _, h4⟩ := unifiedToEditScript_spec (by decide) hal
      rw [wordDist, ← h1, ← h2, ← h4 rfl]
      exact editDist_le_cost Costs.indel (unifiedToEditScript s)
  | lev =>
    refine ⟨?_, ?_⟩
    · let s0 := optScript Costs.unit u v
      refine ⟨UnifiedScript.ofEditScript s0, UnifiedScript.allowed_ofEditScript_lev s0, ?_, ?_, ?_⟩
      · rw [UnifiedScript.src_ofEditScript, src_optScript]
      · rw [UnifiedScript.tgt_ofEditScript, tgt_optScript]
      · rw [UnifiedScript.cost_ofEditScript_unit, cost_optScript, wordDist]
    · rintro c ⟨s, hal, rfl, rfl, rfl⟩
      obtain ⟨h1, h2, h3, _⟩ := unifiedToEditScript_spec (by decide) hal
      rw [wordDist, ← h1, ← h2, ← h3 rfl]
      exact editDist_le_cost Costs.unit (unifiedToEditScript s)
  | dl =>
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hsrc, htgt, hcost⟩ := exists_dlScript_of_dlDist u v
      exact ⟨s, allowed_dl_all s, hsrc, htgt, hcost⟩
    · rintro c ⟨s, _, rfl, rfl, rfl⟩
      exact dlDist_le_script s

/-- **Operational characterization**: `wordDist d u v` is the exact minimum number of permissible
single-step edit operations required to rewrite `u` into `v` (Table 1, `main.tex:193-211`). -/
theorem isLeast_wordDist (d : EditMetric) (u v : List B) :
    IsLeast {n | EditSteps d n u v} (wordDist d u v) := by
  obtain ⟨⟨s, hal, hsrc, htgt, hcost⟩, hmin⟩ := isLeast_wordDist_unifiedScript d u v
  refine ⟨?_, ?_⟩
  · simpa [hsrc, htgt, hcost] using UnifiedScript.toEditSteps hal
  · intro n hn
    obtain ⟨s', hal', hsrc', htgt', hcost'⟩ := exists_unifiedScript_of_editSteps hn
    exact (hmin ⟨s', hal', hsrc', htgt', rfl⟩).trans hcost'

/-- `wordDist d u v ≤ k` iff `u` can be rewritten to `v` in at most `k` edit steps. -/
theorem wordDist_le_iff_exists_editSteps {d : EditMetric} {u v : List B} {k : ℕ} :
    wordDist d u v ≤ k ↔ ∃ n ≤ k, EditSteps d n u v := by
  constructor
  · intro h
    exact ⟨wordDist d u v, h, (isLeast_wordDist d u v).1⟩
  · rintro ⟨n, hnk, hn⟩
    exact ((isLeast_wordDist d u v).2 hn).trans hnk

/-- `wordDist d u v ≤ k` iff there exists an allowed `UnifiedScript` of cost at most `k`. -/
theorem wordDist_le_iff_exists_unifiedScript {d : EditMetric} {u v : List B} {k : ℕ} :
    wordDist d u v ≤ k ↔
      ∃ s : UnifiedScript B, UnifiedScript.Allowed d s ∧
        UnifiedScript.src s = u ∧ UnifiedScript.tgt s = v ∧ UnifiedScript.cost s ≤ k := by
  constructor
  · intro h
    obtain ⟨s, hal, hsrc, htgt, hcost⟩ := (isLeast_wordDist_unifiedScript d u v).1
    exact ⟨s, hal, hsrc, htgt, hcost.le.trans h⟩
  · rintro ⟨s, hal, hsrc, htgt, hcost⟩
    exact ((isLeast_wordDist_unifiedScript d u v).2 ⟨s, hal, hsrc, htgt, rfl⟩).trans hcost

@[simp] theorem wordDist_self (d : EditMetric) (u : List B) : wordDist d u u = 0 :=
  Nat.eq_zero_of_le_zero ((isLeast_wordDist d u u).2 (.refl u))

/-- Separation axiom for `wordDist`. -/
theorem wordDist_eq_zero_iff (d : EditMetric) (u v : List B) :
    wordDist d u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hs : EditSteps d 0 u v := h ▸ (isLeast_wordDist d u v).1
    cases hs
    rfl
  · rintro rfl; exact wordDist_self d u

/-- Symmetry axiom for `wordDist`. -/
theorem wordDist_comm (d : EditMetric) (u v : List B) :
    wordDist d u v = wordDist d v u :=
  le_antisymm ((isLeast_wordDist d u v).2 (isLeast_wordDist d v u).1.symm)
    ((isLeast_wordDist d v u).2 (isLeast_wordDist d u v).1.symm)

/-- Triangle inequality for `wordDist`. -/
theorem wordDist_triangle (d : EditMetric) (u v w : List B) :
    wordDist d u w ≤ wordDist d u v + wordDist d v w :=
  (isLeast_wordDist d u w).2 ((isLeast_wordDist d u v).1.trans (isLeast_wordDist d v w).1)

/-- Subadditivity of `wordDist` under word concatenation. -/
theorem wordDist_append_le (d : EditMetric) (u₁ u₂ v₁ v₂ : List B) :
    wordDist d (u₁ ++ u₂) (v₁ ++ v₂) ≤ wordDist d u₁ v₁ + wordDist d u₂ v₂ :=
  (isLeast_wordDist d _ _).2 ((isLeast_wordDist d u₁ v₁).1.append (isLeast_wordDist d u₂ v₂).1)

/-- Common prefixes can be dropped from upper bounds on `wordDist`. -/
theorem wordDist_append_left_le (d : EditMetric) (p u v : List B) :
    wordDist d (p ++ u) (p ++ v) ≤ wordDist d u v := by
  simpa [wordDist_self] using wordDist_append_le d p u p v

/-- Common suffixes can be dropped from upper bounds on `wordDist`. -/
theorem wordDist_append_right_le (d : EditMetric) (u v q : List B) :
    wordDist d (u ++ q) (v ++ q) ≤ wordDist d u v := by
  simpa [wordDist_self] using wordDist_append_le d u q v q

/-- Upper bound `d(u, v) ≤ |u| + |v|`. -/
theorem wordDist_le_length_add (d : EditMetric) (u v : List B) :
    wordDist d u v ≤ u.length + v.length :=
  (isLeast_wordDist d u v).2 ((EditSteps.del_all u).trans (EditSteps.ins_all v))

/-- Length-difference lower bound `|u| - |v| ≤ d(u, v)` and `|v| - |u| ≤ d(u, v)`. -/
theorem length_le_add_wordDist (d : EditMetric) (u v : List B) :
    u.length ≤ v.length + wordDist d u v ∧ v.length ≤ u.length + wordDist d u v :=
  (isLeast_wordDist d u v).1.length_le

/-- Distance to the empty word equals the word length. -/
@[simp] theorem wordDist_nil_right (d : EditMetric) (u : List B) :
    wordDist d u [] = u.length := by
  have h1 := wordDist_le_length_add d u []
  have h2 := (length_le_add_wordDist d u []).1
  simp at h1 h2; omega

/-- Distance from the empty word equals the word length. -/
@[simp] theorem wordDist_nil_left (d : EditMetric) (v : List B) :
    wordDist d [] v = v.length := by
  rw [wordDist_comm, wordDist_nil_right]

/-- Bi-Lipschitz inequality: $d_{dl}(u, v) \le d_l(u, v)$. -/
theorem wordDist_dl_le_lev (u v : List B) : wordDist .dl u v ≤ wordDist .lev u v :=
  (isLeast_wordDist .dl u v).2 (isLeast_wordDist .lev u v).1.lev_to_dl

/-- Bi-Lipschitz inequality: $d_l(u, v) \le d_{lcs}(u, v)$. -/
theorem wordDist_lev_le_lcs (u v : List B) : wordDist .lev u v ≤ wordDist .lcs u v :=
  (isLeast_wordDist .lev u v).2 (isLeast_wordDist .lcs u v).1.lcs_to_lev

/-- Bi-Lipschitz inequality: $d_{lcs}(u, v) \le 2 \cdot d_{dl}(u, v)$. -/
theorem wordDist_lcs_le_two_mul_dl (u v : List B) :
    wordDist .lcs u v ≤ 2 * wordDist .dl u v := by
  obtain ⟨m, hm, hsteps⟩ := (isLeast_wordDist .dl u v).1.dl_to_lcs
  exact ((isLeast_wordDist .lcs u v).2 hsteps).trans hm

/-- Uniform bi-Lipschitz equivalence across all metrics in Table 1:
$d_{dl}(u, v) \le d(u, v) \le d_{lcs}(u, v) \le 2 \cdot d(u, v)$. -/
theorem wordDist_equiv_lcs (d : EditMetric) (u v : List B) :
    wordDist d u v ≤ wordDist .lcs u v ∧ wordDist .lcs u v ≤ 2 * wordDist d u v := by
  cases d with
  | lcs => exact ⟨le_rfl, by omega⟩
  | lev =>
    exact ⟨wordDist_lev_le_lcs u v,
      (wordDist_lcs_le_two_mul_dl u v).trans (Nat.mul_le_mul_left 2 (wordDist_dl_le_lev u v))⟩
  | dl =>
    exact ⟨(wordDist_dl_le_lev u v).trans (wordDist_lev_le_lcs u v),
      wordDist_lcs_le_two_mul_dl u v⟩

/-- Exact relation between $d_{lcs}$ and `lcsLength` (reusing `CslibFrontier`). -/
theorem wordDist_lcs_add_two_mul_lcsLength (u v : List B) :
    wordDist .lcs u v + 2 * lcsLength u v = u.length + v.length :=
  editDist_indel_add_two_mul u v

private theorem lcsLength_reverse (u v : List B) :
    lcsLength u.reverse v.reverse = lcsLength u v := by
  have hle : ∀ x y : List B, lcsLength x y ≤ lcsLength x.reverse y.reverse := fun x y ↦ by
    obtain ⟨h1, h2, hlen⟩ := lcs_spec x y
    have := length_le_lcsLength h1.reverse h2.reverse
    simpa [hlen] using this
  exact le_antisymm (by simpa using hle u.reverse v.reverse) (hle u v)

/-- Exact left-cancellation invariance of $d_{lcs}$: $d_{lcs}(pu, pv) = d_{lcs}(u, v)$. -/
theorem wordDist_lcs_append_left (p u v : List B) :
    wordDist .lcs (p ++ u) (p ++ v) = wordDist .lcs u v := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have h1 := wordDist_lcs_add_two_mul_lcsLength (a :: (p ++ u)) (a :: (p ++ v))
    have h2 := wordDist_lcs_add_two_mul_lcsLength (p ++ u) (p ++ v)
    simp only [lcsLength_cons_cons, ↓reduceIte, List.length_cons] at h1
    change wordDist .lcs (a :: (p ++ u)) (a :: (p ++ v)) = wordDist .lcs u v
    omega

/-- Exact right-cancellation invariance of $d_{lcs}$: $d_{lcs}(uq, vq) = d_{lcs}(u, v)$. -/
theorem wordDist_lcs_append_right (u v q : List B) :
    wordDist .lcs (u ++ q) (v ++ q) = wordDist .lcs u v := by
  have hrev : ∀ x y : List B, wordDist .lcs x.reverse y.reverse = wordDist .lcs x y := fun x y ↦ by
    have h1 := wordDist_lcs_add_two_mul_lcsLength x.reverse y.reverse
    have h2 := wordDist_lcs_add_two_mul_lcsLength x y
    rw [lcsLength_reverse, List.length_reverse, List.length_reverse] at h1
    omega
  rw [← hrev (u ++ q) (v ++ q), List.reverse_append, List.reverse_append,
    wordDist_lcs_append_left, hrev]

/-- Lower bound for concatenated words under $d_{lcs}$:
$d_{lcs}(A_0, A_1) \le d_{lcs}(A_0 B_0, A_1 B_1) + d_{lcs}(B_0, B_1)$. -/
theorem wordDist_lcs_le_append_add (A₀ B₀ A₁ B₁ : List B) :
    wordDist .lcs A₀ A₁ ≤ wordDist .lcs (A₀ ++ B₀) (A₁ ++ B₁) + wordDist .lcs B₀ B₁ := by
  calc wordDist .lcs A₀ A₁
      = wordDist .lcs (A₀ ++ B₀) (A₁ ++ B₀) := (wordDist_lcs_append_right A₀ A₁ B₀).symm
    _ ≤ wordDist .lcs (A₀ ++ B₀) (A₁ ++ B₁) + wordDist .lcs (A₁ ++ B₁) (A₁ ++ B₀) :=
        wordDist_triangle .lcs _ _ _
    _ = wordDist .lcs (A₀ ++ B₀) (A₁ ++ B₁) + wordDist .lcs B₁ B₀ := by
        rw [wordDist_lcs_append_left]
    _ = wordDist .lcs (A₀ ++ B₀) (A₁ ++ B₁) + wordDist .lcs B₀ B₁ := by
        rw [wordDist_comm .lcs B₁ B₀]

end ComputableWordDist

end Papers.arxiv_2605_06269
