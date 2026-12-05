module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Andreas Malcher, Matthias
   Wendlandt, "On some Open Problems for Finite Automata with Translucent Input Letters",
   arXiv:2606.26683, https://arxiv.org/abs/2606.26683, DOI: https://doi.org/10.4204/EPTCS.446.5.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26683.Concat

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Non-Closure under Kleene Star and Reversal (Section 3.1)

This module completes Section 3.1 of Kutrib, Malcher, and Wendlandt (`arXiv:2606.26683`),
proving non-closure of `ℒ(nrDFAwtl)` and `ℒ(nrNFAwtl)` under Kleene star (Theorem 4) and
reversal (Lemma 5 and Corollary 6).

## Main results

* `langCPrime_isNRDFAwtlLanguage`: `L'_c = L_{c,1} ∪ L_{c,2} ∈ ℒ(nrDFAwtl)`.
* `nrdfawtl_not_closed_kstar`, `nrnfawtl_not_closed_kstar`:
  **Theorem 4** (`theo:nr-not-closed-star`).
* `hash_not_mem_langC_reverse`: witness `# ∉ L_c^R`.
* `langC_reverse_isNRDFAwtlLanguage`:
  **Lemma 5** (`lem:lcr-accepted-nrndawtl`), `L_c^R ∈ ℒ(nrDFAwtl)`.
* `nrdfawtl_not_closed_reverse`, `nrnfawtl_not_closed_reverse`:
  **Corollary 6** (`cor:nrnfa-not-closed-rev`).
-/

namespace Papers.arxiv_2606_26683

public section

/-! ### `L'_c ∈ ℒ(nrDFAwtl)` and Theorem 4 (`theo:nr-not-closed-star`) -/

private inductive CPrimeState : Type where
  | q0 | p0 | pa | ph | r2 | c2Init | c2Eq | c2a | c2b | c2Ret
  deriving DecidableEq

private instance : Fintype CPrimeState :=
  Fintype.ofEquiv (Fin 10)
    { toFun := fun
        | ⟨0, _⟩ => .q0 | ⟨1, _⟩ => .p0 | ⟨2, _⟩ => .pa | ⟨3, _⟩ => .ph | ⟨4, _⟩ => .r2
        | ⟨5, _⟩ => .c2Init | ⟨6, _⟩ => .c2Eq | ⟨7, _⟩ => .c2a | ⟨8, _⟩ => .c2b
        | ⟨9, _⟩ => .c2Ret
      invFun := fun
        | .q0 => 0 | .p0 => 1 | .pa => 2 | .ph => 3 | .r2 => 4
        | .c2Init => 5 | .c2Eq => 6 | .c2a => 7 | .c2b => 8 | .c2Ret => 9
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
        | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

private def autCPrime : TranslucentNFA CPrimeState ABHash where
  start := .q0
  translucent
    | .q0 | .p0 | .c2Init | .c2Eq => ∅
    | .pa | .r2 | .c2a => {.a}
    | .ph => {.hash}
    | .c2b => {.b}
    | .c2Ret => Set.univ
  step s c :=
    match s, c with
    | .q0, .a => {.pa}
    | .q0, .hash => {.c2Init}
    | .p0, .a => {.pa}
    | .pa, .hash => {.ph}
    | .ph, .a => {.r2}
    | .c2Init, .a => {.c2a}
    | .c2Init, .b => {.c2b}
    | .c2Eq, .a => {.c2a}
    | .c2Eq, .b => {.c2b}
    | .c2a, .b => {.c2Ret}
    | .c2b, .a => {.c2Ret}
    | _, _ => ∅
  endStep
    | .q0 | .p0 | .c2Eq => .accept
    | .r2 => .returnTo {.p0}
    | .c2Ret => .returnTo {.c2Eq}
    | _ => .returnTo ∅

private theorem autCPrime_det : autCPrime.IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff]
  refine ⟨fun s c => ?_, fun s => ?_⟩
  · cases s <;> cases c <;> simp [autCPrime, Set.subsingleton_singleton, Set.subsingleton_empty]
  · cases s <;> simp [autCPrime, Set.subsingleton_singleton, Set.subsingleton_empty]

private def embedC1 : C1State → CPrimeState
  | .p0 => .p0
  | .pa => .pa
  | .ph => .ph
  | .r2 => .r2

private def mapConfigC1 : NRConfig C1State ABHash → NRConfig CPrimeState ABHash
  | .running u q v => .running u (embedC1 q) v
  | .accept => .accept

private theorem autCPrime_c1_iff (q : C1State) (u v : List ABHash) :
    NRStepsPlus autCPrime (.running u (embedC1 q) v) .accept ↔
      NRStepsPlus autC1 (.running u q v) .accept := by
  constructor
  · intro h
    generalize hc : NRConfig.running u (embedC1 q) v = c₀ at h
    induction h using Relation.TransGen.head_induction_on generalizing q u v with
    | single hstep =>
      subst hc
      rcases TranslucentNFA.nrStep_running_cases hstep with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, hend⟩
      · cases hc_eq
      · cases hc_eq
      · have hq : q = .p0 := by cases q <;> simp [embedC1, autCPrime] at hend ⊢
        subst hq
        exact Relation.TransGen.single
          (NRStep.acceptEnd (M := autC1) u .p0 v
            (by simpa [autC1_translucent, embedC1, autCPrime] using hvt)
            (autC1_endStep .p0))
    | head hstep hrest ih =>
      subst hc
      rcases TranslucentNFA.nrStep_running_cases hstep with
        ⟨q', x, c, y, hv, hc_eq, hx, hnc, hq'⟩ |
        ⟨r, targets, hc_eq, hvt, hend, hr⟩ |
        ⟨hc_eq, _, _⟩
      · have hex : ∃ q₁ : C1State, q' = embedC1 q₁ ∧ q₁ ∈ autC1.step q c := by
          cases q with
          | p0 =>
            cases c with
            | a => exact ⟨.pa, hq', by simp [autC1_step]⟩
            | _ => cases hq'
          | pa =>
            cases c with
            | hash => exact ⟨.ph, hq', by simp [autC1_step]⟩
            | _ => cases hq'
          | ph =>
            cases c with
            | a => exact ⟨.r2, hq', by simp [autC1_step]⟩
            | _ => cases hq'
          | r2 => cases c <;> cases hq'
        obtain ⟨q₁, rfl, hq₁⟩ := hex
        have hstep1 : NRStep autC1 (.running u q v) (.running (u ++ x) q₁ y) := by
          rw [hv]
          have htr : autC1.translucent q = autCPrime.translucent (embedC1 q) := by
            cases q <;> simp [autC1_translucent, embedC1, autCPrime]
          exact NRStep.consume (M := autC1) u q q₁ x c y (htr ▸ hx) (htr ▸ hnc) hq₁
        exact Relation.TransGen.head hstep1 (ih q₁ (u ++ x) y hc_eq.symm)
      · have hq : q = .r2 ∧ r = .p0 := by
          cases q with
          | p0 => cases hend
          | pa | ph =>
            cases hend
            exact absurd hr (Set.notMem_empty _)
          | r2 =>
            cases hend
            exact ⟨rfl, hr⟩
        obtain ⟨rfl, rfl⟩ := hq
        have hstep1 : NRStep autC1 (.running u .r2 v) (.running [] .p0 (u ++ v)) :=
          NRStep.returnEnd (M := autC1) u .r2 .p0 v {.p0}
            (by simpa [autC1_translucent, embedC1, autCPrime] using hvt)
            (autC1_endStep .r2) rfl
        exact Relation.TransGen.head hstep1 (ih .p0 [] (u ++ v) hc_eq.symm)
      · subst hc_eq
        rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
  · intro h
    have hstep_map : ∀ {c₁ c₂ : NRConfig C1State ABHash},
        NRStep autC1 c₁ c₂ → NRStep autCPrime (mapConfigC1 c₁) (mapConfigC1 c₂) := by
      intro c₁ c₂ hs
      cases hs with
      | consume u q q' x c y hx hnc hq' =>
        have htr : autCPrime.translucent (embedC1 q) = autC1.translucent q := by
          cases q <;> simp [autC1_translucent, embedC1, autCPrime]
        have hq'' : embedC1 q' ∈ autCPrime.step (embedC1 q) c := by
          cases q <;> cases c <;>
            simp only [autC1_step, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
          all_goals (subst hq'; simp [embedC1, autCPrime])
        exact NRStep.consume (M := autCPrime) u (embedC1 q) (embedC1 q') x c y
          (htr ▸ hx) (htr ▸ hnc) hq''
      | returnEnd u q r v targets hvt hend hr =>
        cases q with
        | p0 => rw [autC1_endStep] at hend; cases hend
        | pa | ph =>
          rw [autC1_endStep] at hend
          cases hend
          exact absurd hr (Set.notMem_empty _)
        | r2 =>
          rw [autC1_endStep] at hend
          cases hend
          simp only [Set.mem_singleton_iff] at hr
          subst hr
          exact NRStep.returnEnd (M := autCPrime) u .r2 .p0 v {.p0}
            (by simpa [autC1_translucent, autCPrime] using hvt) rfl rfl
      | acceptEnd u q v hvt hend =>
        cases q <;> simp [autC1_endStep] at hend
        exact NRStep.acceptEnd (M := autCPrime) u .p0 v
          (by simpa [autC1_translucent, autCPrime] using hvt) rfl
    exact h.lift mapConfigC1 (fun _ _ hs => hstep_map hs)

private theorem autCPrime_c2Eq_iff (v : List ABHash) :
    NRStepsPlus autCPrime (.running [] .c2Eq v) .accept ↔
      (∀ c ∈ v, c ≠ .hash) ∧ v.count .a = v.count .b := by
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
        · cases hc_eq
        · cases hc_eq
        · cases v with
          | nil => exact ⟨(fun _ h => by cases h), rfl⟩
          | cons d ds => exact absurd (hvt d List.mem_cons_self) (by simp [autCPrime])
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨_, _, _, _, hend, _⟩ | ⟨hc1_eq, _, _⟩
        · have hx₁_nil : x₁ = [] := by
            cases x₁ with
            | nil => rfl
            | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autCPrime])
          subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
          rw [hc1_eq, List.nil_append] at hrest
          cases c₁ with
          | hash => simp [autCPrime] at hq₁
          | a =>
            simp only [autCPrime, Set.mem_singleton_iff] at hq₁; subst hq₁
            rcases TranslucentNFA.nrStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
              · cases hc_eq
              · cases hc_eq
              · simp [autCPrime] at hend
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
                ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
              · have hc₂_b : c₂ = .b ∧ q₂ = .c2Ret := by
                  cases c₂ with
                  | b => exact ⟨rfl, hq₂⟩
                  | _ => cases hq₂
                obtain ⟨rfl, rfl⟩ := hc₂_b
                rw [hc2_eq, List.nil_append] at hrest₂
                rcases TranslucentNFA.nrStepsPlus_cases_head hrest₂ with h3 | ⟨cfg₃, h3, hrest₃⟩
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
                  · cases hc_eq
                  · cases hc_eq
                  · simp [autCPrime] at hend
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, c₃, _, _, _, _, hc₃, _⟩ |
                    ⟨r, targets, hc3_eq, _, hend₃, hr₃⟩ | ⟨_, _, hend₃⟩
                  · exact absurd (Set.mem_univ c₃) hc₃
                  · simp only [autCPrime, EndTransition.returnTo.injEq] at hend₃
                    subst hend₃; simp only [Set.mem_singleton_iff] at hr₃; subst hr₃
                    rw [hc3_eq] at hrest₃
                    have hlen_lt : (x₂ ++ y₂).length < len := by rw [← hn, hv₂]; simp; omega
                    obtain ⟨hnh, hcnt⟩ := (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₃
                    have hx₂_a : ∀ z ∈ x₂, z = .a := fun z hz => by simpa [autCPrime] using hx₂ z hz
                    refine ⟨fun z hz => ?_, ?_⟩
                    · rw [hv₂] at hz; simp only [List.mem_cons, List.mem_append] at hz
                      rcases hz with rfl | (hz | (rfl | hz))
                      · decide
                      · rw [hx₂_a z hz]; decide
                      · decide
                      · exact hnh z (List.mem_append_right _ hz)
                    · rw [hv₂]
                      simp at hcnt ⊢
                      omega
                  · simp [autCPrime] at hend₃
              · simp only [autCPrime, EndTransition.returnTo.injEq] at hend
                subst hend; exact absurd hr (Set.notMem_empty _)
              · simp [autCPrime] at hend
          | b =>
            simp only [autCPrime, Set.mem_singleton_iff] at hq₁; subst hq₁
            rcases TranslucentNFA.nrStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
              · cases hc_eq
              · cases hc_eq
              · simp [autCPrime] at hend
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
                ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
              · have hc₂_a : c₂ = .a ∧ q₂ = .c2Ret := by
                  cases c₂ with
                  | a => exact ⟨rfl, hq₂⟩
                  | _ => cases hq₂
                obtain ⟨rfl, rfl⟩ := hc₂_a
                rw [hc2_eq, List.nil_append] at hrest₂
                rcases TranslucentNFA.nrStepsPlus_cases_head hrest₂ with h3 | ⟨cfg₃, h3, hrest₃⟩
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
                  · cases hc_eq
                  · cases hc_eq
                  · simp [autCPrime] at hend
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, c₃, _, _, _, _, hc₃, _⟩ |
                    ⟨r, targets, hc3_eq, _, hend₃, hr₃⟩ | ⟨_, _, hend₃⟩
                  · exact absurd (Set.mem_univ c₃) hc₃
                  · simp only [autCPrime, EndTransition.returnTo.injEq] at hend₃
                    subst hend₃; simp only [Set.mem_singleton_iff] at hr₃; subst hr₃
                    rw [hc3_eq] at hrest₃
                    have hlen_lt : (x₂ ++ y₂).length < len := by rw [← hn, hv₂]; simp; omega
                    obtain ⟨hnh, hcnt⟩ := (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₃
                    have hx₂_b : ∀ z ∈ x₂, z = .b := fun z hz => by simpa [autCPrime] using hx₂ z hz
                    refine ⟨fun z hz => ?_, ?_⟩
                    · rw [hv₂] at hz; simp only [List.mem_cons, List.mem_append] at hz
                      rcases hz with rfl | (hz | (rfl | hz))
                      · decide
                      · rw [hx₂_b z hz]; decide
                      · decide
                      · exact hnh z (List.mem_append_right _ hz)
                    · rw [hv₂]
                      simp at hcnt ⊢
                      omega
                  · simp [autCPrime] at hend₃
              · simp only [autCPrime, EndTransition.returnTo.injEq] at hend
                subst hend; exact absurd hr (Set.notMem_empty _)
              · simp [autCPrime] at hend
        · simp [autCPrime] at hend
        · subst hc1_eq
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨hnh, hcnt⟩
      cases v with
      | nil =>
        exact Relation.TransGen.single
          (NRStep.acceptEnd (M := autCPrime) [] .c2Eq [] (fun _ h => by cases h) rfl)
      | cons d ds =>
        cases d with
        | hash => exact absurd rfl (hnh .hash List.mem_cons_self)
        | a =>
          have hb_mem : ABHash.b ∈ ds := by
            by_contra hnb
            have hcb : ds.count .b = 0 := List.count_eq_zero.2 hnb
            simp [hcb] at hcnt
          obtain ⟨x, c, y, rfl, hx, hne⟩ := exists_first_neq .a ds ⟨.b, hb_mem, by decide⟩
          have hc_b : c = .b := by
            cases c with
            | a => exact absurd rfl hne
            | b => rfl
            | hash => exact absurd rfl (hnh .hash (by simp))
          subst hc_b
          have hsub : NRStepsPlus autCPrime (.running [] .c2Eq (x ++ y)) .accept := by
            refine (ih (x ++ y).length (by rw [← hn]; simp; omega) (x ++ y) rfl).2 ⟨?_, ?_⟩
            · intro z hz
              rcases List.mem_append.1 hz with hz | hz
              · exact hnh z (by simp [hz])
              · exact hnh z (by simp [hz])
            · simp at hcnt ⊢
              omega
          have s1 := NRStep.consume (M := autCPrime) [] .c2Eq .c2a [] .a (x ++ .b :: y)
            (fun _ h => by cases h) (by simp [autCPrime]) (by simp [autCPrime])
          have s2 := NRStep.consume (M := autCPrime) [] .c2a .c2Ret x .b y
            (fun z hz => by simp [autCPrime, hx z hz]) (by simp [autCPrime]) (by simp [autCPrime])
          have s3 := NRStep.returnEnd (M := autCPrime) x .c2Ret .c2Eq y {.c2Eq}
            (fun z _ => Set.mem_univ z) rfl rfl
          exact Relation.TransGen.head s1
            (Relation.TransGen.head s2 (Relation.TransGen.head s3 hsub))
        | b =>
          have ha_mem : ABHash.a ∈ ds := by
            by_contra hna
            have hca : ds.count .a = 0 := List.count_eq_zero.2 hna
            simp [hca] at hcnt
          obtain ⟨x, c, y, rfl, hx, hne⟩ := exists_first_neq .b ds ⟨.a, ha_mem, by decide⟩
          have hc_a : c = .a := by
            cases c with
            | b => exact absurd rfl hne
            | a => rfl
            | hash => exact absurd rfl (hnh .hash (by simp))
          subst hc_a
          have hsub : NRStepsPlus autCPrime (.running [] .c2Eq (x ++ y)) .accept := by
            refine (ih (x ++ y).length (by rw [← hn]; simp; omega) (x ++ y) rfl).2 ⟨?_, ?_⟩
            · intro z hz
              rcases List.mem_append.1 hz with hz | hz
              · exact hnh z (by simp [hz])
              · exact hnh z (by simp [hz])
            · simp at hcnt ⊢
              omega
          have s1 := NRStep.consume (M := autCPrime) [] .c2Eq .c2b [] .b (x ++ .a :: y)
            (fun _ h => by cases h) (by simp [autCPrime]) (by simp [autCPrime])
          have s2 := NRStep.consume (M := autCPrime) [] .c2b .c2Ret x .a y
            (fun z hz => by simp [autCPrime, hx z hz]) (by simp [autCPrime]) (by simp [autCPrime])
          have s3 := NRStep.returnEnd (M := autCPrime) x .c2Ret .c2Eq y {.c2Eq}
            (fun z _ => Set.mem_univ z) rfl rfl
          exact Relation.TransGen.head s1
            (Relation.TransGen.head s2 (Relation.TransGen.head s3 hsub))

/-- `L'_c = L_{c,1} ∪ L_{c,2}` is accepted by an `nrDFAwtl`. -/
theorem langCPrime_isNRDFAwtlLanguage : IsNRDFAwtlLanguage langCPrime := by
  rw [isNRDFAwtlLanguage_iff]
  refine ⟨CPrimeState, inferInstance, autCPrime, autCPrime_det, ?_⟩
  ext w
  rw [TranslucentNFA.mem_nrLanguage_iff, mem_langCPrime_iff]
  constructor
  · intro hacc
    rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
    · rcases TranslucentNFA.nrStep_running_cases h1 with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
      · cases hc_eq
      · cases hc_eq
      · cases w with
        | nil => exact Or.inl (mem_langC1_iff.2 ⟨0, rfl⟩)
        | cons d ds => exact absurd (hvt d List.mem_cons_self) (by simp [autCPrime])
    · rcases TranslucentNFA.nrStep_running_cases h1 with
        ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
        ⟨_, _, _, _, hend, _⟩ | ⟨hc1_eq, _, _⟩
      · have hx₁_nil : x₁ = [] := by
          cases x₁ with
          | nil => rfl
          | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autCPrime])
        subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
        rw [hc1_eq, List.nil_append] at hrest
        cases c₁ with
        | b => simp [autCPrime] at hq₁
        | a =>
          simp only [autCPrime, Set.mem_singleton_iff] at hq₁; subst hq₁
          have hsub : NRStepsPlus autC1 (.running [] .pa y₁) .accept :=
            (autCPrime_c1_iff .pa [] y₁).1 hrest
          have s0 := NRStep.consume (M := autC1) [] .p0 .pa [] .a y₁
            (fun _ h => by cases h) (by simp [autC1_translucent]) (by simp [autC1_step])
          exact Or.inl ((autC1_accept_iff (.a :: y₁)).1 (Relation.TransGen.head s0 hsub))
        | hash =>
          simp only [autCPrime, Set.mem_singleton_iff] at hq₁; subst hq₁
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
          · rcases TranslucentNFA.nrStep_running_cases h2 with
              ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
            · cases hc_eq
            · cases hc_eq
            · simp [autCPrime] at hend
          · rcases TranslucentNFA.nrStep_running_cases h2 with
              ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
              ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
            · have hx₂_nil : x₂ = [] := by
                cases x₂ with
                | nil => rfl
                | cons d ds => exact absurd (hx₂ d List.mem_cons_self) (by simp [autCPrime])
              subst hx₂_nil; rw [List.nil_append] at hv₂; subst hv₂
              have hstep_eq : NRStep autCPrime (.running [] .c2Eq (c₂ :: y₂)) cfg₂ := by
                have hq₂' : q₂ ∈ autCPrime.step .c2Eq c₂ := by
                  cases c₂ <;> exact hq₂
                rw [hc2_eq]
                exact NRStep.consume (M := autCPrime) [] .c2Eq q₂ [] c₂ y₂
                  (fun _ h => by cases h) (by simp [autCPrime]) hq₂'
              obtain ⟨hnh, hcnt⟩ := (autCPrime_c2Eq_iff (c₂ :: y₂)).1
                (Relation.TransGen.head hstep_eq hrest₂)
              exact Or.inr (mem_langC2_iff.2 ⟨c₂ :: y₂, rfl, List.cons_ne_nil _ _, hnh, hcnt⟩)
            · simp only [autCPrime, EndTransition.returnTo.injEq] at hend
              subst hend; exact absurd hr (Set.notMem_empty _)
            · simp [autCPrime] at hend
      · simp [autCPrime] at hend
      · subst hc1_eq
        rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
  · simp only [mem_langC1_iff, mem_langC2_iff]
    rintro (⟨k, rfl⟩ | ⟨v, rfl, hv_ne, hnh, hcnt⟩)
    · cases k with
      | zero =>
        exact Relation.TransGen.single
          (NRStep.acceptEnd (M := autCPrime) [] .q0 [] (fun _ h => by cases h) rfl)
      | succ k' =>
        have h1 : NRStepsPlus autC1 (.running [] .p0
            (List.replicate (k' + 1) .a ++ List.replicate (k' + 1) .hash ++
              List.replicate (k' + 1) .a)) .accept :=
          (autC1_accept_iff _).2 (mem_langC1_iff.2 ⟨k' + 1, rfl⟩)
        have h2 := (autCPrime_c1_iff .p0 [] _).2 h1
        dsimp only [embedC1] at h2
        rcases TranslucentNFA.nrStepsPlus_cases_head h2 with hs | ⟨cfg₁, hs, hrest⟩
        · rcases TranslucentNFA.nrStep_running_cases hs with
            ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
          · cases hc_eq
          · cases hc_eq
          · exact absurd (hvt .a (by simp [List.replicate_succ])) (by simp [autCPrime])
        · rcases TranslucentNFA.nrStep_running_cases hs with
            ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ | ⟨_, _, _, _, hend, _⟩ | ⟨hc1_eq, _, _⟩
          · have hx₁_nil : x₁ = [] := by
              cases x₁ with
              | nil => rfl
              | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autCPrime])
            subst hx₁_nil
            have hc₁_a : c₁ = .a ∧ q₁ = .pa := by
              cases c₁ with
              | a => exact ⟨rfl, hq₁⟩
              | _ => cases hq₁
            obtain ⟨rfl, rfl⟩ := hc₁_a
            have s0 : NRStep autCPrime (.running [] .q0
                (List.replicate (k' + 1) .a ++ List.replicate (k' + 1) .hash ++
                  List.replicate (k' + 1) .a)) cfg₁ := by
              rw [hv₁, hc1_eq]
              exact NRStep.consume (M := autCPrime) [] .q0 .pa [] .a y₁
                (fun _ h => by cases h) (by simp [autCPrime]) (by simp [autCPrime])
            exact Relation.TransGen.head s0 hrest
          · simp [autCPrime] at hend
          · subst hc1_eq
            rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · have h2 : NRStepsPlus autCPrime (.running [] .c2Eq v) .accept :=
        (autCPrime_c2Eq_iff v).2 ⟨hnh, hcnt⟩
      rcases TranslucentNFA.nrStepsPlus_cases_head h2 with hs | ⟨cfg₁, hs, hrest⟩
      · rcases TranslucentNFA.nrStep_running_cases hs with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, _⟩
        · cases hc_eq
        · cases hc_eq
        · cases v with
          | nil => exact absurd rfl hv_ne
          | cons d ds => exact absurd (hvt d List.mem_cons_self) (by simp [autCPrime])
      · rcases TranslucentNFA.nrStep_running_cases hs with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ | ⟨_, _, _, _, hend, _⟩ | ⟨hc1_eq, _, _⟩
        · have hx₁_nil : x₁ = [] := by
            cases x₁ with
            | nil => rfl
            | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autCPrime])
          subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
          have s0 := NRStep.consume (M := autCPrime) [] .q0 .c2Init [] .hash (c₁ :: y₁)
            (fun _ h => by cases h) (by simp [autCPrime]) (by simp [autCPrime])
          have s1 : NRStep autCPrime (.running [] .c2Init (c₁ :: y₁)) cfg₁ := by
            have hq₁' : q₁ ∈ autCPrime.step .c2Init c₁ := by
              cases c₁ <;> exact hq₁
            rw [hc1_eq]
            exact NRStep.consume (M := autCPrime) [] .c2Init q₁ [] c₁ y₁
              (fun _ h => by cases h) (by simp [autCPrime]) hq₁'
          exact Relation.TransGen.head s0 (Relation.TransGen.head s1 hrest)
        · simp [autCPrime] at hend
        · subst hc1_eq
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb

/-- **Theorem 4** (`theo:nr-not-closed-star`, deterministic part): `ℒ(nrDFAwtl)` is not closed
under Kleene star. -/
theorem nrdfawtl_not_closed_kstar :
    ∃ L : Language ABHash, IsNRDFAwtlLanguage L ∧ ¬ IsNRDFAwtlLanguage (KStar.kstar L) :=
  ⟨langCPrime, langCPrime_isNRDFAwtlLanguage,
    fun h => langCPrime_kstar_not_isNRNFAwtlLanguage
      (isNRNFAwtlLanguage_of_isNRDFAwtlLanguage h)⟩

/-- **Theorem 4** (`theo:nr-not-closed-star`, nondeterministic part): `ℒ(nrNFAwtl)` is not closed
under Kleene star. -/
theorem nrnfawtl_not_closed_kstar :
    ∃ L : Language ABHash, IsNRNFAwtlLanguage L ∧ ¬ IsNRNFAwtlLanguage (KStar.kstar L) :=
  ⟨langCPrime, isNRNFAwtlLanguage_of_isNRDFAwtlLanguage langCPrime_isNRDFAwtlLanguage,
    langCPrime_kstar_not_isNRNFAwtlLanguage⟩

/-! ### Lemma 5 (`lem:lcr-accepted-nrndawtl`) and Corollary 6 (`cor:nrnfa-not-closed-rev`) -/

/-- The single-symbol word `#` does not belong to `L_c^R` (since `v ∈ {a, b}^+` is nonempty in
`L_{c,2}`). -/
theorem hash_not_mem_langC_reverse : [.hash] ∉ langC.reverse := by
  intro h
  rw [Language.mem_reverse, List.reverse_singleton, mem_langC_iff] at h
  obtain ⟨u, _, w₂, hw₂, heq⟩ := h
  obtain ⟨v, rfl, hv_ne, _, _⟩ := mem_langC2_iff.1 hw₂
  have hlen := congrArg List.length heq
  simp at hlen
  exact hv_ne (List.eq_nil_of_length_eq_zero (by omega))

private inductive RevCState : Type where
  | qInit | q0 | qa | qb | r1 | p0 | pa | ph | r2
  deriving DecidableEq

private instance : Fintype RevCState :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun
        | ⟨0, _⟩ => .qInit | ⟨1, _⟩ => .q0 | ⟨2, _⟩ => .qa | ⟨3, _⟩ => .qb | ⟨4, _⟩ => .r1
        | ⟨5, _⟩ => .p0 | ⟨6, _⟩ => .pa | ⟨7, _⟩ => .ph | ⟨8, _⟩ => .r2
      invFun := fun
        | .qInit => 0 | .q0 => 1 | .qa => 2 | .qb => 3 | .r1 => 4
        | .p0 => 5 | .pa => 6 | .ph => 7 | .r2 => 8
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
        | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Nine-state `nrDFAwtl` accepting `L_c^R` (splitting initial state `qInit` from `q0` so that the
`{a, b}^+` prefix before the first `#` is enforced to be nonempty). -/
private def autRevC : TranslucentNFA RevCState ABHash where
  start := .qInit
  translucent
    | .qInit | .q0 | .p0 => ∅
    | .qa | .pa | .r2 => {.a}
    | .qb => {.b}
    | .ph => {.hash}
    | .r1 => Set.univ
  step s c :=
    match s, c with
    | .qInit, .a => {.qa}
    | .qInit, .b => {.qb}
    | .q0, .a => {.qa}
    | .q0, .b => {.qb}
    | .q0, .hash => {.p0}
    | .qa, .b => {.r1}
    | .qb, .a => {.r1}
    | .p0, .a => {.pa}
    | .pa, .hash => {.ph}
    | .ph, .a => {.r2}
    | _, _ => ∅
  endStep
    | .r1 => .returnTo {.q0}
    | .r2 => .returnTo {.p0}
    | .p0 => .accept
    | _ => .returnTo ∅

private theorem autRevC_det : autRevC.IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff]
  refine ⟨fun s c => ?_, fun s => ?_⟩
  · cases s <;> cases c <;> simp [autRevC, Set.subsingleton_singleton, Set.subsingleton_empty]
  · cases s <;> simp [autRevC, Set.subsingleton_singleton, Set.subsingleton_empty]

private def embedRevC1 : C1State → RevCState
  | .p0 => .p0
  | .pa => .pa
  | .ph => .ph
  | .r2 => .r2

private def mapConfigRevC1 : NRConfig C1State ABHash → NRConfig RevCState ABHash
  | .running u q v => .running u (embedRevC1 q) v
  | .accept => .accept

private theorem autRevC_c1_iff (q : C1State) (u v : List ABHash) :
    NRStepsPlus autRevC (.running u (embedRevC1 q) v) .accept ↔
      NRStepsPlus autC1 (.running u q v) .accept := by
  constructor
  · intro h
    generalize hc : NRConfig.running u (embedRevC1 q) v = c₀ at h
    induction h using Relation.TransGen.head_induction_on generalizing q u v with
    | single hstep =>
      subst hc
      rcases TranslucentNFA.nrStep_running_cases hstep with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, hvt, hend⟩
      · cases hc_eq
      · cases hc_eq
      · have hq : q = .p0 := by cases q <;> simp [embedRevC1, autRevC] at hend ⊢
        subst hq
        exact Relation.TransGen.single
          (NRStep.acceptEnd (M := autC1) u .p0 v
            (by simpa [autC1_translucent, embedRevC1, autRevC] using hvt)
            (autC1_endStep .p0))
    | head hstep hrest ih =>
      subst hc
      rcases TranslucentNFA.nrStep_running_cases hstep with
        ⟨q', x, c, y, hv, hc_eq, hx, hnc, hq'⟩ |
        ⟨r, targets, hc_eq, hvt, hend, hr⟩ | ⟨hc_eq, _, _⟩
      · have hex : ∃ q₁ : C1State, q' = embedRevC1 q₁ ∧ q₁ ∈ autC1.step q c := by
          cases q with
          | p0 =>
            cases c with
            | a => exact ⟨.pa, hq', by simp [autC1_step]⟩
            | _ => cases hq'
          | pa =>
            cases c with
            | hash => exact ⟨.ph, hq', by simp [autC1_step]⟩
            | _ => cases hq'
          | ph =>
            cases c with
            | a => exact ⟨.r2, hq', by simp [autC1_step]⟩
            | _ => cases hq'
          | r2 => cases c <;> cases hq'
        obtain ⟨q₁, rfl, hq₁⟩ := hex
        have hstep1 : NRStep autC1 (.running u q v) (.running (u ++ x) q₁ y) := by
          rw [hv]
          have htr : autC1.translucent q = autRevC.translucent (embedRevC1 q) := by
            cases q <;> simp [autC1_translucent, embedRevC1, autRevC]
          exact NRStep.consume (M := autC1) u q q₁ x c y (htr ▸ hx) (htr ▸ hnc) hq₁
        exact Relation.TransGen.head hstep1 (ih q₁ (u ++ x) y hc_eq.symm)
      · have hq : q = .r2 ∧ r = .p0 := by
          cases q with
          | p0 => cases hend
          | pa | ph =>
            cases hend
            exact absurd hr (Set.notMem_empty _)
          | r2 =>
            cases hend
            exact ⟨rfl, hr⟩
        obtain ⟨rfl, rfl⟩ := hq
        have hstep1 : NRStep autC1 (.running u .r2 v) (.running [] .p0 (u ++ v)) :=
          NRStep.returnEnd (M := autC1) u .r2 .p0 v {.p0}
            (by simpa [autC1_translucent, embedRevC1, autRevC] using hvt)
            (autC1_endStep .r2) rfl
        exact Relation.TransGen.head hstep1 (ih .p0 [] (u ++ v) hc_eq.symm)
      · subst hc_eq
        rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
  · intro h
    have hstep_map : ∀ {c₁ c₂ : NRConfig C1State ABHash},
        NRStep autC1 c₁ c₂ → NRStep autRevC (mapConfigRevC1 c₁) (mapConfigRevC1 c₂) := by
      intro c₁ c₂ hs
      cases hs with
      | consume u q q' x c y hx hnc hq' =>
        have htr : autRevC.translucent (embedRevC1 q) = autC1.translucent q := by
          cases q <;> simp [autC1_translucent, embedRevC1, autRevC]
        have hq'' : embedRevC1 q' ∈ autRevC.step (embedRevC1 q) c := by
          cases q <;> cases c <;>
            simp only [autC1_step, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hq'
          all_goals (subst hq'; simp [embedRevC1, autRevC])
        exact NRStep.consume (M := autRevC) u (embedRevC1 q) (embedRevC1 q') x c y
          (htr ▸ hx) (htr ▸ hnc) hq''
      | returnEnd u q r v targets hvt hend hr =>
        cases q with
        | p0 => rw [autC1_endStep] at hend; cases hend
        | pa | ph =>
          rw [autC1_endStep] at hend
          cases hend
          exact absurd hr (Set.notMem_empty _)
        | r2 =>
          rw [autC1_endStep] at hend
          cases hend
          simp only [Set.mem_singleton_iff] at hr
          subst hr
          exact NRStep.returnEnd (M := autRevC) u .r2 .p0 v {.p0}
            (by simpa [autC1_translucent, autRevC] using hvt) rfl rfl
      | acceptEnd u q v hvt hend =>
        cases q <;> simp [autC1_endStep] at hend
        exact NRStep.acceptEnd (M := autRevC) u .p0 v
          (by simpa [autC1_translucent, autRevC] using hvt) rfl
    exact h.lift mapConfigRevC1 (fun _ _ hs => hstep_map hs)

private theorem autRevC_q0_iff (w : List ABHash) :
    NRStepsPlus autRevC (.running [] .q0 w) .accept ↔
      ∃ v w₂, w = v ++ .hash :: w₂ ∧ (∀ c ∈ v, c ≠ .hash) ∧
        v.count .a = v.count .b ∧ w₂ ∈ langC1 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    constructor
    · intro hacc
      rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
        · cases hc_eq
        · cases hc_eq
        · simp [autRevC] at hend
      · rcases TranslucentNFA.nrStep_running_cases h1 with
          ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
          ⟨_, _, _, _, hend, hr⟩ | ⟨hc1_eq, _, _⟩
        · have hx₁_nil : x₁ = [] := by
            cases x₁ with
            | nil => rfl
            | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autRevC])
          subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
          rw [hc1_eq, List.nil_append] at hrest
          cases c₁ with
          | hash =>
            simp only [autRevC, Set.mem_singleton_iff] at hq₁; subst hq₁
            have hc1 : y₁ ∈ langC1 :=
              (autC1_accept_iff y₁).1 ((autRevC_c1_iff .p0 [] y₁).1 hrest)
            exact ⟨[], y₁, rfl, (fun _ h => by cases h), rfl, hc1⟩
          | a =>
            simp only [autRevC, Set.mem_singleton_iff] at hq₁; subst hq₁
            rcases TranslucentNFA.nrStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
              · cases hc_eq
              · cases hc_eq
              · simp [autRevC] at hend
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
                ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
              · have hc₂_b : c₂ = .b ∧ q₂ = .r1 := by
                  cases c₂ with
                  | b => exact ⟨rfl, hq₂⟩
                  | _ => cases hq₂
                obtain ⟨rfl, rfl⟩ := hc₂_b
                rw [hc2_eq, List.nil_append] at hrest₂
                rcases TranslucentNFA.nrStepsPlus_cases_head hrest₂ with h3 | ⟨cfg₃, h3, hrest₃⟩
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
                  · cases hc_eq
                  · cases hc_eq
                  · simp [autRevC] at hend
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, c₃, _, _, _, _, hc₃, _⟩ |
                    ⟨r, targets, hc3_eq, _, hend₃, hr₃⟩ | ⟨_, _, hend₃⟩
                  · exact absurd (Set.mem_univ c₃) hc₃
                  · simp only [autRevC, EndTransition.returnTo.injEq] at hend₃
                    subst hend₃; simp only [Set.mem_singleton_iff] at hr₃; subst hr₃
                    rw [hc3_eq] at hrest₃
                    have hlen_lt : (x₂ ++ y₂).length < len := by rw [← hn, hv₂]; simp; omega
                    obtain ⟨v', w₂, hv'_eq, hv'_nh, hv'_cnt, hw₂⟩ :=
                      (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₃
                    have hx₂_a : ∀ z ∈ x₂, z = .a := fun z hz => by simpa [autRevC] using hx₂ z hz
                    have hsplit : ∃ v₂, y₂ = v₂ ++ .hash :: w₂ ∧ v' = x₂ ++ v₂ := by
                      have hne_x₂ : ∀ z ∈ x₂, z ≠ .hash := fun z hz => by rw [hx₂_a z hz]; decide
                      have hle : x₂.length ≤ v'.length := by
                        by_contra hlt
                        push Not at hlt
                        have hmem : ABHash.hash ∈ x₂ := by
                          have h1 := congrArg (fun l => l[v'.length]?) hv'_eq
                          have h2 : (v' ++ .hash :: w₂)[v'.length]? = some .hash := by
                            simp
                          rw [h2] at h1
                          have h3 : (x₂ ++ y₂)[v'.length]? = some x₂[v'.length] := by
                            rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
                          rw [h3, Option.some.injEq] at h1
                          exact h1 ▸ List.getElem_mem hlt
                        exact hne_x₂ .hash hmem rfl
                      have hpref : x₂ = v'.take x₂.length := by
                        have := congrArg (List.take x₂.length) hv'_eq
                        simp only [List.take_left', List.take_append_of_le_length hle] at this
                        exact this
                      refine ⟨v'.drop x₂.length, ?_,
                        by conv_lhs => rw [← List.take_append_drop x₂.length v']; rw [← hpref]⟩
                      have := congrArg (List.drop x₂.length) hv'_eq
                      simp only [List.drop_left', List.drop_append_of_le_length hle] at this
                      exact this
                    obtain ⟨v₂, rfl, rfl⟩ := hsplit
                    refine ⟨.a :: (x₂ ++ .b :: v₂), w₂, ?_, ?_, ?_, hw₂⟩
                    · rw [hv₂]; simp [List.append_assoc]
                    · intro z hz
                      simp only [List.mem_cons, List.mem_append] at hz
                      rcases hz with rfl | (hz | (rfl | hz))
                      · decide
                      · rw [hx₂_a z hz]; decide
                      · decide
                      · exact hv'_nh z (List.mem_append_right _ hz)
                    · simp at hv'_cnt ⊢
                      omega
                  · simp [autRevC] at hend₃
              · simp only [autRevC, EndTransition.returnTo.injEq] at hend
                subst hend; exact absurd hr (Set.notMem_empty _)
              · simp [autRevC] at hend
          | b =>
            simp only [autRevC, Set.mem_singleton_iff] at hq₁; subst hq₁
            rcases TranslucentNFA.nrStepsPlus_cases_head hrest with h2 | ⟨cfg₂, h2, hrest₂⟩
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
              · cases hc_eq
              · cases hc_eq
              · simp [autRevC] at hend
            · rcases TranslucentNFA.nrStep_running_cases h2 with
                ⟨q₂, x₂, c₂, y₂, hv₂, hc2_eq, hx₂, _, hq₂⟩ |
                ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
              · have hc₂_a : c₂ = .a ∧ q₂ = .r1 := by
                  cases c₂ with
                  | a => exact ⟨rfl, hq₂⟩
                  | _ => cases hq₂
                obtain ⟨rfl, rfl⟩ := hc₂_a
                rw [hc2_eq, List.nil_append] at hrest₂
                rcases TranslucentNFA.nrStepsPlus_cases_head hrest₂ with h3 | ⟨cfg₃, h3, hrest₃⟩
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
                  · cases hc_eq
                  · cases hc_eq
                  · simp [autRevC] at hend
                · rcases TranslucentNFA.nrStep_running_cases h3 with
                    ⟨_, _, c₃, _, _, _, _, hc₃, _⟩ |
                    ⟨r, targets, hc3_eq, _, hend₃, hr₃⟩ | ⟨_, _, hend₃⟩
                  · exact absurd (Set.mem_univ c₃) hc₃
                  · simp only [autRevC, EndTransition.returnTo.injEq] at hend₃
                    subst hend₃; simp only [Set.mem_singleton_iff] at hr₃; subst hr₃
                    rw [hc3_eq] at hrest₃
                    have hlen_lt : (x₂ ++ y₂).length < len := by rw [← hn, hv₂]; simp; omega
                    obtain ⟨v', w₂, hv'_eq, hv'_nh, hv'_cnt, hw₂⟩ :=
                      (ih _ hlen_lt (x₂ ++ y₂) rfl).1 hrest₃
                    have hx₂_b : ∀ z ∈ x₂, z = .b := fun z hz => by simpa [autRevC] using hx₂ z hz
                    have hsplit : ∃ v₂, y₂ = v₂ ++ .hash :: w₂ ∧ v' = x₂ ++ v₂ := by
                      have hne_x₂ : ∀ z ∈ x₂, z ≠ .hash := fun z hz => by rw [hx₂_b z hz]; decide
                      have hle : x₂.length ≤ v'.length := by
                        by_contra hlt
                        push Not at hlt
                        have hmem : ABHash.hash ∈ x₂ := by
                          have h1 := congrArg (fun l => l[v'.length]?) hv'_eq
                          have h2 : (v' ++ .hash :: w₂)[v'.length]? = some .hash := by simp
                          rw [h2] at h1
                          have h3 : (x₂ ++ y₂)[v'.length]? = some x₂[v'.length] := by
                            rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
                          rw [h3, Option.some.injEq] at h1
                          exact h1 ▸ List.getElem_mem hlt
                        exact hne_x₂ .hash hmem rfl
                      have hpref : x₂ = v'.take x₂.length := by
                        have := congrArg (List.take x₂.length) hv'_eq
                        simp only [List.take_left', List.take_append_of_le_length hle] at this
                        exact this
                      refine ⟨v'.drop x₂.length, ?_,
                        by conv_lhs => rw [← List.take_append_drop x₂.length v']; rw [← hpref]⟩
                      have := congrArg (List.drop x₂.length) hv'_eq
                      simp only [List.drop_left', List.drop_append_of_le_length hle] at this
                      exact this
                    obtain ⟨v₂, rfl, rfl⟩ := hsplit
                    refine ⟨.b :: (x₂ ++ .a :: v₂), w₂, ?_, ?_, ?_, hw₂⟩
                    · rw [hv₂]; simp [List.append_assoc]
                    · intro z hz
                      simp only [List.mem_cons, List.mem_append] at hz
                      rcases hz with rfl | (hz | (rfl | hz))
                      · decide
                      · rw [hx₂_b z hz]; decide
                      · decide
                      · exact hv'_nh z (List.mem_append_right _ hz)
                    · simp at hv'_cnt ⊢
                      omega
                  · simp [autRevC] at hend₃
              · simp only [autRevC, EndTransition.returnTo.injEq] at hend
                subst hend; exact absurd hr (Set.notMem_empty _)
              · simp [autRevC] at hend
        · simp only [autRevC, EndTransition.returnTo.injEq] at hend
          subst hend; exact absurd hr (Set.notMem_empty _)
        · subst hc1_eq
          rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
    · rintro ⟨v, w₂, rfl, hnh, hcnt, hw₂⟩
      cases v with
      | nil =>
        have s0 := NRStep.consume (M := autRevC) [] .q0 .p0 [] .hash w₂
          (fun _ h => by cases h) (by simp [autRevC]) (by simp [autRevC])
        have hsub : NRStepsPlus autRevC (.running [] .p0 w₂) .accept :=
          (autRevC_c1_iff .p0 [] w₂).2 ((autC1_accept_iff w₂).2 hw₂)
        exact Relation.TransGen.head s0 hsub
      | cons d ds =>
        cases d with
        | hash => exact absurd rfl (hnh .hash List.mem_cons_self)
        | a =>
          have hb_mem : ABHash.b ∈ ds := by
            by_contra hnb
            have hcb : ds.count .b = 0 := List.count_eq_zero.2 hnb
            simp [hcb] at hcnt
          obtain ⟨x, c, y, rfl, hx, hne⟩ := exists_first_neq .a ds ⟨.b, hb_mem, by decide⟩
          have hc_b : c = .b := by
            cases c with
            | a => exact absurd rfl hne
            | b => rfl
            | hash => exact absurd rfl (hnh .hash (by simp))
          subst hc_b
          have hsub : NRStepsPlus autRevC (.running [] .q0 (x ++ y ++ .hash :: w₂)) .accept := by
            refine (ih _ (by rw [← hn]; simp; omega) _ rfl).2
              ⟨x ++ y, w₂, rfl, fun z hz => ?_, ?_, hw₂⟩
            · rcases List.mem_append.1 hz with hz | hz
              · exact hnh z (by simp [hz])
              · exact hnh z (by simp [hz])
            · simp at hcnt ⊢
              omega
          have s1 := NRStep.consume (M := autRevC) [] .q0 .qa [] .a (x ++ .b :: (y ++ .hash :: w₂))
            (fun _ h => by cases h) (by simp [autRevC]) (by simp [autRevC])
          have s2 := NRStep.consume (M := autRevC) [] .qa .r1 x .b (y ++ .hash :: w₂)
            (fun z hz => by simp [autRevC, hx z hz]) (by simp [autRevC]) (by simp [autRevC])
          have s3 := NRStep.returnEnd (M := autRevC) x .r1 .q0 (y ++ .hash :: w₂) {.q0}
            (fun z _ => Set.mem_univ z) rfl rfl
          have htot := Relation.TransGen.head s1
            (Relation.TransGen.head s2 (Relation.TransGen.head s3
              (by simpa [List.append_assoc] using hsub)))
          simpa [List.append_assoc] using htot
        | b =>
          have ha_mem : ABHash.a ∈ ds := by
            by_contra hna
            have hca : ds.count .a = 0 := List.count_eq_zero.2 hna
            simp [hca] at hcnt
          obtain ⟨x, c, y, rfl, hx, hne⟩ := exists_first_neq .b ds ⟨.a, ha_mem, by decide⟩
          have hc_a : c = .a := by
            cases c with
            | b => exact absurd rfl hne
            | a => rfl
            | hash => exact absurd rfl (hnh .hash (by simp))
          subst hc_a
          have hsub : NRStepsPlus autRevC (.running [] .q0 (x ++ y ++ .hash :: w₂)) .accept := by
            refine (ih _ (by rw [← hn]; simp; omega) _ rfl).2
              ⟨x ++ y, w₂, rfl, fun z hz => ?_, ?_, hw₂⟩
            · rcases List.mem_append.1 hz with hz | hz
              · exact hnh z (by simp [hz])
              · exact hnh z (by simp [hz])
            · simp at hcnt ⊢
              omega
          have s1 := NRStep.consume (M := autRevC) [] .q0 .qb [] .b (x ++ .a :: (y ++ .hash :: w₂))
            (fun _ h => by cases h) (by simp [autRevC]) (by simp [autRevC])
          have s2 := NRStep.consume (M := autRevC) [] .qb .r1 x .a (y ++ .hash :: w₂)
            (fun z hz => by simp [autRevC, hx z hz]) (by simp [autRevC]) (by simp [autRevC])
          have s3 := NRStep.returnEnd (M := autRevC) x .r1 .q0 (y ++ .hash :: w₂) {.q0}
            (fun z _ => Set.mem_univ z) rfl rfl
          have htot := Relation.TransGen.head s1
            (Relation.TransGen.head s2 (Relation.TransGen.head s3
              (by simpa [List.append_assoc] using hsub)))
          simpa [List.append_assoc] using htot

/-- **Lemma 5** (`lem:lcr-accepted-nrndawtl`): `L_c^R` is accepted by an `nrDFAwtl`. -/
theorem langC_reverse_isNRDFAwtlLanguage : IsNRDFAwtlLanguage langC.reverse := by
  rw [isNRDFAwtlLanguage_iff]
  refine ⟨RevCState, inferInstance, autRevC, autRevC_det, ?_⟩
  ext w
  rw [TranslucentNFA.mem_nrLanguage_iff, Language.mem_reverse, mem_langC_iff]
  have hchar : (∃ u ∈ langC1, ∃ t ∈ langC2, u ++ t = w.reverse) ↔
      ∃ v w₂, w = v ++ .hash :: w₂ ∧ v ≠ [] ∧ (∀ c ∈ v, c ≠ .hash) ∧
        v.count .a = v.count .b ∧ w₂ ∈ langC1 := by
    constructor
    · rintro ⟨u, hu, t, ht, heq⟩
      obtain ⟨n, rfl⟩ := mem_langC1_iff.1 hu
      obtain ⟨v, rfl, hv_ne, hv_nh, hv_cnt⟩ := mem_langC2_iff.1 ht
      have hw : w = v.reverse ++ .hash ::
          (List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a) := by
        have h1 := congrArg List.reverse heq
        rw [List.reverse_reverse] at h1
        simpa [List.reverse_append, List.append_assoc] using h1.symm
      refine ⟨v.reverse, List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a,
        hw, by simpa using hv_ne, fun c hc => hv_nh c (List.mem_reverse.1 hc),
        by simpa [List.count_reverse] using hv_cnt, mem_langC1_iff.2 ⟨n, rfl⟩⟩
    · rintro ⟨v, w₂, rfl, hv_ne, hv_nh, hv_cnt, hw₂⟩
      obtain ⟨n, rfl⟩ := mem_langC1_iff.1 hw₂
      refine ⟨List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a,
        mem_langC1_iff.2 ⟨n, rfl⟩,
        .hash :: v.reverse,
        mem_langC2_iff.2 ⟨v.reverse, rfl, by simpa using hv_ne,
          fun c hc => hv_nh c (List.mem_reverse.1 hc),
          by simpa [List.count_reverse] using hv_cnt⟩, ?_⟩
      simp [List.reverse_append, List.append_assoc]
  rw [hchar]
  constructor
  · intro hacc
    rcases TranslucentNFA.nrStepsPlus_cases_head hacc with h1 | ⟨cfg₁, h1, hrest⟩
    · rcases TranslucentNFA.nrStep_running_cases h1 with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
      · cases hc_eq
      · cases hc_eq
      · simp [autRevC] at hend
    · rcases TranslucentNFA.nrStep_running_cases h1 with
        ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
        ⟨_, _, _, _, hend, hr⟩ | ⟨hc1_eq, _, _⟩
      · have hx₁_nil : x₁ = [] := by
          cases x₁ with
          | nil => rfl
          | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autRevC])
        subst hx₁_nil; rw [List.nil_append] at hv₁; subst hv₁
        have hstep_q0 : NRStep autRevC (.running [] .q0 (c₁ :: y₁)) cfg₁ := by
          have hq₁' : q₁ ∈ autRevC.step .q0 c₁ := by
            cases c₁ with
            | a => exact hq₁
            | b => exact hq₁
            | hash => cases hq₁
          rw [hc1_eq]
          exact NRStep.consume (M := autRevC) [] .q0 q₁ [] c₁ y₁
            (fun _ h => by cases h) (by simp [autRevC]) hq₁'
        obtain ⟨v, w₂, heq, hnh, hcnt, hw₂⟩ :=
          (autRevC_q0_iff (c₁ :: y₁)).1 (Relation.TransGen.head hstep_q0 hrest)
        have hv_ne : v ≠ [] := by
          rintro rfl
          simp only [List.nil_append, List.cons.injEq] at heq
          rw [heq.1] at hq₁
          simp [autRevC] at hq₁
        exact ⟨v, w₂, heq, hv_ne, hnh, hcnt, hw₂⟩
      · simp only [autRevC, EndTransition.returnTo.injEq] at hend
        subst hend; exact absurd hr (Set.notMem_empty _)
      · subst hc1_eq
        rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb
  · rintro ⟨v, w₂, rfl, hv_ne, hnh, hcnt, hw₂⟩
    have hq0 : NRStepsPlus autRevC (.running [] .q0 (v ++ .hash :: w₂)) .accept :=
      (autRevC_q0_iff _).2 ⟨v, w₂, rfl, hnh, hcnt, hw₂⟩
    rcases TranslucentNFA.nrStepsPlus_cases_head hq0 with h1 | ⟨cfg₁, h1, hrest⟩
    · rcases TranslucentNFA.nrStep_running_cases h1 with
        ⟨_, _, _, _, _, hc_eq, _, _, _⟩ | ⟨_, _, hc_eq, _, _, _⟩ | ⟨_, _, hend⟩
      · cases hc_eq
      · cases hc_eq
      · simp [autRevC] at hend
    · rcases TranslucentNFA.nrStep_running_cases h1 with
        ⟨q₁, x₁, c₁, y₁, hv₁, hc1_eq, hx₁, _, hq₁⟩ |
        ⟨_, _, _, _, hend, hr⟩ | ⟨hc1_eq, _, _⟩
      · have hx₁_nil : x₁ = [] := by
          cases x₁ with
          | nil => rfl
          | cons d ds => exact absurd (hx₁ d List.mem_cons_self) (by simp [autRevC])
        subst hx₁_nil; rw [List.nil_append] at hv₁
        cases v with
        | nil => exact absurd rfl hv_ne
        | cons d ds =>
          simp only [List.cons_append, List.cons.injEq] at hv₁
          obtain ⟨rfl, rfl⟩ := hv₁
          have hne_h : d ≠ .hash := hnh d List.mem_cons_self
          have hq₁' : q₁ ∈ autRevC.step .qInit d := by
            cases d with
            | hash => exact absurd rfl hne_h
            | a => exact hq₁
            | b => exact hq₁
          have s0 : NRStep autRevC (.running [] .qInit (d :: (ds ++ .hash :: w₂))) cfg₁ := by
            rw [hc1_eq]
            exact NRStep.consume (M := autRevC) [] .qInit q₁ [] d (ds ++ .hash :: w₂)
              (fun _ h => by cases h) (by simp [autRevC]) hq₁'
          exact Relation.TransGen.head s0 hrest
      · simp only [autRevC, EndTransition.returnTo.injEq] at hend
        subst hend; exact absurd hr (Set.notMem_empty _)
      · subst hc1_eq
        rcases TranslucentNFA.nrStepsPlus_cases_head hrest with hb | ⟨_, hb, _⟩ <;> cases hb

/-- **Corollary 6** (`cor:nrnfa-not-closed-rev`, deterministic part): `ℒ(nrDFAwtl)` is not closed
under reversal. -/
theorem nrdfawtl_not_closed_reverse :
    ∃ L : Language ABHash, IsNRDFAwtlLanguage L ∧ ¬ IsNRDFAwtlLanguage L.reverse :=
  ⟨langC.reverse, langC_reverse_isNRDFAwtlLanguage, by
    rw [Language.reverse_reverse]
    exact fun h => langC_not_isNRNFAwtlLanguage (isNRNFAwtlLanguage_of_isNRDFAwtlLanguage h)⟩

/-- **Corollary 6** (`cor:nrnfa-not-closed-rev`, nondeterministic part): `ℒ(nrNFAwtl)` is not
closed under reversal. -/
theorem nrnfawtl_not_closed_reverse :
    ∃ L : Language ABHash, IsNRNFAwtlLanguage L ∧ ¬ IsNRNFAwtlLanguage L.reverse :=
  ⟨langC.reverse,
    isNRNFAwtlLanguage_of_isNRDFAwtlLanguage langC_reverse_isNRDFAwtlLanguage, by
    rw [Language.reverse_reverse]
    exact langC_not_isNRNFAwtlLanguage⟩

end

end Papers.arxiv_2606_26683
