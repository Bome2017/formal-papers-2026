module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ketan M. Patel, "Graph-theoretic
   determination of massless modes in latticized theory-space models", arXiv:2604.20138 (v2),
   https://arxiv.org/abs/2604.20138, DOI: https://doi.org/10.1007/JHEP10(2026)201. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20138.AlternatingPaths

/-!
# Berge's Theorem and Alternating-Path Characterization of `gallaiEdmondsD`

This module formalizes Berge's theorem (`\label{th:Berge}`) in Section 2 (`\label{sec:graph}`)
and the alternating-path characterization of vertices missed by some maximum matching (Section 4)
of Ketan M. Patel, *Graph-theoretic determination of massless modes in latticized theory-space
models* (`arXiv:2604.20138v2`), under standard Lean axioms:

1. **Berge's theorem** (`berge_theorem`, `berge_theorem_subgraph`): a matching of a finite simple
   graph is a maximum matching if and only if it admits no augmenting path.
2. **Even-length alternating-path characterization of `gallaiEdmondsD`**
   (`mem_gallaiEdmondsD_iff_exists_even_altWalk`): for any maximum matching `m` of a finite simple
   graph `G`, a vertex `v` belongs to `G.gallaiEdmondsD Finset.univ` if and only if `v` is
   reachable from some `m`-exposed vertex by an even-length `m`-alternating simple path.

## Main declarations

- `berge_theorem`: Berge's theorem for partial-involution matchings (`IsMatchOn`).
- `berge_theorem_subgraph`: Berge's theorem for subgraph matchings (`Subgraph.IsMatching`).
- `mem_gallaiEdmondsD_iff_exists_even_altWalk`: equivalence between `G.gallaiEdmondsD Finset.univ`
  and even-length `m`-alternating reachability from `m`-exposed vertices.

## Source correspondence

Corresponds to `matching_v2.tex`, Section 2 (`\label{th:Berge}`)
and Section 4 (`\label{lm:DM1}`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset SimpleGraph

section BergeProof

variable {V : Type*}

/-- Greedy alternating-walk builder from a vertex `u` between two edge-disjoint matchings `m` and
`m'` on `S`, producing a simple alternating path inside `S`. -/
private noncomputable def traceAltWalk {G : SimpleGraph V} {S : Finset V}
    {m m' : V → Option V} (hm : G.IsMatchOn S m) (hm' : G.IsMatchOn S m') :
    ℕ → ∀ (u : V), Bool → Σ v : V, G.Walk u v
  | 0, u, _ => ⟨u, .nil⟩
  | k + 1, u, false =>
      match h : m' u with
      | none => ⟨u, .nil⟩
      | some w =>
          let ⟨v, rest⟩ := traceAltWalk hm hm' k w true
          ⟨v, .cons ((isMatchOn_def G S m' |>.mp hm').1 u w h).2.2 rest⟩
  | k + 1, u, true =>
      match h : m u with
      | none => ⟨u, .nil⟩
      | some w =>
          let ⟨v, rest⟩ := traceAltWalk hm hm' k w false
          ⟨v, .cons ((isMatchOn_def G S m |>.mp hm).1 u w h).2.2 rest⟩

private lemma traceAltWalk_succ_false_none {G : SimpleGraph V} {S : Finset V}
    {m m' : V → Option V} (hm : G.IsMatchOn S m) (hm' : G.IsMatchOn S m') (k : ℕ) (u : V)
    (h : m' u = none) :
    traceAltWalk hm hm' (k + 1) u false = ⟨u, .nil⟩ := by
  simp only [traceAltWalk]; split <;> simp_all

private lemma traceAltWalk_succ_false_some {G : SimpleGraph V} {S : Finset V}
    {m m' : V → Option V} (hm : G.IsMatchOn S m) (hm' : G.IsMatchOn S m') (k : ℕ) (u w : V)
    (h : m' u = some w) :
    traceAltWalk hm hm' (k + 1) u false =
      let ⟨v, rest⟩ := traceAltWalk hm hm' k w true
      ⟨v, .cons ((isMatchOn_def G S m' |>.mp hm').1 u w h).2.2 rest⟩ := by
  simp only [traceAltWalk]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i w' heq; cases Option.some.inj (heq.symm.trans h); rfl

private lemma traceAltWalk_succ_true_none {G : SimpleGraph V} {S : Finset V}
    {m m' : V → Option V} (hm : G.IsMatchOn S m) (hm' : G.IsMatchOn S m') (k : ℕ) (u : V)
    (h : m u = none) :
    traceAltWalk hm hm' (k + 1) u true = ⟨u, .nil⟩ := by
  simp only [traceAltWalk]; split <;> simp_all

private lemma traceAltWalk_succ_true_some {G : SimpleGraph V} {S : Finset V}
    {m m' : V → Option V} (hm : G.IsMatchOn S m) (hm' : G.IsMatchOn S m') (k : ℕ) (u w : V)
    (h : m u = some w) :
    traceAltWalk hm hm' (k + 1) u true =
      let ⟨v, rest⟩ := traceAltWalk hm hm' k w false
      ⟨v, .cons ((isMatchOn_def G S m |>.mp hm).1 u w h).2.2 rest⟩ := by
  simp only [traceAltWalk]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i w' heq; cases Option.some.inj (heq.symm.trans h); rfl

private lemma traceAltWalk_props [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m m' : V → Option V} (hm : G.IsMatchOn S m) (hm' : G.IsMatchOn S m')
    (hdisj_m : ∀ x y, m x = some y → m' x ≠ some y) :
    ∀ (k : ℕ) (u₀ u : V) (fl : Bool) (vis : Finset V),
      u₀ ∈ S → m u₀ = none → (m' u₀).isSome →
      u ∈ S → u ∉ vis →
      (∀ x ∈ vis,
        (x = u₀ ∨ (∃ q ∈ vis, m x = some q) ∨
          (if fl then m x = some u ∧ m' u = some x else m x = some u)) ∧
        (m' x).isSome ∧ ∃ b ∈ (if fl then insert u vis else vis), m' x = some b) →
      (if fl then ∃ p ∈ vis, m' u = some p else (u = u₀ ∧ vis = ∅) ∨ ∃ p ∈ vis, m u = some p) →
      (∀ x ∈ vis, (∀ a, m x = some a → a ∈ insert u vis) ∧
        (∀ b, m' x = some b → b ∈ insert u vis)) →
      let res := traceAltWalk hm hm' k u fl
      (∀ z ∈ res.2.support, z ∈ S) ∧
      (∀ z ∈ res.2.support, z ∉ vis) ∧
      res.2.IsPath ∧
      IsAltWalk m fl res.2 ∧
      IsAltWalk m' (!fl) res.2 ∧
      (res.2.length < k → m res.1 = none ∨ m' res.1 = none) ∧
      (∀ z ∈ res.2.support, z ≠ u → z ≠ res.1 → (m z).isSome ∧ (m' z).isSome) ∧
      (res.2.length < k →
        ∀ z ∈ res.2.support.toFinset ∪ vis,
          (∀ a, m z = some a → a ∈ res.2.support.toFinset ∪ vis) ∧
          (∀ b, m' z = some b → b ∈ res.2.support.toFinset ∪ vis)) := by
  have hm_d := isMatchOn_def G S m |>.mp hm
  have hm'_d := isMatchOn_def G S m' |>.mp hm'
  intro k
  induction k with
  | zero =>
    intro u₀ u fl vis _ _ _ huS huvis _ _ _
    simp only [traceAltWalk, Walk.support_nil, Walk.length_nil]
    exact ⟨fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ huS,
      fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ huvis,
      Walk.IsPath.nil, trivial, trivial, fun h ↦ by omega,
      fun z hz hzu _ ↦ False.elim (hzu (List.mem_singleton.mp hz)),
      fun h ↦ by omega⟩
  | succ k ih =>
    intro u₀ u fl vis hu₀ hmu₀ hmu₀' huS huvis hvis hprev hvis_cl
    cases fl with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hprev
      dsimp only
      cases hmu' : m' u with
      | none =>
        rw [traceAltWalk_succ_false_none hm hm' k u hmu']
        simp only [Walk.support_nil, Walk.length_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.singleton_union]
        refine ⟨fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ huS,
          fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ huvis,
          Walk.IsPath.nil, trivial, trivial, fun _ ↦ Or.inr hmu',
          fun z hz hzu _ ↦ False.elim (hzu (List.mem_singleton.mp hz)), fun _ z hz ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · refine ⟨fun a hma ↦ ?_, fun b hmb ↦ by rw [hmu'] at hmb; cases hmb⟩
          rcases hprev with ⟨rfl, _⟩ | ⟨p, hpv, hmp⟩
          · rw [hmu₀] at hma; cases hma
          · rw [hmp] at hma; exact Finset.mem_insert_of_mem (Option.some.inj hma ▸ hpv)
        · exact hvis_cl z hzv
      | some w =>
        rw [traceAltWalk_succ_false_some hm hm' k u w hmu']
        dsimp only
        have hwS : w ∈ S := (hm'_d.1 u w hmu').2.1
        have hmw'u : m' w = some u := hm'_d.2 u w hmu'
        have hw_ne_u : w ≠ u := (G.ne_of_adj (hm'_d.1 u w hmu').2.2).symm
        have hwvis : w ∉ vis := by
          intro hwv
          obtain ⟨_, _, b, hb, hm'w⟩ := hvis w hwv
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          rw [hmw'u] at hm'w
          exact huvis (Option.some.inj hm'w ▸ hb)
        have hvis' : ∀ x ∈ insert u vis,
            (x = u₀ ∨ (∃ q ∈ insert u vis, m x = some q) ∨
              (m x = some w ∧ m' w = some x)) ∧
            (m' x).isSome ∧ ∃ b ∈ insert w (insert u vis), m' x = some b := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxv
          · refine ⟨?_, by simp [hmu'], w, Finset.mem_insert_self w _, hmu'⟩
            rcases hprev with ⟨rfl, _⟩ | ⟨p, hpv, hmp⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨p, Finset.mem_insert_of_mem hpv, hmp⟩)
          · obtain ⟨hm_x, hm2, b, hb, hmb⟩ := hvis x hxv
            simp only [Bool.false_eq_true, ↓reduceIte] at hm_x hb
            refine ⟨?_, hm2, b, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb), hmb⟩
            rcases hm_x with rfl | ⟨q, hqv, hmq⟩ | hmxu
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨q, Finset.mem_insert_of_mem hqv, hmq⟩)
            · exact Or.inr (Or.inl ⟨u, Finset.mem_insert_self u vis, hmxu⟩)
        have hvis_cl' : ∀ x ∈ insert u vis,
            (∀ a, m x = some a → a ∈ insert w (insert u vis)) ∧
            (∀ b, m' x = some b → b ∈ insert w (insert u vis)) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxv
          · refine ⟨fun a hma ↦ ?_, fun b hmb ↦ ?_⟩
            · rcases hprev with ⟨rfl, _⟩ | ⟨p, hpv, hmp⟩
              · rw [hmu₀] at hma; cases hma
              · rw [hmp] at hma
                exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Option.some.inj hma ▸ hpv))
            · rw [hmu'] at hmb; exact Option.some.inj hmb ▸ Finset.mem_insert_self w _
          · obtain ⟨h1, h2⟩ := hvis_cl x hxv
            exact ⟨fun a hma ↦ Finset.mem_insert_of_mem (h1 a hma),
              fun b hmb ↦ Finset.mem_insert_of_mem (h2 b hmb)⟩
        obtain ⟨hS_r, hvis_r, hpath_r, halt_r, halt'_r, hlen_r, hmid_r, hcl_r⟩ :=
          ih u₀ w true (insert u vis) hu₀ hmu₀ hmu₀' hwS
            (by simp [hw_ne_u, hwvis]) (by simpa only [↓reduceIte] using hvis')
            (by simp only [↓reduceIte]; exact ⟨u, Finset.mem_insert_self u vis, hmw'u⟩) hvis_cl'
        have hmu_ne_w : m u ≠ some w := fun hmuw ↦ hdisj_m u w hmuw hmu'
        refine ⟨?_, ?_, ?_, ⟨hmu_ne_w, halt_r⟩, ⟨hmu', by simpa using halt'_r⟩, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact huS
          · exact hS_r z hz'
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact huvis
          · exact fun hzv ↦ hvis_r z hz' (Finset.mem_insert_of_mem hzv)
        · rw [Walk.cons_isPath_iff]
          exact ⟨hpath_r, fun hu_in ↦ hvis_r u hu_in (Finset.mem_insert_self u vis)⟩
        · intro hlt
          simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hlt
          exact hlen_r hlt
        · intro z hz hzu hzend
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact False.elim (hzu rfl)
          · by_cases hzw : z = w
            · subst hzw
              cases ha : m z with
              | none =>
                have hend_eq : (traceAltWalk hm hm' k z true).1 = z := by
                  cases k with
                  | zero => simp [traceAltWalk]
                  | succ k' => rw [traceAltWalk_succ_true_none hm hm' k' z ha]
                exact False.elim (hzend hend_eq.symm)
              | some a => exact ⟨by simp, by rw [hmw'u]; simp⟩
            · exact hmid_r z hz' hzw hzend
        · intro hlt
          simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hlt
          have heq_set :
              (Walk.cons (hm'_d.1 u w hmu').2.2 (traceAltWalk hm hm' k w true).2).support.toFinset
                ∪ vis =
              (traceAltWalk hm hm' k w true).2.support.toFinset ∪ insert u vis := by
            ext z; simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_union,
              Finset.mem_insert]; tauto
          rw [heq_set]
          exact hcl_r hlt
    | true =>
      simp only [↓reduceIte] at hprev
      rcases hprev with ⟨p, hpv, hmu'p⟩
      dsimp only
      cases hmu : m u with
      | none =>
        rw [traceAltWalk_succ_true_none hm hm' k u hmu]
        simp only [Walk.support_nil, Walk.length_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.singleton_union]
        refine ⟨fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ huS,
          fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ huvis,
          Walk.IsPath.nil, trivial, trivial, fun _ ↦ Or.inl hmu,
          fun z hz hzu _ ↦ False.elim (hzu (List.mem_singleton.mp hz)), fun _ z hz ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · refine ⟨fun a hma ↦ (by rw [hmu] at hma; cases hma), fun b hmb ↦ ?_⟩
          rw [hmu'p] at hmb; exact Finset.mem_insert_of_mem (Option.some.inj hmb ▸ hpv)
        · exact hvis_cl z hzv
      | some w =>
        rw [traceAltWalk_succ_true_some hm hm' k u w hmu]
        dsimp only
        have hwS : w ∈ S := (hm_d.1 u w hmu).2.1
        have hmwu : m w = some u := hm_d.2 u w hmu
        have hw_ne_u : w ≠ u := (G.ne_of_adj (hm_d.1 u w hmu).2.2).symm
        have hwvis : w ∉ vis := by
          intro hwv
          obtain ⟨hm_w, _, _⟩ := hvis w hwv
          simp only [↓reduceIte] at hm_w
          rcases hm_w with hwu0 | ⟨q, hqv, hmwq⟩ | ⟨_, hm'uw⟩
          · rw [hwu0, hmu₀] at hmwu; cases hmwu
          · rw [hmwu] at hmwq; exact huvis (Option.some.inj hmwq ▸ hqv)
          · exact hdisj_m u w hmu hm'uw
        have hvis' : ∀ x ∈ insert u vis,
            (x = u₀ ∨ (∃ q ∈ insert u vis, m x = some q) ∨ m x = some w) ∧
            (m' x).isSome ∧ ∃ b ∈ insert u vis, m' x = some b := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxv
          · exact ⟨Or.inr (Or.inr hmu), by simp [hmu'p], p,
              Finset.mem_insert_of_mem hpv, hmu'p⟩
          · obtain ⟨hm_x, hm2, b, hb, hmb⟩ := hvis x hxv
            simp only [↓reduceIte] at hm_x hb
            refine ⟨?_, hm2, b, hb, hmb⟩
            rcases hm_x with rfl | ⟨q, hqv, hmq⟩ | ⟨hmxu, _⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨q, Finset.mem_insert_of_mem hqv, hmq⟩)
            · exact Or.inr (Or.inl ⟨u, Finset.mem_insert_self u vis, hmxu⟩)
        have hvis_cl' : ∀ x ∈ insert u vis,
            (∀ a, m x = some a → a ∈ insert w (insert u vis)) ∧
            (∀ b, m' x = some b → b ∈ insert w (insert u vis)) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxv
          · refine ⟨fun a hma ↦ ?_, fun b hmb ↦ ?_⟩
            · rw [hmu] at hma; exact Option.some.inj hma ▸ Finset.mem_insert_self w _
            · rw [hmu'p] at hmb
              exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Option.some.inj hmb ▸ hpv))
          · obtain ⟨h1, h2⟩ := hvis_cl x hxv
            exact ⟨fun a hma ↦ Finset.mem_insert_of_mem (h1 a hma),
              fun b hmb ↦ Finset.mem_insert_of_mem (h2 b hmb)⟩
        obtain ⟨hS_r, hvis_r, hpath_r, halt_r, halt'_r, hlen_r, hmid_r, hcl_r⟩ :=
          ih u₀ w false (insert u vis) hu₀ hmu₀ hmu₀' hwS
            (by simp [hw_ne_u, hwvis])
            (by simpa only [Bool.false_eq_true, ↓reduceIte] using hvis')
            (by simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inr ⟨u, Finset.mem_insert_self u vis, hmwu⟩)
            hvis_cl'
        have hmu'_ne_w : m' u ≠ some w := fun hmu'w ↦ hdisj_m u w hmu hmu'w
        refine ⟨?_, ?_, ?_, ⟨hmu, halt_r⟩, ⟨hmu'_ne_w, by simpa using halt'_r⟩, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact huS
          · exact hS_r z hz'
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact huvis
          · exact fun hzv ↦ hvis_r z hz' (Finset.mem_insert_of_mem hzv)
        · rw [Walk.cons_isPath_iff]
          exact ⟨hpath_r, fun hu_in ↦ hvis_r u hu_in (Finset.mem_insert_self u vis)⟩
        · intro hlt
          simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hlt
          exact hlen_r hlt
        · intro z hz hzu hzend
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact False.elim (hzu rfl)
          · by_cases hzw : z = w
            · subst hzw
              cases hb : m' z with
              | none =>
                have hend_eq : (traceAltWalk hm hm' k z false).1 = z := by
                  cases k with
                  | zero => simp [traceAltWalk]
                  | succ k' => rw [traceAltWalk_succ_false_none hm hm' k' z hb]
                exact False.elim (hzend hend_eq.symm)
              | some b => exact ⟨by rw [hmwu]; simp, by simp⟩
            · exact hmid_r z hz' hzw hzend
        · intro hlt
          simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hlt
          have heq_set :
              (Walk.cons (hm_d.1 u w hmu).2.2 (traceAltWalk hm hm' k w false).2).support.toFinset
                ∪ vis =
              (traceAltWalk hm hm' k w false).2.support.toFinset ∪ insert u vis := by
            ext z; simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_union,
              Finset.mem_insert]; tauto
          rw [heq_set]
          exact hcl_r hlt

private lemma walk_end_isSome_of_alt {G : SimpleGraph V} {S : Finset V} {d₁ d₂ : V → Option V}
    (hd₁ : G.IsMatchOn S d₁) (hd₂ : G.IsMatchOn S d₂) :
    ∀ (k : ℕ) {u v : V} (p : G.Walk u v),
      p.length = k → u ≠ v → d₁ v = none → IsAltWalk d₁ false p → IsAltWalk d₂ true p →
      (d₂ u).isSome ∧ (d₂ v).isSome := by
  have hd₁_d := isMatchOn_def G S d₁ |>.mp hd₁
  have hd₂_d := isMatchOn_def G S d₂ |>.mp hd₂
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v p hlen hne hd₁v halt₁ halt₂
    cases p with
    | nil => exact False.elim (hne rfl)
    | @cons u w v hadj q =>
      have hd₂uw : d₂ u = some w := halt₂.1
      have hd₂wu : d₂ w = some u := hd₂_d.2 u w hd₂uw
      cases q with
      | nil => exact ⟨by simp [hd₂uw], by simp [hd₂wu]⟩
      | @cons w y v hadj₂ r =>
        have hd₁wy : d₁ w = some y := halt₁.2.1
        have hd₁yw : d₁ y = some w := hd₁_d.2 w y hd₁wy
        have hyv : y ≠ v := fun hyv ↦ by rw [hyv, hd₁v] at hd₁yw; cases hd₁yw
        have hlen_r : r.length < k := by simp only [Walk.length_cons] at hlen; omega
        exact ⟨by simp [hd₂uw], (ih r.length hlen_r r rfl hyv hd₁v halt₁.2.2 halt₂.2.2).2⟩

private lemma symmDiffMatchOn [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m₁ m₂ : V → Option V} (hm₁ : G.IsMatchOn S m₁) (hm₂ : G.IsMatchOn S m₂) :
    let d₁ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₁ x
    let d₂ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₂ x
    G.IsMatchOn S d₁ ∧ G.IsMatchOn S d₂ ∧ (∀ x y, d₁ x = some y → d₂ x ≠ some y) := by
  have hm₁_d := isMatchOn_def G S m₁ |>.mp hm₁
  have hm₂_d := isMatchOn_def G S m₂ |>.mp hm₂
  let d₁ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₁ x
  let d₂ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₂ x
  refine ⟨isMatchOn_def G S d₁ |>.mpr ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩,
    isMatchOn_def G S d₂ |>.mpr ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩, fun x y h1 h2 ↦ ?_⟩
  · simp only [d₁] at hxy; split_ifs at hxy with heq; exact hm₁_d.1 x y hxy
  · simp only [d₁] at hxy ⊢
    split_ifs at hxy with heq
    split_ifs with heq'
    · have h1 : m₁ y = some x := hm₁_d.2 x y hxy
      exact False.elim (heq (hxy.trans (hm₂_d.2 y x (heq' ▸ h1)).symm))
    · exact hm₁_d.2 x y hxy
  · simp only [d₂] at hxy; split_ifs at hxy with heq; exact hm₂_d.1 x y hxy
  · simp only [d₂] at hxy ⊢
    split_ifs at hxy with heq
    split_ifs with heq'
    · have h2 : m₂ y = some x := hm₂_d.2 x y hxy
      exact False.elim (heq ((hm₁_d.2 y x (heq'.trans h2)).trans hxy.symm))
    · exact hm₂_d.2 x y hxy
  · dsimp only at h1 h2
    split_ifs at h1 h2 with heq
    exact heq (h1.trans h2.symm)

private lemma altWalk_of_symmDiff [DecidableEq V] {G : SimpleGraph V} {m₁ m₂ : V → Option V} :
    let d₁ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₁ x
    let d₂ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₂ x
    ∀ {a b : V} (q : G.Walk a b) (fl : Bool),
      IsAltWalk d₁ fl q → IsAltWalk d₂ (!fl) q → IsAltWalk m₁ fl q := by
  intro d₁ d₂ a b q
  induction q with
  | nil => intro _ _ _; trivial
  | @cons a c b hadjq q' ihq =>
    intro fl hq₁ hq₂
    cases fl with
    | false =>
      refine ⟨fun hm1 ↦ ?_, ihq true hq₁.2 (by simpa using hq₂.2)⟩
      have hd₂ac : d₂ a = some c := hq₂.1
      simp only [d₂] at hd₂ac
      split_ifs at hd₂ac with heq
      have h1 := hq₁.1
      simp only [d₁] at h1
      split_ifs at h1
      exact h1 hm1
    | true =>
      refine ⟨?_, ihq false hq₁.2 (by simpa using hq₂.2)⟩
      have h1 := hq₁.1
      simp only [d₁] at h1
      split_ifs at h1
      exact h1

/-- If `m₁` and `m₂` are matchings on `S` with `matchedOn S m₁ < matchedOn S m₂`, then there exists
an `m₁`-augmenting path whose vertices all lie in `S`. -/
private lemma exists_augmentingWalk_of_lt {G : SimpleGraph V} {S : Finset V}
    {m₁ m₂ : V → Option V} (hm₁ : G.IsMatchOn S m₁) (hm₂ : G.IsMatchOn S m₂)
    (hlt : matchedOn S m₁ < matchedOn S m₂) :
    ∃ (u v : V) (p : G.Walk u v), (∀ z ∈ p.support, z ∈ S) ∧ IsAugmentingWalk m₁ p := by
  classical
  let d₁ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₁ x
  let d₂ : V → Option V := fun x ↦ if m₁ x = m₂ x then none else m₂ x
  obtain ⟨hd₁, hd₂, hdisj⟩ := symmDiffMatchOn hm₁ hm₂
  have hd_lt : matchedOn S d₁ < matchedOn S d₂ := by
    have hsplit : ∀ (m d : V → Option V),
        (∀ x, d x = if m₁ x = m₂ x then none else m x) →
        matchedOn S m =
          matchedOn S d + (S.filter fun x ↦ m₁ x = m₂ x ∧ (m x).isSome).card := by
      intro m d hd
      rw [matchedOn_def, matchedOn_def, ← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_union, hd]
        by_cases heq : m₁ x = m₂ x <;> simp [heq]
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2
        simp [hd, h2.1] at h1
    have hc₁ := hsplit m₁ d₁ (fun _ ↦ rfl)
    have hc₂ := hsplit m₂ d₂ (fun _ ↦ rfl)
    have heq_shared :
        (S.filter fun x ↦ m₁ x = m₂ x ∧ (m₁ x).isSome).card =
        (S.filter fun x ↦ m₁ x = m₂ x ∧ (m₂ x).isSome).card := by
      congr 1; ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hx, heq, hs⟩; exact ⟨hx, heq, heq ▸ hs⟩
      · rintro ⟨hx, heq, hs⟩; exact ⟨hx, heq, heq.symm ▸ hs⟩
    omega
  have haux : ∀ (n : ℕ) (S : Finset V) (d₁ d₂ : V → Option V),
      S.card = n → G.IsMatchOn S d₁ → G.IsMatchOn S d₂ →
      (∀ x y, d₁ x = some y → d₂ x ≠ some y) →
      matchedOn S d₁ < matchedOn S d₂ →
      ∃ (u v : V) (p : G.Walk u v), (∀ z ∈ p.support, z ∈ S) ∧
        u ≠ v ∧ d₁ u = none ∧ d₁ v = none ∧ p.IsPath ∧
        IsAltWalk d₁ false p ∧ IsAltWalk d₂ true p := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S d₁ d₂ hScard hd₁ hd₂ hdisj hlt
      have hd₁_d := isMatchOn_def G S d₁ |>.mp hd₁
      have hd₂_d := isMatchOn_def G S d₂ |>.mp hd₂
      have hex_u₀ : ∃ u₀ ∈ S, d₁ u₀ = none ∧ (d₂ u₀).isSome := by
        by_contra! hall
        have hsub : (S.filter fun x ↦ (d₂ x).isSome) ⊆ S.filter fun x ↦ (d₁ x).isSome := by
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          cases h1 : d₁ x with
          | none => exact False.elim (hall x hx.1 h1 hx.2)
          | some _ => simp
        have hle := Finset.card_le_card hsub
        rw [matchedOn_def, matchedOn_def] at hlt
        omega
      obtain ⟨u₀, hu₀S, hd₁u₀, hd₂u₀⟩ := hex_u₀
      let res := traceAltWalk hd₁ hd₂ (S.card + 1) u₀ false
      obtain ⟨hsupp, _, hpath, halt, halt', hlen, hmid, hcl⟩ :=
        traceAltWalk_props hd₁ hd₂ hdisj (S.card + 1) u₀ u₀ false ∅
          hu₀S hd₁u₀ hd₂u₀ hu₀S (Finset.notMem_empty _)
          (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
          (by simp) (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      have hlen_lt : res.2.length < S.card + 1 := by
        have hnodup : res.2.support.Nodup := hpath.support_nodup
        have hsub : res.2.support.toFinset ⊆ S := fun z hz ↦ hsupp z (List.mem_toFinset.mp hz)
        have hcard_le : res.2.support.length ≤ S.card := by
          rw [← List.toFinset_card_of_nodup hnodup]
          exact Finset.card_le_card hsub
        rw [Walk.length_support] at hcard_le
        omega
      have hend_none : d₁ res.1 = none ∨ d₂ res.1 = none := hlen hlen_lt
      by_cases hd₁_end : d₁ res.1 = none
      · have hne : u₀ ≠ res.1 := by
          cases h2 : d₂ u₀ with
          | none => simp [h2] at hd₂u₀
          | some w =>
            have hwS : w ∈ S := (hd₂_d.1 u₀ w h2).2.1
            have hmw'u : d₂ w = some u₀ := hd₂_d.2 u₀ w h2
            have hw_ne_u₀ : w ≠ u₀ := (G.ne_of_adj (hd₂_d.1 u₀ w h2).2.2).symm
            have hprops_w := traceAltWalk_props hd₁ hd₂ hdisj S.card u₀ w true {u₀}
              hu₀S hd₁u₀ hd₂u₀ hwS (by simp [hw_ne_u₀])
              (fun x hx ↦ by
                rcases Finset.mem_singleton.mp hx with rfl
                exact ⟨Or.inl rfl, by simp [h2], w, Finset.mem_insert_self w _, h2⟩)
              (by simp only [↓reduceIte]; exact ⟨u₀, Finset.mem_singleton_self u₀, hmw'u⟩)
              (fun x hx ↦ by
                rcases Finset.mem_singleton.mp hx with rfl
                refine ⟨fun a ha ↦ (by rw [hd₁u₀] at ha; cases ha), fun b hb ↦ ?_⟩
                rw [h2] at hb
                exact Option.some.inj hb ▸ Finset.mem_insert_self w _)
            have hstep : res = let ⟨v, rest⟩ := traceAltWalk hd₁ hd₂ S.card w true
                ⟨v, .cons (hd₂_d.1 u₀ w h2).2.2 rest⟩ :=
              traceAltWalk_succ_false_some hd₁ hd₂ S.card u₀ w h2
            intro heq
            have hend_mem : (traceAltWalk hd₁ hd₂ S.card w true).1 ∈
                (traceAltWalk hd₁ hd₂ S.card w true).2.support :=
              Walk.end_mem_support _
            have hnot_u₀ := hprops_w.2.1 _ hend_mem
            have hend_eq : res.1 = (traceAltWalk hd₁ hd₂ S.card w true).1 := by
              rw [hstep]
            rw [← hend_eq, ← heq] at hnot_u₀
            exact hnot_u₀ (Finset.mem_singleton_self u₀)
        exact ⟨u₀, res.1, res.2, hsupp, hne, hd₁u₀, hd₁_end, hpath, halt, by simpa using halt'⟩
      · have hd₂_end : d₂ res.1 = none := hend_none.resolve_left hd₁_end
        let T : Finset V := res.2.support.toFinset
        have hT_sub : T ⊆ S := fun z hz ↦ hsupp z (List.mem_toFinset.mp hz)
        have hu₀T : u₀ ∈ T := List.mem_toFinset.mpr (Walk.start_mem_support res.2)
        have hendT : res.1 ∈ T := List.mem_toFinset.mpr (Walk.end_mem_support res.2)
        have hT_closed : ∀ z ∈ T, (∀ a, d₁ z = some a → a ∈ T) ∧ (∀ b, d₂ z = some b → b ∈ T) := by
          intro z hz
          simpa [T] using hcl hlen_lt z (by simpa [T] using hz)
        have hd₁_end_some : (d₁ res.1).isSome := by
          cases h1 : d₁ res.1 with
          | none => exact False.elim (hd₁_end h1)
          | some _ => simp
        let S' : Finset V := S \ T
        let r₁ : V → Option V := fun x ↦ if x ∈ S' then d₁ x else none
        let r₂ : V → Option V := fun x ↦ if x ∈ S' then d₂ x else none
        have hr₁ : G.IsMatchOn S' r₁ := by
          refine isMatchOn_def G S' r₁ |>.mpr ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
          · simp only [r₁] at hxy; split_ifs at hxy with hx
            have hyS : y ∈ S := (hd₁_d.1 x y hxy).2.1
            have hy_not_T : y ∉ T := fun hyT ↦
              (Finset.mem_sdiff.mp hx).2 ((hT_closed y hyT).1 x (hd₁_d.2 x y hxy))
            exact ⟨hx, Finset.mem_sdiff.mpr ⟨hyS, hy_not_T⟩, (hd₁_d.1 x y hxy).2.2⟩
          · simp only [r₁] at hxy ⊢; split_ifs at hxy with hx
            have hyS : y ∈ S := (hd₁_d.1 x y hxy).2.1
            have hy_not_T : y ∉ T := fun hyT ↦
              (Finset.mem_sdiff.mp hx).2 ((hT_closed y hyT).1 x (hd₁_d.2 x y hxy))
            have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hy_not_T⟩
            simp [hyS', hd₁_d.2 x y hxy]
        have hr₂ : G.IsMatchOn S' r₂ := by
          refine isMatchOn_def G S' r₂ |>.mpr ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
          · simp only [r₂] at hxy; split_ifs at hxy with hx
            have hyS : y ∈ S := (hd₂_d.1 x y hxy).2.1
            have hy_not_T : y ∉ T := fun hyT ↦
              (Finset.mem_sdiff.mp hx).2 ((hT_closed y hyT).2 x (hd₂_d.2 x y hxy))
            exact ⟨hx, Finset.mem_sdiff.mpr ⟨hyS, hy_not_T⟩, (hd₂_d.1 x y hxy).2.2⟩
          · simp only [r₂] at hxy ⊢; split_ifs at hxy with hx
            have hyS : y ∈ S := (hd₂_d.1 x y hxy).2.1
            have hy_not_T : y ∉ T := fun hyT ↦
              (Finset.mem_sdiff.mp hx).2 ((hT_closed y hyT).2 x (hd₂_d.2 x y hxy))
            have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hy_not_T⟩
            simp [hyS', hd₂_d.2 x y hxy]
        have hTfilt₁ : (T.filter fun x ↦ (d₁ x).isSome) = T.erase u₀ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hxT, hmx⟩ ↦ ⟨fun hxu ↦ by simp [hxu, hd₁u₀] at hmx, hxT⟩,
            fun ⟨hxu, hxT⟩ ↦ ⟨hxT, ?_⟩⟩
          by_cases hxend : x = res.1
          · exact hxend ▸ hd₁_end_some
          · exact (hmid x (List.mem_toFinset.mp hxT) hxu hxend).1
        have hTfilt₂ : (T.filter fun x ↦ (d₂ x).isSome) = T.erase res.1 := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hxT, hmx⟩ ↦ ⟨fun hxu ↦ by simp [hxu, hd₂_end] at hmx, hxT⟩,
            fun ⟨hxu, hxT⟩ ↦ ⟨hxT, ?_⟩⟩
          by_cases hxu₀ : x = u₀
          · exact hxu₀ ▸ hd₂u₀
          · exact (hmid x (List.mem_toFinset.mp hxT) hxu₀ hxu).2
        have hunion : S = S' ∪ T := (Finset.sdiff_union_of_subset hT_sub).symm
        have hdisj_ST : Disjoint S' T := Finset.sdiff_disjoint
        have hcount₁ : matchedOn S d₁ = matchedOn S' r₁ + (T.card - 1) := by
          have h1 : (S.filter fun x ↦ (d₁ x).isSome).card =
              (S'.filter fun x ↦ (d₁ x).isSome).card + (T.filter fun x ↦ (d₁ x).isSome).card := by
            rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj_ST)]
          have h2 : (S'.filter fun x ↦ (r₁ x).isSome) = S'.filter fun x ↦ (d₁ x).isSome := by
            ext x; simp only [Finset.mem_filter, r₁]; split_ifs with hx <;> simp [hx]
          rw [matchedOn_def, matchedOn_def, h1, h2, hTfilt₁, Finset.card_erase_of_mem hu₀T]
        have hcount₂ : matchedOn S d₂ = matchedOn S' r₂ + (T.card - 1) := by
          have h1 : (S.filter fun x ↦ (d₂ x).isSome).card =
              (S'.filter fun x ↦ (d₂ x).isSome).card + (T.filter fun x ↦ (d₂ x).isSome).card := by
            rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj_ST)]
          have h2 : (S'.filter fun x ↦ (r₂ x).isSome) = S'.filter fun x ↦ (d₂ x).isSome := by
            ext x; simp only [Finset.mem_filter, r₂]; split_ifs with hx <;> simp [hx]
          rw [matchedOn_def, matchedOn_def, h1, h2, hTfilt₂, Finset.card_erase_of_mem hendT]
        have hScard_lt : S'.card < n := by
          have hcard_add : S'.card + T.card = S.card :=
            Finset.card_sdiff_add_card_eq_card hT_sub
          have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨u₀, hu₀T⟩
          omega
        have hr_disj : ∀ x y, r₁ x = some y → r₂ x ≠ some y := by
          intro x y h1 h2
          simp only [r₁, r₂] at h1 h2
          split_ifs at h1 h2 with hx
          exact hdisj x y h1 h2
        obtain ⟨u, v, p, hp_supp, hne_p, hru, hrv, hpath_p, halt_p, halt'_p⟩ :=
          ih S'.card hScard_lt S' r₁ r₂ rfl hr₁ hr₂ hr_disj (by omega)
        have huS' : u ∈ S' := hp_supp u (Walk.start_mem_support p)
        have hvS' : v ∈ S' := hp_supp v (Walk.end_mem_support p)
        have htrans : ∀ (r d : V → Option V), (∀ x ∈ S', r x = d x) →
            ∀ {a b : V} (q : G.Walk a b) (fl : Bool),
              (∀ z ∈ q.support, z ∈ S') → IsAltWalk r fl q → IsAltWalk d fl q := by
          intro r d hrd a b q
          induction q with
          | nil => intro _ _ _; trivial
          | @cons a c b hadjq q' ihq =>
            intro fl hqS hq
            have haS' : a ∈ S' := hqS a (Walk.start_mem_support _)
            have hqS' : ∀ z ∈ q'.support, z ∈ S' := fun z hz ↦
              hqS z (by simp [Walk.support_cons, hz])
            cases fl with
            | false => exact ⟨hrd a haS' ▸ hq.1, ihq true hqS' hq.2⟩
            | true => exact ⟨hrd a haS' ▸ hq.1, ihq false hqS' hq.2⟩
        refine ⟨u, v, p, fun z hz ↦ Finset.mem_sdiff.mp (hp_supp z hz) |>.1,
          hne_p, by simpa [r₁, huS'] using hru, by simpa [r₁, hvS'] using hrv, hpath_p,
          htrans r₁ d₁ (fun x hx ↦ by simp [r₁, hx]) p false hp_supp halt_p,
          htrans r₂ d₂ (fun x hx ↦ by simp [r₂, hx]) p true hp_supp halt'_p⟩
  obtain ⟨u, v, p, hp_supp, hne, hd₁u, hd₁v, hpath_p, halt_p, halt'_p⟩ :=
    haux S.card S d₁ d₂ rfl hd₁ hd₂ hdisj hd_lt
  obtain ⟨hd₂u, hd₂v⟩ := walk_end_isSome_of_alt hd₁ hd₂ p.length p rfl hne hd₁v halt_p halt'_p
  have hm₁u : m₁ u = none := by
    simp only [d₁] at hd₁u
    split_ifs at hd₁u with heq
    · simp [heq] at hd₂u
    · exact hd₁u
  have hm₁v : m₁ v = none := by
    simp only [d₁] at hd₁v
    split_ifs at hd₁v with heq
    · simp [heq] at hd₂v
    · exact hd₁v
  exact ⟨u, v, p, hp_supp, hne, hm₁u, hm₁v, hpath_p,
    altWalk_of_symmDiff p false halt_p (by simpa using halt'_p)⟩

/-- **Berge's theorem** for partial-involution matchings: on any finite simple graph `G`, a
matching `m` (`G.IsMatchOn Finset.univ m`) attains the maximum matched vertex count
`G.maxMatchedOn Finset.univ` if and only if `G` contains no `m`-augmenting path. -/
theorem berge_theorem [Fintype V] {G : SimpleGraph V} {m : V → Option V}
    (hm : G.IsMatchOn Finset.univ m) :
    matchedOn Finset.univ m = G.maxMatchedOn Finset.univ ↔
      ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingWalk m p := by
  classical
  constructor
  · intro hmax ⟨u, v, p, haug⟩
    obtain ⟨hm', hgt, _⟩ :=
      matchedOn_augmentAlongWalk hm (fun _ _ ↦ Finset.mem_univ _) haug
    have hle := G.matchedOn_le_maxMatchedOn hm'
    omega
  · intro hno_aug
    apply le_antisymm (G.matchedOn_le_maxMatchedOn hm)
    obtain ⟨m', hm', hmax'⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    rw [← hmax']
    by_contra! hlt
    obtain ⟨u, v, p, _, haug⟩ := exists_augmentingWalk_of_lt hm hm' hlt
    exact hno_aug ⟨u, v, p, haug⟩

/-- **Berge's theorem** for subgraph matchings (`M.IsMatching`): a matching subgraph `M` of a
finite simple graph `G` is a maximum matching (`IsMaxMatching G M`) if and only if `G` contains
no `M`-augmenting path. -/
theorem berge_theorem_subgraph [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    IsMaxMatching G M ↔ ¬ ∃ (u v : V) (p : G.Walk u v), IsSubgraphAugmentingWalk M p := by
  cases nonempty_fintype V
  have hm := isMatchOn_matchOnOfSubgraph hM
  have hcard := matchedOn_matchOnOfSubgraph hM
  have hmax := maxMatchedOn_univ_eq_two_mul_matchingNumber G
  rw [isMaxMatching_iff]
  have heq : (M.IsMatching ∧ M.coe.edgeSet.ncard = G.matchingNumber) ↔
      matchedOn Finset.univ (matchOnOfSubgraph hM) = G.maxMatchedOn Finset.univ := by
    refine ⟨fun ⟨_, hc⟩ ↦ by omega, fun h ↦ ⟨hM, by omega⟩⟩
  rw [heq, berge_theorem hm]
  simp only [isSubgraphAugmentingWalk_iff_isAugmentingWalk hM]

private lemma even_length_of_isAltWalk_true_end_none {G : SimpleGraph V} {S : Finset V}
    {d : V → Option V} (hd : G.IsMatchOn S d) :
    ∀ (k : ℕ) {a b : V} (q : G.Walk a b),
      q.length = k → IsAltWalk d true q → d b = none → Even q.length := by
  have hd_symm := (isMatchOn_def G S d |>.mp hd).2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b q hlen hq hdb
    cases q with
    | nil => exact ⟨0, rfl⟩
    | @cons a w b hadj₁ rest =>
      cases rest with
      | nil =>
        have hdba : d b = some a := hd_symm a b hq.1
        rw [hdb] at hdba; cases hdba
      | @cons w y b hadj₂ r =>
        have hlen_r : r.length < k := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨t, ht⟩ := ih r.length hlen_r r rfl hq.2.2 hdb
        exact ⟨t + 1, by simp only [Walk.length_cons, ht]; omega⟩

private lemma isAltWalk_false_append_of_even {G : SimpleGraph V} {m : V → Option V} :
    ∀ (k : ℕ) {a b c : V} (q₁ : G.Walk a b) (q₂ : G.Walk b c),
      q₁.length = k → Even q₁.length → IsAltWalk m false q₁ → IsAltWalk m false q₂ →
      IsAltWalk m false (q₁.append q₂) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b c q₁ q₂ hlen heven h₁ h₂
    cases q₁ with
    | nil => simpa using h₂
    | @cons a w b hadj₁ rest =>
      cases rest with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at heven
        obtain ⟨t, ht⟩ := heven; omega
      | @cons w y b hadj₂ r =>
        have heven_r : Even r.length := by
          simp only [Walk.length_cons] at heven
          obtain ⟨t, ht⟩ := heven
          exact ⟨t - 1, by omega⟩
        have hlen_r : r.length < k := by simp only [Walk.length_cons] at hlen; omega
        simp only [Walk.cons_append]
        exact ⟨h₁.1, h₁.2.1, ih r.length hlen_r r q₂ rfl heven_r h₁.2.2 h₂⟩

private lemma isAltWalk_false_reverse_of_true_even {G : SimpleGraph V} {S : Finset V}
    {m : V → Option V} (hm : G.IsMatchOn S m) :
    ∀ (k : ℕ) {a b : V} (q : G.Walk a b),
      q.length = k → Even q.length → IsAltWalk m true q → IsAltWalk m false q.reverse := by
  have hm_symm := (isMatchOn_def G S m |>.mp hm).2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b q hlen heven hq
    cases q with
    | nil => simp
    | @cons a w b hadj₁ rest =>
      cases rest with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at heven
        obtain ⟨t, ht⟩ := heven; omega
      | @cons w y b hadj₂ r =>
        have heven_r : Even r.length := by
          simp only [Walk.length_cons] at heven
          obtain ⟨t, ht⟩ := heven
          exact ⟨t - 1, by omega⟩
        have hlen_r : r.length < k := by simp only [Walk.length_cons] at hlen; omega
        have hr_rev : IsAltWalk m false r.reverse := ih r.length hlen_r r rfl heven_r hq.2.2
        have hmwa : m w = some a := hm_symm a w hq.1
        have hmy_ne_w : m y ≠ some w := fun hmyw ↦ hq.2.1 (hm_symm y w hmyw)
        have htwo : IsAltWalk m false (.cons hadj₂.symm (.cons hadj₁.symm .nil)) :=
          ⟨hmy_ne_w, hmwa, trivial⟩
        have hrev_eq : (Walk.cons hadj₁ (Walk.cons hadj₂ r)).reverse =
            r.reverse.append (.cons hadj₂.symm (.cons hadj₁.symm .nil)) := by
          rw [Walk.reverse_cons, Walk.reverse_cons]
          exact (Walk.append_assoc _ _ _).symm
        rw [hrev_eq]
        exact isAltWalk_false_append_of_even r.reverse.length r.reverse _ rfl
          (by simpa using heven_r) hr_rev htwo

/-- **Even-length alternating-path characterization of `gallaiEdmondsD`**: for any maximum matching
`m` of a finite simple graph `G`, a vertex `v` belongs to `G.gallaiEdmondsD Finset.univ` (is
missed by some maximum matching of `G`) if and only if `v` is reachable from some `m`-exposed
vertex `u` (`m u = none`) via an even-length `m`-alternating simple path. -/
theorem mem_gallaiEdmondsD_iff_exists_even_altWalk [Fintype V] {G : SimpleGraph V}
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) (v : V) :
    v ∈ G.gallaiEdmondsD Finset.univ ↔
      ∃ (u : V) (p : G.Walk u v), m u = none ∧ p.IsPath ∧ IsAltWalk m false p ∧ Even p.length := by
  classical
  rw [G.mem_gallaiEdmondsD]
  constructor
  · rintro ⟨_, m', hm', hmax', hm'v⟩
    cases hmv : m v with
    | none => exact ⟨v, .nil, hmv, Walk.IsPath.nil, trivial, ⟨0, rfl⟩⟩
    | some w₀ =>
      let d₂ : V → Option V := fun x ↦ if m' x = m x then none else m' x
      let d₁ : V → Option V := fun x ↦ if m' x = m x then none else m x
      obtain ⟨hd₂, hd₁, hdisj⟩ := symmDiffMatchOn hm' hm
      have hd₁_d := isMatchOn_def G Finset.univ d₁ |>.mp hd₁
      have hd₂v : d₂ v = none := by simp [d₂, hm'v, hmv]
      have hd₁v_eq : d₁ v = some w₀ := by simp [d₁, hm'v, hmv]
      have hd₁v : (d₁ v).isSome := by simp [hd₁v_eq]
      let res := traceAltWalk hd₂ hd₁ (Fintype.card V + 1) v false
      obtain ⟨_, _, hpath, halt₂, halt₁, hlen, _, _⟩ :=
        traceAltWalk_props hd₂ hd₁ hdisj (Fintype.card V + 1) v v false ∅
          (Finset.mem_univ v) hd₂v hd₁v (Finset.mem_univ v) (Finset.notMem_empty _)
          (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
          (by simp) (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      have hlen_lt : res.2.length < Fintype.card V + 1 := by
        have hnodup : res.2.support.Nodup := hpath.support_nodup
        have hcard_le : res.2.support.length ≤ Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hnodup]
          simpa using Finset.card_le_univ res.2.support.toFinset
        rw [Walk.length_support] at hcard_le
        omega
      have hend_none : d₂ res.1 = none ∨ d₁ res.1 = none := hlen hlen_lt
      by_cases hd₂_end : d₂ res.1 = none
      · exfalso
        have hne : v ≠ res.1 := by
          have hwS : w₀ ∈ (Finset.univ : Finset V) := Finset.mem_univ w₀
          have hmw₀ : d₁ w₀ = some v := hd₁_d.2 v w₀ hd₁v_eq
          have hw_ne_v : w₀ ≠ v := (G.ne_of_adj (hd₁_d.1 v w₀ hd₁v_eq).2.2).symm
          have hprops_w := traceAltWalk_props hd₂ hd₁ hdisj (Fintype.card V) v w₀ true {v}
            (Finset.mem_univ v) hd₂v hd₁v hwS (by simp [hw_ne_v])
            (fun x hx ↦ by
              rcases Finset.mem_singleton.mp hx with rfl
              exact ⟨Or.inl rfl, by simp [hm'v, hmv], w₀, Finset.mem_insert_self w₀ _,
                by simp [hm'v, hmv]⟩)
            (by simp only [↓reduceIte]; exact ⟨v, Finset.mem_singleton_self v, hmw₀⟩)
            (fun x hx ↦ by
              rcases Finset.mem_singleton.mp hx with rfl
              refine ⟨fun a ha ↦ (by simp [hm'v, hmv] at ha), fun b hb ↦ ?_⟩
              simp only [hm'v, hmv, reduceCtorEq, ↓reduceIte, Option.some.injEq] at hb
              exact hb ▸ Finset.mem_insert_self w₀ _)
          have hstep : res = let ⟨z, rest⟩ := traceAltWalk hd₂ hd₁ (Fintype.card V) w₀ true
              ⟨z, .cons (hd₁_d.1 v w₀ hd₁v_eq).2.2 rest⟩ := by
            simpa [res, Finset.card_univ] using
              traceAltWalk_succ_false_some hd₂ hd₁ (Fintype.card V) v w₀ hd₁v_eq
          intro heq
          have hend_mem : (traceAltWalk hd₂ hd₁ (Fintype.card V) w₀ true).1 ∈
              (traceAltWalk hd₂ hd₁ (Fintype.card V) w₀ true).2.support :=
            Walk.end_mem_support _
          have hnot_v := hprops_w.2.1 _ hend_mem
          have hend_eq : res.1 = (traceAltWalk hd₂ hd₁ (Fintype.card V) w₀ true).1 := by
            rw [hstep]
          rw [← hend_eq, ← heq] at hnot_v
          exact hnot_v (Finset.mem_singleton_self v)
        obtain ⟨_, hd₁_end_some⟩ :=
          walk_end_isSome_of_alt hd₂ hd₁ res.2.length res.2 rfl hne hd₂_end halt₂
            (by simpa using halt₁)
        have hm'_end : m' res.1 = none := by
          simp only [d₂] at hd₂_end
          split_ifs at hd₂_end with heq
          · simp [heq] at hd₁_end_some
          · exact hd₂_end
        have halt_m' : IsAltWalk m' false res.2 :=
          altWalk_of_symmDiff res.2 false halt₂ (by simpa using halt₁)
        exact ((berge_theorem hm').mp hmax') ⟨v, res.1, res.2, hne, hm'v, hm'_end, hpath, halt_m'⟩
      · have hd₁_end : d₁ res.1 = none := hend_none.resolve_left hd₂_end
        have hm_end : m res.1 = none := by
          simp only [d₁] at hd₁_end
          split_ifs at hd₁_end with heq
          · exact False.elim (hd₂_end (by simp [d₂, heq]))
          · exact hd₁_end
        have heven : Even res.2.length :=
          even_length_of_isAltWalk_true_end_none hd₁ res.2.length res.2 rfl
            (by simpa using halt₁) hd₁_end
        have halt_m_true : IsAltWalk m true res.2 := by
          have hswap1 : (fun x ↦ if m' x = m x then none else m x) =
              fun x ↦ if m x = m' x then none else m x := by
            ext x; by_cases h : m' x = m x
            · simp [h]
            · have h' : m x ≠ m' x := Ne.symm h; simp [h, h']
          have hswap2 : (fun x ↦ if m' x = m x then none else m' x) =
              fun x ↦ if m x = m' x then none else m' x := by
            ext x; by_cases h : m' x = m x
            · simp [h]
            · have h' : m x ≠ m' x := Ne.symm h; simp [h, h']
          have h1 : IsAltWalk (fun x ↦ if m x = m' x then none else m x) true res.2 := by
            rw [← hswap1]; simpa using halt₁
          have h2 : IsAltWalk (fun x ↦ if m x = m' x then none else m' x) (!true) res.2 := by
            rw [← hswap2]; simpa using halt₂
          exact altWalk_of_symmDiff res.2 true h1 h2
        have halt_rev : IsAltWalk m false res.2.reverse :=
          isAltWalk_false_reverse_of_true_even hm res.2.length res.2 rfl heven halt_m_true
        exact ⟨res.1, res.2.reverse, hm_end, hpath.reverse, halt_rev, by simpa using heven⟩
  · rintro ⟨u, p, hmu, hp, halt, heven⟩
    obtain ⟨hm', hcard', hmv'⟩ :=
      augmentAlongWalk_even hm (fun _ _ ↦ Finset.mem_univ _) hmu hp halt heven
    exact ⟨Finset.mem_univ v, augmentAlongWalk m p, hm', hcard'.trans hmax, hmv'⟩

end BergeProof

end Papers.arxiv_2604_20138
