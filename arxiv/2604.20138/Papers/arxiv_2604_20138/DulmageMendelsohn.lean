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

public import Papers.arxiv_2604_20138.BergeAugmentingPath

/-!
# Dulmage–Mendelsohn Decomposition of Bipartite Graphs

This module formalizes the Dulmage–Mendelsohn (DM) vertex partition and structural lemmas in
Section 4 (`\label{sec:}`, Lemmas 3–5, `\label{lm:DM1}`–`\label{lm:DM3}`) of Ketan M. Patel,
*Graph-theoretic determination of massless modes in latticized theory-space models*
(`arXiv:2604.20138v2`), under standard Lean axioms:

1. **Even-reachable, odd-reachable, and unreachable vertices** (`IsEvenReachable`,
   `IsOddReachable`, `IsUnreachable`, `dmEven`, `dmOdd`, `dmUnreachable`): alternating-path
   reachability from exposed vertices with respect to a maximum matching `m`, together with
   left/right balanced-bipartite projections (`dmEvenL`, `dmEvenR`, `dmOddL`, `dmOddR`,
   `dmUnreachableL`, `dmUnreachableR`).
2. **Equivalence with the Gallai–Edmonds decomposition on bipartite graphs**
   (`gallaiEdmondsD_indep_of_isBipartite`, `dmEven_eq_gallaiEdmondsD`,
   `dmOdd_eq_gallaiEdmondsA`, `dmUnreachable_eq_gallaiEdmondsU`): proves
   `dmEven m = G.gallaiEdmondsD Finset.univ`, `dmOdd m = G.gallaiEdmondsA Finset.univ`, and
   `dmUnreachable m = Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ G.gallaiEdmondsA Finset.univ)`.
3. **Lemmas 3, 4, and 5** (`dm_partition_disjoint_and_indep`, `dm_no_edge_even_even_or_unreachable`,
   `dm_matching_structure`, `dm_matchingNumber_formula`): pairwise disjointness and
   matching-independence of `ℰ, 𝒪, 𝒰`; absence of edges between `ℰ` and `ℰ ∪ 𝒰`; bijective
   matching between `𝒪` and `ℰ` and within `𝒰`; and `2 * ν(G) = 2 * |𝒪| + |𝒰|` with `|𝒰|` even.

## Main declarations

- `IsEvenReachable`, `IsOddReachable`, `IsUnreachable`, `dmEven`, `dmOdd`, `dmUnreachable`,
  `dmEvenL`, `dmEvenR`, `dmOddL`, `dmOddR`, `dmUnreachableL`, `dmUnreachableR`: Dulmage–Mendelsohn
  partition sets.
- `gallaiEdmondsD_indep_of_isBipartite`, `dmEven_eq_gallaiEdmondsD`, `dmOdd_eq_gallaiEdmondsA`,
  `dmUnreachable_eq_gallaiEdmondsU`: equivalence between alternating-path reachability and
  Gallai–Edmonds sets on bipartite graphs.
- `dm_partition_disjoint_and_indep`: Lemma 3 (`\label{lm:DM1}`).
- `dm_no_edge_even_even_or_unreachable`: Lemma 4 (`\label{lm:DM2}`).
- `dm_matching_structure`, `dm_matchingNumber_formula`: Lemma 5 (`\label{lm:DM3}`) and
  `ν(G) = |𝒪| + |𝒰| / 2`.

## Source correspondence

Corresponds to `matching_v2.tex`, Section 4 (`\label{lm:DM1}`–
`\label{lm:DM3}`), formalized under standard Lean axioms:
- `\label{lm:DM1}`: `dm_partition_disjoint_and_indep`.
- `\label{lm:DM2}`: `dm_no_edge_even_even_or_unreachable`.
- `\label{lm:DM3}`: `dm_matching_structure`, `dm_matchingNumber_formula`.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset SimpleGraph

section DulmageMendelsohnSets

variable {V : Type*}

/-- A vertex `v : V` is **even-reachable** with respect to a matching `m : V → Option V` if there
exists an `m`-exposed vertex `u` (`m u = none`) and an `m`-alternating simple path
`p : G.Walk u v` of even length starting with an unmatched edge. -/
def IsEvenReachable {G : SimpleGraph V} (m : V → Option V) (v : V) : Prop :=
  ∃ (u : V) (p : G.Walk u v), m u = none ∧ p.IsPath ∧ IsAltWalk m false p ∧ Even p.length

@[simp]
lemma isEvenReachable_iff {G : SimpleGraph V} {m : V → Option V} {v : V} :
    IsEvenReachable (G := G) m v ↔
      ∃ (u : V) (p : G.Walk u v), m u = none ∧ p.IsPath ∧ IsAltWalk m false p ∧ Even p.length :=
  Iff.rfl

/-- A vertex `v : V` is **odd-reachable** with respect to a matching `m : V → Option V` if there
exists an `m`-exposed vertex `u` (`m u = none`) and an `m`-alternating simple path
`p : G.Walk u v` of odd length starting with an unmatched edge. -/
def IsOddReachable {G : SimpleGraph V} (m : V → Option V) (v : V) : Prop :=
  ∃ (u : V) (p : G.Walk u v), m u = none ∧ p.IsPath ∧ IsAltWalk m false p ∧ Odd p.length

@[simp]
lemma isOddReachable_iff {G : SimpleGraph V} {m : V → Option V} {v : V} :
    IsOddReachable (G := G) m v ↔
      ∃ (u : V) (p : G.Walk u v), m u = none ∧ p.IsPath ∧ IsAltWalk m false p ∧ Odd p.length :=
  Iff.rfl

/-- A vertex `v : V` is **unreachable** with respect to `m` if it is neither even-reachable nor
odd-reachable from any `m`-exposed vertex. -/
def IsUnreachable {G : SimpleGraph V} (m : V → Option V) (v : V) : Prop :=
  ¬ IsEvenReachable (G := G) m v ∧ ¬ IsOddReachable (G := G) m v

@[simp]
lemma isUnreachable_iff {G : SimpleGraph V} {m : V → Option V} {v : V} :
    IsUnreachable (G := G) m v ↔
      ¬ IsEvenReachable (G := G) m v ∧ ¬ IsOddReachable (G := G) m v :=
  Iff.rfl

/-- Finite set `ℰ` of even-reachable vertices with respect to `m`. -/
noncomputable def dmEven [Fintype V] {G : SimpleGraph V} (m : V → Option V) : Finset V := by
  classical exact Finset.univ.filter (IsEvenReachable (G := G) m)

/-- Finite set `𝒪` of odd-reachable vertices with respect to `m`. -/
noncomputable def dmOdd [Fintype V] {G : SimpleGraph V} (m : V → Option V) : Finset V := by
  classical exact Finset.univ.filter (IsOddReachable (G := G) m)

/-- Finite set `𝒰` of unreachable vertices with respect to `m`. -/
noncomputable def dmUnreachable [Fintype V] {G : SimpleGraph V} (m : V → Option V) : Finset V := by
  classical exact Finset.univ.filter (IsUnreachable (G := G) m)

@[simp]
lemma mem_dmEven [Fintype V] {G : SimpleGraph V} {m : V → Option V} {v : V} :
    v ∈ dmEven (G := G) m ↔ IsEvenReachable (G := G) m v := by
  classical simp [dmEven]

@[simp]
lemma mem_dmOdd [Fintype V] {G : SimpleGraph V} {m : V → Option V} {v : V} :
    v ∈ dmOdd (G := G) m ↔ IsOddReachable (G := G) m v := by
  classical simp [dmOdd]

@[simp]
lemma mem_dmUnreachable [Fintype V] {G : SimpleGraph V} {m : V → Option V} {v : V} :
    v ∈ dmUnreachable (G := G) m ↔ IsUnreachable (G := G) m v := by
  classical simp [dmUnreachable]

/-- Every `m`-exposed vertex (`m u = none`) is even-reachable (via the trivial length-0 walk). -/
lemma isEvenReachable_of_none {G : SimpleGraph V} {m : V → Option V} {u : V} (hu : m u = none) :
    IsEvenReachable (G := G) m u :=
  ⟨u, .nil, hu, Walk.IsPath.nil, trivial, ⟨0, rfl⟩⟩

section BalancedParts

variable {ι : Type*} [Fintype ι]

/-- Left even-reachable vertices `ℰ_L = {i : ι | Sum.inl i ∈ ℰ}`. -/
noncomputable def dmEvenL {G : SimpleGraph (ι ⊕ ι)} (m : ι ⊕ ι → Option (ι ⊕ ι)) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ IsEvenReachable (G := G) m (Sum.inl i)

/-- Right even-reachable vertices `ℰ_R = {j : ι | Sum.inr j ∈ ℰ}`. -/
noncomputable def dmEvenR {G : SimpleGraph (ι ⊕ ι)} (m : ι ⊕ ι → Option (ι ⊕ ι)) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ IsEvenReachable (G := G) m (Sum.inr j)

/-- Left odd-reachable vertices `𝒪_L = {i : ι | Sum.inl i ∈ 𝒪}`. -/
noncomputable def dmOddL {G : SimpleGraph (ι ⊕ ι)} (m : ι ⊕ ι → Option (ι ⊕ ι)) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ IsOddReachable (G := G) m (Sum.inl i)

/-- Right odd-reachable vertices `𝒪_R = {j : ι | Sum.inr j ∈ 𝒪}`. -/
noncomputable def dmOddR {G : SimpleGraph (ι ⊕ ι)} (m : ι ⊕ ι → Option (ι ⊕ ι)) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ IsOddReachable (G := G) m (Sum.inr j)

/-- Left unreachable vertices `𝒰_L = {i : ι | Sum.inl i ∈ 𝒰}`. -/
noncomputable def dmUnreachableL {G : SimpleGraph (ι ⊕ ι)} (m : ι ⊕ ι → Option (ι ⊕ ι)) :
    Finset ι := by
  classical exact Finset.univ.filter fun i ↦ IsUnreachable (G := G) m (Sum.inl i)

/-- Right unreachable vertices `𝒰_R = {j : ι | Sum.inr j ∈ 𝒰}`. -/
noncomputable def dmUnreachableR {G : SimpleGraph (ι ⊕ ι)} (m : ι ⊕ ι → Option (ι ⊕ ι)) :
    Finset ι := by
  classical exact Finset.univ.filter fun j ↦ IsUnreachable (G := G) m (Sum.inr j)

@[simp]
lemma mem_dmEvenL {G : SimpleGraph (ι ⊕ ι)} {m : ι ⊕ ι → Option (ι ⊕ ι)} {i : ι} :
    i ∈ dmEvenL (G := G) m ↔ IsEvenReachable (G := G) m (Sum.inl i) := by
  classical simp [dmEvenL]

@[simp]
lemma mem_dmEvenR {G : SimpleGraph (ι ⊕ ι)} {m : ι ⊕ ι → Option (ι ⊕ ι)} {j : ι} :
    j ∈ dmEvenR (G := G) m ↔ IsEvenReachable (G := G) m (Sum.inr j) := by
  classical simp [dmEvenR]

@[simp]
lemma mem_dmOddL {G : SimpleGraph (ι ⊕ ι)} {m : ι ⊕ ι → Option (ι ⊕ ι)} {i : ι} :
    i ∈ dmOddL (G := G) m ↔ IsOddReachable (G := G) m (Sum.inl i) := by
  classical simp [dmOddL]

@[simp]
lemma mem_dmOddR {G : SimpleGraph (ι ⊕ ι)} {m : ι ⊕ ι → Option (ι ⊕ ι)} {j : ι} :
    j ∈ dmOddR (G := G) m ↔ IsOddReachable (G := G) m (Sum.inr j) := by
  classical simp [dmOddR]

@[simp]
lemma mem_dmUnreachableL {G : SimpleGraph (ι ⊕ ι)} {m : ι ⊕ ι → Option (ι ⊕ ι)} {i : ι} :
    i ∈ dmUnreachableL (G := G) m ↔ IsUnreachable (G := G) m (Sum.inl i) := by
  classical simp [dmUnreachableL]

@[simp]
lemma mem_dmUnreachableR {G : SimpleGraph (ι ⊕ ι)} {m : ι ⊕ ι → Option (ι ⊕ ι)} {j : ι} :
    j ∈ dmUnreachableR (G := G) m ↔ IsUnreachable (G := G) m (Sum.inr j) := by
  classical simp [dmUnreachableR]

end BalancedParts

end DulmageMendelsohnSets

section BipartiteGallaiEdmonds

variable {V : Type*}

private lemma color_eq_of_walk_even {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) :
    ∀ {a b : V} (w : G.Walk a b), (Even w.length ↔ c a = c b) := by
  intro a b w
  induction w with
  | nil => simp
  | @cons a d b hadj rest ih =>
    have hcd : c a ≠ c d := hc hadj
    rw [Walk.length_cons, Nat.even_add_one, ih]
    cases hca : c a <;> cases hcd' : c d <;> cases hcb : c b <;> simp_all

private lemma isAltWalk_concat_false {G : SimpleGraph V} {m : V → Option V} :
    ∀ (k : ℕ) {a b c : V} (q : G.Walk a b) (hadj : G.Adj b c),
      q.length = k → IsAltWalk m false q → Even q.length → m b ≠ some c →
      IsAltWalk m false (q.concat hadj) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b c q hadj hlen hq heven hmb
    cases q with
    | nil =>
      change IsAltWalk m false (.cons hadj .nil)
      exact ⟨hmb, trivial⟩
    | @cons a d b hadj₁ rest =>
      cases rest with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at heven
        obtain ⟨t, ht⟩ := heven; omega
      | @cons d e b hadj₂ rest₂ =>
        have hlen₂ : rest₂.length < k := by simp only [Walk.length_cons] at hlen; omega
        have heven₂ : Even rest₂.length := by
          simp only [Walk.length_cons] at heven
          obtain ⟨t, ht⟩ := heven; exact ⟨t - 1, by omega⟩
        simp only [Walk.concat_cons, isAltWalk_false_cons, isAltWalk_true_cons]
        exact ⟨hq.1, hq.2.1, ih rest₂.length hlen₂ rest₂ hadj rfl hq.2.2 heven₂ hmb⟩

private lemma last_matched_of_isAltWalk {G : SimpleGraph V} {S : Finset V} {m : V → Option V}
    (hm : G.IsMatchOn S m) :
    ∀ (k : ℕ) {a b : V} (q : G.Walk a b) (fl : Bool),
      q.length = k → IsAltWalk m fl q → 0 < q.length → Even q.length = (fl == false) →
      ∃ w ∈ q.support, m b = some w := by
  have hm_symm := (isMatchOn_def G S m |>.mp hm).2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b q fl hlen hq hpos hpar
    cases q with
    | nil => simp at hpos
    | @cons a d b hadj₁ rest =>
      cases rest with
      | nil =>
        cases fl with
        | false =>
          exfalso
          simp only [Walk.length_cons, Walk.length_nil, zero_add, beq_self_eq_true, eq_iff_iff,
            iff_true] at hpar
          obtain ⟨t, ht⟩ := hpar; omega
        | true => exact ⟨a, by simp [Walk.support_cons], hm_symm a b hq.1⟩
      | @cons d e b hadj₂ rest₂ =>
        have hlen' : (Walk.cons hadj₂ rest₂).length < k := by
          simp only [Walk.length_cons] at hlen ⊢; omega
        have hpos' : 0 < (Walk.cons hadj₂ rest₂).length := by simp
        have hpar' : Even (Walk.cons hadj₂ rest₂).length = ((!fl) == false) := by
          cases fl <;> simpa [Walk.length_cons, Nat.even_add_one] using hpar
        obtain ⟨w, hw, hmw⟩ :=
          ih _ hlen' (.cons hadj₂ rest₂) (!fl) rfl (by cases fl <;> exact hq.2) hpos' hpar'
        exact ⟨w, List.mem_cons_of_mem _ hw, hmw⟩

private lemma isAltWalk_takeUntil [DecidableEq V] {G : SimpleGraph V} {m : V → Option V}
    {a b : V} (q : G.Walk a b) (v : V) (hv : v ∈ q.support) (fl : Bool) :
    IsAltWalk m fl q → IsAltWalk m fl (q.takeUntil v hv) := by
  intro hq
  induction q generalizing fl with
  | nil =>
    obtain rfl : v = _ := by simpa using hv
    simp only [Walk.takeUntil]; cases fl <;> trivial
  | @cons a d b hadj rest ih =>
    by_cases hva : a = v
    · subst a; simp only [Walk.takeUntil, ↓reduceDIte]; cases fl <;> trivial
    · simp only [Walk.takeUntil, hva, ↓reduceDIte]
      have hv_rest : v ∈ rest.support := by
        have := hv; simp only [Walk.support_cons, List.mem_cons] at this
        exact this.resolve_left (Ne.symm hva)
      cases fl with
      | false => exact ⟨hq.1, ih hv_rest true hq.2⟩
      | true => exact ⟨hq.1, ih hv_rest false hq.2⟩

private lemma not_mem_altWalk_of_none {G : SimpleGraph V} {S : Finset V} {m : V → Option V}
    (hm : G.IsMatchOn S m) :
    ∀ (k : ℕ) {a b : V} (q : G.Walk a b) (fl : Bool) {v : V},
      q.length = k → m v = none → IsAltWalk m fl q → Even q.length → v ∈ q.support →
      (fl = false ∧ v = a) ∨ (fl = true ∧ v = b) := by
  have hm_symm := (isMatchOn_def G S m |>.mp hm).2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b q fl v hlen hmv hq heven hv
    cases q with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hv
      cases fl <;> simp [hv]
    | @cons a d b' hadj₁ rest =>
      simp only [Walk.support_cons, List.mem_cons] at hv
      cases fl with
      | false =>
        rcases hv with rfl | hv_rest
        · exact Or.inl ⟨rfl, rfl⟩
        · exfalso
          cases rest with
          | nil =>
            simp only [Walk.length_cons, Walk.length_nil] at heven
            obtain ⟨t, ht⟩ := heven; omega
          | @cons d e b' hadj₂ rest₂ =>
            have hde : m d = some e := hq.2.1
            have hed : m e = some d := hm_symm d e hde
            simp only [Walk.support_cons, List.mem_cons] at hv_rest
            rcases hv_rest with hvd | hv_r2
            · rw [← hvd, hmv] at hde; cases hde
            · by_cases hve : v = e
              · rw [← hve, hmv] at hed; cases hed
              · have hlen₂ : rest₂.length < k := by simp only [Walk.length_cons] at hlen; omega
                have heven₂ : Even rest₂.length := by
                  simp only [Walk.length_cons] at heven
                  obtain ⟨t, ht⟩ := heven; exact ⟨t - 1, by omega⟩
                rcases ih rest₂.length hlen₂ rest₂ false rfl hmv hq.2.2 heven₂ hv_r2 with
                  ⟨_, rfl⟩ | ⟨hfl, _⟩
                · rw [hmv] at hed; cases hed
                · simp at hfl
      | true =>
        have had : m a = some d := hq.1
        have hda : m d = some a := hm_symm a d had
        rcases hv with rfl | hv_rest
        · rw [hmv] at had; cases had
        · cases rest with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hv_rest
            exact Or.inr ⟨rfl, hv_rest⟩
          | @cons d e b' hadj₂ rest₂ =>
            simp only [Walk.support_cons, List.mem_cons] at hv_rest
            rcases hv_rest with hvd | hv_r2
            · rw [← hvd, hmv] at hda; cases hda
            · have hlen₂ : rest₂.length < k := by simp only [Walk.length_cons] at hlen; omega
              have heven₂ : Even rest₂.length := by
                simp only [Walk.length_cons] at heven
                obtain ⟨t, ht⟩ := heven; exact ⟨t - 1, by omega⟩
              have hq₂ : IsAltWalk m true rest₂ := hq.2.2
              rcases ih rest₂.length hlen₂ rest₂ true rfl hmv hq₂ heven₂ hv_r2 with
                ⟨hfl, _⟩ | ⟨_, rfl⟩
              · simp at hfl
              · exact Or.inr ⟨rfl, rfl⟩

private lemma split_penultimate_support {G : SimpleGraph V} {m : V → Option V} :
    ∀ {a b : V} (p : G.Walk a b) (fl : Bool),
      0 < p.length → p.IsPath → IsAltWalk m fl p → Even p.length = (fl == true) →
      ∃ (w : V) (q : G.Walk a w),
        q.IsPath ∧ IsAltWalk m fl q ∧ Even q.length = (fl == false) ∧
        (∀ z ∈ q.support, z ∈ p.support) ∧ G.Adj w b := by
  intro a b p fl hpos hp halt hpar
  induction p generalizing fl with
  | nil => simp at hpos
  | @cons a d b hadj₁ rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, .nil, Walk.IsPath.nil, ?_, ?_, fun z hz ↦ ?_, hadj₁⟩
      · cases fl <;> simp
      · cases fl <;> simp_all [Walk.length_cons]
      · simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact Walk.start_mem_support _
    | @cons d e b hadj₂ rest₂ =>
      have hpos' : 0 < (Walk.cons hadj₂ rest₂).length := by simp
      have hpar' : Even (Walk.cons hadj₂ rest₂).length = ((!fl) == true) := by
        cases fl <;> simpa [Walk.length_cons, Nat.even_add_one] using hpar
      have halt' : IsAltWalk m (!fl) (.cons hadj₂ rest₂) := by
        cases fl <;> exact halt.2
      obtain ⟨w, q, hq_path, hq_alt, hq_par, hq_supp, hwb⟩ :=
        ih (!fl) hpos' hp.of_cons halt' hpar'
      refine ⟨w, .cons hadj₁ q, ?_, ?_, ?_, fun z hz ↦ ?_, hwb⟩
      · rw [Walk.cons_isPath_iff]
        refine ⟨hq_path, fun ha_mem ↦ ?_⟩
        exact (List.nodup_cons.mp hp.support_nodup).1 (hq_supp a ha_mem)
      · cases fl <;> exact ⟨halt.1, hq_alt⟩
      · cases fl <;> simpa [Walk.length_cons, Nat.even_add_one] using hq_par
      · rw [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hq_supp z hz')

/-- On a bipartite finite graph `G` with maximum matching `m`, no edge joins two vertices of
`G.gallaiEdmondsD Finset.univ`. -/
theorem gallaiEdmondsD_indep_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u v : V}
    (hu : u ∈ G.gallaiEdmondsD Finset.univ) (hv : v ∈ G.gallaiEdmondsD Finset.univ) :
    ¬ G.Adj u v := by
  classical
  intro hadj
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  obtain ⟨u₁, p, hmu₁, hp, halt_p, heven_p⟩ :=
    (mem_gallaiEdmondsD_iff_exists_even_altWalk hm hmax u).mp hu
  obtain ⟨hm', hmax', hm'u⟩ :=
    augmentAlongWalk_even hm (fun _ _ ↦ Finset.mem_univ _) hmu₁ hp halt_p heven_p
  let m' := augmentAlongWalk m p
  have hmax_m' : matchedOn Finset.univ m' = G.maxMatchedOn Finset.univ := hmax'.trans hmax
  obtain ⟨u₀, q, hm'u₀, hq, halt_q, heven_q⟩ :=
    (mem_gallaiEdmondsD_iff_exists_even_altWalk hm' hmax_m' v).mp hv
  by_cases huq : u ∈ q.support
  · rcases not_mem_altWalk_of_none hm' q.length q false rfl hm'u halt_q heven_q huq with
      ⟨_, hu_u₀⟩ | ⟨hfl, _⟩
    · subst hu_u₀
      obtain ⟨c, hc⟩ := hbip
      let cb : V → Bool := fun x ↦ decide (c x = 0)
      have hcb : ∀ ⦃x y : V⦄, G.Adj x y → cb x ≠ cb y := by
        intro x y hxy
        have hne : c x ≠ c y := hc hxy
        dsimp only [cb]
        have hx := (c x).isLt
        have hy := (c y).isLt
        have hval : (c x).val ≠ (c y).val := fun h ↦ hne (Fin.ext h)
        by_cases hx0 : c x = 0 <;> by_cases hy0 : c y = 0
        · exact False.elim (hne (hx0.trans hy0.symm))
        · simp [hx0, hy0]
        · simp [hx0, hy0]
        · exfalso
          have hx1 : (c x).val = 1 := by
            have : (c x).val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
            omega
          have hy1 : (c y).val = 1 := by
            have : (c y).val ≠ 0 := fun h ↦ hy0 (Fin.ext h)
            omega
          exact hval (hx1.trans hy1.symm)
      have hceq : cb u = cb v := (color_eq_of_walk_even hcb q).mp heven_q
      exact hcb hadj hceq
    · simp at hfl
  · have hne : u₀ ≠ u := fun h ↦ huq (h ▸ Walk.start_mem_support q)
    have hm'v_ne : m' v ≠ some u := fun h ↦ by
      have := (isMatchOn_def G Finset.univ m' |>.mp hm').2 v u h
      change augmentAlongWalk m p u = some v at this
      rw [hm'u] at this; cases this
    have halt_cat : IsAltWalk m' false (q.concat hadj.symm) :=
      isAltWalk_concat_false q.length q hadj.symm rfl halt_q heven_q hm'v_ne
    have hpath_cat : (q.concat hadj.symm).IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_concat, List.nodup_append]
      refine ⟨hq.support_nodup, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      rintro rfl
      exact huq hx
    exact ((berge_theorem hm').mp hmax_m')
      ⟨u₀, u, q.concat hadj.symm, hne, hm'u₀, hm'u, hpath_cat, halt_cat⟩

/-- **Characterization of `dmEven`**: for any maximum matching `m` of a finite simple graph `G`,
`dmEven m = G.gallaiEdmondsD Finset.univ`. -/
theorem dmEven_eq_gallaiEdmondsD [Fintype V] {G : SimpleGraph V}
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    dmEven (G := G) m = G.gallaiEdmondsD Finset.univ := by
  ext v
  simp only [mem_dmEven, isEvenReachable_iff, mem_gallaiEdmondsD_iff_exists_even_altWalk hm hmax]

private lemma isOddReachable_of_adj_even [Fintype V] {G : SimpleGraph V}
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    {u v : V} (hu : IsEvenReachable (G := G) m u) (hv_not : ¬ IsEvenReachable (G := G) m v)
    (hadj : G.Adj u v) :
    IsOddReachable (G := G) m v := by
  classical
  obtain ⟨u₀, p, hmu₀, hp, halt_p, heven_p⟩ := hu
  by_cases hvp : v ∈ p.support
  · let hpre := p.takeUntil v hvp
    have hpre_path : hpre.IsPath := hp.takeUntil hvp
    have hpre_alt : IsAltWalk m false hpre := isAltWalk_takeUntil p v hvp false halt_p
    rcases Nat.even_or_odd hpre.length with hev | hodd
    · exact False.elim (hv_not ⟨u₀, hpre, hmu₀, hpre_path, hpre_alt, hev⟩)
    · exact ⟨u₀, hpre, hmu₀, hpre_path, hpre_alt, hodd⟩
  · have hmv_not : m u ≠ some v := by
      intro hmuv
      cases hlen : p.length with
      | zero =>
        obtain ⟨rfl⟩ : u₀ = u := by
          cases p with
          | nil => rfl
          | cons _ _ => simp at hlen
        rw [hmu₀] at hmuv; cases hmuv
      | succ k =>
        obtain ⟨w, hw, hmw⟩ :=
          last_matched_of_isAltWalk hm p.length p false rfl halt_p (by omega)
            (by simpa using heven_p)
        rw [hmuv] at hmw
        exact hvp (Option.some.inj hmw ▸ hw)
    have halt_cat : IsAltWalk m false (p.concat hadj) :=
      isAltWalk_concat_false p.length p hadj rfl halt_p heven_p hmv_not
    have hpath_cat : (p.concat hadj).IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_concat, List.nodup_append]
      refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      rintro rfl
      exact hvp hx
    have hodd_cat : Odd (p.concat hadj).length := by
      rw [Walk.length_concat]
      obtain ⟨t, ht⟩ := heven_p
      exact ⟨t, by omega⟩
    exact ⟨u₀, p.concat hadj, hmu₀, hpath_cat, halt_cat, hodd_cat⟩

/-- **Characterization of `dmOdd` on bipartite graphs**: for any maximum matching `m` of a finite
bipartite graph `G`, `dmOdd m = G.gallaiEdmondsA Finset.univ`. -/
theorem dmOdd_eq_gallaiEdmondsA [Fintype V] {G : SimpleGraph V} (hbip : G.IsBipartite)
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    dmOdd (G := G) m = G.gallaiEdmondsA Finset.univ := by
  classical
  ext v
  rw [mem_dmOdd, G.mem_gallaiEdmondsA]
  constructor
  · rintro ⟨u₀, p, hmu₀, hp, halt_p, hodd_p⟩
    obtain ⟨w, q, hq_path, hq_alt, hq_par, _, hwb⟩ :=
      split_penultimate_support p false (by obtain ⟨t, ht⟩ := hodd_p; omega) hp halt_p
        (by simpa [Nat.not_even_iff_odd] using hodd_p)
    have hw_even : IsEvenReachable (G := G) m w :=
      ⟨u₀, q, hmu₀, hq_path, hq_alt, by simpa using hq_par⟩
    have hwD : w ∈ G.gallaiEdmondsD Finset.univ := by
      rw [← dmEven_eq_gallaiEdmondsD hm hmax, mem_dmEven]
      exact hw_even
    have hvD : v ∉ G.gallaiEdmondsD Finset.univ := fun hvD ↦
      gallaiEdmondsD_indep_of_isBipartite hbip hwD hvD hwb
    exact ⟨Finset.mem_univ v, hvD, w, hwD, hwb⟩
  · rintro ⟨_, hvD, u, huD, hadj⟩
    have hu_even : IsEvenReachable (G := G) m u := by
      rw [← mem_dmEven, dmEven_eq_gallaiEdmondsD hm hmax]
      exact huD
    have hv_not_even : ¬ IsEvenReachable (G := G) m v := fun hv_even ↦
      hvD (by rw [← dmEven_eq_gallaiEdmondsD hm hmax, mem_dmEven]; exact hv_even)
    exact isOddReachable_of_adj_even hm hu_even hv_not_even hadj

/-- **Characterization of `dmUnreachable` on bipartite graphs**: for any maximum matching `m` of a
finite bipartite graph `G`, `dmUnreachable m = Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪
G.gallaiEdmondsA Finset.univ)`. -/
theorem dmUnreachable_eq_gallaiEdmondsU [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    dmUnreachable (G := G) m =
      Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ G.gallaiEdmondsA Finset.univ) := by
  ext v
  simp only [mem_dmUnreachable, isUnreachable_iff, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_union, true_and, not_or]
  rw [← mem_dmEven, dmEven_eq_gallaiEdmondsD hm hmax,
    ← mem_dmOdd, dmOdd_eq_gallaiEdmondsA hbip hm hmax]

end BipartiteGallaiEdmonds

section DulmageMendelsohnLemmas

variable {V : Type*}

/-- **Lemma 3** (`\label{lm:DM1}`): On a finite bipartite graph `G`, the sets `ℰ = dmEven m`,
`𝒪 = dmOdd m`, and `𝒰 = dmUnreachable m` are pairwise disjoint, cover `Finset.univ`, and are
independent of the choice of maximum matching `m`. -/
theorem dm_partition_disjoint_and_indep [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    Disjoint (dmEven (G := G) m) (dmOdd (G := G) m) ∧
      Disjoint (dmOdd (G := G) m) (dmUnreachable (G := G) m) ∧
      Disjoint (dmUnreachable (G := G) m) (dmEven (G := G) m) ∧
      dmEven (G := G) m ∪ dmOdd (G := G) m ∪ dmUnreachable (G := G) m = Finset.univ ∧
      (∀ {m' : V → Option V}, G.IsMatchOn Finset.univ m' →
        matchedOn Finset.univ m' = G.maxMatchedOn Finset.univ →
        dmEven (G := G) m' = dmEven (G := G) m ∧
          dmOdd (G := G) m' = dmOdd (G := G) m ∧
          dmUnreachable (G := G) m' = dmUnreachable (G := G) m) := by
  rw [dmEven_eq_gallaiEdmondsD hm hmax, dmOdd_eq_gallaiEdmondsA hbip hm hmax,
    dmUnreachable_eq_gallaiEdmondsU hbip hm hmax]
  refine ⟨G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxU
    simp only [Finset.mem_sdiff, Finset.mem_union] at hxU
    exact hxU.2 (Or.inr hxA)
  · rw [Finset.disjoint_left]
    intro x hxU hxD
    simp only [Finset.mem_sdiff, Finset.mem_union] at hxU
    exact hxU.2 (Or.inl hxD)
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  · intro m' hm' hmax'
    rw [dmEven_eq_gallaiEdmondsD hm' hmax', dmOdd_eq_gallaiEdmondsA hbip hm' hmax',
      dmUnreachable_eq_gallaiEdmondsU hbip hm' hmax']
    exact ⟨rfl, rfl, rfl⟩

/-- **Lemma 4** (`\label{lm:DM2}`): On a finite bipartite graph `G` with maximum matching `m`,
no edge in `G` is incident to a vertex in `ℰ = dmEven m` and a vertex in `ℰ ∪ 𝒰`. -/
theorem dm_no_edge_even_even_or_unreachable [Fintype V] {G : SimpleGraph V} (hbip : G.IsBipartite)
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
    {u v : V} (hu : u ∈ dmEven (G := G) m)
    (hv : v ∈ dmEven (G := G) m ∨ v ∈ dmUnreachable (G := G) m) :
    ¬ G.Adj u v := by
  classical
  rw [dmEven_eq_gallaiEdmondsD hm hmax] at hu
  intro hadj
  rcases hv with hvD | hvU
  · rw [dmEven_eq_gallaiEdmondsD hm hmax] at hvD
    exact gallaiEdmondsD_indep_of_isBipartite hbip hu hvD hadj
  · rw [dmUnreachable_eq_gallaiEdmondsU hbip hm hmax] at hvU
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hvU
    exact hvU.2 (G.mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ v, hvU.1, u, hu, hadj⟩)

/-- **Lemma 5 (matching structure)** (`\label{lm:DM3}`): On a finite bipartite graph `G`, in any
maximum matching `m`:
1. every vertex in `𝒪` is matched with a vertex in `ℰ`;
2. every vertex in `𝒰` is matched with another vertex in `𝒰`. -/
theorem dm_matching_structure [Fintype V] {G : SimpleGraph V} (hbip : G.IsBipartite)
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    (∀ o ∈ dmOdd (G := G) m, ∃ e ∈ dmEven (G := G) m, m o = some e) ∧
      (∀ u ∈ dmUnreachable (G := G) m, ∃ u' ∈ dmUnreachable (G := G) m, m u = some u') := by
  classical
  have hm_d := (isMatchOn_def G Finset.univ m |>.mp hm).1
  have hm_symm := (isMatchOn_def G Finset.univ m |>.mp hm).2
  obtain ⟨hA_part, _⟩ := G.gallai_edmonds_tightness hm hmax
  have hO_eq : dmOdd (G := G) m = G.gallaiEdmondsA Finset.univ :=
    dmOdd_eq_gallaiEdmondsA hbip hm hmax
  have hE_eq : dmEven (G := G) m = G.gallaiEdmondsD Finset.univ :=
    dmEven_eq_gallaiEdmondsD hm hmax
  have hU_eq : dmUnreachable (G := G) m =
      Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ G.gallaiEdmondsA Finset.univ) :=
    dmUnreachable_eq_gallaiEdmondsU hbip hm hmax
  refine ⟨fun o ho ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hO_eq] at ho
    rw [hE_eq]
    exact hA_part o ho
  · rw [hU_eq] at hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hu
    have hmu_some : ∃ u', m u = some u' := by
      cases hmu : m u with
      | some u' => exact ⟨u', rfl⟩
      | none =>
        exfalso
        exact hu.1 (by rw [← hE_eq, mem_dmEven]; exact isEvenReachable_of_none hmu)
    obtain ⟨u', hmu'⟩ := hmu_some
    have hadj : G.Adj u u' := (hm_d u u' hmu').2.2
    have hu'D : u' ∉ G.gallaiEdmondsD Finset.univ := fun hu'D ↦
      hu.2 (G.mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ u, hu.1, u', hu'D, hadj.symm⟩)
    have hu'A : u' ∉ G.gallaiEdmondsA Finset.univ := fun hu'A ↦ by
      obtain ⟨e, heD, hmu'e⟩ := hA_part u' hu'A
      have hmu'u : m u' = some u := hm_symm u u' hmu'
      have hue : u = e := Option.some.inj (hmu'u.symm.trans hmu'e)
      exact hu.1 (hue ▸ heD)
    refine ⟨u', ?_, hmu'⟩
    rw [hU_eq]
    simp [hu'D, hu'A]

/-- **Cardinal formula for the matching number** (`\label{lm:DM3}`): on any finite bipartite graph
`G` with maximum matching `m`, `2 * G.matchingNumber = 2 * (dmOdd m).card + (dmUnreachable m).card`
and `Even (dmUnreachable m).card`, i.e., `ν(G) = |𝒪| + |𝒰| / 2`. -/
theorem dm_matchingNumber_formula [Fintype V] {G : SimpleGraph V} (hbip : G.IsBipartite)
    {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    Even (dmUnreachable (G := G) m).card ∧
      2 * G.matchingNumber = 2 * (dmOdd (G := G) m).card + (dmUnreachable (G := G) m).card := by
  classical
  have hm_d := (isMatchOn_def G Finset.univ m |>.mp hm).1
  have hm_symm := (isMatchOn_def G Finset.univ m |>.mp hm).2
  obtain ⟨hEO, hOU, hUE, hunion, _⟩ := dm_partition_disjoint_and_indep hbip hm hmax
  obtain ⟨hO_match, hU_match⟩ := dm_matching_structure hbip hm hmax
  let E := dmEven (G := G) m
  let O := dmOdd (G := G) m
  let U := dmUnreachable (G := G) m
  let Mverts := Finset.univ.filter fun x : V ↦ (m x).isSome
  have hM_card : Mverts.card = 2 * G.matchingNumber := by
    rw [← matchedOn_def, hmax, maxMatchedOn_univ_eq_two_mul_matchingNumber]
  have hEO_match : (E ∩ Mverts).card = O.card := by
    refine Finset.card_bij (fun e he ↦ (m e).getD e) ?_ ?_ ?_
    · intro e he
      obtain ⟨heE, heM⟩ := Finset.mem_inter.mp he
      simp only [Mverts, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_exists] at heM
      obtain ⟨o, hmeo⟩ := heM
      have hadj : G.Adj e o := (hm_d e o hmeo).2.2
      have ho_in : o ∈ O := by
        have hmem_uni : o ∈ E ∪ O ∪ U := hunion ▸ Finset.mem_univ o
        simp only [Finset.mem_union] at hmem_uni
        rcases hmem_uni with (hoE | hoO) | hoU
        · exact False.elim (dm_no_edge_even_even_or_unreachable hbip hm hmax heE (Or.inl hoE) hadj)
        · exact hoO
        · exact False.elim (dm_no_edge_even_even_or_unreachable hbip hm hmax heE (Or.inr hoU) hadj)
      simpa [hmeo] using ho_in
    · intro e₁ he₁ e₂ he₂ heq
      cases h1 : m e₁ with
      | none =>
        exfalso
        have : e₁ ∈ Mverts := (Finset.mem_inter.mp he₁).2
        simp [Mverts, h1] at this
      | some o₁ =>
        cases h2 : m e₂ with
        | none =>
          exfalso
          have : e₂ ∈ Mverts := (Finset.mem_inter.mp he₂).2
          simp [Mverts, h2] at this
        | some o₂ =>
          simp only [h1, h2, Option.getD_some] at heq
          subst heq
          exact Option.some.inj ((hm_symm e₁ o₁ h1).symm.trans (hm_symm e₂ o₁ h2))
    · intro o ho
      obtain ⟨e, heE, hmoe⟩ := hO_match o ho
      have hmeo : m e = some o := hm_symm o e hmoe
      refine ⟨e, Finset.mem_inter.mpr ⟨heE, by simp [Mverts, hmeo]⟩, ?_⟩
      simp [hmeo]
  have hO_sub : O ⊆ Mverts := fun o ho ↦ by
    obtain ⟨e, _, hmoe⟩ := hO_match o ho
    simp [Mverts, hmoe]
  have hU_sub : U ⊆ Mverts := fun u hu ↦ by
    obtain ⟨u', _, hmu'⟩ := hU_match u hu
    simp [Mverts, hmu']
  have hU_even : Even U.card := by
    let mU : V → Option V := fun x ↦ if x ∈ U then m x else none
    have hmU : G.IsMatchOn U mU := by
      refine isMatchOn_def G U mU |>.mpr ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · simp only [mU] at hxy; split_ifs at hxy with hx
        obtain ⟨u', hu', hmu'⟩ := hU_match x hx
        have hyu' : y = u' := Option.some.inj (hxy.symm.trans hmu')
        exact ⟨hx, hyu' ▸ hu', (hm_d x y hxy).2.2⟩
      · simp only [mU] at hxy ⊢; split_ifs at hxy with hx
        obtain ⟨u', hu', hmu'⟩ := hU_match x hx
        have hyu' : y = u' := Option.some.inj (hxy.symm.trans hmu')
        have hyU : y ∈ U := hyu' ▸ hu'
        simp [hyU, hm_symm x y hxy]
    have hU_matched : matchedOn U mU = U.card := by
      rw [matchedOn_def]
      congr 1; ext x; simp only [Finset.mem_filter, mU]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ by
        obtain ⟨_, _, hmx⟩ := hU_match x hx; exact ⟨hx, by simp [hx, hmx]⟩⟩
    exact hU_matched ▸ SimpleGraph.even_matchedOn hmU
  have hM_eq : Mverts = (E ∩ Mverts) ∪ O ∪ U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hxM
      have hxu : x ∈ E ∪ O ∪ U := hunion ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hxu
      rcases hxu with (h | h) | h
      · exact Or.inl (Or.inl ⟨h, hxM⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((⟨_, hxM⟩ | hxO) | hxU)
      · exact hxM
      · exact hO_sub hxO
      · exact hU_sub hxU
  have hd₁ : Disjoint (E ∩ Mverts) O :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left hEO
  have hd₂ : Disjoint ((E ∩ Mverts) ∪ O) U := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_of_subset_left Finset.inter_subset_left hUE.symm, hOU⟩
  have hsum : Mverts.card = (E ∩ Mverts).card + O.card + U.card := by
    have h1 : ((E ∩ Mverts) ∪ O ∪ U).card = (E ∩ Mverts).card + O.card + U.card := by
      rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁]
    rwa [← hM_eq] at h1
  dsimp only [O, U] at hsum hEO_match
  exact ⟨hU_even, by omega⟩

end DulmageMendelsohnLemmas


end Papers.arxiv_2604_20138
