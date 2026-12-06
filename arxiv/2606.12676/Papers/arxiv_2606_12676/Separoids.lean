module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12676.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Apartness Separoids: Cryptomorphy, Generation, and Effective Enumeration

This module formalizes Section 3 and Examples 4.8–4.9 of Alpay and Basaran (`arXiv:2606.12676`):

## Main results

* `apartnessEquivAcyclic` (Proposition 3.2, `prop:crypto`): the complementation bijection between
  apartness separoids over `E` and acyclic separoids on `E`.
* `closureSeparoid_isLeast`, `apart_iff_closure_maximal`, `cross_iff_exists_minimalRadon`
  (Lemma 3.5, `lem:generation`): leastness of `cl(Γ)` and determination of an apartness separoid
  by its maximal bilateral separations `M_Σ` and dually by its minimal Radon partitions `R_Σ`.
* `AccessModel`, `enumMaximalFromTable`, `enumMinimalRadonFromTable`,
  `enumFromAccessModelWithCost`, and step-instrumented query / comparison complexity bounds
  (Definition 3.6 `def:presentations` and Proposition 3.7 `prop:effective`).
* `radonLatticeSeparoid` (Example 4.8, `ex:radonlattice`) and `card_maximalSeparations_simploid`
  (Example 4.9, `ex:largek`: `|M_{σ^d}| = 2^d - 1`).
-/

public section

namespace Papers.arxiv_2606_12676

/-! ### Proposition 3.2: Cryptomorphy (`prop:crypto`) -/

/-- **Proposition 3.2 (Cryptomorphy, `prop:crypto`)**: complementation in `𝒟(E)` gives a bijection
between apartness separoids over `E` and acyclic separoids on `E`. -/
def apartnessEquivAcyclic (E : Type*) [Fintype E] :
    ApartnessSeparoid E ≃ AcyclicSeparoid E where
  toFun S :=
    { relSet := {p | ∃ h : Disjoint p.1 p.2, S.Cross ⟨p.1, p.2, h⟩}
      symm := fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, (S.cross_swap_iff ⟨_, _, h⟩).mpr hc⟩
      disjoint := fun _ _ ⟨h, _⟩ ↦ h
      mono_right := fun A B C _ ⟨hAB, hc⟩ hAC ↦
        ⟨Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩,
          S.cross_of_dominates hc
            (DisjointPair.dominates_mk Finset.Subset.rfl Finset.subset_union_left)⟩
      acyclic := fun ⟨h, hc⟩ ↦
        (S.cross_iff _).mp hc (S.apart_of_isVacuous (DisjointPair.isVacuous_iff.mpr (Or.inl rfl))) }
  invFun T :=
    { apartSet := {p | ¬ T.rel p.left p.right}
      symm := fun p hp hswap ↦ hp (T.symm p.right p.left hswap)
      subsumption := fun {p q} hq hpq hrel ↦ by
        classical
        have hstep1 : T.rel p.left q.right := by
          have hdisj : Disjoint p.left (q.right \ p.right) :=
            Finset.disjoint_of_subset_right Finset.sdiff_subset
              (Finset.disjoint_of_subset_left (DisjointPair.dominates_left hpq) q.disjoint)
          have h1 := T.mono_right p.left p.right (q.right \ p.right) hrel hdisj
          rwa [Finset.union_sdiff_of_subset (DisjointPair.dominates_right hpq)] at h1
        have hstep2 : T.rel q.right p.left := T.symm _ _ hstep1
        have hstep3 : T.rel q.right q.left := by
          have hdisj : Disjoint q.right (q.left \ p.left) :=
            Finset.disjoint_of_subset_right Finset.sdiff_subset q.disjoint.symm
          have h2 := T.mono_right q.right p.left (q.left \ p.left) hstep2 hdisj
          rwa [Finset.union_sdiff_of_subset (DisjointPair.dominates_left hpq)] at h2
        exact hq (T.symm _ _ hstep3)
      vacuous_left := fun B hrel ↦ by
        classical
        have hall : T.rel ∅ Finset.univ := by
          have h1 := T.mono_right ∅ B (Finset.univ \ B) hrel (Finset.disjoint_empty_left _)
          rwa [Finset.union_sdiff_of_subset (Finset.subset_univ B)] at h1
        exact T.acyclic hall }
  left_inv S := by
    ext p
    change (¬ ∃ h : Disjoint p.left p.right, S.Cross ⟨p.left, p.right, h⟩) ↔ S.apart p
    simp only [not_exists]
    constructor
    · intro h
      exact not_not.mp fun hna ↦ h p.disjoint ((S.cross_iff p).mpr hna)
    · intro ha _ hc
      exact (S.cross_iff p).mp hc ha
  right_inv T := by
    ext A B
    exact ⟨fun ⟨_, hc⟩ ↦ not_not.mp ((ApartnessSeparoid.cross_iff _ _).mp hc),
      fun h ↦ ⟨T.disjoint A B h, (ApartnessSeparoid.cross_iff _ _).mpr (not_not.mpr h)⟩⟩

/-! ### Lemma 3.5: Generation (`lem:generation`) -/

/-- **Lemma 3.5 (part 1, `lem:generation`)**: `cl(Γ)` is the least apartness separoid containing
`Γ`. -/
theorem closureSeparoid_isLeast {E : Type*} (Γ : Set (DisjointPair E)) :
    (∀ p ∈ Γ, (closureSeparoid Γ).apart p) ∧
    ∀ S : ApartnessSeparoid E, (∀ q ∈ Γ, S.apart q) →
      ∀ p, (closureSeparoid Γ).apart p → S.apart p := by
  constructor
  · intro p hp
    exact (mem_closureSeparoid_iff Γ p).mpr
      (Or.inr ⟨p, hp, Or.inl (DisjointPair.dominates_refl p)⟩)
  · intro S hS p hp
    rcases (mem_closureSeparoid_iff Γ p).mp hp with hv | ⟨q, hq, h | h⟩
    · exact S.apart_of_isVacuous hv
    · exact S.subsumption (hS q hq) h
    · exact S.subsumption (S.symm q (hS q hq)) h

/-- Every bilateral separation in a finite apartness separoid is dominated by a maximal bilateral
separation. -/
theorem exists_maximalBilateral_dominating {E : Type*} [Finite E]
    (S : ApartnessSeparoid E) {p : DisjointPair E} (hb : p.IsBilateral) (ha : S.apart p) :
    ∃ m : DisjointPair E, S.IsMaximalBilateral m ∧ p.dominates m := by
  have := Fintype.ofFinite E
  classical
  let cand : Finset (DisjointPair E) :=
    Finset.univ.filter fun q ↦ q.IsBilateral ∧ S.apart q ∧ p.dominates q
  have hne : cand.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ha,
    DisjointPair.dominates_refl p⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    cand.exists_max_image (fun q : DisjointPair E ↦ q.left.card + q.right.card) hne
  have hm_prop := (Finset.mem_filter.mp hm_mem).2
  refine ⟨m, (S.isMaximalBilateral_iff m).mpr ⟨hm_prop.1, hm_prop.2.1, fun q hqb hqa hmq ↦ ?_⟩,
    hm_prop.2.2⟩
  have hq_mem : q ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hqb, hqa, DisjointPair.dominates_trans hm_prop.2.2 hmq⟩
  have hcard_le := hm_max q hq_mem
  have hl_le : m.left.card ≤ q.left.card := Finset.card_le_card (DisjointPair.dominates_left hmq)
  have hr_le : m.right.card ≤ q.right.card := Finset.card_le_card (DisjointPair.dominates_right hmq)
  have hl_eq : m.left = q.left :=
    Finset.eq_of_subset_of_card_le (DisjointPair.dominates_left hmq) (by omega)
  have hr_eq : m.right = q.right :=
    Finset.eq_of_subset_of_card_le (DisjointPair.dominates_right hmq) (by omega)
  exact DisjointPair.ext hl_eq.symm hr_eq.symm

/-- Every Radon partition in a finite apartness separoid dominates a minimal Radon partition. -/
theorem exists_minimalRadon_dominated {E : Type*} [Finite E]
    (S : ApartnessSeparoid E) {p : DisjointPair E} (hc : S.Cross p) :
    ∃ r : DisjointPair E, S.IsMinimalRadon r ∧ r.dominates p := by
  have := Fintype.ofFinite E
  classical
  let cand : Finset (DisjointPair E) :=
    Finset.univ.filter fun q ↦ S.Cross q ∧ q.dominates p
  have hne : cand.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc,
    DisjointPair.dominates_refl p⟩⟩
  obtain ⟨r, hr_mem, hr_min⟩ :=
    cand.exists_min_image (fun q : DisjointPair E ↦ q.left.card + q.right.card) hne
  have hr_prop := (Finset.mem_filter.mp hr_mem).2
  refine ⟨r, (S.isMinimalRadon_iff r).mpr ⟨hr_prop.1, fun q hqc hqr ↦ ?_⟩, hr_prop.2⟩
  have hq_mem : q ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hqc, DisjointPair.dominates_trans hqr hr_prop.2⟩
  have hcard_le := hr_min q hq_mem
  have hl_le : q.left.card ≤ r.left.card := Finset.card_le_card (DisjointPair.dominates_left hqr)
  have hr_le : q.right.card ≤ r.right.card := Finset.card_le_card (DisjointPair.dominates_right hqr)
  have hl_eq : q.left = r.left :=
    Finset.eq_of_subset_of_card_le (DisjointPair.dominates_left hqr) (by omega)
  have hr_eq : q.right = r.right :=
    Finset.eq_of_subset_of_card_le (DisjointPair.dominates_right hqr) (by omega)
  exact DisjointPair.ext hl_eq hr_eq

/-- **Lemma 3.5 (part 2, `lem:generation`)**: `‡_Σ = cl(M)` for any set `M` containing at least
one ordered representative of every unordered maximal bilateral separation of `Σ`. -/
theorem apart_iff_closure_maximal {E : Type*} [Fintype E] [DecidableEq E]
    (S : ApartnessSeparoid E) {M : Set (DisjointPair E)}
    (hM_sub : ∀ m ∈ M, S.IsMaximalBilateral m)
    (hM_rep : ∀ u ∈ S.maximalSeparations, ∃ m ∈ M, m.toSym2 = u)
    (p : DisjointPair E) :
    S.apart p ↔ (closureSeparoid M).apart p := by
  constructor
  · intro hp
    rw [mem_closureSeparoid_iff]
    by_cases hv : p.IsVacuous
    · exact Or.inl hv
    · have hb : p.IsBilateral := DisjointPair.isBilateral_iff_not_isVacuous.mpr hv
      obtain ⟨m, hm_max, hpm⟩ := exists_maximalBilateral_dominating S hb hp
      have hu : m.toSym2 ∈ S.maximalSeparations :=
        (S.mem_maximalSeparations_iff).mpr ⟨m, hm_max, rfl⟩
      obtain ⟨m', hm'_mem, hm'_eq⟩ := hM_rep _ hu
      rcases DisjointPair.toSym2_eq_iff.mp hm'_eq with rfl | hswap
      · exact Or.inr ⟨m', hm'_mem, Or.inl hpm⟩
      · exact Or.inr ⟨m', hm'_mem, Or.inr (hswap ▸ hpm)⟩
  · exact (closureSeparoid_isLeast M).2 S
      (fun m hm ↦ ((S.isMaximalBilateral_iff m).mp (hM_sub m hm)).2.1) p

/-- **Lemma 3.5 (part 3, `lem:generation`, dual statement)**: a disjoint pair crosses in `Σ` if
and only if it dominates (directly or after a swap) some representative of a minimal Radon
partition of `Σ`. -/
theorem cross_iff_exists_minimalRadon {E : Type*} [Fintype E] [DecidableEq E]
    (S : ApartnessSeparoid E) {R : Set (DisjointPair E)}
    (hR_sub : ∀ r ∈ R, S.IsMinimalRadon r)
    (hR_rep : ∀ u ∈ S.minimalRadons, ∃ r ∈ R, r.toSym2 = u)
    (p : DisjointPair E) :
    S.Cross p ↔ ∃ r ∈ R, r.dominates p ∨ r.swap.dominates p := by
  constructor
  · intro hc
    obtain ⟨r, hr_min, hrp⟩ := exists_minimalRadon_dominated S hc
    have hu : r.toSym2 ∈ S.minimalRadons :=
      (S.mem_minimalRadons_iff).mpr ⟨r, hr_min, rfl⟩
    obtain ⟨r', hr'_mem, hr'_eq⟩ := hR_rep _ hu
    rcases DisjointPair.toSym2_eq_iff.mp hr'_eq with rfl | hswap
    · exact ⟨r', hr'_mem, Or.inl hrp⟩
    · refine ⟨r', hr'_mem, Or.inr ?_⟩
      have heq : r'.swap = r := by simpa using congrArg DisjointPair.swap hswap
      exact heq.symm ▸ hrp
  · rintro ⟨r, hr_mem, h | h⟩
    · exact S.cross_of_dominates ((S.isMinimalRadon_iff r).mp (hR_sub r hr_mem)).1 h
    · exact S.cross_of_dominates
        ((S.cross_swap_iff r).mpr ((S.isMinimalRadon_iff r).mp (hR_sub r hr_mem)).1) h

/-! ### Definition 3.6 & Proposition 3.7: Finite presentations and enumeration -/

/-- Exact comparison cost of testing `(A, B) ⊑ (A', B')` on bit-vectors of length `n = |E|`. -/
def dominatesWork (n : ℕ) : ℕ := 2 * n

/-- Step-instrumented dominance test `(p, q) ↦ (decide (p.dominates q), 2n)`. -/
def dominatesWithCost {E : Type*} [DecidableEq E] (n : ℕ) (p q : DisjointPair E) : Bool × ℕ :=
  (decide (p.dominates q), dominatesWork n)

/-- Membership test for `cl(G)` from a positive generator list `G` (Definition 3.6). -/
def memClosureList {E : Type*} [DecidableEq E]
    (G : List (DisjointPair E)) (p : DisjointPair E) : Bool :=
  decide p.IsVacuous || G.any fun q ↦ decide (p.dominates q ∨ p.dominates q.swap)

theorem memClosureList_eq_true_iff {E : Type*} [DecidableEq E]
    (G : List (DisjointPair E)) (p : DisjointPair E) :
    memClosureList G p = true ↔ (closureSeparoid {q | q ∈ G}).apart p := by
  rw [mem_closureSeparoid_iff {q | q ∈ G} p]
  simp [memClosureList]

/-- Recursive helper for `memClosureListWithCost`, scanning every `q ∈ G`. -/
def memClosureListAuxWithCost {E : Type*} [DecidableEq E]
    (n : ℕ) (p : DisjointPair E) : List (DisjointPair E) → Bool × ℕ
  | [] => (false, 0)
  | q :: qs =>
    let d1 := dominatesWithCost n p q
    let d2 := dominatesWithCost n p q.swap
    let rest := memClosureListAuxWithCost n p qs
    (d1.1 || d2.1 || rest.1, d1.2 + d2.2 + rest.2)

/-- Step-instrumented membership test for `cl(G)`, returning `(memClosureList G p, bitOps)`. -/
def memClosureListWithCost {E : Type*} [DecidableEq E]
    (n : ℕ) (G : List (DisjointPair E)) (p : DisjointPair E) : Bool × ℕ :=
  let res := memClosureListAuxWithCost n p G
  (decide p.IsVacuous || res.1, res.2)

/-- Bit-comparison work for `memClosureList G p`: `2` dominance tests per generator. -/
def memClosureListWork {E : Type*} (n : ℕ) (G : List (DisjointPair E)) : ℕ :=
  G.length * (2 * dominatesWork n)

theorem memClosureListWork_eq {E : Type*} (n : ℕ) (G : List (DisjointPair E)) :
    memClosureListWork n G = 4 * G.length * n := by
  simp [memClosureListWork, dominatesWork]
  ring

private lemma memClosureListAuxWithCost_spec {E : Type*} [DecidableEq E]
    (n : ℕ) (G : List (DisjointPair E)) (p : DisjointPair E) :
    (memClosureListAuxWithCost n p G).1 =
      (G.any fun q ↦ decide (p.dominates q ∨ p.dominates q.swap)) ∧
    (memClosureListAuxWithCost n p G).2 = 4 * G.length * n := by
  induction G with
  | nil => simp [memClosureListAuxWithCost]
  | cons q qs ih =>
    simp only [memClosureListAuxWithCost, dominatesWithCost, dominatesWork, List.any_cons,
      List.length_cons, ih.1, ih.2]
    refine ⟨?_, by ring⟩
    by_cases h1 : p.dominates q <;> by_cases h2 : p.dominates q.swap <;> simp [h1, h2]

/-- **Proposition 3.7 (Positive-generator membership complexity, `prop:effective`)**:
`memClosureListWithCost n G p` agrees with `memClosureList G p` and executes `4 · |G| · n` bit
operations (`O(|G|n)`). -/
theorem memClosureListWithCost_spec {E : Type*} [DecidableEq E]
    (n : ℕ) (G : List (DisjointPair E)) (p : DisjointPair E) :
    (memClosureListWithCost n G p).1 = memClosureList G p ∧
    (memClosureListWithCost n G p).2 = 4 * G.length * n := by
  have h := memClosureListAuxWithCost_spec n G p
  simp only [memClosureListWithCost, memClosureList, h.1, h.2, and_self]

/-- Upward-closure crossing test from a minimal-Radon list `R₀` (Definition 3.6): a pair crosses
iff it is bilateral and dominates some member of `R₀`, possibly swapped. -/
def memRadonList {E : Type*} [DecidableEq E]
    (R₀ : List (DisjointPair E)) (p : DisjointPair E) : Bool :=
  decide p.IsBilateral && R₀.any fun r ↦ decide (r.dominates p ∨ r.swap.dominates p)

/-- The apartness separoid represented by a minimal-Radon presentation `R₀` (Definition 3.6). -/
def minRadonSeparoid {E : Type*} [DecidableEq E]
    (R₀ : List (DisjointPair E)) : ApartnessSeparoid E where
  apartSet := {p | memRadonList R₀ p = false}
  symm p hp := by
    simp only [memRadonList, Bool.and_eq_false_iff, List.any_eq_false,
      decide_eq_false_iff_not, decide_eq_true_eq, not_or] at hp ⊢
    rcases hp with hv | hall
    · exact Or.inl fun hb ↦ hv (DisjointPair.isBilateral_swap.mp hb)
    · refine Or.inr fun r hr ↦ ?_
      have h := hall r hr
      refine ⟨fun h1 ↦ h.2 ?_, fun h2 ↦ h.1 ?_⟩
      · exact DisjointPair.dominates_swap_iff.mp (by simpa using h1)
      · exact DisjointPair.dominates_swap_iff.mp h2
  subsumption {p q} hq hpq := by
    simp only [memRadonList, Bool.and_eq_false_iff, List.any_eq_false,
      decide_eq_false_iff_not, decide_eq_true_eq, not_or] at hq ⊢
    rcases hq with hv | hall
    · exact Or.inl fun hb ↦ hv (DisjointPair.isBilateral_of_dominates hb hpq)
    · refine Or.inr fun r hr ↦ ?_
      have h := hall r hr
      exact ⟨fun h1 ↦ h.1 (DisjointPair.dominates_trans h1 hpq),
        fun h2 ↦ h.2 (DisjointPair.dominates_trans h2 hpq)⟩
  vacuous_left B := by
    simp [memRadonList, DisjointPair.isBilateral_iff]

theorem memRadonList_eq_true_iff {E : Type*} [DecidableEq E]
    (R₀ : List (DisjointPair E)) (p : DisjointPair E) :
    memRadonList R₀ p = true ↔ (minRadonSeparoid R₀).Cross p := by
  rw [ApartnessSeparoid.cross_iff]
  change memRadonList R₀ p = true ↔ ¬ memRadonList R₀ p = false
  cases memRadonList R₀ p <;> simp

/-- Recursive helper for `memRadonListWithCost`, scanning every `r ∈ R₀`. -/
def memRadonListAuxWithCost {E : Type*} [DecidableEq E]
    (n : ℕ) (p : DisjointPair E) : List (DisjointPair E) → Bool × ℕ
  | [] => (false, 0)
  | r :: rs =>
    let d1 := dominatesWithCost n r p
    let d2 := dominatesWithCost n r.swap p
    let rest := memRadonListAuxWithCost n p rs
    (d1.1 || d2.1 || rest.1, d1.2 + d2.2 + rest.2)

/-- Step-instrumented crossing test from a minimal-Radon list `R₀`, returning
`(memRadonList R₀ p, bitOps)`. -/
def memRadonListWithCost {E : Type*} [DecidableEq E]
    (n : ℕ) (R₀ : List (DisjointPair E)) (p : DisjointPair E) : Bool × ℕ :=
  let res := memRadonListAuxWithCost n p R₀
  (decide p.IsBilateral && res.1, res.2)

/-- Bit-comparison work for `memRadonList R₀ p`: `2` dominance tests per listed Radon pair. -/
def memRadonListWork {E : Type*} (n : ℕ) (R₀ : List (DisjointPair E)) : ℕ :=
  R₀.length * (2 * dominatesWork n)

theorem memRadonListWork_eq {E : Type*} (n : ℕ) (R₀ : List (DisjointPair E)) :
    memRadonListWork n R₀ = 4 * R₀.length * n := by
  simp [memRadonListWork, dominatesWork]
  ring

private lemma memRadonListAuxWithCost_spec {E : Type*} [DecidableEq E]
    (n : ℕ) (R₀ : List (DisjointPair E)) (p : DisjointPair E) :
    (memRadonListAuxWithCost n p R₀).1 =
      (R₀.any fun r ↦ decide (r.dominates p ∨ r.swap.dominates p)) ∧
    (memRadonListAuxWithCost n p R₀).2 = 4 * R₀.length * n := by
  induction R₀ with
  | nil => simp [memRadonListAuxWithCost]
  | cons r rs ih =>
    simp only [memRadonListAuxWithCost, dominatesWithCost, dominatesWork, List.any_cons,
      List.length_cons, ih.1, ih.2]
    refine ⟨?_, by ring⟩
    by_cases h1 : r.dominates p <;> by_cases h2 : r.swap.dominates p <;> simp [h1, h2]

/-- **Proposition 3.7 (Minimal-Radon membership complexity, `prop:effective`)**:
`memRadonListWithCost n R₀ p` agrees with `memRadonList R₀ p` and executes `4 · |R₀| · n` bit
operations (`O(|R₀|n)`). -/
theorem memRadonListWithCost_spec {E : Type*} [DecidableEq E]
    (n : ℕ) (R₀ : List (DisjointPair E)) (p : DisjointPair E) :
    (memRadonListWithCost n R₀ p).1 = memRadonList R₀ p ∧
    (memRadonListWithCost n R₀ p).2 = 4 * R₀.length * n := by
  have h := memRadonListAuxWithCost_spec n R₀ p
  simp only [memRadonListWithCost, memRadonList, h.1, h.2, and_self]

/-- Querying the apartness predicate of an access model. -/
def AccessModel.eval {E : Type*} [DecidableEq E] : AccessModel E → DisjointPair E → Bool
  | .fullTable t, p => t p
  | .generators G, p => memClosureList G p
  | .minRadon R₀, p => !memRadonList R₀ p
  | .oracle q, p => q p

/-- Step-instrumented evaluation of `AccessModel.eval`, separating table/oracle queries from
set-comparison bit operations. -/
def AccessModel.evalWithCost {E : Type*} [Fintype E] [DecidableEq E] :
    AccessModel E → DisjointPair E → Bool × EnumCost
  | .fullTable t, p => (t p, ⟨1, 0⟩)
  | .oracle q, p => (q p, ⟨1, 0⟩)
  | .generators G, p =>
    let r := memClosureListWithCost (Fintype.card E) G p
    (r.1, ⟨0, r.2⟩)
  | .minRadon R₀, p =>
    let r := memRadonListWithCost (Fintype.card E) R₀ p
    (!r.1, ⟨0, r.2⟩)

private lemma AccessModel.evalWithCost_fst {E : Type*} [Fintype E] [DecidableEq E]
    (M : AccessModel E) (p : DisjointPair E) :
    (M.evalWithCost p).1 = M.eval p := by
  cases M with
  | fullTable _ | oracle _ => rfl
  | generators G =>
    simp [AccessModel.evalWithCost, AccessModel.eval, (memClosureListWithCost_spec _ G p).1]
  | minRadon R₀ =>
    simp [AccessModel.evalWithCost, AccessModel.eval, (memRadonListWithCost_spec _ R₀ p).1]

/-- Canonical list of all `3^{|E|}` disjoint pairs over `E` (Proposition 3.7). -/
noncomputable def allDisjointPairs (E : Type*) [Fintype E] [DecidableEq E] :
    List (DisjointPair E) :=
  (Finset.univ : Finset (DisjointPair E)).toList

theorem length_allDisjointPairs (E : Type*) [Fintype E] [DecidableEq E] :
    (allDisjointPairs E).length = 3 ^ Fintype.card E := by
  rw [allDisjointPairs, Finset.length_toList, Finset.card_univ, DisjointPair.card_eq]

theorem mem_allDisjointPairs {E : Type*} [Fintype E] [DecidableEq E] (p : DisjointPair E) :
    p ∈ allDisjointPairs E :=
  Finset.mem_toList.mpr (Finset.mem_univ p)

/-- Cache `M.eval` over a list of disjoint pairs, accumulating `(queries, bitOps)`. -/
def cacheListWithCost {E : Type*} [Fintype E] [DecidableEq E]
    (M : AccessModel E) : List (DisjointPair E) → List (DisjointPair E × Bool) × EnumCost
  | [] => ([], ⟨0, 0⟩)
  | p :: ps =>
    let r := M.evalWithCost p
    let rest := cacheListWithCost M ps
    ((p, r.1) :: rest.1, ⟨r.2.queries + rest.2.queries, r.2.bitOps + rest.2.bitOps⟩)

private lemma cacheListWithCost_spec {E : Type*} [Fintype E] [DecidableEq E]
    (M : AccessModel E) (ps : List (DisjointPair E)) :
    (cacheListWithCost M ps).1 = (ps.map fun p ↦ (p, M.eval p)) ∧
    (match M with
      | .fullTable _ =>
        (cacheListWithCost M ps).2.queries = ps.length ∧ (cacheListWithCost M ps).2.bitOps = 0
      | .oracle _ =>
        (cacheListWithCost M ps).2.queries = ps.length ∧ (cacheListWithCost M ps).2.bitOps = 0
      | .generators G =>
        (cacheListWithCost M ps).2.queries = 0 ∧
        (cacheListWithCost M ps).2.bitOps = ps.length * (4 * G.length * Fintype.card E)
      | .minRadon R₀ =>
        (cacheListWithCost M ps).2.queries = 0 ∧
        (cacheListWithCost M ps).2.bitOps = ps.length * (4 * R₀.length * Fintype.card E)) := by
  induction ps with
  | nil =>
    cases M <;> simp [cacheListWithCost]
  | cons p ps ih =>
    refine ⟨?_, ?_⟩
    · simp only [cacheListWithCost, List.map_cons, AccessModel.evalWithCost_fst, ih.1]
    · cases M with
      | fullTable t =>
        simp only [cacheListWithCost, AccessModel.evalWithCost, List.length_cons] at ih ⊢
        omega
      | oracle q =>
        simp only [cacheListWithCost, AccessModel.evalWithCost, List.length_cons] at ih ⊢
        omega
      | generators G =>
        have hspec := (memClosureListWithCost_spec (Fintype.card E) G p).2
        simp only [cacheListWithCost, AccessModel.evalWithCost, List.length_cons, hspec] at ih ⊢
        exact ⟨by omega, by rw [ih.2.2]; ring⟩
      | minRadon R₀ =>
        have hspec := (memRadonListWithCost_spec (Fintype.card E) R₀ p).2
        simp only [cacheListWithCost, AccessModel.evalWithCost, List.length_cons, hspec] at ih ⊢
        exact ⟨by omega, by rw [ih.2.2]; ring⟩

/-- Enumerate maximal bilateral separations from a cached Boolean table `f : 𝒟(E) → Bool`. -/
noncomputable def enumMaximalFromTable {E : Type*} [Fintype E] [DecidableEq E]
    (f : DisjointPair E → Bool) : Finset (Sym2 (Finset E)) :=
  ((allDisjointPairs E).filter fun p ↦
    decide p.IsBilateral && f p &&
      (allDisjointPairs E).all fun q ↦
        !(decide q.IsBilateral && f q && decide (p.dominates q) && decide (q ≠ p))).map
    DisjointPair.toSym2 |>.toFinset

/-- Enumerate minimal Radon partitions from a cached Boolean table `f : 𝒟(E) → Bool`. -/
noncomputable def enumMinimalRadonFromTable {E : Type*} [Fintype E] [DecidableEq E]
    (f : DisjointPair E → Bool) : Finset (Sym2 (Finset E)) :=
  ((allDisjointPairs E).filter fun p ↦
    !f p &&
      (allDisjointPairs E).all fun q ↦
        !(!f q && decide (q.dominates p) && decide (q ≠ p))).map
    DisjointPair.toSym2 |>.toFinset

/-- Inner scan over a cached table checking whether `p` is maximal among bilateral separations
in the table, accumulating dominance bit operations. -/
def scanMaximalInnerWithCost {E : Type*} [DecidableEq E] (n : ℕ) (p : DisjointPair E) :
    List (DisjointPair E × Bool) → Bool × ℕ
  | [] => (true, 0)
  | (q, bq) :: rest =>
    let dom := dominatesWithCost n p q
    let tail := scanMaximalInnerWithCost n p rest
    let ok := !(decide q.IsBilateral && bq && dom.1 && decide (q ≠ p))
    (ok && tail.1, dom.2 + tail.2)

/-- Step-instrumented enumeration of maximal bilateral separations from a cached table, matching
`enumMaximalFromTable` and recording total dominance bit operations. -/
def enumMaximalFromCachedWithCost {E : Type*} [DecidableEq E] (n : ℕ)
    (tbl : List (DisjointPair E × Bool)) :
    List (DisjointPair E × Bool) → Finset (Sym2 (Finset E)) × ℕ
  | [] => (∅, 0)
  | (p, bp) :: rest =>
    let inner := scanMaximalInnerWithCost n p tbl
    let tail := enumMaximalFromCachedWithCost n tbl rest
    let s := if decide p.IsBilateral && bp && inner.1 then insert p.toSym2 tail.1 else tail.1
    (s, inner.2 + tail.2)

/-- Inner scan over a cached table checking whether `p` is minimal among crossing pairs in the
table, accumulating dominance bit operations. -/
def scanMinimalRadonInnerWithCost {E : Type*} [DecidableEq E] (n : ℕ) (p : DisjointPair E) :
    List (DisjointPair E × Bool) → Bool × ℕ
  | [] => (true, 0)
  | (q, bq) :: rest =>
    let dom := dominatesWithCost n q p
    let tail := scanMinimalRadonInnerWithCost n p rest
    let ok := !(!bq && dom.1 && decide (q ≠ p))
    (ok && tail.1, dom.2 + tail.2)

/-- Step-instrumented enumeration of minimal Radon partitions from a cached table, matching
`enumMinimalRadonFromTable` and recording total dominance bit operations. -/
def enumMinimalRadonFromCachedWithCost {E : Type*} [DecidableEq E] (n : ℕ)
    (tbl : List (DisjointPair E × Bool)) :
    List (DisjointPair E × Bool) → Finset (Sym2 (Finset E)) × ℕ
  | [] => (∅, 0)
  | (p, bp) :: rest =>
    let inner := scanMinimalRadonInnerWithCost n p tbl
    let tail := enumMinimalRadonFromCachedWithCost n tbl rest
    let s := if !bp && inner.1 then insert p.toSym2 tail.1 else tail.1
    (s, inner.2 + tail.2)

private lemma scanMaximalInnerWithCost_spec {E : Type*} [DecidableEq E] (n : ℕ)
    (f : DisjointPair E → Bool) (p : DisjointPair E) (ps : List (DisjointPair E)) :
    (scanMaximalInnerWithCost n p (ps.map fun q ↦ (q, f q))).1 =
      (ps.all fun q ↦
        !(decide q.IsBilateral && f q && decide (p.dominates q) && decide (q ≠ p))) ∧
    (scanMaximalInnerWithCost n p (ps.map fun q ↦ (q, f q))).2 =
      ps.length * dominatesWork n := by
  induction ps with
  | nil => simp [scanMaximalInnerWithCost]
  | cons q qs ih =>
    simp only [List.map_cons, scanMaximalInnerWithCost, dominatesWithCost, List.all_cons,
      List.length_cons, ih.1, ih.2]
    exact ⟨trivial, by ring⟩

private lemma enumMaximalFromCachedWithCost_spec {E : Type*} [DecidableEq E] (n : ℕ)
    (f : DisjointPair E → Bool) (ps qs : List (DisjointPair E)) :
    (enumMaximalFromCachedWithCost n
        (ps.map fun q ↦ (q, f q)) (qs.map fun p ↦ (p, f p))).1 =
      ((qs.filter fun p ↦
        decide p.IsBilateral && f p &&
          ps.all fun q ↦
            !(decide q.IsBilateral && f q && decide (p.dominates q) && decide (q ≠ p))).map
        DisjointPair.toSym2).toFinset ∧
    (enumMaximalFromCachedWithCost n
        (ps.map fun q ↦ (q, f q)) (qs.map fun p ↦ (p, f p))).2 =
      qs.length * (ps.length * dominatesWork n) := by
  induction qs with
  | nil => simp [enumMaximalFromCachedWithCost]
  | cons p qs ih =>
    have hinner := scanMaximalInnerWithCost_spec n f p ps
    simp only [List.map_cons, enumMaximalFromCachedWithCost, hinner.1, hinner.2, List.filter_cons,
      List.length_cons, ih.1, ih.2]
    constructor
    · split_ifs <;> simp [List.map_cons, List.toFinset_cons]
    · ring

private lemma scanMinimalRadonInnerWithCost_spec {E : Type*} [DecidableEq E] (n : ℕ)
    (f : DisjointPair E → Bool) (p : DisjointPair E) (ps : List (DisjointPair E)) :
    (scanMinimalRadonInnerWithCost n p (ps.map fun q ↦ (q, f q))).1 =
      (ps.all fun q ↦ !(!f q && decide (q.dominates p) && decide (q ≠ p))) ∧
    (scanMinimalRadonInnerWithCost n p (ps.map fun q ↦ (q, f q))).2 =
      ps.length * dominatesWork n := by
  induction ps with
  | nil => simp [scanMinimalRadonInnerWithCost]
  | cons q qs ih =>
    simp only [List.map_cons, scanMinimalRadonInnerWithCost, dominatesWithCost, List.all_cons,
      List.length_cons, ih.1, ih.2]
    exact ⟨trivial, by ring⟩

private lemma enumMinimalRadonFromCachedWithCost_spec {E : Type*} [DecidableEq E] (n : ℕ)
    (f : DisjointPair E → Bool) (ps qs : List (DisjointPair E)) :
    (enumMinimalRadonFromCachedWithCost n
        (ps.map fun q ↦ (q, f q)) (qs.map fun p ↦ (p, f p))).1 =
      ((qs.filter fun p ↦
        !f p &&
          ps.all fun q ↦ !(!f q && decide (q.dominates p) && decide (q ≠ p))).map
        DisjointPair.toSym2).toFinset ∧
    (enumMinimalRadonFromCachedWithCost n
        (ps.map fun q ↦ (q, f q)) (qs.map fun p ↦ (p, f p))).2 =
      qs.length * (ps.length * dominatesWork n) := by
  induction qs with
  | nil => simp [enumMinimalRadonFromCachedWithCost]
  | cons p qs ih =>
    have hinner := scanMinimalRadonInnerWithCost_spec n f p ps
    simp only [List.map_cons, enumMinimalRadonFromCachedWithCost, hinner.1, hinner.2,
      List.filter_cons, List.length_cons, ih.1, ih.2]
    constructor
    · split_ifs <;> simp [List.map_cons, List.toFinset_cons]
    · ring

/-- **Proposition 3.7 (Step-instrumented enumeration algorithm, `prop:effective`)**:
caches `M.eval` once across all `N_E = 3^n` pairs in `𝒟(E)` (`cacheListWithCost`), then
computes `M_Σ` (`enumMaximalFromCachedWithCost`) and `R_Σ` (`enumMinimalRadonFromCachedWithCost`)
from the cached table with zero further oracle/table queries. -/
noncomputable def enumFromAccessModelWithCost {E : Type*} [Fintype E] [DecidableEq E]
    (M : AccessModel E) :
    (Finset (Sym2 (Finset E)) × Finset (Sym2 (Finset E))) × EnumCost :=
  let cached := cacheListWithCost M (allDisjointPairs E)
  let maxRes := enumMaximalFromCachedWithCost (Fintype.card E) cached.1 cached.1
  let minRes := enumMinimalRadonFromCachedWithCost (Fintype.card E) cached.1 cached.1
  ((maxRes.1, minRes.1), ⟨cached.2.queries, cached.2.bitOps + maxRes.2 + minRes.2⟩)

theorem enumFromAccessModelWithCost_eq_fromTable {E : Type*} [Fintype E] [DecidableEq E]
    (M : AccessModel E) :
    (enumFromAccessModelWithCost M).1 =
      (enumMaximalFromTable M.eval, enumMinimalRadonFromTable M.eval) := by
  have hc := (cacheListWithCost_spec M (allDisjointPairs E)).1
  have hmax := (enumMaximalFromCachedWithCost_spec (Fintype.card E) M.eval
    (allDisjointPairs E) (allDisjointPairs E)).1
  have hmin := (enumMinimalRadonFromCachedWithCost_spec (Fintype.card E) M.eval
    (allDisjointPairs E) (allDisjointPairs E)).1
  simp only [enumFromAccessModelWithCost, hc, hmax, hmin]
  rfl

/-- **Proposition 3.7 (Enumeration correctness, `prop:effective`)**: from any access model
representing an apartness separoid `Σ`, caching its truth values on `𝒟(E)` and scanning pairwise
dominance enumerates `M_Σ` and `R_Σ` exactly. -/
theorem enum_from_accessModel_correct {E : Type*} [Fintype E] [DecidableEq E]
    (M : AccessModel E) (S : ApartnessSeparoid E)
    (hrep : ∀ p, M.eval p = true ↔ S.apart p) :
    enumMaximalFromTable M.eval = S.maximalSeparations ∧
    enumMinimalRadonFromTable M.eval = S.minimalRadons := by
  constructor
  · ext u
    rw [S.mem_maximalSeparations_iff]
    simp only [enumMaximalFromTable, List.mem_toFinset, List.mem_map, List.mem_filter,
      Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, hrep, mem_allDisjointPairs, true_and,
      forall_const]
    constructor
    · rintro ⟨p, ⟨⟨hb, ha⟩, hmax⟩, rfl⟩
      refine ⟨p, (S.isMaximalBilateral_iff p).mpr ⟨hb, ha, fun q hqb hqa hpq ↦ ?_⟩, rfl⟩
      by_contra hne
      rcases hmax q with ((h1 | h2) | h3) | h4
      · exact h1 hqb
      · exact (hrep q).mpr hqa |> fun h ↦ by simp [h] at h2
      · exact h3 hpq
      · exact h4 hne
    · rintro ⟨p, hpm, rfl⟩
      obtain ⟨hb, ha, hmax⟩ := (S.isMaximalBilateral_iff p).mp hpm
      refine ⟨p, ⟨⟨hb, ha⟩, fun q ↦ ?_⟩, rfl⟩
      by_cases hqb : q.IsBilateral
      · by_cases hqa : S.apart q
        · by_cases hpq : p.dominates q
          · exact Or.inr (not_not.mpr (hmax q hqb hqa hpq))
          · exact Or.inl (Or.inr hpq)
        · exact Or.inl (Or.inl (Or.inr (by
            cases h : M.eval q
            · rfl
            · exact absurd ((hrep q).mp h) hqa)))
      · exact Or.inl (Or.inl (Or.inl hqb))
  · ext u
    rw [S.mem_minimalRadons_iff]
    simp only [enumMinimalRadonFromTable, List.mem_toFinset, List.mem_map, List.mem_filter,
      Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      List.all_eq_true, decide_eq_false_iff_not, mem_allDisjointPairs, true_and, forall_const]
    have hcross : ∀ p, M.eval p = false ↔ S.Cross p := fun p ↦ by
      rw [ApartnessSeparoid.cross_iff, ← hrep p]
      cases M.eval p <;> simp
    constructor
    · rintro ⟨p, ⟨hc, hmin⟩, rfl⟩
      refine ⟨p, (S.isMinimalRadon_iff p).mpr ⟨(hcross p).mp hc, fun q hqc hqp ↦ ?_⟩, rfl⟩
      by_contra hne
      rcases hmin q with (h1 | h2) | h3
      · exact (S.cross_iff q).mp hqc ((hrep q).mp h1)
      · exact h2 hqp
      · exact h3 hne
    · rintro ⟨p, hpm, rfl⟩
      obtain ⟨hc, hmin⟩ := (S.isMinimalRadon_iff p).mp hpm
      refine ⟨p, ⟨(hcross p).mpr hc, fun q ↦ ?_⟩, rfl⟩
      by_cases hqc : S.Cross q
      · by_cases hqp : q.dominates p
        · exact Or.inr (not_not.mpr (hmin q hqc hqp))
        · exact Or.inl (Or.inr hqp)
      · exact Or.inl (Or.inl ((hrep q).mpr (not_not.mp ((S.cross_iff q).not.mp hqc))))

/-- Correctness of the step-instrumented enumeration algorithm `enumFromAccessModelWithCost`. -/
theorem enumFromAccessModelWithCost_correct {E : Type*} [Fintype E] [DecidableEq E]
    (M : AccessModel E) (S : ApartnessSeparoid E)
    (hrep : ∀ p, M.eval p = true ↔ S.apart p) :
    (enumFromAccessModelWithCost M).1 = (S.maximalSeparations, S.minimalRadons) := by
  rw [enumFromAccessModelWithCost_eq_fromTable]
  have h := enum_from_accessModel_correct M S hrep
  exact Prod.ext h.1 h.2

/-- Total table-entry reads or membership-oracle queries performed by
`enumFromAccessModelWithCost`. -/
noncomputable def enumTotalQueries {E : Type*} [Fintype E] [DecidableEq E] : AccessModel E → ℕ
  | M => (enumFromAccessModelWithCost M).2.queries

/-- Total bit-comparison operations performed by `enumFromAccessModelWithCost` (caching plus
both cached-table dominance scans). -/
noncomputable def enumTotalWork {E : Type*} [Fintype E] [DecidableEq E] : AccessModel E → ℕ
  | M => (enumFromAccessModelWithCost M).2.bitOps

/-- **Proposition 3.7 (Oracle and table-query complexity, `prop:effective`)**:
`fullTable` and `oracle` each make exactly `N_E = 3^n` queries (`O(N_E)`), while `generators`
and `minRadon` make `0` queries. -/
theorem enumTotalQueries_bounds {E : Type*} [Fintype E] [DecidableEq E] :
    (∀ t : DisjointPair E → Bool,
      enumTotalQueries (.fullTable t) = 3 ^ Fintype.card E) ∧
    (∀ q : DisjointPair E → Bool,
      enumTotalQueries (.oracle q) = 3 ^ Fintype.card E) ∧
    (∀ G : List (DisjointPair E),
      enumTotalQueries (.generators G) = 0) ∧
    (∀ R₀ : List (DisjointPair E),
      enumTotalQueries (.minRadon R₀) = 0) := by
  refine ⟨fun t ↦ ?_, fun q ↦ ?_, fun G ↦ ?_, fun R₀ ↦ ?_⟩
  · have h := (cacheListWithCost_spec (.fullTable t) (allDisjointPairs E)).2
    simp [enumTotalQueries, enumFromAccessModelWithCost, h.1, length_allDisjointPairs]
  · have h := (cacheListWithCost_spec (.oracle q) (allDisjointPairs E)).2
    simp [enumTotalQueries, enumFromAccessModelWithCost, h.1, length_allDisjointPairs]
  · have h := (cacheListWithCost_spec (.generators G) (allDisjointPairs E)).2
    simp [enumTotalQueries, enumFromAccessModelWithCost, h.1]
  · have h := (cacheListWithCost_spec (.minRadon R₀) (allDisjointPairs E)).2
    simp [enumTotalQueries, enumFromAccessModelWithCost, h.1]

/-- **Proposition 3.7 (Bit-comparison complexity, `prop:effective`)**: exact step-instrumented
bit-comparison counts of `enumFromAccessModelWithCost` in terms of `n = |E|` and `N_E = 3^n`
(`4 · N_E^2 · n = O(N_E^2 · n)` for `fullTable`/`oracle`, plus `4 · N_E · |G| · n` or
`4 · N_E · |R₀| · n` for `generators`/`minRadon`). -/
theorem enumTotalWork_bounds {E : Type*} [Fintype E] [DecidableEq E] :
    (∀ t : DisjointPair E → Bool,
      enumTotalWork (.fullTable t) = 4 * (3 ^ Fintype.card E) ^ 2 * Fintype.card E) ∧
    (∀ q : DisjointPair E → Bool,
      enumTotalWork (.oracle q) = 4 * (3 ^ Fintype.card E) ^ 2 * Fintype.card E) ∧
    (∀ G : List (DisjointPair E),
      enumTotalWork (.generators G) =
        4 * (3 ^ Fintype.card E) ^ 2 * Fintype.card E +
          4 * 3 ^ Fintype.card E * G.length * Fintype.card E) ∧
    (∀ R₀ : List (DisjointPair E),
      enumTotalWork (.minRadon R₀) =
        4 * (3 ^ Fintype.card E) ^ 2 * Fintype.card E +
          4 * 3 ^ Fintype.card E * R₀.length * Fintype.card E) := by
  have hmax_cost : ∀ (M : AccessModel E),
      (enumMaximalFromCachedWithCost (Fintype.card E)
        (cacheListWithCost M (allDisjointPairs E)).1
        (cacheListWithCost M (allDisjointPairs E)).1).2 =
      (allDisjointPairs E).length *
        ((allDisjointPairs E).length * dominatesWork (Fintype.card E)) :=
    fun M ↦ by
      rw [(cacheListWithCost_spec M (allDisjointPairs E)).1]
      exact (enumMaximalFromCachedWithCost_spec (Fintype.card E) M.eval
        (allDisjointPairs E) (allDisjointPairs E)).2
  have hmin_cost : ∀ (M : AccessModel E),
      (enumMinimalRadonFromCachedWithCost (Fintype.card E)
        (cacheListWithCost M (allDisjointPairs E)).1
        (cacheListWithCost M (allDisjointPairs E)).1).2 =
      (allDisjointPairs E).length *
        ((allDisjointPairs E).length * dominatesWork (Fintype.card E)) :=
    fun M ↦ by
      rw [(cacheListWithCost_spec M (allDisjointPairs E)).1]
      exact (enumMinimalRadonFromCachedWithCost_spec (Fintype.card E) M.eval
        (allDisjointPairs E) (allDisjointPairs E)).2
  refine ⟨fun t ↦ ?_, fun q ↦ ?_, fun G ↦ ?_, fun R₀ ↦ ?_⟩
  · have hc := (cacheListWithCost_spec (.fullTable t) (allDisjointPairs E)).2
    simp only [enumTotalWork, enumFromAccessModelWithCost, hc.2, hmax_cost, hmin_cost,
      length_allDisjointPairs, dominatesWork]
    ring
  · have hc := (cacheListWithCost_spec (.oracle q) (allDisjointPairs E)).2
    simp only [enumTotalWork, enumFromAccessModelWithCost, hc.2, hmax_cost, hmin_cost,
      length_allDisjointPairs, dominatesWork]
    ring
  · have hc := (cacheListWithCost_spec (.generators G) (allDisjointPairs E)).2
    simp only [enumTotalWork, enumFromAccessModelWithCost, hc.2, hmax_cost, hmin_cost,
      length_allDisjointPairs, dominatesWork]
    ring
  · have hc := (cacheListWithCost_spec (.minRadon R₀) (allDisjointPairs E)).2
    simp only [enumTotalWork, enumFromAccessModelWithCost, hc.2, hmax_cost, hmin_cost,
      length_allDisjointPairs, dominatesWork]
    ring

/-! ### Examples 4.8 and 4.9 (`ex:radonlattice`, `ex:largek`) -/

/-- **Example 4.8 (A Radon lattice from a negative presentation, `ex:radonlattice`)**: on
`E = {0, 1, 2, 3}` (`{a, b, c, d}`), the separoid with minimal Radon partitions `({a}, {b, c})`
and `({d}, {b, c})`. -/
def radonLatticeSeparoid : ApartnessSeparoid (Fin 4) :=
  minRadonSeparoid [⟨{0}, {1, 2}, by decide⟩, ⟨{3}, {1, 2}, by decide⟩]

/-- Verification of Example 4.8: the minimal Radon partitions and the four maximal bilateral
separations of `radonLatticeSeparoid`. -/
theorem radonLatticeSeparoid_structure :
    radonLatticeSeparoid.minimalRadons =
      {s({0}, {1, 2}), s({3}, {1, 2})} ∧
    radonLatticeSeparoid.maximalSeparations =
      {s({0, 1, 3}, {2}), s({0, 2}, {1, 3}), s({0, 1}, {2, 3}), s({0, 2, 3}, {1})} := by
  let p1 : DisjointPair (Fin 4) := ⟨{0}, {1, 2}, by decide⟩
  let p2 : DisjointPair (Fin 4) := ⟨{3}, {1, 2}, by decide⟩
  let R₀ : List (DisjointPair (Fin 4)) := [p1, p2]
  have hcr : ∀ p : DisjointPair (Fin 4),
      radonLatticeSeparoid.Cross p ↔
        p1.dominates p ∨ p1.swap.dominates p ∨ p2.dominates p ∨ p2.swap.dominates p := by
    intro p
    change (minRadonSeparoid R₀).Cross p ↔ _
    rw [← memRadonList_eq_true_iff R₀ p]
    simp only [memRadonList, R₀, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, (h | h) | (h | h)⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | h | h)
      · exact ⟨DisjointPair.isBilateral_of_dominates (by decide) h, Or.inl (Or.inl h)⟩
      · exact ⟨DisjointPair.isBilateral_of_dominates (by decide) h, Or.inl (Or.inr h)⟩
      · exact ⟨DisjointPair.isBilateral_of_dominates (by decide) h, Or.inr (Or.inl h)⟩
      · exact ⟨DisjointPair.isBilateral_of_dominates (by decide) h, Or.inr (Or.inr h)⟩
  have hmin_p1 : radonLatticeSeparoid.IsMinimalRadon p1 := by
    rw [radonLatticeSeparoid.isMinimalRadon_iff]
    refine ⟨(hcr p1).mpr (Or.inl (DisjointPair.dominates_refl _)), fun q hqc hqp ↦ ?_⟩
    rcases (hcr q).mp hqc with h | h | h | h
    · exact DisjointPair.dominates_antisymm hqp h
    · exfalso
      have h12 := DisjointPair.dominates_trans h hqp
      exact absurd h12 (by decide)
    · exfalso
      have h12 := DisjointPair.dominates_trans h hqp
      exact absurd h12 (by decide)
    · exfalso
      have h12 := DisjointPair.dominates_trans h hqp
      exact absurd h12 (by decide)
  have hmin_p2 : radonLatticeSeparoid.IsMinimalRadon p2 := by
    rw [radonLatticeSeparoid.isMinimalRadon_iff]
    refine ⟨(hcr p2).mpr (Or.inr (Or.inr (Or.inl (DisjointPair.dominates_refl _)))),
      fun q hqc hqp ↦ ?_⟩
    rcases (hcr q).mp hqc with h | h | h | h
    · exfalso
      have h12 := DisjointPair.dominates_trans h hqp
      exact absurd h12 (by decide)
    · exfalso
      have h12 := DisjointPair.dominates_trans h hqp
      exact absurd h12 (by decide)
    · exact DisjointPair.dominates_antisymm hqp h
    · exfalso
      have h12 := DisjointPair.dominates_trans h hqp
      exact absurd h12 (by decide)
  constructor
  · ext u
    rw [radonLatticeSeparoid.mem_minimalRadons_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hpm, rfl⟩
      obtain ⟨hpc, hpmin⟩ := (radonLatticeSeparoid.isMinimalRadon_iff p).mp hpm
      rcases (hcr p).mp hpc with h | h | h | h
      · have heq := hpmin p1 ((radonLatticeSeparoid.isMinimalRadon_iff _).mp hmin_p1).1 h
        exact Or.inl (by rw [← heq]; rfl)
      · have heq := hpmin p1.swap
          ((radonLatticeSeparoid.cross_swap_iff _).mpr
            ((radonLatticeSeparoid.isMinimalRadon_iff _).mp hmin_p1).1) h
        exact Or.inl (by rw [← heq, DisjointPair.toSym2_swap]; rfl)
      · have heq := hpmin p2 ((radonLatticeSeparoid.isMinimalRadon_iff _).mp hmin_p2).1 h
        exact Or.inr (by rw [← heq]; rfl)
      · have heq := hpmin p2.swap
          ((radonLatticeSeparoid.cross_swap_iff _).mpr
            ((radonLatticeSeparoid.isMinimalRadon_iff _).mp hmin_p2).1) h
        exact Or.inr (by rw [← heq, DisjointPair.toSym2_swap]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨p1, hmin_p1, rfl⟩
      · exact ⟨p2, hmin_p2, rfl⟩
  · let m1 : DisjointPair (Fin 4) := ⟨{0, 1, 3}, {2}, by decide⟩
    let m2 : DisjointPair (Fin 4) := ⟨{0, 2}, {1, 3}, by decide⟩
    let m3 : DisjointPair (Fin 4) := ⟨{0, 1}, {2, 3}, by decide⟩
    let m4 : DisjointPair (Fin 4) := ⟨{0, 2, 3}, {1}, by decide⟩
    have hap : ∀ p : DisjointPair (Fin 4),
        radonLatticeSeparoid.apart p ↔
          ¬ (p1.dominates p ∨ p1.swap.dominates p ∨ p2.dominates p ∨ p2.swap.dominates p) := by
      intro p
      rw [← hcr p, radonLatticeSeparoid.cross_iff, not_not]
    have hmax_part : ∀ m : DisjointPair (Fin 4),
        m.IsBilateral → m.left ∪ m.right = Finset.univ → radonLatticeSeparoid.apart m →
        radonLatticeSeparoid.IsMaximalBilateral m := by
      intro m hmb hmuniv hma
      rw [radonLatticeSeparoid.isMaximalBilateral_iff]
      refine ⟨hmb, hma, fun q _ _ hmq ↦ ?_⟩
      have hql : q.left ⊆ m.left := by
        intro x hx
        have hxu : x ∈ m.left ∪ m.right := hmuniv.symm ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hxu with h | h
        · exact h
        · exact absurd (DisjointPair.dominates_right hmq h) (Finset.disjoint_left.mp q.disjoint hx)
      have hqr : q.right ⊆ m.right := by
        intro x hx
        have hxu : x ∈ m.left ∪ m.right := hmuniv.symm ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hxu with h | h
        · exact absurd (DisjointPair.dominates_left hmq h)
            (Finset.disjoint_right.mp q.disjoint hx)
        · exact h
      exact DisjointPair.ext
        (Finset.Subset.antisymm hql (DisjointPair.dominates_left hmq))
        (Finset.Subset.antisymm hqr (DisjointPair.dominates_right hmq))
    have hm1 : radonLatticeSeparoid.IsMaximalBilateral m1 :=
      hmax_part m1 (by decide) (by decide) ((hap m1).mpr (by decide))
    have hm2 : radonLatticeSeparoid.IsMaximalBilateral m2 :=
      hmax_part m2 (by decide) (by decide) ((hap m2).mpr (by decide))
    have hm3 : radonLatticeSeparoid.IsMaximalBilateral m3 :=
      hmax_part m3 (by decide) (by decide) ((hap m3).mpr (by decide))
    have hm4 : radonLatticeSeparoid.IsMaximalBilateral m4 :=
      hmax_part m4 (by decide) (by decide) ((hap m4).mpr (by decide))
    have hdom_all : ∀ p : DisjointPair (Fin 4), p.IsBilateral → radonLatticeSeparoid.apart p →
        ∃ m ∈ [m1, m1.swap, m2, m2.swap, m3, m3.swap, m4, m4.swap], p.dominates m := by
      intro p hpb hpa
      have hna := (hap p).mp hpa
      have hbi := DisjointPair.isBilateral_iff.mp hpb
      have hnot12A : ¬ ((1 : Fin 4) ∈ p.left ∧ (2 : Fin 4) ∈ p.left) := by
        rintro ⟨h1, h2⟩
        obtain ⟨b, hb⟩ := hbi.2
        fin_cases b
        · exact hna (Or.inr (Or.inl (DisjointPair.dominates_mk
            (fun x hx ↦ by
              simp only [p1, DisjointPair.swap_left, Finset.mem_insert,
                Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
            (fun x hx ↦ by
              simp only [p1, DisjointPair.swap_right, Finset.mem_singleton] at hx
              exact hx ▸ hb))))
        · exact Finset.disjoint_left.mp p.disjoint h1 hb
        · exact Finset.disjoint_left.mp p.disjoint h2 hb
        · exact hna (Or.inr (Or.inr (Or.inr (DisjointPair.dominates_mk
            (fun x hx ↦ by
              simp only [p2, DisjointPair.swap_left, Finset.mem_insert,
                Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
            (fun x hx ↦ by
              simp only [p2, DisjointPair.swap_right, Finset.mem_singleton] at hx
              exact hx ▸ hb)))))
      have hnot12B : ¬ ((1 : Fin 4) ∈ p.right ∧ (2 : Fin 4) ∈ p.right) := by
        rintro ⟨h1, h2⟩
        obtain ⟨a, ha⟩ := hbi.1
        fin_cases a
        · exact hna (Or.inl (DisjointPair.dominates_mk
            (fun x hx ↦ by
              simp only [p1, Finset.mem_singleton] at hx
              exact hx ▸ ha)
            (fun x hx ↦ by
              simp only [p1, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)))
        · exact Finset.disjoint_left.mp p.disjoint ha h1
        · exact Finset.disjoint_left.mp p.disjoint ha h2
        · exact hna (Or.inr (Or.inr (Or.inl (DisjointPair.dominates_mk
            (fun x hx ↦ by
              simp only [p2, Finset.mem_singleton] at hx
              exact hx ▸ ha)
            (fun x hx ↦ by
              simp only [p2, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)))))
      have hdom_by : ∀ (m : DisjointPair (Fin 4)),
          (∀ x : Fin 4, x ∈ p.left → x ∈ m.left) → (∀ x : Fin 4, x ∈ p.right → x ∈ m.right) →
          p.dominates m := fun m hL hR ↦ DisjointPair.dominates_mk hL hR
      have hsplit : ∀ (h2A : (2 : Fin 4) ∉ p.left) (h1B : (1 : Fin 4) ∉ p.right),
          ∃ m ∈ [m1, m1.swap, m2, m2.swap, m3, m3.swap, m4, m4.swap], p.dominates m := by
        intro h2A h1B
        by_cases h0B : (0 : Fin 4) ∈ p.right
        · have h0A : (0 : Fin 4) ∉ p.left := Finset.disjoint_right.mp p.disjoint h0B
          by_cases h3B : (3 : Fin 4) ∈ p.right
          · have h3A : (3 : Fin 4) ∉ p.left := Finset.disjoint_right.mp p.disjoint h3B
            refine ⟨m4.swap, by simp, hdom_by m4.swap
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
          · refine ⟨m2.swap, by simp, hdom_by m2.swap
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
        · by_cases h3B : (3 : Fin 4) ∈ p.right
          · have h3A : (3 : Fin 4) ∉ p.left := Finset.disjoint_right.mp p.disjoint h3B
            refine ⟨m3, by simp, hdom_by m3
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
          · refine ⟨m1, by simp, hdom_by m1
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
              (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
      by_cases h1A : (1 : Fin 4) ∈ p.left
      · exact hsplit (fun h2 ↦ hnot12A ⟨h1A, h2⟩) (Finset.disjoint_left.mp p.disjoint h1A)
      · by_cases h2B : (2 : Fin 4) ∈ p.right
        · exact hsplit (Finset.disjoint_right.mp p.disjoint h2B) (fun h1 ↦ hnot12B ⟨h1, h2B⟩)
        · by_cases h0B : (0 : Fin 4) ∈ p.right
          · have h0A : (0 : Fin 4) ∉ p.left := Finset.disjoint_right.mp p.disjoint h0B
            by_cases h3B : (3 : Fin 4) ∈ p.right
            · have h3A : (3 : Fin 4) ∉ p.left := Finset.disjoint_right.mp p.disjoint h3B
              refine ⟨m1.swap, by simp, hdom_by m1.swap
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
            · refine ⟨m3.swap, by simp, hdom_by m3.swap
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
          · by_cases h3B : (3 : Fin 4) ∈ p.right
            · have h3A : (3 : Fin 4) ∉ p.left := Finset.disjoint_right.mp p.disjoint h3B
              refine ⟨m2, by simp, hdom_by m2
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
            · refine ⟨m4, by simp, hdom_by m4
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx ‹_› | decide)⟩
    ext u
    rw [radonLatticeSeparoid.mem_maximalSeparations_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hpm, rfl⟩
      obtain ⟨hpb, hpa, hpmax⟩ := (radonLatticeSeparoid.isMaximalBilateral_iff p).mp hpm
      obtain ⟨m, hm_mem, hpm_dom⟩ := hdom_all p hpb hpa
      have hm_max : radonLatticeSeparoid.IsMaximalBilateral m := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
        rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hm1
        · exact (radonLatticeSeparoid.isMaximalBilateral_swap_iff _).mpr hm1
        · exact hm2
        · exact (radonLatticeSeparoid.isMaximalBilateral_swap_iff _).mpr hm2
        · exact hm3
        · exact (radonLatticeSeparoid.isMaximalBilateral_swap_iff _).mpr hm3
        · exact hm4
        · exact (radonLatticeSeparoid.isMaximalBilateral_swap_iff _).mpr hm4
      have hmb := ((radonLatticeSeparoid.isMaximalBilateral_iff m).mp hm_max).1
      have hma := ((radonLatticeSeparoid.isMaximalBilateral_iff m).mp hm_max).2.1
      have heq : m = p := hpmax m hmb hma hpm_dom
      subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl (DisjointPair.toSym2_swap m1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl (DisjointPair.toSym2_swap m2))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl (DisjointPair.toSym2_swap m3)))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inr (DisjointPair.toSym2_swap m4)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨m1, hm1, rfl⟩
      · exact ⟨m2, hm2, rfl⟩
      · exact ⟨m3, hm3, rfl⟩
      · exact ⟨m4, hm4, rfl⟩

/-- **Example 4.9 (`ex:largek`)**: for the `d`-dimensional simploid `σ^d` on `d + 1` sites,
`|M_{σ^d}| = 2^d - 1`. -/
theorem card_maximalSeparations_simploid (d : ℕ) :
    (ApartnessSeparoid.simploid d).maximalSeparations.card = 2 ^ d - 1 := by
  classical
  let S := ApartnessSeparoid.simploid d
  have hmax : ∀ p : DisjointPair (Fin (d + 1)),
      S.IsMaximalBilateral p ↔ p.IsBilateral ∧ p.right = p.leftᶜ := by
    intro p
    rw [S.isMaximalBilateral_iff]
    constructor
    · rintro ⟨hb, _, hmax⟩
      refine ⟨hb, ?_⟩
      have hdom : p.dominates ⟨p.left, p.leftᶜ, disjoint_compl_right⟩ :=
        DisjointPair.dominates_mk Finset.Subset.rfl
          (Finset.subset_compl_iff_disjoint_left.mpr p.disjoint)
      have hbi :
          (⟨p.left, p.leftᶜ, disjoint_compl_right⟩ : DisjointPair (Fin (d + 1))).IsBilateral :=
        DisjointPair.isBilateral_iff.mpr
          ⟨(DisjointPair.isBilateral_iff.mp hb).1,
            (DisjointPair.isBilateral_iff.mp hb).2.mono (DisjointPair.dominates_right hdom)⟩
      have heq := hmax ⟨p.left, p.leftᶜ, disjoint_compl_right⟩ hbi
        (ApartnessSeparoid.simploid_apart d _) hdom
      exact (congrArg DisjointPair.right heq).symm
    · rintro ⟨hb, hrc⟩
      refine ⟨hb, ApartnessSeparoid.simploid_apart d p, fun q _ _ hpq ↦ ?_⟩
      have hql : q.left ⊆ p.left := by
        intro x hx
        by_contra hxn
        have hx' : x ∈ p.right := by rw [hrc]; exact Finset.mem_compl.mpr hxn
        exact Finset.disjoint_left.mp q.disjoint hx (DisjointPair.dominates_right hpq hx')
      have hqr : q.right ⊆ p.right := by
        rw [hrc]
        exact Finset.subset_compl_iff_disjoint_left.mpr
          (Finset.disjoint_of_subset_left (DisjointPair.dominates_left hpq) q.disjoint)
      exact DisjointPair.ext
        (Finset.Subset.antisymm hql (DisjointPair.dominates_left hpq))
        (Finset.Subset.antisymm hqr (DisjointPair.dominates_right hpq))
  let ordMax : Finset (DisjointPair (Fin (d + 1))) :=
    Finset.univ.filter S.IsMaximalBilateral
  have hcard_ord : ordMax.card = 2 ^ (d + 1) - 2 := by
    let proper : Finset (Finset (Fin (d + 1))) :=
      Finset.univ.filter fun A ↦ A.Nonempty ∧ A ≠ Finset.univ
    have hbij : ordMax.card = proper.card := by
      refine Finset.card_bij (fun p _ ↦ p.left) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun A hA ↦ ?_)
      · have hmp := (hmax p).mp (Finset.mem_filter.mp hp).2
        have hbi := DisjointPair.isBilateral_iff.mp hmp.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi.1, fun huniv ↦ ?_⟩
        have hr0 : p.right = ∅ := by rw [hmp.2, huniv, Finset.compl_univ]
        exact hbi.2.ne_empty hr0
      · have h1 := (hmax p₁).mp (Finset.mem_filter.mp hp₁).2
        have h2 := (hmax p₂).mp (Finset.mem_filter.mp hp₂).2
        exact DisjointPair.ext heq (by rw [h1.2, h2.2, heq])
      · have hAp := (Finset.mem_filter.mp hA).2
        have hAc : Aᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0
          exact hAp.2 (by simpa using congrArg Compl.compl h0)
        refine ⟨⟨A, Aᶜ, disjoint_compl_right⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hmax _).mpr ⟨DisjointPair.isBilateral_iff.mpr ⟨hAp.1, hAc⟩, rfl⟩⟩,
          rfl⟩
    rw [hbij]
    have hpart : proper = (Finset.univ \ {∅, Finset.univ}) := by
      ext A
      simp [proper, Finset.nonempty_iff_ne_empty]
    rw [hpart, Finset.card_sdiff]
    have hsub : ({∅, Finset.univ} : Finset (Finset (Fin (d + 1)))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hne : (∅ : Finset (Fin (d + 1))) ≠ Finset.univ := by
      intro h
      have h0 : (0 : Fin (d + 1)) ∈ (∅ : Finset (Fin (d + 1))) := h ▸ Finset.mem_univ 0
      simp at h0
    rw [Finset.card_pair hne]
  have htwo : 2 * S.maximalSeparations.card = ordMax.card := by
    have hM_eq : S.maximalSeparations = ordMax.image DisjointPair.toSym2 := by
      ext u
      simp [S.mem_maximalSeparations_iff, ordMax]
    rw [hM_eq]
    have hfiber : ∀ u ∈ ordMax.image DisjointPair.toSym2,
        (ordMax.filter fun p ↦ p.toSym2 = u).card = 2 := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      have hp_max := (Finset.mem_filter.mp hp).2
      have hswap_mem : p.swap ∈ ordMax :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.isMaximalBilateral_swap_iff p).mpr hp_max⟩
      have heq : (ordMax.filter fun q ↦ q.toSym2 = p.toSym2) = {p, p.swap} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          DisjointPair.toSym2_eq_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [heq, Finset.card_pair
        (DisjointPair.swap_ne_self_of_isBilateral ((S.isMaximalBilateral_iff p).mp hp_max).1).symm]
    have hsum := Finset.card_eq_sum_card_image DisjointPair.toSym2 ordMax
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  dsimp only [S] at htwo
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  have hge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

attribute [nolint defsWithUnderscore]
  AccessModel.eval
  AccessModel.evalWithCost
  allDisjointPairs
  apartnessEquivAcyclic
  cacheListWithCost
  dominatesWithCost
  dominatesWork
  enumFromAccessModelWithCost
  enumMaximalFromCachedWithCost
  enumMaximalFromTable
  enumMinimalRadonFromCachedWithCost
  enumMinimalRadonFromTable
  enumTotalQueries
  enumTotalWork
  memClosureList
  memClosureListAuxWithCost
  memClosureListWithCost
  memClosureListWork
  memRadonList
  memRadonListAuxWithCost
  memRadonListWithCost
  memRadonListWork
  minRadonSeparoid
  radonLatticeSeparoid
  scanMaximalInnerWithCost
  scanMinimalRadonInnerWithCost

end Papers.arxiv_2606_12676
