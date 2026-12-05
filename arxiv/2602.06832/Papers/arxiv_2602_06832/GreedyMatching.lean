module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.Model

/-!
# Greedy Seeded Graph Matching Algorithm

Formalization of the greedy neighborhood-overlap seeded graph matching algorithm
(`alg:greedy_matching`) and its cycle-step score inequality
from Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded graph matching*
(`arXiv:2602.06832`).

## Main declarations

- `IsGreedyOrder`, `greedyMatchPairs`, `greedyMatchingOfOrderFun`, `greedyMatchingOfOrder`,
  `mem_greedyMatchPairs_iff_greedyMatchingOfOrder`, `overlapScore_le_of_greedyMatchPairs_first`,
  `IsGreedyOutput`, `canonicalGreedyOrder`, `greedyEstimator`.
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

section GreedyMatching

/-- A list of unrevealed candidate pairs is a greedy ordering if it enumerates every pair
`(u, v) ∈ U × (V \ π_R(R))` once in nonincreasing order of `overlapScore`. -/
def IsGreedyOrder {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V) (L : List (unrevealedSet R × unrevealedTarget R πR)) : Prop :=
  L.Nodup ∧ (∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L) ∧
    L.Pairwise fun p q ↦ overlapScore A B R πR q.1.1 q.2.1 ≤ overlapScore A B R πR p.1.1 p.2.1

/-- Greedy matching sweep over an ordered candidate list `L` given sets of already-matched
left and right vertices. -/
def greedyMatchPairs {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (usedL : Finset (unrevealedSet R))
    (usedR : Finset (unrevealedTarget R πR)) :
    List (unrevealedSet R × unrevealedTarget R πR) →
      List (unrevealedSet R × unrevealedTarget R πR)
  | [] => []
  | (u, v) :: rest =>
    if u ∈ usedL ∨ v ∈ usedR then
      greedyMatchPairs R πR usedL usedR rest
    else
      (u, v) :: greedyMatchPairs R πR (insert u usedL) (insert v usedR) rest

lemma mem_greedyMatchPairs_imp {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} {usedL : Finset (unrevealedSet R)}
    {usedR : Finset (unrevealedTarget R πR)}
    {L : List (unrevealedSet R × unrevealedTarget R πR)}
    {p : unrevealedSet R × unrevealedTarget R πR}
    (hp : p ∈ greedyMatchPairs R πR usedL usedR L) :
    p ∈ L ∧ p.1 ∉ usedL ∧ p.2 ∉ usedR := by
  induction L generalizing usedL usedR with
  | nil => simp [greedyMatchPairs] at hp
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    simp only [greedyMatchPairs] at hp
    split_ifs at hp with hused
    · obtain ⟨htl, huL, hvR⟩ := ih hp
      exact ⟨List.mem_cons_of_mem _ htl, huL, hvR⟩
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨List.mem_cons_self, by tauto⟩
      · obtain ⟨htl', huL, hvR⟩ := ih htl
        exact ⟨List.mem_cons_of_mem _ htl',
          fun hmem ↦ huL (Finset.mem_insert_of_mem hmem),
          fun hmem ↦ hvR (Finset.mem_insert_of_mem hmem)⟩

lemma greedyMatchPairs_nodup_fst_snd {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (usedL : Finset (unrevealedSet R))
    (usedR : Finset (unrevealedTarget R πR))
    (L : List (unrevealedSet R × unrevealedTarget R πR)) :
    ((greedyMatchPairs R πR usedL usedR L).map Prod.fst).Nodup ∧
      ((greedyMatchPairs R πR usedL usedR L).map Prod.snd).Nodup := by
  induction L generalizing usedL usedR with
  | nil => simp [greedyMatchPairs]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    simp only [greedyMatchPairs]
    split_ifs with hused
    · exact ih usedL usedR
    · obtain ⟨ih1, ih2⟩ := ih (insert u usedL) (insert v usedR)
      simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, not_exists, not_and]
      refine ⟨⟨fun u' v' hmem heq ↦ ?_, ih1⟩, ⟨fun u' v' hmem heq ↦ ?_, ih2⟩⟩
      · have h := (mem_greedyMatchPairs_imp hmem).2.1
        subst heq; exact h (Finset.mem_insert_self u' usedL)
      · have h := (mem_greedyMatchPairs_imp hmem).2.2
        subst heq; exact h (Finset.mem_insert_self v' usedR)

lemma greedyMatchPairs_card_cover {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} (usedL : Finset (unrevealedSet R))
    (usedR : Finset (unrevealedTarget R πR))
    (L : List (unrevealedSet R × unrevealedTarget R πR)) :
    (∀ u ∉ usedL, ∀ v ∉ usedR, (u, v) ∈ L) →
    usedL.card = usedR.card →
    Fintype.card (unrevealedSet R) = Fintype.card (unrevealedTarget R πR) →
    (∀ u : unrevealedSet R, u ∈ usedL ∨ ∃ v, (u, v) ∈ greedyMatchPairs R πR usedL usedR L) ∧
      (∀ v : unrevealedTarget R πR, v ∈ usedR ∨
        ∃ u, (u, v) ∈ greedyMatchPairs R πR usedL usedR L) := by
  intro hcov hcardeq htot
  induction L generalizing usedL usedR with
  | nil =>
    have hLfull : usedL = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      by_contra hnot
      push Not at hnot
      obtain ⟨u, hu⟩ := hnot
      have hR_lt : usedR.card < Fintype.card (unrevealedTarget R πR) := by
        rw [← htot, ← hcardeq]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hfull ↦
          hu (hfull ▸ Finset.mem_univ u))
      have hR_ne : usedR ≠ Finset.univ := fun hfull ↦ by
        rw [hfull, Finset.card_univ] at hR_lt
        exact lt_irrefl _ hR_lt
      have hnotR : ∃ v : unrevealedTarget R πR, v ∉ usedR := by
        by_contra hnone
        push Not at hnone
        exact hR_ne (Finset.eq_univ_iff_forall.mpr hnone)
      obtain ⟨v, hv⟩ := hnotR
      exact List.not_mem_nil (hcov u hu v hv)
    have hRfull : usedR = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      by_contra hnot
      push Not at hnot
      obtain ⟨v, hv⟩ := hnot
      have hlt : usedR.card < Fintype.card (unrevealedTarget R πR) :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq ↦ hv (heq ▸ Finset.mem_univ v))
      rw [← htot, ← hcardeq, hLfull, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    exact ⟨fun u ↦ Or.inl (hLfull ▸ Finset.mem_univ u),
      fun v ↦ Or.inl (hRfull ▸ Finset.mem_univ v)⟩
  | @cons hd tl ih =>
    rcases hd with ⟨u₀, v₀⟩
    simp only [greedyMatchPairs]
    split_ifs with hused
    · have hcov' : ∀ u ∉ usedL, ∀ v ∉ usedR, (u, v) ∈ tl := fun u hu v hv ↦ by
        rcases List.mem_cons.mp (hcov u hu v hv) with heq | htl
        · exfalso; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; tauto
        · exact htl
      exact ih usedL usedR hcov' hcardeq
    · push Not at hused
      have hcov' : ∀ u ∉ insert u₀ usedL, ∀ v ∉ insert v₀ usedR, (u, v) ∈ tl :=
        fun u hu v hv ↦ by
          have hu' : u ∉ usedL := fun h ↦ hu (Finset.mem_insert_of_mem h)
          have hv' : v ∉ usedR := fun h ↦ hv (Finset.mem_insert_of_mem h)
          rcases List.mem_cons.mp (hcov u hu' v hv') with heq | htl
          · exfalso; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hu (Finset.mem_insert_self u usedL)
          · exact htl
      have hcard' : (insert u₀ usedL).card = (insert v₀ usedR).card := by
        rw [Finset.card_insert_of_notMem hused.1, Finset.card_insert_of_notMem hused.2, hcardeq]
      obtain ⟨ihL, ihR⟩ := ih (insert u₀ usedL) (insert v₀ usedR) hcov' hcard'
      constructor
      · intro u
        rcases ihL u with hu | ⟨v, hv⟩
        · rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Or.inr ⟨v₀, List.mem_cons_self⟩
          · exact Or.inl hu'
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩
      · intro v
        rcases ihR v with hv | ⟨u, hu⟩
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Or.inr ⟨u₀, List.mem_cons_self⟩
          · exact Or.inl hv'
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu⟩

lemma greedyMatchingOfOrder_exists {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    (L : List (unrevealedSet R × unrevealedTarget R πR))
    (hcov : ∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L)
    (u : unrevealedSet R) :
    ∃ v : unrevealedTarget R πR, (u, v) ∈ greedyMatchPairs R πR ∅ ∅ L := by
  have htot : Fintype.card (unrevealedSet R) = Fintype.card (unrevealedTarget R πR) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact (card_unrevealedTarget_eq_card_unrevealedSet hinj).symm
  have hcover := greedyMatchPairs_card_cover (R := R) (πR := πR) ∅ ∅ L
    (fun u _ v _ ↦ hcov (u, v)) rfl htot
  rcases hcover.1 u with hmem | h
  · exact absurd hmem (Finset.notMem_empty u)
  · exact h

/-- Underlying function extracting the match assigned to `u` by `greedyMatchPairs`. -/
noncomputable def greedyMatchingOfOrderFun {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    (L : List (unrevealedSet R × unrevealedTarget R πR))
    (hcov : ∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L)
    (u : unrevealedSet R) : unrevealedTarget R πR :=
  Classical.choose (greedyMatchingOfOrder_exists R πR hinj L hcov u)

lemma greedyMatchingOfOrderFun_mem {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    (L : List (unrevealedSet R × unrevealedTarget R πR))
    (hcov : ∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L)
    (u : unrevealedSet R) :
    (u, greedyMatchingOfOrderFun R πR hinj L hcov u) ∈ greedyMatchPairs R πR ∅ ∅ L :=
  Classical.choose_spec (greedyMatchingOfOrder_exists R πR hinj L hcov u)

lemma greedyMatchingOfOrderFun_bijective {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    (L : List (unrevealedSet R × unrevealedTarget R πR))
    (hcov : ∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L) :
    Function.Bijective (greedyMatchingOfOrderFun R πR hinj L hcov) := by
  classical
  have htot : Fintype.card (unrevealedSet R) = Fintype.card (unrevealedTarget R πR) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact (card_unrevealedTarget_eq_card_unrevealedSet hinj).symm
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u₁ u₂ heq ↦ ?_, htot⟩
  have hnodup := (greedyMatchPairs_nodup_fst_snd R πR ∅ ∅ L).2
  have h1 := greedyMatchingOfOrderFun_mem R πR hinj L hcov u₁
  have h2 := greedyMatchingOfOrderFun_mem R πR hinj L hcov u₂
  rw [heq] at h1
  obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp h2
  have hij : i = j := by
    by_contra hne
    rw [List.nodup_iff_pairwise_ne] at hnodup
    have hpw := List.pairwise_iff_getElem.mp hnodup
    have hi' : i < ((greedyMatchPairs R πR ∅ ∅ L).map Prod.snd).length := by simp [hi]
    have hj' : j < ((greedyMatchPairs R πR ∅ ∅ L).map Prod.snd).length := by simp [hj]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hpw i j hi' hj' hlt ?_
      simpa only [List.getElem_map] using
        (congrArg Prod.snd heqi).trans (congrArg Prod.snd heqj).symm
    · refine hpw j i hj' hi' hgt ?_
      simpa only [List.getElem_map] using
        (congrArg Prod.snd heqj).trans (congrArg Prod.snd heqi).symm
  subst hij
  exact (Prod.mk.inj (heqi.symm.trans heqj)).1

/-- Extracts the unrevealed bijection `U ≃ unrevealedTarget R πR` from a complete greedy
sweep when `Set.InjOn πR R`. -/
noncomputable def greedyMatchingOfOrder {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    (L : List (unrevealedSet R × unrevealedTarget R πR))
    (hcov : ∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L) :
    unrevealedSet R ≃ unrevealedTarget R πR :=
  Equiv.ofBijective (greedyMatchingOfOrderFun R πR hinj L hcov)
    (greedyMatchingOfOrderFun_bijective R πR hinj L hcov)

private lemma greedyMatchingOfOrder_mem_aux {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    (L : List (unrevealedSet R × unrevealedTarget R πR))
    (hcov : ∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L)
    (u : unrevealedSet R) :
    (u, greedyMatchingOfOrder R πR hinj L hcov u) ∈ greedyMatchPairs R πR ∅ ∅ L :=
  greedyMatchingOfOrderFun_mem R πR hinj L hcov u

lemma mem_greedyMatchPairs_iff_greedyMatchingOfOrder {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} (hinj : Set.InjOn πR R)
    {L : List (unrevealedSet R × unrevealedTarget R πR)}
    (hcov : ∀ p : unrevealedSet R × unrevealedTarget R πR, p ∈ L)
    (u : unrevealedSet R) (v : unrevealedTarget R πR) :
    (u, v) ∈ greedyMatchPairs R πR ∅ ∅ L ↔
      greedyMatchingOfOrder R πR hinj L hcov u = v := by
  classical
  constructor
  · intro huv
    have hspec := greedyMatchingOfOrder_mem_aux R πR hinj L hcov u
    have hnodup := (greedyMatchPairs_nodup_fst_snd R πR ∅ ∅ L).1
    obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp huv
    obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp hspec
    have hij : i = j := by
      by_contra hne
      rw [List.nodup_iff_pairwise_ne] at hnodup
      have hpw := List.pairwise_iff_getElem.mp hnodup
      have hi' : i < ((greedyMatchPairs R πR ∅ ∅ L).map Prod.fst).length := by simp [hi]
      have hj' : j < ((greedyMatchPairs R πR ∅ ∅ L).map Prod.fst).length := by simp [hj]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine hpw i j hi' hj' hlt ?_
        simpa only [List.getElem_map] using
          (congrArg Prod.fst heqi).trans (congrArg Prod.fst heqj).symm
      · refine hpw j i hj' hi' hgt ?_
        simpa only [List.getElem_map] using
          (congrArg Prod.fst heqj).trans (congrArg Prod.fst heqi).symm
    subst hij
    exact (Prod.mk.inj (heqj.symm.trans heqi)).2
  · intro heq
    subst heq
    exact greedyMatchingOfOrder_mem_aux R πR hinj L hcov u

/-- Inductive invariant on greedy sweeps: if `q` appears in `L` and `q ∉ M`, then either `q`
collides with initial `usedL`/`usedR` or some pair `r ∈ M` strictly preceding `q` shares `q.1`
or `q.2`. -/
private lemma exists_earlier_match_preceding {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V}
    {usedL : Finset (unrevealedSet R)} {usedR : Finset (unrevealedTarget R πR)}
    {L : List (unrevealedSet R × unrevealedTarget R πR)}
    {q : unrevealedSet R × unrevealedTarget R πR}
    (hqL : q ∈ L) (hqnot : q ∉ greedyMatchPairs R πR usedL usedR L) :
    (q.1 ∈ usedL ∨ q.2 ∈ usedR) ∨
      ∃ r ∈ greedyMatchPairs R πR usedL usedR L,
        (r.1 = q.1 ∨ r.2 = q.2) ∧
        ∀ j : ℕ, (hj : j < L.length) → L[j] = q →
          ∃ (k : ℕ) (hk : k < L.length), k < j ∧ L[k] = r := by
  induction L generalizing usedL usedR with
  | nil => simp at hqL
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    simp only [greedyMatchPairs] at hqnot ⊢
    by_cases hhd : (u, v) = q
    · rcases Prod.mk.inj hhd with ⟨rfl, rfl⟩
      split_ifs at hqnot with hused
      · exact Or.inl hused
      · exfalso; exact hqnot List.mem_cons_self
    · have hq_tl : q ∈ tl := (List.mem_cons.mp hqL).resolve_left (Ne.symm hhd)
      by_cases hused : u ∈ usedL ∨ v ∈ usedR
      · have hqnot' : q ∉ greedyMatchPairs R πR usedL usedR tl := by
          simpa [hused] using hqnot
        rcases ih hq_tl hqnot' with hinit | ⟨r, hrM, hreq, hidx⟩
        · exact Or.inl hinit
        · refine Or.inr ⟨r, by simpa [hused] using hrM, hreq, fun j hj hLj ↦ ?_⟩
          cases j with
          | zero => exact absurd hLj hhd
          | succ j' =>
            obtain ⟨k', hk', hk'_lt, htk'⟩ :=
              hidx j' (Nat.lt_of_succ_lt_succ hj) (by simpa using hLj)
            exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hk'_lt, by simpa using htk'⟩
      · have hqnot_tl : q ∉ greedyMatchPairs R πR (insert u usedL) (insert v usedR) tl := by
          intro h
          apply hqnot
          simpa [hused] using List.mem_cons_of_mem _ h
        rcases ih hq_tl hqnot_tl with (hu | hv) | ⟨r, hrM, hreq, hidx⟩
        · rcases Finset.mem_insert.mp hu with hqu | hqu'
          · refine Or.inr ⟨(u, v), by simp [hused], Or.inl hqu.symm, fun j hj hLj ↦ ?_⟩
            cases j with
            | zero => exact absurd hLj hhd
            | succ j' => exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ j', rfl⟩
          · exact Or.inl (Or.inl hqu')
        · rcases Finset.mem_insert.mp hv with hqv | hqv'
          · refine Or.inr ⟨(u, v), by simp [hused], Or.inr hqv.symm, fun j hj hLj ↦ ?_⟩
            cases j with
            | zero => exact absurd hLj hhd
            | succ j' => exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ j', rfl⟩
          · exact Or.inl (Or.inr hqv')
        · refine Or.inr ⟨r, by simp [hused, hrM], hreq, fun j hj hLj ↦ ?_⟩
          cases j with
          | zero => exact absurd hLj hhd
          | succ j' =>
            obtain ⟨k', hk', hk'_lt, htk'⟩ :=
              hidx j' (Nat.lt_of_succ_lt_succ hj) (by simpa using hLj)
            exact ⟨k' + 1, Nat.succ_lt_succ hk', Nat.succ_lt_succ hk'_lt, by simpa using htk'⟩

/-- Key cycle-step lemma for `th:greedy_SBM`: given any nonempty subset `S ⊆ U` and target
subset `T` with `T ⊆ πU(S)` (`∀ v ∈ T, ∃ u ∈ S, πU u = v`), if `u₀ ∈ S` is the vertex whose
matched pair `(u₀, πU u₀)` appears earliest in `L`, then for every `v₀ ∈ T`, `(u₀, v₀)` cannot
precede `(u₀, πU u₀)` in `L`, so `overlapScore A B R πR u₀ v₀ ≤ overlapScore A B R πR u₀ (πU u₀)`.
-/
lemma overlapScore_le_of_greedyMatchPairs_first {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} {R : Finset V} {πR : V → V} (hinj : Set.InjOn πR R)
    {L : List (unrevealedSet R × unrevealedTarget R πR)}
    (hord : IsGreedyOrder A B R πR L)
    {S : Finset (unrevealedSet R)} {T : Finset (unrevealedTarget R πR)}
    (hS : S.Nonempty)
    (hTS : ∀ v ∈ T, ∃ u ∈ S, greedyMatchingOfOrder R πR hinj L hord.2.1 u = v) :
    ∃ u₀ ∈ S, ∀ v₀ ∈ T,
      overlapScore A B R πR u₀.1 v₀.1 ≤
        overlapScore A B R πR u₀.1 (greedyMatchingOfOrder R πR hinj L hord.2.1 u₀).1 := by
  classical
  let πU := greedyMatchingOfOrder R πR hinj L hord.2.1
  let M := greedyMatchPairs R πR ∅ ∅ L
  let L_S := L.filter fun p ↦ p.1 ∈ S ∧ p.2 = πU p.1
  have hL_S_ne : L_S ≠ [] := by
    obtain ⟨u₁, hu₁⟩ := hS
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hord.2.1 (u₁, πU u₁), by simp [hu₁]⟩)
  cases hL : L_S with
  | nil => exact absurd hL hL_S_ne
  | cons p₀ rest_S =>
    have hp₀_mem : p₀ ∈ L_S := hL ▸ List.mem_cons_self
    have hp₀_props := List.mem_filter.mp hp₀_mem
    have hp₀L : p₀ ∈ L := hp₀_props.1
    have hp₀_pred : p₀.1 ∈ S ∧ p₀.2 = πU p₀.1 := by simpa using hp₀_props.2
    have hp₀S : p₀.1 ∈ S := hp₀_pred.1
    have hp₀_eq : p₀.2 = πU p₀.1 := hp₀_pred.2
    obtain ⟨j₀, hj₀, hLj₀⟩ := List.mem_iff_getElem.mp hp₀L
    have hj₀_min : ∀ k (hk : k < L.length), L[k] ∈ L_S → j₀ ≤ k := by
      intro k hk hkLS
      by_contra hlt
      push Not at hlt
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hp₀L
      have hlen : l₁.length = j₀ := by
        have hlen_eq := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at hlen_eq
        have hj' : l₁.length < L.length := by omega
        have hget : L[l₁.length] = p₀ := by
          have := congrArg (fun M : List _ ↦ M[l₁.length]?) hsplit
          simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at this
          rw [List.getElem?_eq_getElem hj'] at this
          exact Option.some.inj this
        have hinj_get := List.nodup_iff_injective_getElem.mp hord.1
        have hfin : (⟨l₁.length, hj'⟩ : Fin L.length) = ⟨j₀, hj₀⟩ :=
          hinj_get (hget.trans hLj₀.symm)
        exact congrArg Fin.val hfin
      have hk_l1 : k < l₁.length := hlen ▸ hlt
      have hLk_in_l1 : L[k] ∈ l₁ := by
        have hget : L[k] = l₁[k] := by
          have := congrArg (fun M : List _ ↦ M[k]?) hsplit
          rw [List.getElem?_append_left hk_l1, List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem hk_l1] at this
          exact Option.some.inj this
        rw [hget]
        exact List.getElem_mem hk_l1
      have hfilt : L_S =
          (l₁.filter fun p ↦ p.1 ∈ S ∧ p.2 = πU p.1) ++ [p₀] ++
            (l₂.filter fun p ↦ p.1 ∈ S ∧ p.2 = πU p.1) := by
        have := congrArg (List.filter fun p ↦ p.1 ∈ S ∧ p.2 = πU p.1) hsplit
        simpa [L_S, hp₀S, hp₀_eq, List.append_assoc] using this
      have hLk_filt : L[k] ∈ l₁.filter fun p ↦ p.1 ∈ S ∧ p.2 = πU p.1 :=
        List.mem_filter.mpr ⟨hLk_in_l1, (List.mem_filter.mp hkLS).2⟩
      cases hfl : l₁.filter (fun p ↦ p.1 ∈ S ∧ p.2 = πU p.1) with
      | nil =>
        rw [hfl] at hLk_filt
        exact List.not_mem_nil hLk_filt
      | cons hd tl =>
        rw [hL, hfl, List.append_assoc] at hfilt
        simp only [List.cons_append, List.cons.injEq] at hfilt
        have hnodup_LS : (p₀ :: rest_S).Nodup := hL ▸ hord.1.filter _
        have hp₀_not_rest : p₀ ∉ rest_S := (List.nodup_cons.mp hnodup_LS).1
        rw [hfilt.2] at hp₀_not_rest
        have hmem_tail :
            p₀ ∈ tl ++ p₀ :: List.filter (fun p ↦ decide (p.1 ∈ S ∧ p.2 = πU p.1)) l₂ :=
          List.mem_append.mpr (Or.inr List.mem_cons_self)
        exact hp₀_not_rest hmem_tail
    refine ⟨p₀.1, hp₀S, fun v₀ hv₀ ↦ ?_⟩
    by_cases hv₀_eq : v₀ = πU p₀.1
    · rw [hv₀_eq]
    · have hqL : (p₀.1, v₀) ∈ L := hord.2.1 (p₀.1, v₀)
      obtain ⟨iq, hiq, hLiq⟩ := List.mem_iff_getElem.mp hqL
      have hj₀_lt_iq : j₀ < iq := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hiq_lt_j₀
        · have heq : (p₀.1, v₀) = p₀ := hLiq.symm.trans hLj₀
          exact hv₀_eq ((Prod.ext_iff.mp heq).2.trans hp₀_eq)
        · have hqnotM : (p₀.1, v₀) ∉ M := by
            intro hmem
            exact hv₀_eq ((mem_greedyMatchPairs_iff_greedyMatchingOfOrder hinj hord.2.1 p₀.1 v₀).mp
              hmem).symm
          rcases exists_earlier_match_preceding hqL hqnotM with
            (hinit | hinit) | ⟨r, hrM, hreq, hidx⟩
          · exact Finset.notMem_empty _ hinit
          · exact Finset.notMem_empty _ hinit
          · obtain ⟨kr, hkr_mem, hkr_lt, hLkr⟩ := hidx iq hiq hLiq
            have hkr_lt_j₀ : kr < j₀ := hkr_lt.trans hiq_lt_j₀
            have hr_eq : r.2 = πU r.1 :=
              ((mem_greedyMatchPairs_iff_greedyMatchingOfOrder hinj hord.2.1 r.1 r.2).mp hrM).symm
            have hrS : r.1 ∈ S := by
              rcases hreq with h1 | h2
              · rw [h1]; exact hp₀S
              · obtain ⟨u', hu'S, hu'_eq⟩ := hTS v₀ hv₀
                have hu'_eq_r : u' = r.1 := πU.injective (hu'_eq.trans (h2.symm.trans hr_eq))
                rwa [← hu'_eq_r]
            have hrLS : L[kr] ∈ L_S := by
              rw [hLkr]
              exact List.mem_filter.mpr ⟨(mem_greedyMatchPairs_imp hrM).1, by simp [hrS, hr_eq]⟩
            exact absurd (hj₀_min kr hkr_mem hrLS) (not_le_of_gt hkr_lt_j₀)
      have hpw := List.pairwise_iff_getElem.mp hord.2.2 j₀ iq hj₀ hiq hj₀_lt_iq
      rw [hLj₀, hLiq, hp₀_eq] at hpw
      exact hpw

/-- An output `πhat` is a valid greedy matching output if it extends `πR` via
`greedyMatchingOfOrder` for some valid greedy order `L`. -/
def IsGreedyOutput {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (A B : SimpleGraph V) (πR : V → V) (πhat : V → V) : Prop :=
  ∃ (hinj : Set.InjOn πR R) (L : List (unrevealedSet R × unrevealedTarget R πR))
    (hord : IsGreedyOrder A B R πR L),
    πhat = combineMatchings R πR (greedyMatchingOfOrder R πR hinj L hord.2.1)

/-- Deterministic tie-breaking key sorting `(u, v)` pairs by nonincreasing `overlapScore`. -/
noncomputable def greedySortKey {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) (πR : V → V) :
    unrevealedSet R × unrevealedTarget R πR → Lex (ℤ × ℕ) := fun p ↦
  toLex (-((overlapScore A B R πR p.1.1 p.2.1 : ℤ)), (Fintype.equivFin _ p).1)

lemma greedySortKey_inj {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) (πR : V → V) :
    Function.Injective (greedySortKey A B R πR) := by
  intro p q h
  exact (Fintype.equivFin _).injective (Fin.ext (congrArg (fun x : Lex (ℤ × ℕ) ↦ (ofLex x).2) h))

/-- Canonical nonincreasing `overlapScore` ordering of all unrevealed candidate pairs. -/
noncomputable def canonicalGreedyOrder {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) (πR : V → V) :
    List (unrevealedSet R × unrevealedTarget R πR) := by
  classical
  let inst : LinearOrder (unrevealedSet R × unrevealedTarget R πR) :=
    LinearOrder.lift' (greedySortKey A B R πR) (greedySortKey_inj A B R πR)
  exact (Finset.univ : Finset (unrevealedSet R × unrevealedTarget R πR)).sort inst.le

lemma isGreedyOrder_canonicalGreedyOrder {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) (πR : V → V) :
    IsGreedyOrder A B R πR (canonicalGreedyOrder A B R πR) := by
  classical
  dsimp [canonicalGreedyOrder]
  let inst : LinearOrder (unrevealedSet R × unrevealedTarget R πR) :=
    LinearOrder.lift' (greedySortKey A B R πR) (greedySortKey_inj A B R πR)
  refine ⟨Finset.sort_nodup (Finset.univ : Finset (unrevealedSet R × unrevealedTarget R πR))
    inst.le, fun p ↦ (Finset.mem_sort inst.le).mpr (Finset.mem_univ p), ?_⟩
  refine (Finset.pairwise_sort (Finset.univ : Finset (unrevealedSet R × unrevealedTarget R πR))
    inst.le).imp fun {p q} h ↦ ?_
  have h1 : (ofLex (greedySortKey A B R πR p)).1 ≤ (ofLex (greedySortKey A B R πR q)).1 := by
    have hlex : greedySortKey A B R πR p ≤ greedySortKey A B R πR q := h
    rw [Prod.Lex.le_iff] at hlex
    rcases hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  dsimp [greedySortKey] at h1
  omega

/-- Concrete greedy matching estimator for Algorithm 2. -/
noncomputable def greedyEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) : MatchingEstimator V := fun A B πR _ ↦ by
  classical
  exact if hinj : Set.InjOn πR R then
    let L := canonicalGreedyOrder A B R πR
    let hord := isGreedyOrder_canonicalGreedyOrder A B R πR
    combineMatchings R πR (greedyMatchingOfOrder R πR hinj L hord.2.1)
  else id

lemma isGreedyOutput_greedyEstimator {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    IsGreedyOutput R A B πR (greedyEstimator R A B πR σR) := by
  classical
  have hdef : greedyEstimator R A B πR σR =
      combineMatchings R πR (greedyMatchingOfOrder R πR hinj
        (canonicalGreedyOrder A B R πR) (isGreedyOrder_canonicalGreedyOrder A B R πR).2.1) := by
    simp [greedyEstimator, hinj]
  rw [hdef]
  exact ⟨hinj, canonicalGreedyOrder A B R πR,
    isGreedyOrder_canonicalGreedyOrder A B R πR, rfl⟩

lemma greedyEstimator_extendsSeeds {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    ExtendsSeeds R πR (greedyEstimator R A B πR σR) := by
  rcases isGreedyOutput_greedyEstimator A B hinj σR with ⟨_, L, hord, h⟩
  rw [h]; exact extendsSeeds_combineMatchings R πR _

lemma greedyEstimator_bijective {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    Function.Bijective (greedyEstimator R A B πR σR) := by
  rcases isGreedyOutput_greedyEstimator A B hinj σR with ⟨hinj', L, hord, h⟩
  rw [h]; exact combineMatchings_bijective hinj' _

lemma isLabelEquivariant_greedyEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) : IsLabelEquivariant (greedyEstimator R) := by
  intro _ _ _ _ _; rfl

end GreedyMatching

end Papers.arxiv_2602_06832
