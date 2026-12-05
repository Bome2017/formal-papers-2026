module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Karpov, Klas Markstrom, Soren
   Riis, Bei Zhou, "Improved lower bounds for the maximum size of Condorcet domains",
   arXiv:2601.07336, https://arxiv.org/abs/2601.07336. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.SocialChoice.Ranking
public import CslibFrontier.GameTheory.SocialChoice.Condorcet
public import CslibFrontier.GameTheory.SocialChoice.May
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases

/-!
# Condorcet domains: core definitions, Sen's characterization, and size functions

Core definitions from Sections 2–4 of Karpov, Markström, Riis, and Zhou,
*Improved lower bounds for the maximum size of Condorcet domains* (`arXiv:2601.07336`),
built on the canonical social-choice preference model `Cslib.GameTheory.SocialChoice.Ranking`
and `Cslib.GameTheory.SocialChoice.MajorityPrefers`.

## Main definitions

* `IsCondorcetDomain`: a set of strict rankings on which odd-voter pairwise majority is transitive.
* `TriplePos`, `HasTriplePos`, `SatisfiesNeverOn`, `HasNeverConditionOn`: Sen's never conditions
  (`xNt`, `xNm`, `xNb`) on triples of alternatives.
* `OrderedTriple`, `AxisIdx`, `AxisNeverRule`, `TripleAssignment`, `PartialTripleAssignment`,
  `domainOfAssignment`: Fishburn's societal-axis `iNj` never conditions and complete/partial
  assignments.
* `IsMaximalCD`, `IsMaximumCD`, `IsFullCD`, `IsPeakPitDomain`, `SatisfiesPeakPit`, `HasMaxWidth`,
  `dualDomain`, `IsIsomorphicDomain`, `IsSelfDual`, `IsAdjacentTransposition`, `IsConnectedCD`,
  `fishburnAssignment`, `fishburnDomain`.
* `restrictDomain`, `IsAbundant`, `IsAmple`, `IsCopious`.
* `maxCDSize` (`f`), `maxPeakPitMaxWidthCDSize` (`g`), `maxPeakPitCDSize` (`h`),
  `maxWidthCDSize` (`g_w`).

## Main results

* `isCondorcetDomain_iff_odd_fintype`: equivalence of odd-`Fin` and arbitrary odd-`Fintype`
  electorate definitions.
* `isCondorcetDomain_iff_no_cycle` and `isCondorcetDomain_iff_forall_triple_never`: Sen's (1966)
  value-restriction characterization of Condorcet domains.
* `maxPeakPitMaxWidthCDSize_le_maxPeakPitCDSize`, `maxPeakPitCDSize_le_maxCDSize`,
  `maxPeakPitMaxWidthCDSize_le_maxWidthCDSize`, `maxWidthCDSize_le_maxCDSize`: Section 3
  size-function inequalities.
* `card_le_four_of_isCondorcetDomain`, `isAmple_of_isCopious`,
  `isMaximalCD_of_isFullCD_of_isCopious`: Section 4 restriction and maximality results.
-/

public section

namespace Papers.arxiv_2601_07336

open Cslib.GameTheory.SocialChoice

/-! ### Finite rankings and bottom elements -/

section RankingHelpers

variable {A : Type*}

/-- Every strict ranking on a finite type belongs to a finite type of rankings. -/
theorem finite_ranking [Finite A] : Finite (Ranking A) := by
  refine Finite.of_injective (fun r : Ranking A ↦ r.Prefers) ?_
  intro r₁ r₂ h
  exact Ranking.ext h

/-- The bottom (least-preferred) alternative of a ranking on a finite nonempty type. -/
noncomputable def rankingBottom [Finite A] [Nonempty A] (r : Ranking A) : A :=
  r.reverse.top

/-- `rankingBottom r` is ranked strictly below every other alternative. -/
theorem isBottom_rankingBottom [Finite A] [Nonempty A] (r : Ranking A) :
    r.IsBottom (rankingBottom r) := fun x hx ↦
  r.reverse_prefers.1 (r.reverse.isTop_top x hx)

/-- An alternative is bottom in `r` iff it equals `rankingBottom r`. -/
theorem isBottom_iff_eq_rankingBottom [Finite A] [Nonempty A] (r : Ranking A) {a : A} :
    r.IsBottom a ↔ a = rankingBottom r := by
  have hiff : r.IsBottom a ↔ r.reverse.IsTop a := by
    simp [Ranking.IsBottom, Ranking.IsTop, Ranking.reverse_prefers]
  exact hiff.trans r.reverse.isTop_iff_eq_top

/-- Two alternatives at the bottom of the same ranking coincide. -/
theorem ranking_isBottom_unique {r : Ranking A} {a b : A}
    (ha : r.IsBottom a) (hb : r.IsBottom b) : a = b :=
  Ranking.IsTop.unique (r := r.reverse)
    (fun x hx ↦ r.reverse_prefers.2 (ha x hx))
    (fun x hx ↦ r.reverse_prefers.2 (hb x hx))

/-- Standard descending-preference ranking induced by a linear order: smaller index is more
preferred (`1 ≻ 2 ≻ ⋯ ≻ n`). -/
def standardRanking (A : Type*) [LinearOrder A] : Ranking A where
  Prefers a b := a < b
  irrefl := lt_irrefl
  trans := fun _ _ _ ↦ lt_trans
  total := fun _ _ ↦ lt_or_gt_of_ne

@[simp] theorem standardRanking_prefers [LinearOrder A] {a b : A} :
    (standardRanking A).Prefers a b ↔ a < b := Iff.rfl

/-- Transporting a profile along a bijection of voters preserves pairwise support. -/
private theorem support_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (P : Profile W A) (a b : A) :
    support (fun i ↦ P (e i)) a b = support P a b := by
  classical
  unfold support
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨e.symm j, by simp [hj], e.apply_symm_apply j⟩

end RankingHelpers

/-! ### Condorcet domains and Sen's characterization -/

section CondorcetDomains

variable {A B : Type*}

/-- A set of rankings `D` is a **Condorcet domain** if the pairwise majority relation of every
preference profile with an odd number of voters choosing from `D` is transitive
(`main.tex`, Section 2). -/
def IsCondorcetDomain (D : Set (Ranking A)) : Prop :=
  ∀ (m : ℕ) (P : Profile (Fin (2 * m + 1)) A),
    (∀ i, P i ∈ D) → IsTrans A (MajorityPrefers P)

/-- `IsCondorcetDomain` is equivalent to transitivity of `MajorityPrefers` for every finite
electorate `V` of odd cardinality. -/
theorem isCondorcetDomain_iff_odd_fintype (D : Set (Ranking A)) :
    IsCondorcetDomain D ↔
      ∀ (V : Type) [Fintype V], Odd (Fintype.card V) →
        ∀ (P : Profile V A), (∀ i, P i ∈ D) → IsTrans A (MajorityPrefers P) := by
  constructor
  · intro hD V _ hodd P hP
    obtain ⟨m, hm⟩ := hodd
    let e : Fin (2 * m + 1) ≃ V := (Fintype.equivFinOfCardEq hm).symm
    have htr := hD m (fun i ↦ P (e i)) (fun i ↦ hP (e i))
    refine ⟨fun a b c hab hbc ↦ ?_⟩
    have h1 : MajorityPrefers (fun i ↦ P (e i)) a b := by
      simpa [MajorityPrefers, support_comp_equiv] using hab
    have h2 : MajorityPrefers (fun i ↦ P (e i)) b c := by
      simpa [MajorityPrefers, support_comp_equiv] using hbc
    have h3 := htr.trans a b c h1 h2
    simpa [MajorityPrefers, support_comp_equiv] using h3
  · intro h m P hP
    exact h (Fin (2 * m + 1)) ⟨m, by simp⟩ P hP

/-- Any subset of a Condorcet domain is a Condorcet domain. -/
theorem IsCondorcetDomain.mono {D₁ D₂ : Set (Ranking A)}
    (hD₂ : IsCondorcetDomain D₂) (hsub : D₁ ⊆ D₂) : IsCondorcetDomain D₁ :=
  fun m P hP ↦ hD₂ m P (fun i ↦ hsub (hP i))

/-- Relabelling alternatives preserves the Condorcet domain property. -/
theorem IsCondorcetDomain.relabel {D : Set (Ranking A)}
    (hD : IsCondorcetDomain D) (e : A ≃ B) :
    IsCondorcetDomain ((fun r : Ranking A ↦ r.relabel e) '' D) := by
  classical
  intro m P hP
  have hQ : ∀ i, ∃ r ∈ D, r.relabel e = P i := fun i ↦ hP i
  choose Q hQD hQeq using hQ
  have htr := hD m Q hQD
  have hsupp : ∀ x y : B, support P x y = support Q (e.symm x) (e.symm y) := fun x y ↦ by
    unfold support
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hQeq i, Ranking.relabel_prefers]
  refine ⟨fun a b c hab hbc ↦ ?_⟩
  have h1 : MajorityPrefers Q (e.symm a) (e.symm b) := by
    simpa [MajorityPrefers, hsupp] using hab
  have h2 : MajorityPrefers Q (e.symm b) (e.symm c) := by
    simpa [MajorityPrefers, hsupp] using hbc
  simpa [MajorityPrefers, hsupp] using htr.trans _ _ _ h1 h2

/-- The three positions (`top`, `mid`, `bot`) an alternative can occupy within a triple. -/
inductive TriplePos : Type
  | top
  | mid
  | bot
  deriving DecidableEq, Repr

/-- `HasTriplePos r x y z p` asserts that `x` occupies position `p` among `{x, y, z}` in `r`. -/
def HasTriplePos (r : Ranking A) (x y z : A) : TriplePos → Prop
  | .top => r.Prefers x y ∧ r.Prefers x z
  | .mid => (r.Prefers y x ∧ r.Prefers x z) ∨ (r.Prefers z x ∧ r.Prefers x y)
  | .bot => r.Prefers y x ∧ r.Prefers z x

theorem hasTriplePos_top_iff (r : Ranking A) (x y z : A) :
    HasTriplePos r x y z .top ↔ r.Prefers x y ∧ r.Prefers x z := Iff.rfl

theorem hasTriplePos_mid_iff (r : Ranking A) (x y z : A) :
    HasTriplePos r x y z .mid ↔
      (r.Prefers y x ∧ r.Prefers x z) ∨ (r.Prefers z x ∧ r.Prefers x y) := Iff.rfl

theorem hasTriplePos_bot_iff (r : Ranking A) (x y z : A) :
    HasTriplePos r x y z .bot ↔ r.Prefers y x ∧ r.Prefers z x := Iff.rfl

theorem hasTriplePos_comm (r : Ranking A) (x y z : A) (p : TriplePos) :
    HasTriplePos r x y z p ↔ HasTriplePos r x z y p := by
  cases p <;> simp [HasTriplePos, and_comm, or_comm]

theorem hasTriplePos_iff_of_prefers_iff {r₁ : Ranking A} {r₂ : Ranking B}
    {x₁ y₁ z₁ : A} {x₂ y₂ z₂ : B} (p : TriplePos)
    (hxy : r₁.Prefers x₁ y₁ ↔ r₂.Prefers x₂ y₂)
    (hyx : r₁.Prefers y₁ x₁ ↔ r₂.Prefers y₂ x₂)
    (hxz : r₁.Prefers x₁ z₁ ↔ r₂.Prefers x₂ z₂)
    (hzx : r₁.Prefers z₁ x₁ ↔ r₂.Prefers z₂ x₂) :
    HasTriplePos r₁ x₁ y₁ z₁ p ↔ HasTriplePos r₂ x₂ y₂ z₂ p := by
  cases p <;> simp only [HasTriplePos, hxy, hyx, hxz, hzx]

theorem hasTriplePos_reverse (r : Ranking A) (x y z : A) :
    (HasTriplePos r.reverse x y z .top ↔ HasTriplePos r x y z .bot) ∧
    (HasTriplePos r.reverse x y z .mid ↔ HasTriplePos r x y z .mid) ∧
    (HasTriplePos r.reverse x y z .bot ↔ HasTriplePos r x y z .top) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [HasTriplePos, or_comm, and_comm]

/-- Every ranking places `x` in at least one of `top`, `mid`, `bot` among distinct `{x, y, z}`. -/
theorem hasTriplePos_total (r : Ranking A) {x y z : A} (hxy : x ≠ y) (hxz : x ≠ z) :
    HasTriplePos r x y z .top ∨ HasTriplePos r x y z .mid ∨ HasTriplePos r x y z .bot := by
  rcases r.total x y hxy with h1 | h1 <;> rcases r.total x z hxz with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl (Or.inr ⟨h2, h1⟩))
  · exact Or.inr (Or.inl (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- `SatisfiesNeverOn D x y z p` means `x` never occupies position `p` among `{x, y, z}` across all
rankings in `D` (`xNt`, `xNm`, `xNb` in `main.tex`, Section 2). -/
def SatisfiesNeverOn (D : Set (Ranking A)) (x y z : A) (p : TriplePos) : Prop :=
  ∀ r ∈ D, ¬ HasTriplePos r x y z p

theorem satisfiesNeverOn_iff {D : Set (Ranking A)} {x y z : A} {p : TriplePos} :
    SatisfiesNeverOn D x y z p ↔ ∀ r ∈ D, ¬ HasTriplePos r x y z p := Iff.rfl

/-- `HasNeverConditionOn D a b c` means the restriction of `D` to `{a, b, c}` satisfies at least
one of the nine never conditions (`a`, `b`, or `c` never `top`, `mid`, or `bot`). -/
def HasNeverConditionOn (D : Set (Ranking A)) (a b c : A) : Prop :=
  ∃ p : TriplePos,
    SatisfiesNeverOn D a b c p ∨ SatisfiesNeverOn D b a c p ∨ SatisfiesNeverOn D c a b p

theorem hasNeverConditionOn_iff {D : Set (Ranking A)} {a b c : A} :
    HasNeverConditionOn D a b c ↔
      ∃ p : TriplePos,
        SatisfiesNeverOn D a b c p ∨ SatisfiesNeverOn D b a c p ∨ SatisfiesNeverOn D c a b p :=
  Iff.rfl

/-- `HasCondorcetCycleOn D a b c` means `D` contains rankings witnessing the cyclic triple
`a ≻ b ≻ c`, `b ≻ c ≻ a`, and `c ≻ a ≻ b`. -/
def HasCondorcetCycleOn (D : Set (Ranking A)) (a b c : A) : Prop :=
  (∃ r ∈ D, r.Prefers a b ∧ r.Prefers b c) ∧
  (∃ r ∈ D, r.Prefers b c ∧ r.Prefers c a) ∧
  (∃ r ∈ D, r.Prefers c a ∧ r.Prefers a b)

/-- A domain is a Condorcet domain iff it contains no cyclic triple on any three distinct
alternatives. -/
theorem isCondorcetDomain_iff_no_cycle (D : Set (Ranking A)) :
    IsCondorcetDomain D ↔
      ∀ a b c : A, a ≠ b → b ≠ c → a ≠ c → ¬ HasCondorcetCycleOn D a b c := by
  classical
  constructor
  · intro hD a b c hab hbc hac ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩, ⟨r₃, hr₃, h₃⟩⟩
    let P : Profile (Fin 3) A := fun i ↦ match i with | 0 => r₁ | 1 => r₂ | 2 => r₃
    have hP : ∀ i : Fin 3, P i ∈ D := fun i ↦ by fin_cases i <;> assumption
    have htr := hD 1 P hP
    have h_ab : MajorityPrefers P a b := by
      rw [majorityPrefers_iff_card_lt_two_mul hab]
      have hsub : ({(0 : Fin 3), 2} : Finset (Fin 3)) ⊆
          Finset.univ.filter (fun i ↦ (P i).Prefers a b) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · exact h₁.1
        · exact h₃.2
      have hcard := Finset.card_le_card hsub
      have h2c : ({(0 : Fin 3), 2} : Finset (Fin 3)).card = 2 := by decide
      have hV : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
      unfold support; omega
    have h_bc : MajorityPrefers P b c := by
      rw [majorityPrefers_iff_card_lt_two_mul hbc]
      have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter (fun i ↦ (P i).Prefers b c) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · exact h₁.2
        · exact h₂.1
      have hcard := Finset.card_le_card hsub
      have h2c : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2 := by decide
      have hV : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
      unfold support; omega
    have h_ca : MajorityPrefers P c a := by
      rw [majorityPrefers_iff_card_lt_two_mul hac.symm]
      have hsub : ({(1 : Fin 3), 2} : Finset (Fin 3)) ⊆
          Finset.univ.filter (fun i ↦ (P i).Prefers c a) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · exact h₂.2
        · exact h₃.1
      have hcard := Finset.card_le_card hsub
      have h2c : ({(1 : Fin 3), 2} : Finset (Fin 3)).card = 2 := by decide
      have hV : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
      unfold support; omega
    exact (htr.trans a b c h_ab h_bc).asymm h_ca
  · intro hnc m P hP
    refine ⟨fun a b c hab hbc ↦ ?_⟩
    have hne_ab : a ≠ b := hab.ne
    have hne_bc : b ≠ c := hbc.ne
    have hne_ac : a ≠ c := by
      rintro rfl
      exact hab.asymm hbc
    by_contra hnot_ac
    have hV : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1 := Fintype.card_fin _
    have hsum_ac := support_add_support P hne_ac
    have h_ab' : m + 1 ≤ support P a b := by
      have := (majorityPrefers_iff_card_lt_two_mul hne_ab).1 hab; omega
    have h_bc' : m + 1 ≤ support P b c := by
      have := (majorityPrefers_iff_card_lt_two_mul hne_bc).1 hbc; omega
    have h_ca' : m + 1 ≤ support P c a := by
      have hle : support P a c ≤ support P c a := by
        unfold MajorityPrefers at hnot_ac; omega
      omega
    have pigeon : ∀ x y z : A,
        m + 1 ≤ support P x y → m + 1 ≤ support P y z →
        ∃ i : Fin (2 * m + 1), (P i).Prefers x y ∧ (P i).Prefers y z := by
      intro x y z hxy hyz
      let S₁ := Finset.univ.filter (fun i : Fin (2 * m + 1) ↦ (P i).Prefers x y)
      let S₂ := Finset.univ.filter (fun i : Fin (2 * m + 1) ↦ (P i).Prefers y z)
      have hcard_u : (S₁ ∪ S₂).card ≤ 2 * m + 1 :=
        (Finset.card_le_univ _).trans_eq hV
      have hinter : 0 < (S₁ ∩ S₂).card := by
        have h := Finset.card_union_add_card_inter S₁ S₂
        change S₁.card ≥ m + 1 at hxy
        change S₂.card ≥ m + 1 at hyz
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hinter
      rw [Finset.mem_inter] at hi
      exact ⟨i, (Finset.mem_filter.1 hi.1).2, (Finset.mem_filter.1 hi.2).2⟩
    obtain ⟨i₁, hi₁⟩ := pigeon a b c h_ab' h_bc'
    obtain ⟨i₂, hi₂⟩ := pigeon b c a h_bc' h_ca'
    obtain ⟨i₃, hi₃⟩ := pigeon c a b h_ca' h_ab'
    exact hnc a b c hne_ab hne_bc hne_ac
      ⟨⟨P i₁, hP i₁, hi₁⟩, ⟨P i₂, hP i₂, hi₂⟩, ⟨P i₃, hP i₃, hi₃⟩⟩

/-- **Sen's value-restriction theorem** (Sen 1966; `main.tex`, Section 2): a domain is a Condorcet
domain if and only if its restriction to every triple of distinct alternatives satisfies a never
condition (`xNt`, `xNm`, or `xNb`). -/
theorem isCondorcetDomain_iff_forall_triple_never (D : Set (Ranking A)) :
    IsCondorcetDomain D ↔
      ∀ a b c : A, a ≠ b → b ≠ c → a ≠ c → HasNeverConditionOn D a b c := by
  rw [isCondorcetDomain_iff_no_cycle]
  constructor
  · intro hnc a b c hab hbc hac
    by_contra hnone
    simp only [HasNeverConditionOn, SatisfiesNeverOn, not_exists, not_or, not_forall,
      Classical.not_not] at hnone
    have hP_or_Q :
        (∃ r ∈ D, r.Prefers a b ∧ r.Prefers b c) ∨ (∃ r ∈ D, r.Prefers a c ∧ r.Prefers c b) := by
      obtain ⟨r, hr, htop⟩ := (hnone .top).1
      rcases r.total b c hbc with h | h
      · exact Or.inl ⟨r, hr, htop.1, h⟩
      · exact Or.inr ⟨r, hr, htop.2, h⟩
    have hP1 : (∃ r ∈ D, r.Prefers a b ∧ r.Prefers b c) ∨
        (∃ r ∈ D, r.Prefers c b ∧ r.Prefers b a) := by
      obtain ⟨r, hr, hmid⟩ := (hnone .mid).2.1
      rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨r, hr, h1, h2⟩
      · exact Or.inr ⟨r, hr, h1, h2⟩
    have hP2 : (∃ r ∈ D, r.Prefers a b ∧ r.Prefers b c) ∨
        (∃ r ∈ D, r.Prefers b a ∧ r.Prefers a c) := by
      obtain ⟨r, hr, hbot⟩ := (hnone .bot).2.2
      rcases r.total a b hab with h | h
      · exact Or.inl ⟨r, hr, h, hbot.2⟩
      · exact Or.inr ⟨r, hr, h, hbot.1⟩
    have hP3 : (∃ r ∈ D, r.Prefers b c ∧ r.Prefers c a) ∨
        (∃ r ∈ D, r.Prefers a c ∧ r.Prefers c b) := by
      obtain ⟨r, hr, hmid⟩ := (hnone .mid).2.2
      rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨r, hr, h1, h2⟩
      · exact Or.inl ⟨r, hr, h1, h2⟩
    have hP4 : (∃ r ∈ D, r.Prefers b c ∧ r.Prefers c a) ∨
        (∃ r ∈ D, r.Prefers c b ∧ r.Prefers b a) := by
      obtain ⟨r, hr, hbot⟩ := (hnone .bot).1
      rcases r.total b c hbc with h | h
      · exact Or.inl ⟨r, hr, h, hbot.2⟩
      · exact Or.inr ⟨r, hr, h, hbot.1⟩
    have hP5 : (∃ r ∈ D, r.Prefers b c ∧ r.Prefers c a) ∨
        (∃ r ∈ D, r.Prefers b a ∧ r.Prefers a c) := by
      obtain ⟨r, hr, htop⟩ := (hnone .top).2.1
      rcases r.total a c hac with h | h
      · exact Or.inr ⟨r, hr, htop.1, h⟩
      · exact Or.inl ⟨r, hr, htop.2, h⟩
    have hP6 : (∃ r ∈ D, r.Prefers c a ∧ r.Prefers a b) ∨
        (∃ r ∈ D, r.Prefers a c ∧ r.Prefers c b) := by
      obtain ⟨r, hr, hbot⟩ := (hnone .bot).2.1
      rcases r.total a c hac with h | h
      · exact Or.inr ⟨r, hr, h, hbot.2⟩
      · exact Or.inl ⟨r, hr, h, hbot.1⟩
    have hP7 : (∃ r ∈ D, r.Prefers c a ∧ r.Prefers a b) ∨
        (∃ r ∈ D, r.Prefers c b ∧ r.Prefers b a) := by
      obtain ⟨r, hr, htop⟩ := (hnone .top).2.2
      rcases r.total a b hab with h | h
      · exact Or.inl ⟨r, hr, htop.1, h⟩
      · exact Or.inr ⟨r, hr, htop.2, h⟩
    have hP8 : (∃ r ∈ D, r.Prefers c a ∧ r.Prefers a b) ∨
        (∃ r ∈ D, r.Prefers b a ∧ r.Prefers a c) := by
      obtain ⟨r, hr, hmid⟩ := (hnone .mid).1
      rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨r, hr, h1, h2⟩
      · exact Or.inl ⟨r, hr, h1, h2⟩
    by_cases h1 : ∃ r ∈ D, r.Prefers a b ∧ r.Prefers b c
    · by_cases h2 : ∃ r ∈ D, r.Prefers b c ∧ r.Prefers c a
      · by_cases h3 : ∃ r ∈ D, r.Prefers c a ∧ r.Prefers a b
        · exact hnc a b c hab hbc hac ⟨h1, h2, h3⟩
        · exact hnc a c b hac hbc.symm hab ⟨hP6.resolve_left h3, hP7.resolve_left h3,
            hP8.resolve_left h3⟩
      · exact hnc a c b hac hbc.symm hab ⟨hP3.resolve_left h2, hP4.resolve_left h2,
          hP5.resolve_left h2⟩
    · exact hnc a c b hac hbc.symm hab ⟨hP_or_Q.resolve_left h1, hP1.resolve_left h1,
        hP2.resolve_left h1⟩
  · intro hnev a b c hab hbc hac ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩, ⟨r₃, hr₃, h₃⟩⟩
    obtain ⟨p, hp⟩ := hnev a b c hab hbc hac
    cases p
    · rcases hp with h | h | h
      · exact h r₁ hr₁ ⟨h₁.1, r₁.trans _ _ _ h₁.1 h₁.2⟩
      · exact h r₂ hr₂ ⟨r₂.trans _ _ _ h₂.1 h₂.2, h₂.1⟩
      · exact h r₃ hr₃ ⟨h₃.1, r₃.trans _ _ _ h₃.1 h₃.2⟩
    · rcases hp with h | h | h
      · exact h r₃ hr₃ (Or.inr ⟨h₃.1, h₃.2⟩)
      · exact h r₁ hr₁ (Or.inl ⟨h₁.1, h₁.2⟩)
      · exact h r₂ hr₂ (Or.inr ⟨h₂.1, h₂.2⟩)
    · rcases hp with h | h | h
      · exact h r₂ hr₂ ⟨r₂.trans _ _ _ h₂.1 h₂.2, h₂.2⟩
      · exact h r₃ hr₃ ⟨h₃.2, r₃.trans _ _ _ h₃.1 h₃.2⟩
      · exact h r₁ hr₁ ⟨r₁.trans _ _ _ h₁.1 h₁.2, h₁.2⟩

end CondorcetDomains

/-! ### Societal-axis never conditions and complete/partial assignments -/

section SocietalAxis

variable {A : Type*}

/-- Strictly ordered triple `fst < snd < thd` in a linearly ordered set of alternatives. -/
@[ext] structure OrderedTriple (A : Type*) [LinearOrder A] where
  /-- First (smallest) alternative in the societal axis. -/
  fst : A
  /-- Second (middle) alternative in the societal axis. -/
  snd : A
  /-- Third (largest) alternative in the societal axis. -/
  thd : A
  /-- Strict ordering `fst < snd`. -/
  fst_lt_snd : fst < snd
  /-- Strict ordering `snd < thd`. -/
  snd_lt_thd : snd < thd

theorem OrderedTriple.fst_lt_thd [LinearOrder A] (t : OrderedTriple A) : t.fst < t.thd :=
  t.fst_lt_snd.trans t.snd_lt_thd

theorem OrderedTriple.fst_ne_snd [LinearOrder A] (t : OrderedTriple A) : t.fst ≠ t.snd :=
  t.fst_lt_snd.ne

theorem OrderedTriple.snd_ne_thd [LinearOrder A] (t : OrderedTriple A) : t.snd ≠ t.thd :=
  t.snd_lt_thd.ne

theorem OrderedTriple.fst_ne_thd [LinearOrder A] (t : OrderedTriple A) : t.fst ≠ t.thd :=
  t.fst_lt_thd.ne

/-- Position (`1`, `2`, or `3`) of an alternative within a triple ordered by the societal axis. -/
inductive AxisIdx : Type
  | first
  | second
  | third
  deriving DecidableEq, Repr

/-- Fishburn's societal-axis never condition `iNj`: the `idx`-th element of a sorted triple never
occupies position `pos` (`main.tex`, Section 2). -/
@[ext] structure AxisNeverRule : Type where
  /-- Which alternative (`1`, `2`, or `3` in the societal axis) is restricted. -/
  idx : AxisIdx
  /-- Which ranking position (`top`, `mid`, or `bot`) is forbidden. -/
  pos : TriplePos
  deriving DecidableEq, Repr

namespace AxisNeverRule

/-- Never condition `1N1`: first element never top. -/
@[expose] def oneNOne : AxisNeverRule := ⟨.first, .top⟩
/-- Never condition `1N2`: first element never middle. -/
@[expose] def oneNMid : AxisNeverRule := ⟨.first, .mid⟩
/-- Never condition `1N3`: first element never bottom. -/
@[expose] def oneNBot : AxisNeverRule := ⟨.first, .bot⟩
/-- Never condition `2N1`: middle element never top. -/
@[expose] def twoNOne : AxisNeverRule := ⟨.second, .top⟩
/-- Never condition `2N2`: middle element never middle. -/
@[expose] def twoNMid : AxisNeverRule := ⟨.second, .mid⟩
/-- Never condition `2N3`: middle element never bottom. -/
@[expose] def twoNBot : AxisNeverRule := ⟨.second, .bot⟩
/-- Never condition `3N1`: third element never top. -/
@[expose] def threeNOne : AxisNeverRule := ⟨.third, .top⟩
/-- Never condition `3N2`: third element never middle. -/
@[expose] def threeNMid : AxisNeverRule := ⟨.third, .mid⟩
/-- Never condition `3N3`: third element never bottom. -/
@[expose] def threeNBot : AxisNeverRule := ⟨.third, .bot⟩

/-- A never condition is **peak-pit** if it forbids position `1` (`top`) or `3` (`bot`)
(`main.tex`, Section 2). -/
@[expose] def IsPeakPit (rule : AxisNeverRule) : Prop :=
  rule.pos = .top ∨ rule.pos = .bot

instance instDecidablePredIsPeakPit : DecidablePred IsPeakPit := fun rule ↦
  inferInstanceAs (Decidable (rule.pos = .top ∨ rule.pos = .bot))

theorem isPeakPit_oneNOne : oneNOne.IsPeakPit := Or.inl rfl
theorem isPeakPit_oneNBot : oneNBot.IsPeakPit := Or.inr rfl
theorem isPeakPit_twoNOne : twoNOne.IsPeakPit := Or.inl rfl
theorem isPeakPit_twoNBot : twoNBot.IsPeakPit := Or.inr rfl
theorem isPeakPit_threeNOne : threeNOne.IsPeakPit := Or.inl rfl
theorem isPeakPit_threeNBot : threeNBot.IsPeakPit := Or.inr rfl

end AxisNeverRule

/-- `SatisfiesAxisRule r a b c rule` holds when ranking `r` satisfies the societal-axis never
condition `rule` on the sorted triple `a < b < c`. -/
def SatisfiesAxisRule (r : Ranking A) (a b c : A) (rule : AxisNeverRule) : Prop :=
  match rule.idx with
  | .first => ¬ HasTriplePos r a b c rule.pos
  | .second => ¬ HasTriplePos r b a c rule.pos
  | .third => ¬ HasTriplePos r c a b rule.pos

theorem satisfiesAxisRule_first_iff (r : Ranking A) (a b c : A) (p : TriplePos) :
    SatisfiesAxisRule r a b c ⟨.first, p⟩ ↔ ¬ HasTriplePos r a b c p := Iff.rfl

theorem satisfiesAxisRule_second_iff (r : Ranking A) (a b c : A) (p : TriplePos) :
    SatisfiesAxisRule r a b c ⟨.second, p⟩ ↔ ¬ HasTriplePos r b a c p := Iff.rfl

theorem satisfiesAxisRule_third_iff (r : Ranking A) (a b c : A) (p : TriplePos) :
    SatisfiesAxisRule r a b c ⟨.third, p⟩ ↔ ¬ HasTriplePos r c a b p := Iff.rfl

theorem satisfiesAxisRule_oneNOne_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.oneNOne ↔ ¬ HasTriplePos r a b c .top := Iff.rfl

theorem satisfiesAxisRule_oneNMid_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.oneNMid ↔ ¬ HasTriplePos r a b c .mid := Iff.rfl

theorem satisfiesAxisRule_oneNBot_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.oneNBot ↔ ¬ HasTriplePos r a b c .bot := Iff.rfl

theorem satisfiesAxisRule_twoNOne_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.twoNOne ↔ ¬ HasTriplePos r b a c .top := Iff.rfl

theorem satisfiesAxisRule_twoNMid_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.twoNMid ↔ ¬ HasTriplePos r b a c .mid := Iff.rfl

theorem satisfiesAxisRule_twoNBot_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.twoNBot ↔ ¬ HasTriplePos r b a c .bot := Iff.rfl

theorem satisfiesAxisRule_threeNOne_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.threeNOne ↔ ¬ HasTriplePos r c a b .top := Iff.rfl

theorem satisfiesAxisRule_threeNMid_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.threeNMid ↔ ¬ HasTriplePos r c a b .mid := Iff.rfl

theorem satisfiesAxisRule_threeNBot_iff (r : Ranking A) (a b c : A) :
    SatisfiesAxisRule r a b c AxisNeverRule.threeNBot ↔ ¬ HasTriplePos r c a b .bot := Iff.rfl

theorem satisfiesAxisRule_iff_of_prefers_iff {B : Type*} {r₁ : Ranking A} {r₂ : Ranking B}
    {a₁ b₁ c₁ : A} {a₂ b₂ c₂ : B} (rule : AxisNeverRule)
    (hab : r₁.Prefers a₁ b₁ ↔ r₂.Prefers a₂ b₂)
    (hba : r₁.Prefers b₁ a₁ ↔ r₂.Prefers b₂ a₂)
    (hbc : r₁.Prefers b₁ c₁ ↔ r₂.Prefers b₂ c₂)
    (hcb : r₁.Prefers c₁ b₁ ↔ r₂.Prefers c₂ b₂)
    (hac : r₁.Prefers a₁ c₁ ↔ r₂.Prefers a₂ c₂)
    (hca : r₁.Prefers c₁ a₁ ↔ r₂.Prefers c₂ a₂) :
    SatisfiesAxisRule r₁ a₁ b₁ c₁ rule ↔ SatisfiesAxisRule r₂ a₂ b₂ c₂ rule := by
  cases hidx : rule.idx with
  | first =>
    simp only [SatisfiesAxisRule, hidx]
    exact not_congr (hasTriplePos_iff_of_prefers_iff rule.pos hab hba hac hca)
  | second =>
    simp only [SatisfiesAxisRule, hidx]
    exact not_congr (hasTriplePos_iff_of_prefers_iff rule.pos hba hab hbc hcb)
  | third =>
    simp only [SatisfiesAxisRule, hidx]
    exact not_congr (hasTriplePos_iff_of_prefers_iff rule.pos hca hac hcb hbc)

/-- A complete assignment `\mathcal{N}_{[n]}` of never conditions to all ordered triples. -/
abbrev TripleAssignment (A : Type*) [LinearOrder A] := OrderedTriple A → AxisNeverRule

/-- A partial assignment of never conditions to ordered triples. -/
abbrev PartialTripleAssignment (A : Type*) [LinearOrder A] := OrderedTriple A → Option AxisNeverRule

/-- The set of unassigned triples `\mathcal{U}(\mathcal{N})` of a partial assignment
(`main.tex`, Section 2). -/
def unassignedTriples [LinearOrder A] (N : PartialTripleAssignment A) : Set (OrderedTriple A) :=
  { t | N t = none }

theorem mem_unassignedTriples_iff [LinearOrder A] {N : PartialTripleAssignment A}
    {t : OrderedTriple A} : t ∈ unassignedTriples N ↔ N t = none := Iff.rfl

/-- The Condorcet domain `\mathcal{D}(\mathcal{N})` of all rankings satisfying a complete
assignment `N` (`main.tex`, Section 2). -/
def domainOfAssignment [LinearOrder A] (N : TripleAssignment A) : Set (Ranking A) :=
  { r | ∀ t : OrderedTriple A, SatisfiesAxisRule r t.fst t.snd t.thd (N t) }

theorem mem_domainOfAssignment_iff [LinearOrder A] {N : TripleAssignment A} {r : Ranking A} :
    r ∈ domainOfAssignment N ↔
      ∀ t : OrderedTriple A, SatisfiesAxisRule r t.fst t.snd t.thd (N t) := Iff.rfl

/-- The set of rankings satisfying all assigned conditions in a partial assignment `N`. -/
def domainOfPartialAssignment [LinearOrder A] (N : PartialTripleAssignment A) : Set (Ranking A) :=
  { r | ∀ t : OrderedTriple A, ∀ rule, N t = some rule →
      SatisfiesAxisRule r t.fst t.snd t.thd rule }

theorem mem_domainOfPartialAssignment_iff [LinearOrder A] {N : PartialTripleAssignment A}
    {r : Ranking A} :
    r ∈ domainOfPartialAssignment N ↔
      ∀ t : OrderedTriple A, ∀ rule, N t = some rule →
        SatisfiesAxisRule r t.fst t.snd t.thd rule := Iff.rfl

/-- Sorting three pairwise distinct elements of a linear order yields an `OrderedTriple` whose
components are a permutation of `{a, b, c}`. -/
theorem exists_orderedTriple_of_distinct [LinearOrder A] {a b c : A}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ t : OrderedTriple A,
      ({t.fst, t.snd, t.thd} : Set A) = {a, b, c} := by
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact ⟨⟨a, b, c, h1, h2⟩, rfl⟩
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · refine ⟨⟨a, c, b, h3, h2⟩, ?_⟩
        ext x; simp [or_comm]
      · refine ⟨⟨c, a, b, h3, h1⟩, ?_⟩
        ext x; simp [or_comm, or_left_comm]
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · refine ⟨⟨b, a, c, h1, h2⟩, ?_⟩
      ext x; simp [or_left_comm]
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · refine ⟨⟨b, c, a, h3, h2⟩, ?_⟩
        ext x; simp [or_comm, or_left_comm]
      · refine ⟨⟨c, b, a, h3, h1⟩, ?_⟩
        ext x; simp [or_comm, or_left_comm]

/-- A fixed-position never condition on `{x, y, z}` transfers to any permutation `{a, b, c}` of
the same three elements. -/
theorem satisfiesNeverOn_triple_perm {D : Set (Ranking A)} {a b c x y z : A} {p : TriplePos}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hset : ({x, y, z} : Set A) = {a, b, c})
    (h : SatisfiesNeverOn D x y z p ∨ SatisfiesNeverOn D y x z p ∨ SatisfiesNeverOn D z x y p) :
    SatisfiesNeverOn D a b c p ∨ SatisfiesNeverOn D b a c p ∨ SatisfiesNeverOn D c a b p := by
  have hmem : ∀ u, u ∈ ({x, y, z} : Set A) ↔ u ∈ ({a, b, c} : Set A) := fun u ↦ by rw [hset]
  have hx : x = a ∨ x = b ∨ x = c := by simpa using (hmem x).1 (by simp)
  have hy : y = a ∨ y = b ∨ y = c := by simpa using (hmem y).1 (by simp)
  have hz : z = a ∨ z = b ∨ z = c := by simpa using (hmem z).1 (by simp)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    try (exfalso; first | exact hxy rfl | exact hyz rfl | exact hxz rfl)
  · exact h
  · rcases h with h1 | h1 | h1
    · exact Or.inl (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr)
    · exact Or.inr (Or.inr (fun r hr ↦ h1 r hr))
    · exact Or.inr (Or.inl (fun r hr ↦ h1 r hr))
  · rcases h with h1 | h1 | h1
    · exact Or.inr (Or.inl (fun r hr ↦ h1 r hr))
    · exact Or.inl (fun r hr ↦ h1 r hr)
    · exact Or.inr (Or.inr (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr))
  · rcases h with h1 | h1 | h1
    · exact Or.inr (Or.inl (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr))
    · exact Or.inr (Or.inr (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr))
    · exact Or.inl (fun r hr ↦ h1 r hr)
  · rcases h with h1 | h1 | h1
    · exact Or.inr (Or.inr (fun r hr ↦ h1 r hr))
    · exact Or.inl (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr)
    · exact Or.inr (Or.inl (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr))
  · rcases h with h1 | h1 | h1
    · exact Or.inr (Or.inr (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr))
    · exact Or.inr (Or.inl (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr))
    · exact Or.inl (fun r hr ↦ by rw [hasTriplePos_comm]; exact h1 r hr)

/-- `HasNeverConditionOn` is invariant under permuting the triple. -/
theorem hasNeverConditionOn_of_set_eq {D : Set (Ranking A)} {a b c x y z : A}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hset : ({x, y, z} : Set A) = {a, b, c})
    (h : HasNeverConditionOn D x y z) :
    HasNeverConditionOn D a b c := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, satisfiesNeverOn_triple_perm hxy hyz hxz hset hp⟩

/-- Every domain defined by a complete triple assignment `N` is a Condorcet domain. -/
theorem isCondorcetDomain_domainOfAssignment [LinearOrder A] (N : TripleAssignment A) :
    IsCondorcetDomain (domainOfAssignment N) := by
  rw [isCondorcetDomain_iff_forall_triple_never]
  intro a b c hab hbc hac
  obtain ⟨t, ht⟩ := exists_orderedTriple_of_distinct hab hbc hac
  refine hasNeverConditionOn_of_set_eq t.fst_ne_snd t.snd_ne_thd t.fst_ne_thd ht ?_
  refine ⟨(N t).pos, ?_⟩
  cases hidx : (N t).idx
  · left
    intro r hr
    have hrt := hr t
    simp only [SatisfiesAxisRule, hidx] at hrt
    exact hrt
  · right; left
    intro r hr
    have hrt := hr t
    simp only [SatisfiesAxisRule, hidx] at hrt
    exact hrt
  · right; right
    intro r hr
    have hrt := hr t
    simp only [SatisfiesAxisRule, hidx] at hrt
    exact hrt

/-- Every Condorcet domain is contained in `domainOfAssignment N` for some complete assignment
`N`. -/
theorem exists_tripleAssignment_subset [LinearOrder A] {D : Set (Ranking A)}
    (hD : IsCondorcetDomain D) :
    ∃ N : TripleAssignment A, D ⊆ domainOfAssignment N := by
  classical
  have hnev := (isCondorcetDomain_iff_forall_triple_never D).1 hD
  have hstep : ∀ t : OrderedTriple A, ∃ rule : AxisNeverRule,
      ∀ r ∈ D, SatisfiesAxisRule r t.fst t.snd t.thd rule := fun t ↦ by
    obtain ⟨p, hp⟩ := hnev t.fst t.snd t.thd t.fst_ne_snd t.snd_ne_thd t.fst_ne_thd
    rcases hp with h | h | h
    · exact ⟨⟨.first, p⟩, h⟩
    · exact ⟨⟨.second, p⟩, h⟩
    · exact ⟨⟨.third, p⟩, h⟩
  choose N hN using hstep
  exact ⟨N, fun r hr t ↦ hN t r hr⟩

end SocietalAxis

/-! ### Domain subclasses: maximal, maximum, full, peak-pit, maximum width, Fishburn, connected -/

section Subclasses

variable {A B : Type*}

/-- A Condorcet domain is **maximal** (MCD) if no strictly larger Condorcet domain contains it
(`main.tex`, Section 2). -/
def IsMaximalCD (D : Set (Ranking A)) : Prop :=
  IsCondorcetDomain D ∧ ∀ D' : Set (Ranking A), IsCondorcetDomain D' → D ⊆ D' → D' = D

theorem isMaximalCD_iff {D : Set (Ranking A)} :
    IsMaximalCD D ↔
      IsCondorcetDomain D ∧ ∀ D' : Set (Ranking A), IsCondorcetDomain D' → D ⊆ D' → D' = D :=
  Iff.rfl

/-- A Condorcet domain is **maximum** if it achieves the largest cardinality among all Condorcet
domains on the same finite set of alternatives (`main.tex`, Section 2). -/
def IsMaximumCD (D : Set (Ranking A)) : Prop :=
  IsCondorcetDomain D ∧ ∀ D' : Set (Ranking A), IsCondorcetDomain D' → D'.ncard ≤ D.ncard

/-- Every maximum Condorcet domain on a finite set of alternatives is maximal
(`main.tex`, Section 2). -/
theorem IsMaximumCD.isMaximalCD [Finite A] {D : Set (Ranking A)} (hD : IsMaximumCD D) :
    IsMaximalCD D := by
  have : Finite (Ranking A) := finite_ranking
  refine ⟨hD.1, fun D' hD' hsub ↦ ?_⟩
  exact (Set.eq_of_subset_of_ncard_le hsub (hD.2 D' hD') (Set.toFinite D')).symm

/-- Two domains are **isomorphic** if one is obtained from the other by relabelling alternatives
(`main.tex`, Section 2). -/
def IsIsomorphicDomain (D₁ : Set (Ranking A)) (D₂ : Set (Ranking B)) : Prop :=
  ∃ e : A ≃ B, (fun r : Ranking A ↦ r.relabel e) '' D₁ = D₂

/-- The **dual** of a domain, obtained by reversing every ranking (`main.tex`, Section 2). -/
def dualDomain (D : Set (Ranking A)) : Set (Ranking A) :=
  Ranking.reverse '' D

/-- A domain is **self-dual** if it is isomorphic to its dual (`main.tex`, Section 2). -/
def IsSelfDual (D : Set (Ranking A)) : Prop :=
  IsIsomorphicDomain D (dualDomain D)

/-- The **dual** of a Condorcet domain is a Condorcet domain. -/
theorem IsCondorcetDomain.dual {D : Set (Ranking A)} (hD : IsCondorcetDomain D) :
    IsCondorcetDomain (dualDomain D) := by
  rw [isCondorcetDomain_iff_forall_triple_never] at hD ⊢
  intro a b c hab hbc hac
  obtain ⟨p, hp⟩ := hD a b c hab hbc hac
  cases p
  · refine ⟨.bot, ?_⟩
    rcases hp with h | h | h
    · left; rintro _ ⟨r, hr, rfl⟩ hr'; exact h r hr ((hasTriplePos_reverse r a b c).2.2.1 hr')
    · right; left; rintro _ ⟨r, hr, rfl⟩ hr'
      exact h r hr ((hasTriplePos_reverse r b a c).2.2.1 hr')
    · right; right; rintro _ ⟨r, hr, rfl⟩ hr'
      exact h r hr ((hasTriplePos_reverse r c a b).2.2.1 hr')
  · refine ⟨.mid, ?_⟩
    rcases hp with h | h | h
    · left; rintro _ ⟨r, hr, rfl⟩ hr'; exact h r hr ((hasTriplePos_reverse r a b c).2.1.1 hr')
    · right; left; rintro _ ⟨r, hr, rfl⟩ hr'
      exact h r hr ((hasTriplePos_reverse r b a c).2.1.1 hr')
    · right; right; rintro _ ⟨r, hr, rfl⟩ hr'
      exact h r hr ((hasTriplePos_reverse r c a b).2.1.1 hr')
  · refine ⟨.top, ?_⟩
    rcases hp with h | h | h
    · left; rintro _ ⟨r, hr, rfl⟩ hr'; exact h r hr ((hasTriplePos_reverse r a b c).1.1 hr')
    · right; left; rintro _ ⟨r, hr, rfl⟩ hr'
      exact h r hr ((hasTriplePos_reverse r b a c).1.1 hr')
    · right; right; rintro _ ⟨r, hr, rfl⟩ hr'
      exact h r hr ((hasTriplePos_reverse r c a b).1.1 hr')

/-- A domain is **full** if it contains every ranking satisfying all never conditions satisfied by
the domain (`main.tex`, Section 2). -/
def IsFullCD (D : Set (Ranking A)) : Prop :=
  IsCondorcetDomain D ∧
    ∀ r : Ranking A,
      (∀ a b c : A, a ≠ b → b ≠ c → a ≠ c → ∀ p : TriplePos,
        SatisfiesNeverOn D a b c p → ¬ HasTriplePos r a b c p) → r ∈ D

theorem isFullCD_iff {D : Set (Ranking A)} :
    IsFullCD D ↔ IsCondorcetDomain D ∧
      ∀ r : Ranking A,
        (∀ a b c : A, a ≠ b → b ≠ c → a ≠ c → ∀ p : TriplePos,
          SatisfiesNeverOn D a b c p → ¬ HasTriplePos r a b c p) → r ∈ D := Iff.rfl

/-- A Condorcet domain is **peak-pit** if it is defined by a complete set of never conditions using
only `iN1` (`top`) and `iN3` (`bot`) (`main.tex`, Section 2). -/
def IsPeakPitDomain [LinearOrder A] (D : Set (Ranking A)) : Prop :=
  ∃ N : TripleAssignment A, (∀ t, (N t).IsPeakPit) ∧ D = domainOfAssignment N

theorem isPeakPitDomain_iff [LinearOrder A] {D : Set (Ranking A)} :
    IsPeakPitDomain D ↔
      ∃ N : TripleAssignment A, (∀ t, (N t).IsPeakPit) ∧ D = domainOfAssignment N := Iff.rfl

/-- Order-independent predicate stating that every triple satisfies a never-top or never-bottom
condition across `D`. -/
def SatisfiesPeakPit (D : Set (Ranking A)) : Prop :=
  ∀ a b c : A, a ≠ b → b ≠ c → a ≠ c →
    ∃ p : TriplePos, (p = .top ∨ p = .bot) ∧
      (SatisfiesNeverOn D a b c p ∨ SatisfiesNeverOn D b a c p ∨ SatisfiesNeverOn D c a b p)

theorem satisfiesPeakPit_iff {D : Set (Ranking A)} :
    SatisfiesPeakPit D ↔
      ∀ a b c : A, a ≠ b → b ≠ c → a ≠ c →
        ∃ p : TriplePos, (p = .top ∨ p = .bot) ∧
          (SatisfiesNeverOn D a b c p ∨ SatisfiesNeverOn D b a c p ∨
            SatisfiesNeverOn D c a b p) := Iff.rfl

theorem IsPeakPitDomain.isCondorcetDomain [LinearOrder A] {D : Set (Ranking A)}
    (hD : IsPeakPitDomain D) : IsCondorcetDomain D := by
  obtain ⟨N, -, rfl⟩ := hD
  exact isCondorcetDomain_domainOfAssignment N

theorem IsPeakPitDomain.satisfiesPeakPit [LinearOrder A] {D : Set (Ranking A)}
    (hD : IsPeakPitDomain D) : SatisfiesPeakPit D := by
  obtain ⟨N, hpp, rfl⟩ := hD
  intro a b c hab hbc hac
  obtain ⟨t, ht⟩ := exists_orderedTriple_of_distinct hab hbc hac
  refine ⟨(N t).pos, hpp t,
    satisfiesNeverOn_triple_perm t.fst_ne_snd t.snd_ne_thd t.fst_ne_thd ht ?_⟩
  cases hidx : (N t).idx
  · left; intro r hr; have hrt := hr t; simp only [SatisfiesAxisRule, hidx] at hrt; exact hrt
  · right; left; intro r hr; have hrt := hr t; simp only [SatisfiesAxisRule, hidx] at hrt
    exact hrt
  · right; right; intro r hr; have hrt := hr t; simp only [SatisfiesAxisRule, hidx] at hrt
    exact hrt

/-- Any domain satisfying `SatisfiesPeakPit` is contained in a peak-pit domain
`domainOfAssignment N` (hence the maximum size is identical under both definitions). -/
theorem exists_isPeakPitDomain_superset [LinearOrder A] {D : Set (Ranking A)}
    (hD : SatisfiesPeakPit D) :
    ∃ D' : Set (Ranking A), IsPeakPitDomain D' ∧ D ⊆ D' := by
  classical
  have hstep : ∀ t : OrderedTriple A, ∃ rule : AxisNeverRule,
      rule.IsPeakPit ∧ ∀ r ∈ D, SatisfiesAxisRule r t.fst t.snd t.thd rule := fun t ↦ by
    obtain ⟨p, hpp, hp⟩ := hD t.fst t.snd t.thd t.fst_ne_snd t.snd_ne_thd t.fst_ne_thd
    rcases hp with h | h | h
    · exact ⟨⟨.first, p⟩, hpp, h⟩
    · exact ⟨⟨.second, p⟩, hpp, h⟩
    · exact ⟨⟨.third, p⟩, hpp, h⟩
  choose N hNpp hNsat using hstep
  exact ⟨domainOfAssignment N, ⟨N, hNpp, rfl⟩, fun r hr t ↦ hNsat t r hr⟩

/-- A domain has **maximum width** if it contains a pair of reverse linear orders
(`main.tex`, Section 2). -/
def HasMaxWidth (D : Set (Ranking A)) : Prop :=
  ∃ r ∈ D, r.reverse ∈ D

theorem hasMaxWidth_iff {D : Set (Ranking A)} :
    HasMaxWidth D ↔ ∃ r ∈ D, r.reverse ∈ D := Iff.rfl

theorem HasMaxWidth.mono {D₁ D₂ : Set (Ranking A)} (h : HasMaxWidth D₁) (hsub : D₁ ⊆ D₂) :
    HasMaxWidth D₂ := by
  obtain ⟨r, hr, hrev⟩ := h
  exact ⟨r, hsub hr, hsub hrev⟩

/-- Two rankings differ by an **adjacent transposition** if they disagree on exactly one unordered
pair of alternatives (`main.tex`, Section 2). -/
def IsAdjacentTransposition (r₁ r₂ : Ranking A) : Prop :=
  ∃ a b : A, a ≠ b ∧
    (∀ x y : A, ({x, y} : Set A) ≠ {a, b} → (r₁.Prefers x y ↔ r₂.Prefers x y)) ∧
    (r₁.Prefers a b ↔ r₂.Prefers b a)

/-- A domain is **connected** if every pair of orders in it is connected by a sequence of adjacent
transpositions staying inside the domain (`main.tex`, Section 2). -/
def IsConnectedCD (D : Set (Ranking A)) : Prop :=
  ∀ r₁ ∈ D, ∀ r₂ ∈ D,
    Relation.ReflTransGen (fun s t ↦ s ∈ D ∧ t ∈ D ∧ IsAdjacentTransposition s t) r₁ r₂

/-- **Fishburn's alternating scheme** (`main.tex`, Section 2): on a sorted triple `(a, b, c)` in
`Fin n`, assign `2N1` if the 1-indexed middle element `b.val + 1` is even, and `2N3` if odd. -/
def fishburnAssignment (n : ℕ) : TripleAssignment (Fin n) := fun t ↦
  if (t.snd.val + 1) % 2 = 0 then AxisNeverRule.twoNOne else AxisNeverRule.twoNBot

theorem fishburnAssignment_of_even {n : ℕ} {t : OrderedTriple (Fin n)}
    (h : (t.snd.val + 1) % 2 = 0) :
    fishburnAssignment n t = AxisNeverRule.twoNOne := by
  simp [fishburnAssignment, h]

theorem fishburnAssignment_of_odd {n : ℕ} {t : OrderedTriple (Fin n)}
    (h : (t.snd.val + 1) % 2 ≠ 0) :
    fishburnAssignment n t = AxisNeverRule.twoNBot := by
  simp [fishburnAssignment, h]

/-- The **Fishburn domain** on `n` alternatives (`main.tex`, Section 2). -/
def fishburnDomain (n : ℕ) : Set (Ranking (Fin n)) :=
  domainOfAssignment (fishburnAssignment n)

theorem mem_fishburnDomain_iff {n : ℕ} {r : Ranking (Fin n)} :
    r ∈ fishburnDomain n ↔
      ∀ t : OrderedTriple (Fin n),
        SatisfiesAxisRule r t.fst t.snd t.thd (fishburnAssignment n t) := Iff.rfl

/-- Every Fishburn domain is a peak-pit Condorcet domain of maximum width. -/
theorem isPeakPitDomain_fishburnDomain (n : ℕ) : IsPeakPitDomain (fishburnDomain n) := by
  refine ⟨fishburnAssignment n, fun t ↦ ?_, rfl⟩
  unfold fishburnAssignment
  split_ifs
  · exact AxisNeverRule.isPeakPit_twoNOne
  · exact AxisNeverRule.isPeakPit_twoNBot

theorem hasMaxWidth_fishburnDomain (n : ℕ) : HasMaxWidth (fishburnDomain n) := by
  refine ⟨standardRanking (Fin n), ?_, ?_⟩
  · intro t
    unfold fishburnAssignment SatisfiesAxisRule
    split_ifs
    · rintro ⟨hba, _⟩
      exact lt_asymm t.fst_lt_snd hba
    · rintro ⟨_, hcb⟩
      exact lt_asymm t.snd_lt_thd hcb
  · intro t
    unfold fishburnAssignment SatisfiesAxisRule
    split_ifs
    · rintro ⟨_, hbc⟩
      exact lt_asymm t.snd_lt_thd ((standardRanking (Fin n)).reverse_prefers.1 hbc)
    · rintro ⟨hab, _⟩
      exact lt_asymm t.fst_lt_snd ((standardRanking (Fin n)).reverse_prefers.1 hab)

end Subclasses

/-! ### Restrictions and abundance (Section 4) -/

section Restrictions

variable {A : Type*}

/-- The **restriction** of a domain `D` to a subset `S` of alternatives (`main.tex`, Section 4). -/
def restrictDomain (D : Set (Ranking A)) (S : Set A) : Set (Ranking S) :=
  (fun r : Ranking A ↦ r.restrict S) '' D

theorem mem_restrictDomain_iff {D : Set (Ranking A)} {S : Set A} {s : Ranking S} :
    s ∈ restrictDomain D S ↔ ∃ r ∈ D, r.restrict S = s := Iff.rfl

theorem restrictDomain_mono {D₁ D₂ : Set (Ranking A)} (h : D₁ ⊆ D₂) (S : Set A) :
    restrictDomain D₁ S ⊆ restrictDomain D₂ S :=
  Set.image_mono h

/-- Restricting a Condorcet domain to any subset yields a Condorcet domain. -/
theorem IsCondorcetDomain.restrict {D : Set (Ranking A)} (hD : IsCondorcetDomain D) (S : Set A) :
    IsCondorcetDomain (restrictDomain D S) := by
  rw [isCondorcetDomain_iff_forall_triple_never] at hD ⊢
  intro a b c hab hbc hac
  have h1 : (a : A) ≠ b := fun h ↦ hab (Subtype.ext h)
  have h2 : (b : A) ≠ c := fun h ↦ hbc (Subtype.ext h)
  have h3 : (a : A) ≠ c := fun h ↦ hac (Subtype.ext h)
  obtain ⟨p, hp⟩ := hD a b c h1 h2 h3
  refine ⟨p, ?_⟩
  rcases hp with h | h | h
  · left; rintro _ ⟨r, hr, rfl⟩ hr'; exact h r hr (by cases p <;> simpa [HasTriplePos] using hr')
  · right; left; rintro _ ⟨r, hr, rfl⟩ hr'
    exact h r hr (by cases p <;> simpa [HasTriplePos] using hr')
  · right; right; rintro _ ⟨r, hr, rfl⟩ hr'
    exact h r hr (by cases p <;> simpa [HasTriplePos] using hr')

/-- A domain `D` is **`(k, s)`-abundant** if its restriction to every `k`-element subset of
alternatives has size at least `s` (`main.tex`, Section 4). -/
def IsAbundant (D : Set (Ranking A)) (k s : ℕ) : Prop :=
  ∀ S : Finset A, S.card = k → s ≤ (restrictDomain D (S : Set A)).ncard

theorem isAbundant_iff {D : Set (Ranking A)} {k s : ℕ} :
    IsAbundant D k s ↔ ∀ S : Finset A, S.card = k → s ≤ (restrictDomain D (S : Set A)).ncard :=
  Iff.rfl

/-- A domain is **ample** if it is `(2, 2)`-abundant (`main.tex`, Section 4). -/
def IsAmple (D : Set (Ranking A)) : Prop :=
  IsAbundant D 2 2

theorem isAmple_iff {D : Set (Ranking A)} : IsAmple D ↔ IsAbundant D 2 2 := Iff.rfl

/-- A domain is **copious** if it is `(3, 4)`-abundant (`main.tex`, Section 4). -/
def IsCopious (D : Set (Ranking A)) : Prop :=
  IsAbundant D 3 4

theorem isCopious_iff {D : Set (Ranking A)} : IsCopious D ↔ IsAbundant D 3 4 := Iff.rfl

end Restrictions

/-! ### Maximum domain size functions (Section 3) -/

section SizeFunctions

/-- `f(n)`: maximum size of a Condorcet domain on `n` alternatives (`main.tex`, Section 3). -/
noncomputable def maxCDSize (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ D : Set (Ranking (Fin n)), IsCondorcetDomain D ∧ D.ncard = m }

/-- `g(n)`: maximum size of a peak-pit Condorcet domain of maximum width on `n` alternatives
(`main.tex`, Section 3). -/
noncomputable def maxPeakPitMaxWidthCDSize (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ D : Set (Ranking (Fin n)),
    IsPeakPitDomain D ∧ HasMaxWidth D ∧ D.ncard = m }

/-- `h(n)`: maximum size of a peak-pit Condorcet domain on `n` alternatives
(`main.tex`, Section 3). -/
noncomputable def maxPeakPitCDSize (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ D : Set (Ranking (Fin n)), IsPeakPitDomain D ∧ D.ncard = m }

/-- `g_w(n)`: maximum size of a Condorcet domain of maximum width on `n` alternatives
(`main.tex`, Section 3). -/
noncomputable def maxWidthCDSize (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ D : Set (Ranking (Fin n)),
    IsCondorcetDomain D ∧ HasMaxWidth D ∧ D.ncard = m }

private theorem bddAbove_ncard_set (n : ℕ) (P : Set (Ranking (Fin n)) → Prop) :
    BddAbove { m : ℕ | ∃ D : Set (Ranking (Fin n)), P D ∧ D.ncard = m } := by
  have : Finite (Ranking (Fin n)) := finite_ranking
  refine ⟨Nat.card (Ranking (Fin n)), ?_⟩
  rintro _ ⟨D, -, rfl⟩
  exact Set.ncard_le_ncard (Set.subset_univ D) (Set.toFinite _) |>.trans_eq
    (Set.ncard_univ (Ranking (Fin n)))

private theorem bddAbove_ncard_set₂ (n : ℕ) (P Q : Set (Ranking (Fin n)) → Prop) :
    BddAbove { m : ℕ | ∃ D : Set (Ranking (Fin n)), P D ∧ Q D ∧ D.ncard = m } := by
  have : Finite (Ranking (Fin n)) := finite_ranking
  refine ⟨Nat.card (Ranking (Fin n)), ?_⟩
  rintro _ ⟨D, -, -, rfl⟩
  exact Set.ncard_le_ncard (Set.subset_univ D) (Set.toFinite _) |>.trans_eq
    (Set.ncard_univ (Ranking (Fin n)))

theorem ncard_le_maxCDSize {n : ℕ} {D : Set (Ranking (Fin n))} (hD : IsCondorcetDomain D) :
    D.ncard ≤ maxCDSize n :=
  le_csSup (bddAbove_ncard_set n _) ⟨D, hD, rfl⟩

theorem ncard_le_maxPeakPitMaxWidthCDSize {n : ℕ} {D : Set (Ranking (Fin n))}
    (hpp : IsPeakPitDomain D) (hmw : HasMaxWidth D) :
    D.ncard ≤ maxPeakPitMaxWidthCDSize n :=
  le_csSup (bddAbove_ncard_set₂ n _ _) ⟨D, hpp, hmw, rfl⟩

theorem ncard_le_maxPeakPitCDSize {n : ℕ} {D : Set (Ranking (Fin n))}
    (hpp : IsPeakPitDomain D) :
    D.ncard ≤ maxPeakPitCDSize n :=
  le_csSup (bddAbove_ncard_set n _) ⟨D, hpp, rfl⟩

theorem ncard_le_maxWidthCDSize {n : ℕ} {D : Set (Ranking (Fin n))}
    (hD : IsCondorcetDomain D) (hmw : HasMaxWidth D) :
    D.ncard ≤ maxWidthCDSize n :=
  le_csSup (bddAbove_ncard_set₂ n _ _) ⟨D, hD, hmw, rfl⟩

theorem exists_attains_maxCDSize (n : ℕ) :
    ∃ D : Set (Ranking (Fin n)), IsCondorcetDomain D ∧ D.ncard = maxCDSize n := by
  have hne : { m : ℕ | ∃ D : Set (Ranking (Fin n)), IsCondorcetDomain D ∧ D.ncard = m }.Nonempty :=
    ⟨_, fishburnDomain n, (isPeakPitDomain_fishburnDomain n).isCondorcetDomain, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_ncard_set n _)

theorem exists_attains_maxPeakPitMaxWidthCDSize (n : ℕ) :
    ∃ D : Set (Ranking (Fin n)),
      IsPeakPitDomain D ∧ HasMaxWidth D ∧ D.ncard = maxPeakPitMaxWidthCDSize n := by
  have hne : { m : ℕ | ∃ D : Set (Ranking (Fin n)),
      IsPeakPitDomain D ∧ HasMaxWidth D ∧ D.ncard = m }.Nonempty :=
    ⟨_, fishburnDomain n, isPeakPitDomain_fishburnDomain n, hasMaxWidth_fishburnDomain n, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_ncard_set₂ n _ _)

theorem exists_attains_maxPeakPitCDSize (n : ℕ) :
    ∃ D : Set (Ranking (Fin n)), IsPeakPitDomain D ∧ D.ncard = maxPeakPitCDSize n := by
  have hne : { m : ℕ | ∃ D : Set (Ranking (Fin n)), IsPeakPitDomain D ∧ D.ncard = m }.Nonempty :=
    ⟨_, fishburnDomain n, isPeakPitDomain_fishburnDomain n, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_ncard_set n _)

theorem exists_attains_maxWidthCDSize (n : ℕ) :
    ∃ D : Set (Ranking (Fin n)),
      IsCondorcetDomain D ∧ HasMaxWidth D ∧ D.ncard = maxWidthCDSize n := by
  have hne : { m : ℕ | ∃ D : Set (Ranking (Fin n)),
      IsCondorcetDomain D ∧ HasMaxWidth D ∧ D.ncard = m }.Nonempty :=
    ⟨_, fishburnDomain n, (isPeakPitDomain_fishburnDomain n).isCondorcetDomain,
      hasMaxWidth_fishburnDomain n, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_ncard_set₂ n _ _)

/-- `g(n) ≤ h(n)` (`main.tex`, Section 3). -/
theorem maxPeakPitMaxWidthCDSize_le_maxPeakPitCDSize (n : ℕ) :
    maxPeakPitMaxWidthCDSize n ≤ maxPeakPitCDSize n := by
  obtain ⟨D, hpp, -, hcard⟩ := exists_attains_maxPeakPitMaxWidthCDSize n
  exact hcard ▸ ncard_le_maxPeakPitCDSize hpp

/-- `h(n) ≤ f(n)` (`main.tex`, Section 3). -/
theorem maxPeakPitCDSize_le_maxCDSize (n : ℕ) :
    maxPeakPitCDSize n ≤ maxCDSize n := by
  obtain ⟨D, hpp, hcard⟩ := exists_attains_maxPeakPitCDSize n
  exact hcard ▸ ncard_le_maxCDSize hpp.isCondorcetDomain

/-- `g(n) ≤ g_w(n)` (`main.tex`, Section 3). -/
theorem maxPeakPitMaxWidthCDSize_le_maxWidthCDSize (n : ℕ) :
    maxPeakPitMaxWidthCDSize n ≤ maxWidthCDSize n := by
  obtain ⟨D, hpp, hmw, hcard⟩ := exists_attains_maxPeakPitMaxWidthCDSize n
  exact hcard ▸ ncard_le_maxWidthCDSize hpp.isCondorcetDomain hmw

/-- `g_w(n) ≤ f(n)` (`main.tex`, Section 3). -/
theorem maxWidthCDSize_le_maxCDSize (n : ℕ) :
    maxWidthCDSize n ≤ maxCDSize n := by
  obtain ⟨D, hD, -, hcard⟩ := exists_attains_maxWidthCDSize n
  exact hcard ▸ ncard_le_maxCDSize hD

/-- `1 ≤ g(n)` for every `n : ℕ` (witnessed by the Fishburn domain containing `standardRanking`). -/
theorem one_le_maxPeakPitMaxWidthCDSize (n : ℕ) : 1 ≤ maxPeakPitMaxWidthCDSize n := by
  have : Finite (Ranking (Fin n)) := finite_ranking
  obtain ⟨r, hr, -⟩ := hasMaxWidth_fishburnDomain n
  have hpos : 0 < (fishburnDomain n).ncard :=
    Set.ncard_pos (Set.toFinite _) |>.2 ⟨r, hr⟩
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos
    (ncard_le_maxPeakPitMaxWidthCDSize (isPeakPitDomain_fishburnDomain n)
      (hasMaxWidth_fishburnDomain n)))

theorem one_le_maxPeakPitCDSize (n : ℕ) : 1 ≤ maxPeakPitCDSize n :=
  (one_le_maxPeakPitMaxWidthCDSize n).trans (maxPeakPitMaxWidthCDSize_le_maxPeakPitCDSize n)

theorem one_le_maxWidthCDSize (n : ℕ) : 1 ≤ maxWidthCDSize n :=
  (one_le_maxPeakPitMaxWidthCDSize n).trans (maxPeakPitMaxWidthCDSize_le_maxWidthCDSize n)

theorem one_le_maxCDSize (n : ℕ) : 1 ≤ maxCDSize n :=
  (one_le_maxPeakPitCDSize n).trans (maxPeakPitCDSize_le_maxCDSize n)

/-- Any domain satisfying `SatisfiesPeakPit` has cardinality at most `maxPeakPitCDSize n`. -/
theorem ncard_le_maxPeakPitCDSize_of_satisfiesPeakPit {n : ℕ} {D : Set (Ranking (Fin n))}
    (hD : SatisfiesPeakPit D) : D.ncard ≤ maxPeakPitCDSize n := by
  have : Finite (Ranking (Fin n)) := finite_ranking
  obtain ⟨D', hpp, hsub⟩ := exists_isPeakPitDomain_superset hD
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_le_maxPeakPitCDSize hpp)

end SizeFunctions

end Papers.arxiv_2601_07336
