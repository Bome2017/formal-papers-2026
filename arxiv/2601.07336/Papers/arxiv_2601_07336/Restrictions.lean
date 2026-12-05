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

public import Papers.arxiv_2601_07336.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Restrictions, copiousness, maximality, and small-order base values

Structural results on restrictions of Condorcet domains (Section 4 of `arXiv:2601.07336`)
together with exact small-order base values (`n = 1, 2, 3`) of the maximum size functions
`f`, `g`, `h`, and `g_w`.

## Main results

* `card_le_four_of_isCondorcetDomain`: every Condorcet domain on 3 alternatives has size at most 4.
* `isAmple_of_isCopious`: every copious domain on at least 3 alternatives is ample.
* `isMaximalCD_of_isFullCD_of_isCopious`: every copious full Condorcet domain is maximal.
* `maxCDSize_one`, `maxCDSize_two`, `maxCDSize_three`, `maxPeakPitMaxWidthCDSize_two`: exact base
  values for `n ≤ 3`.
-/

public section

namespace Papers.arxiv_2601_07336

open Cslib.GameTheory.SocialChoice

section Restrictions

variable {A : Type*}

/-- On a 3-element set, every Condorcet domain has size at most 4 (`main.tex`, Section 4). -/
theorem card_le_four_of_isCondorcetDomain [Fintype A] (hcard : Fintype.card A = 3)
    {D : Set (Ranking A)} (hD : IsCondorcetDomain D) :
    D.ncard ≤ 4 := by
  classical
  have : Finite (Ranking A) := finite_ranking
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  let a : A := e.symm 0
  let b : A := e.symm 1
  let c : A := e.symm 2
  have hab : a ≠ b := fun h ↦ by have := e.symm.injective h; omega
  have hbc : b ≠ c := fun h ↦ by have := e.symm.injective h; omega
  have hac : a ≠ c := fun h ↦ by have := e.symm.injective h; omega
  have hall : ∀ x : A, x = a ∨ x = b ∨ x = c := fun x ↦ by
    have hx : (e x).val < 3 := (e x).isLt
    have h012 : e x = 0 ∨ e x = 1 ∨ e x = 2 := by omega
    rcases h012 with h | h | h
    · exact Or.inl (by rw [← e.symm_apply_apply x, h])
    · exact Or.inr (Or.inl (by rw [← e.symm_apply_apply x, h]))
    · exact Or.inr (Or.inr (by rw [← e.symm_apply_apply x, h]))
  let code : Ranking A → Fin 6 := fun r ↦
    if r.Prefers a b then
      if r.Prefers b c then 0
      else if r.Prefers a c then 1
      else 2
    else
      if r.Prefers c b then 3
      else if r.Prefers c a then 4
      else 5
  have hcode_spec : ∀ r : Ranking A,
      (code r = 0 → r.Prefers a b ∧ r.Prefers b c ∧ r.Prefers a c) ∧
      (code r = 1 → r.Prefers a b ∧ r.Prefers c b ∧ r.Prefers a c) ∧
      (code r = 2 → r.Prefers a b ∧ r.Prefers c b ∧ r.Prefers c a) ∧
      (code r = 3 → r.Prefers b a ∧ r.Prefers c b ∧ r.Prefers c a) ∧
      (code r = 4 → r.Prefers b a ∧ r.Prefers b c ∧ r.Prefers c a) ∧
      (code r = 5 → r.Prefers b a ∧ r.Prefers b c ∧ r.Prefers a c) := fun r ↦ by
    by_cases h1 : r.Prefers a b <;> by_cases h2 : r.Prefers b c <;>
      by_cases h3 : r.Prefers a c
    · have hc : code r = 0 := by simp [code, h1, h2]
      rw [hc]; exact ⟨fun _ ↦ ⟨h1, h2, h3⟩, by omega, by omega, by omega, by omega, by omega⟩
    · exact absurd (r.trans a b c h1 h2) h3
    · have hc : code r = 1 := by simp [code, h1, h2, h3]
      rw [hc]
      exact ⟨by omega, fun _ ↦ ⟨h1, (r.not_prefers_iff hbc).1 h2, h3⟩,
        by omega, by omega, by omega, by omega⟩
    · have hc : code r = 2 := by simp [code, h1, h2, h3]
      rw [hc]
      exact ⟨by omega, by omega,
        fun _ ↦ ⟨h1, (r.not_prefers_iff hbc).1 h2, (r.not_prefers_iff hac).1 h3⟩,
        by omega, by omega, by omega⟩
    · have hcb : ¬ r.Prefers c b := r.asymm h2
      have hca : ¬ r.Prefers c a := r.asymm h3
      have hc : code r = 5 := by simp [code, h1, hcb, hca]
      rw [hc]
      exact ⟨by omega, by omega, by omega, by omega, by omega,
        fun _ ↦ ⟨(r.not_prefers_iff hab).1 h1, h2, h3⟩⟩
    · have hcb : ¬ r.Prefers c b := r.asymm h2
      have hca : r.Prefers c a := (r.not_prefers_iff hac).1 h3
      have hc : code r = 4 := by simp [code, h1, hcb, hca]
      rw [hc]
      exact ⟨by omega, by omega, by omega, by omega,
        fun _ ↦ ⟨(r.not_prefers_iff hab).1 h1, h2, hca⟩, by omega⟩
    · have hba : r.Prefers b a := (r.not_prefers_iff hab).1 h1
      have hcb : r.Prefers c b := (r.not_prefers_iff hbc).1 h2
      exact absurd (r.trans c b a hcb hba) (r.asymm h3)
    · have hba : r.Prefers b a := (r.not_prefers_iff hab).1 h1
      have hcb : r.Prefers c b := (r.not_prefers_iff hbc).1 h2
      have hca : r.Prefers c a := (r.not_prefers_iff hac).1 h3
      have hc : code r = 3 := by simp [code, h1, hcb]
      rw [hc]
      exact ⟨by omega, by omega, by omega, fun _ ↦ ⟨hba, hcb, hca⟩, by omega, by omega⟩
  have hinj : Function.Injective code := by
    intro r₁ r₂ heq
    have hpair : (r₁.Prefers a b ↔ r₂.Prefers a b) ∧
        (r₁.Prefers b c ↔ r₂.Prefers b c) ∧ (r₁.Prefers a c ↔ r₂.Prefers a c) := by
      have hv : code r₁ = 0 ∨ code r₁ = 1 ∨ code r₁ = 2 ∨
          code r₁ = 3 ∨ code r₁ = 4 ∨ code r₁ = 5 := by omega
      rcases hv with h | h | h | h | h | h
      · obtain ⟨p1, p2, p3⟩ := (hcode_spec r₁).1 h
        obtain ⟨q1, q2, q3⟩ := (hcode_spec r₂).1 (heq ▸ h)
        exact ⟨iff_of_true p1 q1, iff_of_true p2 q2, iff_of_true p3 q3⟩
      · obtain ⟨p1, p2, p3⟩ := (hcode_spec r₁).2.1 h
        obtain ⟨q1, q2, q3⟩ := (hcode_spec r₂).2.1 (heq ▸ h)
        exact ⟨iff_of_true p1 q1, iff_of_false (r₁.asymm p2) (r₂.asymm q2), iff_of_true p3 q3⟩
      · obtain ⟨p1, p2, p3⟩ := (hcode_spec r₁).2.2.1 h
        obtain ⟨q1, q2, q3⟩ := (hcode_spec r₂).2.2.1 (heq ▸ h)
        exact ⟨iff_of_true p1 q1, iff_of_false (r₁.asymm p2) (r₂.asymm q2),
          iff_of_false (r₁.asymm p3) (r₂.asymm q3)⟩
      · obtain ⟨p1, p2, p3⟩ := (hcode_spec r₁).2.2.2.1 h
        obtain ⟨q1, q2, q3⟩ := (hcode_spec r₂).2.2.2.1 (heq ▸ h)
        exact ⟨iff_of_false (r₁.asymm p1) (r₂.asymm q1),
          iff_of_false (r₁.asymm p2) (r₂.asymm q2),
          iff_of_false (r₁.asymm p3) (r₂.asymm q3)⟩
      · obtain ⟨p1, p2, p3⟩ := (hcode_spec r₁).2.2.2.2.1 h
        obtain ⟨q1, q2, q3⟩ := (hcode_spec r₂).2.2.2.2.1 (heq ▸ h)
        exact ⟨iff_of_false (r₁.asymm p1) (r₂.asymm q1), iff_of_true p2 q2,
          iff_of_false (r₁.asymm p3) (r₂.asymm q3)⟩
      · obtain ⟨p1, p2, p3⟩ := (hcode_spec r₁).2.2.2.2.2 h
        obtain ⟨q1, q2, q3⟩ := (hcode_spec r₂).2.2.2.2.2 (heq ▸ h)
        exact ⟨iff_of_false (r₁.asymm p1) (r₂.asymm q1), iff_of_true p2 q2, iff_of_true p3 q3⟩
    ext x y
    rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
    · exact iff_of_false (r₁.irrefl _) (r₂.irrefl _)
    · exact hpair.1
    · exact hpair.2.2
    · exact Ranking.prefers_iff_swap hpair.1
    · exact iff_of_false (r₁.irrefl _) (r₂.irrefl _)
    · exact hpair.2.1
    · exact Ranking.prefers_iff_swap hpair.2.2
    · exact Ranking.prefers_iff_swap hpair.2.1
    · exact iff_of_false (r₁.irrefl _) (r₂.irrefl _)
  have hnev := (isCondorcetDomain_iff_forall_triple_never D).1 hD a b c hab hbc hac
  obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 hnev
  have hmiss : ∃ i j : Fin 6, i ≠ j ∧ i ∉ code '' D ∧ j ∉ code '' D := by
    cases p
    · rcases hp with h | h | h
      · refine ⟨0, 1, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h0⟩; obtain ⟨h1, _, h3⟩ := (hcode_spec r).1 h0
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_top_iff ..).2 ⟨h1, h3⟩)
        · rintro ⟨r, hr, h1⟩; obtain ⟨h1', _, h3⟩ := (hcode_spec r).2.1 h1
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_top_iff ..).2 ⟨h1', h3⟩)
      · refine ⟨4, 5, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h4⟩; obtain ⟨h1, h2, _⟩ := (hcode_spec r).2.2.2.2.1 h4
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_top_iff ..).2 ⟨h1, h2⟩)
        · rintro ⟨r, hr, h5⟩; obtain ⟨h1, h2, _⟩ := (hcode_spec r).2.2.2.2.2 h5
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_top_iff ..).2 ⟨h1, h2⟩)
      · refine ⟨2, 3, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h2⟩; obtain ⟨_, h2', h3⟩ := (hcode_spec r).2.2.1 h2
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_top_iff ..).2 ⟨h3, h2'⟩)
        · rintro ⟨r, hr, h3⟩; obtain ⟨_, h2', h3'⟩ := (hcode_spec r).2.2.2.1 h3
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_top_iff ..).2 ⟨h3', h2'⟩)
    · rcases hp with h | h | h
      · refine ⟨2, 5, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h2⟩; obtain ⟨h1, _, h3⟩ := (hcode_spec r).2.2.1 h2
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_mid_iff ..).2 (Or.inr ⟨h3, h1⟩))
        · rintro ⟨r, hr, h5⟩; obtain ⟨h1, _, h3⟩ := (hcode_spec r).2.2.2.2.2 h5
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_mid_iff ..).2 (Or.inl ⟨h1, h3⟩))
      · refine ⟨0, 3, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h0⟩; obtain ⟨h1, h2, _⟩ := (hcode_spec r).1 h0
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_mid_iff ..).2 (Or.inl ⟨h1, h2⟩))
        · rintro ⟨r, hr, h3⟩; obtain ⟨h1, h2, _⟩ := (hcode_spec r).2.2.2.1 h3
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_mid_iff ..).2 (Or.inr ⟨h2, h1⟩))
      · refine ⟨1, 4, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h1⟩; obtain ⟨_, h2, h3⟩ := (hcode_spec r).2.1 h1
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_mid_iff ..).2 (Or.inl ⟨h3, h2⟩))
        · rintro ⟨r, hr, h4⟩; obtain ⟨_, h2, h3⟩ := (hcode_spec r).2.2.2.2.1 h4
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_mid_iff ..).2 (Or.inr ⟨h2, h3⟩))
    · rcases hp with h | h | h
      · refine ⟨3, 4, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h3⟩; obtain ⟨h1, _, h3'⟩ := (hcode_spec r).2.2.2.1 h3
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_bot_iff ..).2 ⟨h1, h3'⟩)
        · rintro ⟨r, hr, h4⟩; obtain ⟨h1, _, h3'⟩ := (hcode_spec r).2.2.2.2.1 h4
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_bot_iff ..).2 ⟨h1, h3'⟩)
      · refine ⟨1, 2, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h1⟩; obtain ⟨h1', h2, _⟩ := (hcode_spec r).2.1 h1
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_bot_iff ..).2 ⟨h1', h2⟩)
        · rintro ⟨r, hr, h2⟩; obtain ⟨h1', h2', _⟩ := (hcode_spec r).2.2.1 h2
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_bot_iff ..).2 ⟨h1', h2'⟩)
      · refine ⟨0, 5, by decide, ?_, ?_⟩
        · rintro ⟨r, hr, h0⟩; obtain ⟨_, h2, h3⟩ := (hcode_spec r).1 h0
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_bot_iff ..).2 ⟨h3, h2⟩)
        · rintro ⟨r, hr, h5⟩; obtain ⟨_, h2, h3⟩ := (hcode_spec r).2.2.2.2.2 h5
          exact satisfiesNeverOn_iff.1 h r hr ((hasTriplePos_bot_iff ..).2 ⟨h3, h2⟩)
  obtain ⟨i, j, hij, hi, hj⟩ := hmiss
  have hsub : code '' D ⊆ ({i, j}ᶜ : Set (Fin 6)) := by
    rintro _ ⟨r, hr, rfl⟩ hmem
    rcases hmem with rfl | rfl
    · exact hi ⟨r, hr, rfl⟩
    · exact hj ⟨r, hr, rfl⟩
  have h1 : D.ncard = (code '' D).ncard := (Set.ncard_image_of_injective D hinj).symm
  have h2 : (code '' D).ncard ≤ ({i, j}ᶜ : Set (Fin 6)).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3 : ({i, j}ᶜ : Set (Fin 6)).ncard = 4 := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_pair hij]
  omega

/-- Every copious domain on at least 3 alternatives is ample (`main.tex`, Section 4). -/
theorem isAmple_of_isCopious [Fintype A] (h3 : 3 ≤ Fintype.card A)
    {D : Set (Ranking A)} (hcop : IsCopious D) :
    IsAmple D := by
  classical
  have : Finite (Ranking A) := finite_ranking
  rw [isAmple_iff, isAbundant_iff]
  intro S hScard
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hScard
  have hne : (Finset.univ \ ({a, b} : Finset A)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : Fintype.card A ≤ 2 := by
      have : Finset.univ ⊆ ({a, b} : Finset A) := Finset.sdiff_eq_empty_iff_subset.1 hemp
      calc Fintype.card A = Finset.univ.card := Finset.card_univ.symm
        _ ≤ ({a, b} : Finset A).card := Finset.card_le_card this
        _ = 2 := Finset.card_pair hab
    omega
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc
  have hca : c ≠ a := fun h ↦ hc.2 (Or.inl h)
  have hcb : c ≠ b := fun h ↦ hc.2 (Or.inr h)
  let T : Finset A := insert c {a, b}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
  have h4 : 4 ≤ (restrictDomain D (T : Set A)).ncard :=
    (isAbundant_iff.1 (isCopious_iff.1 hcop)) T hTcard
  by_contra hlt
  have hle1 : (restrictDomain D (({a, b} : Finset A) : Set A)).ncard ≤ 1 := by omega
  have hconst : (∀ r ∈ D, r.Prefers a b) ∨ (∀ r ∈ D, r.Prefers b a) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ := hboth
    have h₂' : r₂.Prefers a b := r₂.prefers_of_not_prefers hab.symm h₂
    let a' : (({a, b} : Finset A) : Set A) := ⟨a, by simp⟩
    let b' : (({a, b} : Finset A) : Set A) := ⟨b, by simp⟩
    have hneq : r₁.restrict (({a, b} : Finset A) : Set A) ≠
        r₂.restrict (({a, b} : Finset A) : Set A) := fun heq ↦ by
      have hprop := congrArg (fun r : Ranking (({a, b} : Finset A) : Set A) ↦ r.Prefers a' b') heq
      have hiff : r₁.Prefers a b ↔ r₂.Prefers a b := by
        simpa [Ranking.restrict_prefers] using iff_of_eq hprop
      exact h₁ (hiff.2 h₂')
    have hsub : ({r₁.restrict _, r₂.restrict _} : Set _) ⊆
        restrictDomain D (({a, b} : Finset A) : Set A) := by
      rintro _ (rfl | rfl)
      · exact mem_restrictDomain_iff.2 ⟨r₁, hr₁, rfl⟩
      · exact mem_restrictDomain_iff.2 ⟨r₂, hr₂, rfl⟩
    have : Finite (Ranking (({a, b} : Finset A) : Set A)) := finite_ranking
    have h2le : 2 ≤ (restrictDomain D (({a, b} : Finset A) : Set A)).ncard := by
      rw [← Set.ncard_pair hneq]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  let aT : (T : Set A) := ⟨a, by simp [T]⟩
  let bT : (T : Set A) := ⟨b, by simp [T]⟩
  let cT : (T : Set A) := ⟨c, by simp [T]⟩
  have hpos : ∀ r ∈ restrictDomain D (T : Set A),
      ∀ s ∈ restrictDomain D (T : Set A),
        (r.Prefers cT aT ↔ s.Prefers cT aT) → (r.Prefers cT bT ↔ s.Prefers cT bT) → r = s := by
    intro r hr s hs hca' hcb'
    obtain ⟨r, hrD, rfl⟩ := mem_restrictDomain_iff.1 hr
    obtain ⟨s, hsD, rfl⟩ := mem_restrictDomain_iff.1 hs
    have hab_eq : r.Prefers a b ↔ s.Prefers a b := by
      rcases hconst with h | h
      · exact iff_of_true (h r hrD) (h s hsD)
      · exact iff_of_false (r.asymm (h r hrD)) (s.asymm (h s hsD))
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Ranking.restrict_prefers] at hca' hcb' ⊢
    simp only [Finset.mem_coe, T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact iff_of_false (r.irrefl _) (s.irrefl _)
    · exact hca'
    · exact hcb'
    · exact Ranking.prefers_iff_swap hca'
    · exact iff_of_false (r.irrefl _) (s.irrefl _)
    · exact hab_eq
    · exact Ranking.prefers_iff_swap hcb'
    · exact Ranking.prefers_iff_swap hab_eq
    · exact iff_of_false (r.irrefl _) (s.irrefl _)
  let enc : Ranking (T : Set A) → Fin 3 := fun r ↦
    if r.Prefers cT aT then
      if r.Prefers cT bT then 0 else 1
    else
      if r.Prefers cT bT then 1 else 2
  have hinjOn : Set.InjOn enc (restrictDomain D (T : Set A)) := by
    intro r hr s hs heq
    obtain ⟨r', hr', rfl⟩ := mem_restrictDomain_iff.1 hr
    obtain ⟨s', hs', rfl⟩ := mem_restrictDomain_iff.1 hs
    have hcontra : ∀ (u v : Ranking A), u ∈ D → v ∈ D →
        u.Prefers c a → ¬ u.Prefers c b → ¬ v.Prefers c a → v.Prefers c b → False := by
      intro u v hu hv h1 h2 h3 h4'
      rcases hconst with hc' | hc'
      · exact h2 (u.trans c a b h1 (hc' u hu))
      · exact h3 (v.trans c b a h4' (hc' v hv))
    dsimp only [enc] at heq
    simp only [Ranking.restrict_prefers] at heq
    have hpair : (r'.Prefers c a ↔ s'.Prefers c a) ∧ (r'.Prefers c b ↔ s'.Prefers c b) := by
      by_cases hra : r'.Prefers c a <;> by_cases hrb : r'.Prefers c b <;>
        by_cases hsa : s'.Prefers c a <;> by_cases hsb : s'.Prefers c b
      · exact ⟨iff_of_true hra hsa, iff_of_true hrb hsb⟩
      · rw [ite_eq_left hra, ite_eq_left hrb, ite_eq_left hsa, ite_eq_right hsb] at heq; omega
      · rw [ite_eq_left hra, ite_eq_left hrb, ite_eq_right hsa, ite_eq_left hsb] at heq; omega
      · rw [ite_eq_left hra, ite_eq_left hrb, ite_eq_right hsa, ite_eq_right hsb] at heq; omega
      · rw [ite_eq_left hra, ite_eq_right hrb, ite_eq_left hsa, ite_eq_left hsb] at heq; omega
      · exact ⟨iff_of_true hra hsa, iff_of_false hrb hsb⟩
      · exact absurd (hcontra r' s' hr' hs' hra hrb hsa hsb) id
      · rw [ite_eq_left hra, ite_eq_right hrb, ite_eq_right hsa, ite_eq_right hsb] at heq; omega
      · rw [ite_eq_right hra, ite_eq_left hrb, ite_eq_left hsa, ite_eq_left hsb] at heq; omega
      · exact absurd (hcontra s' r' hs' hr' hsa hsb hra hrb) id
      · exact ⟨iff_of_false hra hsa, iff_of_true hrb hsb⟩
      · rw [ite_eq_right hra, ite_eq_left hrb, ite_eq_right hsa, ite_eq_right hsb] at heq; omega
      · rw [ite_eq_right hra, ite_eq_right hrb, ite_eq_left hsa, ite_eq_left hsb] at heq; omega
      · rw [ite_eq_right hra, ite_eq_right hrb, ite_eq_left hsa, ite_eq_right hsb] at heq; omega
      · rw [ite_eq_right hra, ite_eq_right hrb, ite_eq_right hsa, ite_eq_left hsb] at heq; omega
      · exact ⟨iff_of_false hra hsa, iff_of_false hrb hsb⟩
    exact hpos _ (mem_restrictDomain_iff.2 ⟨r', hr', rfl⟩)
      _ (mem_restrictDomain_iff.2 ⟨s', hs', rfl⟩)
      (by simpa [Ranking.restrict_prefers] using hpair.1)
      (by simpa [Ranking.restrict_prefers] using hpair.2)
  have hle3 : (restrictDomain D (T : Set A)).ncard ≤ 3 := by
    calc (restrictDomain D (T : Set A)).ncard
        ≤ (Set.univ : Set (Fin 3)).ncard :=
          Set.ncard_le_ncard_of_injOn enc (fun _ _ ↦ Set.mem_univ _) hinjOn (Set.toFinite _)
      _ = 3 := by simp
  omega

/-- Every copious full Condorcet domain is maximal (`main.tex`, Section 4). -/
theorem isMaximalCD_of_isFullCD_of_isCopious
    {D : Set (Ranking A)} (hfull : IsFullCD D) (hcop : IsCopious D) :
    IsMaximalCD D := by
  classical
  rw [isFullCD_iff] at hfull
  rw [isMaximalCD_iff]
  refine ⟨hfull.1, fun D' hD' hsub ↦ ?_⟩
  refine Set.Subset.antisymm ?_ hsub
  intro r hr'
  apply hfull.2
  intro a b c hab hbc hac p hnev hrp
  let T : Finset A := {a, b, c}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have h4 : 4 ≤ (restrictDomain D (T : Set A)).ncard :=
    (isAbundant_iff.1 (isCopious_iff.1 hcop)) T hTcard
  have hTcard' : Fintype.card (T : Set A) = 3 := by
    simpa using hTcard
  have hle4 : (restrictDomain D' (T : Set A)).ncard ≤ 4 :=
    card_le_four_of_isCondorcetDomain hTcard' (hD'.restrict (T : Set A))
  have hsubT : restrictDomain D (T : Set A) ⊆ restrictDomain D' (T : Set A) :=
    restrictDomain_mono hsub (T : Set A)
  have hnotmem : r.restrict (T : Set A) ∉ restrictDomain D (T : Set A) := by
    intro hmem
    obtain ⟨s, hs, hseq⟩ := mem_restrictDomain_iff.1 hmem
    have h1 : s.Prefers a b ↔ r.Prefers a b := by
      have hp := congrArg (fun q : Ranking (T : Set A) ↦
        q.Prefers ⟨a, by simp [T]⟩ ⟨b, by simp [T]⟩) hseq
      simpa using iff_of_eq hp
    have h2 : s.Prefers a c ↔ r.Prefers a c := by
      have hp := congrArg (fun q : Ranking (T : Set A) ↦
        q.Prefers ⟨a, by simp [T]⟩ ⟨c, by simp [T]⟩) hseq
      simpa using iff_of_eq hp
    have h3 : s.Prefers b a ↔ r.Prefers b a := Ranking.prefers_iff_swap h1
    have h4' : s.Prefers c a ↔ r.Prefers c a := Ranking.prefers_iff_swap h2
    apply satisfiesNeverOn_iff.1 hnev s hs
    cases p
    · rw [hasTriplePos_top_iff] at hrp ⊢
      exact ⟨h1.2 hrp.1, h2.2 hrp.2⟩
    · rw [hasTriplePos_mid_iff] at hrp ⊢
      exact hrp.imp (fun h ↦ ⟨h3.2 h.1, h2.2 h.2⟩) (fun h ↦ ⟨h4'.2 h.1, h1.2 h.2⟩)
    · rw [hasTriplePos_bot_iff] at hrp ⊢
      exact ⟨h3.2 hrp.1, h4'.2 hrp.2⟩
  have : Finite (Ranking (T : Set A)) := finite_ranking
  have hlt : (restrictDomain D (T : Set A)).ncard < (restrictDomain D' (T : Set A)).ncard := by
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨hsubT, fun hrev ↦ hnotmem (hrev (mem_restrictDomain_iff.2 ⟨r, hr', rfl⟩))⟩
  omega

end Restrictions

section BaseValues

/-- Exact base value `f(1) = 1`. -/
theorem maxCDSize_one : maxCDSize 1 = 1 := by
  have : Finite (Ranking (Fin 1)) := finite_ranking
  refine le_antisymm ?_ (one_le_maxCDSize 1)
  obtain ⟨D, -, hcard⟩ := exists_attains_maxCDSize 1
  rw [← hcard]
  have hsub : D ⊆ {standardRanking (Fin 1)} := by
    intro r _
    refine Set.mem_singleton_iff.2 ?_
    ext a b
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha; subst hb
    exact iff_of_false (r.irrefl _) ((standardRanking (Fin 1)).irrefl _)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)

/-- Exact base value `g(1) = 1`. -/
theorem maxPeakPitMaxWidthCDSize_one : maxPeakPitMaxWidthCDSize 1 = 1 :=
  le_antisymm ((maxPeakPitMaxWidthCDSize_le_maxPeakPitCDSize 1).trans
    ((maxPeakPitCDSize_le_maxCDSize 1).trans_eq maxCDSize_one))
    (one_le_maxPeakPitMaxWidthCDSize 1)

/-- Exact base value `h(1) = 1`. -/
theorem maxPeakPitCDSize_one : maxPeakPitCDSize 1 = 1 :=
  le_antisymm ((maxPeakPitCDSize_le_maxCDSize 1).trans_eq maxCDSize_one)
    (one_le_maxPeakPitCDSize 1)

/-- Exact base value `g_w(1) = 1`. -/
theorem maxWidthCDSize_one : maxWidthCDSize 1 = 1 :=
  le_antisymm ((maxWidthCDSize_le_maxCDSize 1).trans_eq maxCDSize_one)
    (one_le_maxWidthCDSize 1)

private theorem subset_two_rankings (D : Set (Ranking (Fin 2))) :
    D ⊆ {standardRanking (Fin 2), (standardRanking (Fin 2)).reverse} := by
  intro r _
  by_cases h01 : r.Prefers 0 1
  · left; ext a b
    fin_cases a <;> fin_cases b
    · exact iff_of_false (r.irrefl _) ((standardRanking (Fin 2)).irrefl _)
    · exact iff_of_true h01 (by simp)
    · exact iff_of_false (r.asymm h01) (by simp)
    · exact iff_of_false (r.irrefl _) ((standardRanking (Fin 2)).irrefl _)
  · right; ext a b
    have h10 : r.Prefers 1 0 := r.prefers_of_not_prefers (by decide) h01
    fin_cases a <;> fin_cases b
    · exact iff_of_false (r.irrefl _) (by simp)
    · exact iff_of_false h01 (by simp)
    · exact iff_of_true h10 (by simp)
    · exact iff_of_false (r.irrefl _) (by simp)

/-- Exact base value `g(2) = 2`. -/
theorem maxPeakPitMaxWidthCDSize_two : maxPeakPitMaxWidthCDSize 2 = 2 := by
  have : Finite (Ranking (Fin 2)) := finite_ranking
  refine le_antisymm ?_ ?_
  · obtain ⟨D, -, -, hcard⟩ := exists_attains_maxPeakPitMaxWidthCDSize 2
    rw [← hcard]
    exact (Set.ncard_le_ncard (subset_two_rankings D) (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  · have hneq : standardRanking (Fin 2) ≠ (standardRanking (Fin 2)).reverse := fun h ↦ by
      have hp := congrArg (fun r : Ranking (Fin 2) ↦ r.Prefers 0 1) h
      have hiff : (0 : Fin 2) < 1 ↔ (1 : Fin 2) < 0 := by
        simpa [Ranking.reverse_prefers] using iff_of_eq hp
      exact absurd (hiff.1 (by decide)) (by decide)
    have hsub : {standardRanking (Fin 2), (standardRanking (Fin 2)).reverse} ⊆
        fishburnDomain 2 := by
      rintro _ (rfl | rfl)
      · rw [mem_fishburnDomain_iff]; intro t
        exfalso; have := t.fst_lt_snd; have := t.snd_lt_thd; omega
      · rw [mem_fishburnDomain_iff]; intro t
        exfalso; have := t.fst_lt_snd; have := t.snd_lt_thd; omega
    calc 2 = ({standardRanking (Fin 2), (standardRanking (Fin 2)).reverse} : Set _).ncard :=
          (Set.ncard_pair hneq).symm
      _ ≤ (fishburnDomain 2).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ maxPeakPitMaxWidthCDSize 2 :=
          ncard_le_maxPeakPitMaxWidthCDSize (isPeakPitDomain_fishburnDomain 2)
            (hasMaxWidth_fishburnDomain 2)

/-- Exact base value `f(2) = 2`. -/
theorem maxCDSize_two : maxCDSize 2 = 2 := by
  have : Finite (Ranking (Fin 2)) := finite_ranking
  refine le_antisymm ?_ ?_
  · obtain ⟨D, -, hcard⟩ := exists_attains_maxCDSize 2
    rw [← hcard]
    exact (Set.ncard_le_ncard (subset_two_rankings D) (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  · calc 2 = maxPeakPitMaxWidthCDSize 2 := maxPeakPitMaxWidthCDSize_two.symm
      _ ≤ maxPeakPitCDSize 2 := maxPeakPitMaxWidthCDSize_le_maxPeakPitCDSize 2
      _ ≤ maxCDSize 2 := maxPeakPitCDSize_le_maxCDSize 2

/-- The Fishburn domain on 3 alternatives has cardinality at least 4. -/
theorem four_le_ncard_fishburnDomain_three : 4 ≤ (fishburnDomain 3).ncard := by
  have : Finite (Ranking (Fin 3)) := finite_ranking
  let r₀ : Ranking (Fin 3) := standardRanking (Fin 3)
  let r₁ : Ranking (Fin 3) := (r₀.toTop 0).toBottom 1
  let r₂ : Ranking (Fin 3) := (r₀.toTop 2).toBottom 1
  let r₃ : Ranking (Fin 3) := r₀.reverse
  have hr₁_bot : r₁.IsBottom 1 := (r₀.toTop 0).isBottom_toBottom 1
  have hr₂_bot : r₂.IsBottom 1 := (r₀.toTop 2).isBottom_toBottom 1
  have hr₁_02 : r₁.Prefers 0 2 :=
    ((r₀.toTop 0).toBottom_prefers_of_ne (by decide) (by decide)).2
      ((r₀.isTop_toTop 0) 2 (by decide))
  have hr₂_20 : r₂.Prefers 2 0 :=
    ((r₀.toTop 2).toBottom_prefers_of_ne (by decide) (by decide)).2
      ((r₀.isTop_toTop 2) 0 (by decide))
  have hmem : ∀ r ∈ ({r₀, r₁, r₂, r₃} : Set (Ranking (Fin 3))), r ∈ fishburnDomain 3 := by
    rintro r (rfl | rfl | rfl | rfl)
    all_goals
      rw [mem_fishburnDomain_iff]; intro t
      have h0 : t.fst = 0 := by have := t.fst_lt_snd; have := t.snd_lt_thd; omega
      have h1 : t.snd = 1 := by have := t.fst_lt_snd; have := t.snd_lt_thd; omega
      have h2 : t.thd = 2 := by have := t.fst_lt_snd; have := t.snd_lt_thd; omega
      have hrule : fishburnAssignment 3 t = AxisNeverRule.twoNOne :=
        fishburnAssignment_of_even (by simp [h1])
      rw [hrule, h0, h1, h2, satisfiesAxisRule_twoNOne_iff, hasTriplePos_top_iff]
    · rintro ⟨h, _⟩; exact lt_asymm (by decide : (0 : Fin 3) < 1) (standardRanking_prefers.1 h)
    · rintro ⟨h, _⟩; exact r₁.asymm (hr₁_bot 0 (by decide)) h
    · rintro ⟨h, _⟩; exact r₂.asymm (hr₂_bot 0 (by decide)) h
    · rintro ⟨_, h⟩
      exact lt_asymm (by decide : (1 : Fin 3) < 2)
        (standardRanking_prefers.1 (r₀.reverse_prefers.1 h))
  have h01 : r₀ ≠ r₁ := fun h ↦ by
    have hp := congrArg (fun r : Ranking (Fin 3) ↦ r.Prefers 1 2) h
    exact r₁.asymm (hr₁_bot 2 (by decide))
      ((iff_of_eq hp).1 (standardRanking_prefers.2 (by decide : (1 : Fin 3) < 2)))
  have h02 : r₀ ≠ r₂ := fun h ↦ by
    have hp := congrArg (fun r : Ranking (Fin 3) ↦ r.Prefers 0 2) h
    exact r₂.asymm hr₂_20
      ((iff_of_eq hp).1 (standardRanking_prefers.2 (by decide : (0 : Fin 3) < 2)))
  have h03 : r₀ ≠ r₃ := fun h ↦ by
    have hp := congrArg (fun r : Ranking (Fin 3) ↦ r.Prefers 0 1) h
    exact lt_asymm (by decide : (0 : Fin 3) < 1)
      (standardRanking_prefers.1 (r₀.reverse_prefers.1
        ((iff_of_eq hp).1 (standardRanking_prefers.2 (by decide : (0 : Fin 3) < 1)))))
  have h12 : r₁ ≠ r₂ := fun h ↦ by
    have hp := congrArg (fun r : Ranking (Fin 3) ↦ r.Prefers 0 2) h
    exact r₂.asymm hr₂_20 ((iff_of_eq hp).1 hr₁_02)
  have h13 : r₁ ≠ r₃ := fun h ↦ by
    have hp := congrArg (fun r : Ranking (Fin 3) ↦ r.Prefers 0 2) h
    exact lt_asymm (by decide : (0 : Fin 3) < 2)
      (standardRanking_prefers.1 (r₀.reverse_prefers.1 ((iff_of_eq hp).1 hr₁_02)))
  have h23 : r₂ ≠ r₃ := fun h ↦ by
    have hp := congrArg (fun r : Ranking (Fin 3) ↦ r.Prefers 1 0) h
    exact r₂.asymm (hr₂_bot 0 (by decide))
      ((iff_of_eq hp).2 (r₀.reverse_prefers.2
        (standardRanking_prefers.2 (by decide : (0 : Fin 3) < 1))))
  have h4 : ({r₀, r₁, r₂, r₃} : Set (Ranking (Fin 3))).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
      Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_pair h23]
  calc 4 = ({r₀, r₁, r₂, r₃} : Set (Ranking (Fin 3))).ncard := h4.symm
    _ ≤ (fishburnDomain 3).ncard := Set.ncard_le_ncard hmem (Set.toFinite _)

/-- Exact base value `f(3) = 4`. -/
theorem maxCDSize_three : maxCDSize 3 = 4 := by
  refine le_antisymm ?_
    (four_le_ncard_fishburnDomain_three.trans
      (ncard_le_maxCDSize (isPeakPitDomain_fishburnDomain 3).isCondorcetDomain))
  obtain ⟨D, hD, hcard⟩ := exists_attains_maxCDSize 3
  rw [← hcard]
  exact card_le_four_of_isCondorcetDomain (Fintype.card_fin 3) hD

/-- Exact base value `g(3) = 4`. -/
theorem maxPeakPitMaxWidthCDSize_three : maxPeakPitMaxWidthCDSize 3 = 4 :=
  le_antisymm
    ((maxPeakPitMaxWidthCDSize_le_maxPeakPitCDSize 3).trans
      ((maxPeakPitCDSize_le_maxCDSize 3).trans_eq maxCDSize_three))
    (four_le_ncard_fishburnDomain_three.trans
      (ncard_le_maxPeakPitMaxWidthCDSize (isPeakPitDomain_fishburnDomain 3)
        (hasMaxWidth_fishburnDomain 3)))

end BaseValues

end Papers.arxiv_2601_07336
