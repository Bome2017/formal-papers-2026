module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.ForbiddenVector
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Invariants and Evaluators for the Vector of Forbidden Elements

This module proves the core structural invariants of `forbiddenVector` (residue congruence, lower
bound `distinctMex p < v`, missing-part upper bound, distinct-class subadditivity, and double-class
bound) for Section 2.1 of Lorenzo Campioni, *Unrefinable Partitions into Distinct Parts and
Numerical Semigroups* (`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.forbiddenVector_le_of_mem_missingParts`: missing-part upper bound
  for every non-minimal missing part.
- `Papers.arxiv_2601_10227.forbiddenVector_mod_and_gt`: residue and lower-bound invariant for
  finite entries of `forbiddenVector`.
- `Papers.arxiv_2601_10227.forbiddenVector_add_le`,
  `Papers.arxiv_2601_10227.forbiddenVector_two_mul_le`: distinct-class subadditivity and
  double-class upper bound for `forbiddenVector`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:156-204` (, Definition 4 invariants):
  `forbiddenVector_le_of_mem_missingParts`, `forbiddenVector_mod_and_gt`,
  `forbiddenVector_add_le`, `forbiddenVector_two_mul_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_10227

section Invariants

private lemma inf_eq_natCast_exists {α : Type*} (s : Finset α) (f : α → ℕ∞) {w : ℕ}
    (h : s.inf f = (w : ℕ∞)) : ∃ x ∈ s, f x = (w : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s _ ih =>
    rw [Finset.inf_insert] at h
    rcases le_total (f a) (s.inf f) with hle | hle
    · rw [inf_eq_left.mpr hle] at h
      exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rw [inf_eq_right.mpr hle] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private lemma forbiddenClosureOnce_mono {m₁ : ℕ} {u v : Fin m₁ → ℕ∞} (h : u ≤ v) :
    forbiddenClosureOnce m₁ u ≤ forbiddenClosureOnce m₁ v := by
  intro i
  simp only [forbiddenClosureOnce_apply]
  refine min_le_min (h i) (Finset.inf_mono_fun fun p _ ↦ ?_)
  split_ifs
  · exact add_le_add (h p.1) (h p.2)
  · exact le_rfl

private lemma forbiddenClosure_mono {m₁ : ℕ} {u v : Fin m₁ → ℕ∞} (h : u ≤ v) :
    forbiddenClosure m₁ u ≤ forbiddenClosure m₁ v := by
  rw [forbiddenClosure_def, forbiddenClosure_def]
  suffices ∀ n : ℕ, (forbiddenClosureOnce m₁)^[n] u ≤ (forbiddenClosureOnce m₁)^[n] v from this m₁
  intro n
  induction n with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact forbiddenClosureOnce_mono ih

private lemma forbiddenProgressionStep_le_self {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenProgressionStep m₁ vec μ ≤ vec := by
  intro i
  rw [forbiddenProgressionStep_apply]
  refine min_le_of_left_le ?_
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private lemma forbiddenMixedSumStep_le_self {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenMixedSumStep m₁ vec μ ≤ vec := by
  intro i
  rw [forbiddenMixedSumStep_apply]
  exact min_le_left _ _

private lemma forbiddenProcessPart_le_self {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenProcessPart m₁ vec μ ≤ vec := by
  rw [forbiddenProcessPart_def]
  split_ifs
  · exact le_rfl
  · exact (forbiddenClosure_le_self _).trans
      ((forbiddenMixedSumStep_le_self _ μ).trans (forbiddenProgressionStep_le_self vec μ))
  · exact le_rfl

private lemma foldl_forbiddenProcessPart_le {m₁ : ℕ} (mus : List ℕ) (vec : Fin m₁ → ℕ∞) :
    mus.foldl (forbiddenProcessPart m₁) vec ≤ vec := by
  induction mus generalizing vec with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (forbiddenProcessPart_le_self vec a)

private lemma forbiddenProgressionStep_mod_le {m₁ : ℕ} (hm₁ : 0 < m₁) (vec : Fin m₁ → ℕ∞)
    (μ : ℕ) :
    forbiddenProgressionStep m₁ vec μ ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ ≤ (μ : ℕ∞) := by
  rw [forbiddenProgressionStep_apply]
  simp only [↓reduceIte]
  exact min_le_of_left_le (min_le_right _ _)

private lemma forbiddenProgressionStep_prog_le {m₁ : ℕ} (hm₁ : 0 < m₁) (vec : Fin m₁ → ℕ∞)
    {μ k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m₁ / Nat.gcd m₁ μ) :
    forbiddenProgressionStep m₁ vec μ ⟨(m₁ + k * μ) % m₁, Nat.mod_lt _ hm₁⟩ ≤
      (↑(m₁ + k * μ) : ℕ∞) := by
  rw [forbiddenProgressionStep_apply]
  refine min_le_of_right_le ?_
  have hmem : k ∈ Finset.Icc 1 (m₁ / Nat.gcd m₁ μ) := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
  have hle := Finset.inf_le (s := Finset.Icc 1 (m₁ / Nat.gcd m₁ μ))
    (f := fun t ↦ if (m₁ + t * μ) % m₁ = (m₁ + k * μ) % m₁ then (↑(m₁ + t * μ) : ℕ∞) else ⊤) hmem
  simpa using hle

private lemma forbiddenProcessPart_mod_le {m₁ : ℕ} (hm₁ : 0 < m₁) (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenProcessPart m₁ vec μ ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ ≤ (μ : ℕ∞) := by
  rw [forbiddenProcessPart_of_pos hm₁]
  split_ifs with hlt
  · exact hlt.le
  · exact ((forbiddenClosure_le_self _ _).trans
      (forbiddenMixedSumStep_le_self _ μ _)).trans (forbiddenProgressionStep_mod_le hm₁ vec μ)

/-- Missing-part upper bound: for every non-minimal missing part `μ ∈ missingParts p`, the entry
of `forbiddenVector p` in residue class `μ % distinctMex p` is at most `μ`. -/
theorem forbiddenVector_le_of_mem_missingParts {N : ℕ} {p : N.Partition} {μ : ℕ}
    (hμ : μ ∈ missingParts p) (hne : μ ≠ distinctMex p) :
    forbiddenVector p ⟨μ % distinctMex p, Nat.mod_lt μ (distinctMex_pos_iff.mpr ⟨μ, hμ⟩)⟩ ≤
      (μ : ℕ∞) := by
  have hm₁ : 0 < distinctMex p := distinctMex_pos_iff.mpr ⟨μ, hμ⟩
  have hmem : μ ∈ sortedNonMexMissingParts p := mem_sortedNonMexMissingParts_iff.mpr ⟨hμ, hne⟩
  rw [forbiddenVector_def, forbiddenVectorOfList_def]
  suffices ∀ (l : List ℕ) (vec : Fin (distinctMex p) → ℕ∞), μ ∈ l →
      l.foldl (forbiddenProcessPart (distinctMex p)) vec
        ⟨μ % distinctMex p, Nat.mod_lt μ hm₁⟩ ≤ (μ : ℕ∞) from
    this _ _ hmem
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a l ih =>
    intro vec h
    simp only [List.mem_cons, List.foldl_cons] at h ⊢
    rcases h with rfl | hl
    · exact (foldl_forbiddenProcessPart_le l _ _).trans (forbiddenProcessPart_mod_le hm₁ vec μ)
    · exact ih _ hl

private def InvRes {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) : Prop :=
  ∀ (r : Fin m₁) (w : ℕ), vec r = (w : ℕ∞) → w % m₁ = r.1 ∧ m₁ < w

private def InvSubadd {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) : Prop :=
  ∀ s j : Fin m₁, s ≠ j → vec ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ ≤ vec s + vec j

private def InvDouble {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) : Prop :=
  ∀ (r : Fin m₁) (w : ℕ), r.1 ≠ 0 → vec r = (w : ℕ∞) →
    vec ⟨(2 * r.1) % m₁, Nat.mod_lt _ r.pos⟩ ≤ ↑(m₁ + 2 * w)

private lemma invRes_progression {m₁ μ : ℕ} {vec : Fin m₁ → ℕ∞} (hres : InvRes vec)
    (hμ : m₁ < μ) : InvRes (forbiddenProgressionStep m₁ vec μ) := by
  intro r w hw
  rw [forbiddenProgressionStep_apply] at hw
  let s := Finset.Icc 1 (m₁ / Nat.gcd m₁ μ)
  let g : ℕ → ℕ∞ := fun k ↦ if (m₁ + k * μ) % m₁ = r.1 then (↑(m₁ + k * μ) : ℕ∞) else ⊤
  change min (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) = ↑w at hw
  rcases le_total (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) with hle | hle
  · rw [min_eq_left hle] at hw
    split_ifs at hw with hmod
    · rcases le_total (vec r) ↑μ with hle' | hle'
      · rw [min_eq_left hle'] at hw
        exact hres r w hw
      · rw [min_eq_right hle', ENat.natCast_inj] at hw
        subst hw
        exact ⟨hmod.symm, hμ⟩
    · exact hres r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨k, hk, hgk⟩ := inf_eq_natCast_exists s g hw
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [g] at hgk
    split_ifs at hgk with hmod
    · rw [ENat.natCast_inj] at hgk
      subst hgk
      have hkpos : m₁ < m₁ + k * μ := by
        have : 1 * μ ≤ k * μ := Nat.mul_le_mul_right μ hk1
        omega
      exact ⟨hmod, hkpos⟩
    · exact absurd hgk (ENat.top_ne_natCast w)

private lemma invRes_closureOnce {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} (hres : InvRes vec) :
    InvRes (forbiddenClosureOnce m₁ vec) := by
  intro r w hw
  rw [forbiddenClosureOnce_apply] at hw
  let g : Fin m₁ × Fin m₁ → ℕ∞ := fun p ↦
    if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = r.1 then vec p.1 + vec p.2 else ⊤
  change min (vec r) (Finset.univ.inf g) = ↑w at hw
  rcases le_total (vec r) (Finset.univ.inf g) with hle | hle
  · rw [min_eq_left hle] at hw
    exact hres r w hw
  · rw [min_eq_right hle] at hw
    obtain ⟨⟨s, j⟩, _, hgp⟩ := inf_eq_natCast_exists Finset.univ g hw
    dsimp only [g] at hgp
    split_ifs at hgp with hcond
    · have hne_top : vec s + vec j ≠ ⊤ := hgp ▸ ENat.natCast_ne_top w
      obtain ⟨hs_ne, hj_ne⟩ := WithTop.add_ne_top.mp hne_top
      lift vec s to ℕ using hs_ne with u hu
      lift vec j to ℕ using hj_ne with v hv
      have hadd : u + v = w := by exact_mod_cast hgp
      obtain ⟨humod, hugt⟩ := hres s u hu.symm
      obtain ⟨hvmod, hvgt⟩ := hres j v hv.symm
      subst hadd
      refine ⟨?_, by omega⟩
      rw [Nat.add_mod, humod, hvmod, hcond.2]
    · exact absurd hgp (ENat.top_ne_natCast w)

private lemma invRes_closure {m₁ : ℕ} {vec : Fin m₁ → ℕ∞} (hres : InvRes vec) :
    InvRes (forbiddenClosure m₁ vec) := by
  rw [forbiddenClosure_def]
  suffices ∀ n : ℕ, InvRes ((forbiddenClosureOnce m₁)^[n] vec) from this m₁
  intro n
  induction n with
  | zero => exact hres
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact invRes_closureOnce ih

private lemma forbiddenClosure_mixedSum_eq_closure_progression {m₁ μ : ℕ} (hm₁ : 0 < m₁)
    {vec : Fin m₁ → ℕ∞}
    (hge : ¬ vec ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ < (μ : ℕ∞)) :
    forbiddenClosure m₁ (forbiddenMixedSumStep m₁ (forbiddenProgressionStep m₁ vec μ) μ) =
      forbiddenClosure m₁ (forbiddenProgressionStep m₁ vec μ) := by
  let rμ : Fin m₁ := ⟨μ % m₁, Nat.mod_lt μ hm₁⟩
  let v₁ := forbiddenProgressionStep m₁ vec μ
  let v₂ := forbiddenMixedSumStep m₁ v₁ μ
  have hv₁_rμ : v₁ rμ = (μ : ℕ∞) := by
    apply le_antisymm (forbiddenProgressionStep_mod_le hm₁ vec μ)
    change ↑μ ≤ forbiddenProgressionStep m₁ vec μ rμ
    rw [forbiddenProgressionStep_apply]
    simp only [rμ, ↓reduceIte]
    refine le_min (le_min (not_lt.mp hge) le_rfl) (Finset.le_inf fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    split_ifs
    · exact ENat.natCast_le_natCast.mpr (by
        have : 1 * μ ≤ k * μ := Nat.mul_le_mul_right μ hk1
        omega)
    · exact le_top
  apply le_antisymm (forbiddenClosure_mono (forbiddenMixedSumStep_le_self v₁ μ))
  have hc₁_le_v₂ : forbiddenClosure m₁ v₁ ≤ v₂ := by
    intro i
    change forbiddenClosure m₁ v₁ i ≤ forbiddenMixedSumStep m₁ v₁ μ i
    rw [forbiddenMixedSumStep_apply]
    refine le_min (forbiddenClosure_le_self v₁ i) (Finset.le_inf fun j _ ↦ ?_)
    split_ifs with hcond
    · obtain ⟨hjne, hmod⟩ := hcond
      have hj_ne_rμ : j ≠ rμ := fun heq ↦ hjne (congrArg Fin.val heq)
      have hi_eq : (⟨(j.1 + rμ.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = i :=
        Fin.ext (by dsimp only [rμ]; rw [Nat.add_mod_mod, hmod])
      calc
        forbiddenClosure m₁ v₁ i
            = forbiddenClosure m₁ v₁ ⟨(j.1 + rμ.1) % m₁, Nat.mod_lt _ hm₁⟩ := by rw [hi_eq]
        _ ≤ forbiddenClosure m₁ v₁ j + forbiddenClosure m₁ v₁ rμ :=
            forbiddenClosure_add_le v₁ hj_ne_rμ
        _ ≤ v₁ j + v₁ rμ := add_le_add (forbiddenClosure_le_self v₁ j)
            (forbiddenClosure_le_self v₁ rμ)
        _ = v₁ j + ↑μ := by rw [hv₁_rμ]
    · exact le_top
  calc
    forbiddenClosure m₁ v₁
        = forbiddenClosure m₁ (forbiddenClosure m₁ v₁) := (forbiddenClosure_idem m₁ v₁).symm
    _ ≤ forbiddenClosure m₁ v₂ := forbiddenClosure_mono hc₁_le_v₂

private lemma mod_eq_ite_of_lt_two_mul {a m : ℕ} (h : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma double_step_progression_leaf {m₁ μ : ℕ} (hm₁ : 0 < m₁)
    {vec : Fin m₁ → ℕ∞} (hdbl : InvDouble vec) {r : Fin m₁} (hr : r.1 ≠ 0) {w : ℕ}
    (hw : forbiddenProgressionStep m₁ vec μ r = (w : ℕ∞)) :
    forbiddenProgressionStep m₁ vec μ ⟨(2 * r.1) % m₁, Nat.mod_lt _ hm₁⟩ ≤ ↑(m₁ + 2 * w) := by
  let q := m₁ / Nat.gcd m₁ μ
  let s := Finset.Icc 1 q
  let g : ℕ → ℕ∞ := fun k ↦ if (m₁ + k * μ) % m₁ = r.1 then (↑(m₁ + k * μ) : ℕ∞) else ⊤
  rw [forbiddenProgressionStep_apply] at hw
  change min (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) = ↑w at hw
  rcases le_total (if r.1 = μ % m₁ then min (vec r) ↑μ else vec r) (s.inf g) with hle | hle
  · rw [min_eq_left hle] at hw
    split_ifs at hw with hrmod
    · rcases le_total (vec r) ↑μ with hle' | hle'
      · rw [min_eq_left hle'] at hw
        exact (forbiddenProgressionStep_le_self vec μ _).trans (hdbl r w hr hw)
      · rw [min_eq_right hle', ENat.natCast_inj] at hw
        subst hw
        have hd_pos : 0 < Nat.gcd m₁ μ := Nat.gcd_pos_of_pos_left μ hm₁
        have hd_le : Nat.gcd m₁ μ ≤ m₁ := Nat.le_of_dvd hm₁ (Nat.gcd_dvd_left m₁ μ)
        have hq_pos : 0 < q := Nat.div_pos hd_le hd_pos
        have hq_ne_one : q ≠ 1 := by
          intro hq1
          have hm₁_eq : m₁ = Nat.gcd m₁ μ := by
            have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left m₁ μ)
            change q * Nat.gcd m₁ μ = m₁ at hmul
            rw [hq1, one_mul] at hmul
            exact hmul.symm
          have hdvd : m₁ ∣ μ := hm₁_eq ▸ Nat.gcd_dvd_right m₁ μ
          exact hr (hrmod.trans (Nat.mod_eq_zero_of_dvd hdvd))
        have hmod2 : (m₁ + 2 * μ) % m₁ = (2 * r.1) % m₁ := by
          rw [Nat.add_mod_left, Nat.mul_mod 2 μ m₁, ← hrmod]
          conv_rhs => rw [Nat.mul_mod 2 r.1 m₁, Nat.mod_eq_of_lt r.isLt]
        have hidx : (⟨(2 * r.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) =
            ⟨(m₁ + 2 * μ) % m₁, Nat.mod_lt _ hm₁⟩ := Fin.ext hmod2.symm
        rw [hidx]
        exact forbiddenProgressionStep_prog_le hm₁ vec (by omega) (by omega)
    · exact (forbiddenProgressionStep_le_self vec μ _).trans (hdbl r w hr hw)
  · rw [min_eq_right hle] at hw
    obtain ⟨k, hk, hgk⟩ := inf_eq_natCast_exists s g hw
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [g] at hgk
    split_ifs at hgk with hkmod
    · rw [ENat.natCast_inj] at hgk
      have hd_pos : 0 < Nat.gcd m₁ μ := Nat.gcd_pos_of_pos_left μ hm₁
      have hd_le : Nat.gcd m₁ μ ≤ m₁ := Nat.le_of_dvd hm₁ (Nat.gcd_dvd_left m₁ μ)
      have hq_pos : 0 < q := Nat.div_pos hd_le hd_pos
      let k' := (2 * k - 1) % q + 1
      have hk'1 : 1 ≤ k' := by omega
      have hk'2 : k' ≤ q := by have := Nat.mod_lt (2 * k - 1) hq_pos; omega
      have hk'_le : k' ≤ 2 * k := by
        have := Nat.mod_le (2 * k - 1) q
        omega
      have hqμ : q * μ = m₁ * (μ / Nat.gcd m₁ μ) := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left m₁ μ)
        have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right m₁ μ)
        calc
          q * μ = (m₁ / Nat.gcd m₁ μ) * ((μ / Nat.gcd m₁ μ) * Nat.gcd m₁ μ) := by rw [h2]
          _ = ((m₁ / Nat.gcd m₁ μ) * Nat.gcd m₁ μ) * (μ / Nat.gcd m₁ μ) := by ring
          _ = m₁ * (μ / Nat.gcd m₁ μ) := by rw [h1]
      have h2k : 2 * k = q * ((2 * k - 1) / q) + k' := by
        have hdiv := Nat.div_add_mod (2 * k - 1) q
        dsimp only [k']
        omega
      have hmod_k' : (m₁ + k' * μ) % m₁ = (2 * r.1) % m₁ := by
        have hmul : 2 * k * μ = m₁ * ((μ / Nat.gcd m₁ μ) * ((2 * k - 1) / q)) + k' * μ := by
          calc
            2 * k * μ = (q * ((2 * k - 1) / q) + k') * μ := by rw [← h2k]
            _ = (q * μ) * ((2 * k - 1) / q) + k' * μ := by ring
            _ = m₁ * ((μ / Nat.gcd m₁ μ) * ((2 * k - 1) / q)) + k' * μ := by rw [hqμ]; ring
        have hcongr : (2 * k * μ) % m₁ = (k' * μ) % m₁ := by
          rw [hmul, Nat.mul_add_mod]
        calc
          (m₁ + k' * μ) % m₁ = (k' * μ) % m₁ := Nat.add_mod_left _ _
          _ = (2 * k * μ) % m₁ := hcongr.symm
          _ = (2 * (k * μ)) % m₁ := by rw [Nat.mul_assoc]
          _ = (2 * ((m₁ + k * μ) % m₁)) % m₁ := by
              rw [Nat.add_mod_left, Nat.mul_mod_mod]
          _ = (2 * r.1) % m₁ := by rw [hkmod]
      have hidx : (⟨(2 * r.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) =
          ⟨(m₁ + k' * μ) % m₁, Nat.mod_lt _ hm₁⟩ := Fin.ext hmod_k'.symm
      rw [hidx]
      refine (forbiddenProgressionStep_prog_le hm₁ vec hk'1 hk'2).trans ?_
      rw [ENat.natCast_le_natCast]
      have hmul_le : k' * μ ≤ 2 * k * μ := Nat.mul_le_mul_right μ hk'_le
      have h2kmul : 2 * k * μ = 2 * (k * μ) := by ring
      omega
    · exact absurd hgk (ENat.top_ne_natCast w)

private lemma invTriple_processPart {m₁ μ : ℕ} (hμ : m₁ < μ) {vec : Fin m₁ → ℕ∞}
    (hres : InvRes vec) (hsub : InvSubadd vec) (hdbl : InvDouble vec) :
    InvRes (forbiddenProcessPart m₁ vec μ) ∧
      InvSubadd (forbiddenProcessPart m₁ vec μ) ∧
      InvDouble (forbiddenProcessPart m₁ vec μ) := by
  rw [forbiddenProcessPart_def]
  split_ifs with hm₁ hlt
  · exact ⟨hres, hsub, hdbl⟩
  · rw [forbiddenClosure_mixedSum_eq_closure_progression hm₁ hlt]
    let v₁ := forbiddenProgressionStep m₁ vec μ
    let v₃ := forbiddenClosure m₁ v₁
    have hres₁ : InvRes v₁ := invRes_progression hres hμ
    have hres₃ : InvRes v₃ := invRes_closure hres₁
    have hsub₃ : InvSubadd v₃ := fun s j hne ↦ forbiddenClosure_add_le v₁ hne
    refine ⟨hres₃, hsub₃, fun r w hr hw ↦ ?_⟩
    change v₃ r = (w : ℕ∞) at hw
    rcases forbiddenClosure_eq_or_exists_add hm₁ v₁ r with hleaf | ⟨s, j, hne, hmod, hsum⟩
    · have hv₁w : v₁ r = (w : ℕ∞) := hleaf.symm.trans hw
      exact (forbiddenClosure_le_self v₁ _).trans (double_step_progression_leaf hm₁ hdbl hr hv₁w)
    · let rSum : Fin m₁ := ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩
      have hr_eq : r = rSum := Fin.ext hmod.symm
      rw [hr_eq] at hw hr
      rw [hr_eq]
      change v₃ ⟨(2 * rSum.1) % m₁, Nat.mod_lt _ hm₁⟩ ≤ ↑(m₁ + 2 * w)
      have hsum_eq : v₃ s + v₃ j = (w : ℕ∞) := hsum.symm.trans (hr_eq ▸ hw)
      obtain ⟨hs_ne, hj_ne⟩ := WithTop.add_ne_top.mp (hsum_eq ▸ ENat.natCast_ne_top w)
      lift v₃ s to ℕ using hs_ne with u hu
      lift v₃ j to ℕ using hj_ne with v hv
      have huv_eq : u + v = w := by exact_mod_cast hsum_eq
      obtain ⟨_, hugt⟩ := hres₃ s u hu.symm
      obtain ⟨_, hvgt⟩ := hres₃ j v hv.symm
      have hs0 : s.1 ≠ 0 := by
        intro hs0
        have hr_eq : rSum = j := Fin.ext (by
          dsimp only [rSum]; rw [hs0, zero_add, Nat.mod_eq_of_lt j.isLt])
        have hw_eq : (w : ℕ∞) = ↑v := hw.symm.trans (hr_eq ▸ hv.symm)
        have : w = v := ENat.natCast_inj.mp hw_eq
        omega
      have hj0 : j.1 ≠ 0 := by
        intro hj0
        have hr_eq : rSum = s := Fin.ext (by
          dsimp only [rSum]; rw [hj0, add_zero, Nat.mod_eq_of_lt s.isLt])
        have hw_eq : (w : ℕ∞) = ↑u := hw.symm.trans (hr_eq ▸ hu.symm)
        have : w = u := ENat.natCast_inj.mp hw_eq
        omega
      have hr_ne_s : rSum ≠ s := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [rSum] at hval
        rw [mod_eq_ite_of_lt_two_mul (by omega)] at hval
        split_ifs at hval <;> omega
      have hr_ne_j : rSum ≠ j := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [rSum] at hval
        rw [mod_eq_ite_of_lt_two_mul (by omega)] at hval
        split_ifs at hval <;> omega
      let r₁ : Fin m₁ := ⟨(rSum.1 + s.1) % m₁, Nat.mod_lt _ hm₁⟩
      let r₂ : Fin m₁ := ⟨(rSum.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩
      have hnot_both : ¬ (r₁ = j ∧ r₂ = s) := by
        rintro ⟨h1, h2⟩
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        have hsj : s.1 ≠ j.1 := Fin.val_ne_of_ne hne
        dsimp only [r₁, r₂, rSum] at hv1 hv2
        rw [mod_eq_ite_of_lt_two_mul (by omega)] at hv1 hv2
        rw [mod_eq_ite_of_lt_two_mul (by omega)] at hv1
        rw [mod_eq_ite_of_lt_two_mul (by omega)] at hv2
        split_ifs at hv1 hv2 <;> omega
      rcases not_and_or.mp hnot_both with hne1 | hne2
      · have hmod1 : (r₁.1 + j.1) % m₁ = (2 * rSum.1) % m₁ := by
          dsimp only [r₁]
          rw [Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod,
            show (s.1 + j.1) % m₁ = rSum.1 from rfl, two_mul]
        have hidx : (⟨(2 * rSum.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) =
            ⟨(r₁.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩ := Fin.ext hmod1.symm
        calc
          v₃ ⟨(2 * rSum.1) % m₁, Nat.mod_lt _ hm₁⟩
              = v₃ ⟨(r₁.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩ := by rw [hidx]
          _ ≤ v₃ r₁ + v₃ j := hsub₃ r₁ j hne1
          _ ≤ (v₃ rSum + v₃ s) + v₃ j := add_le_add (hsub₃ rSum s hr_ne_s) le_rfl
          _ = (↑w + ↑u) + ↑v := by rw [hw, ← hu, ← hv]
          _ ≤ ↑(m₁ + 2 * w) := by
              change ↑(w + u + v) ≤ (↑(m₁ + 2 * w) : ℕ∞)
              rw [ENat.natCast_le_natCast]
              omega
      · have hmod2 : (r₂.1 + s.1) % m₁ = (2 * rSum.1) % m₁ := by
          dsimp only [r₂]
          rw [Nat.mod_add_mod, add_assoc, add_comm j.1 s.1, ← Nat.add_mod_mod,
            show (s.1 + j.1) % m₁ = rSum.1 from rfl, two_mul]
        have hidx : (⟨(2 * rSum.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) =
            ⟨(r₂.1 + s.1) % m₁, Nat.mod_lt _ hm₁⟩ := Fin.ext hmod2.symm
        calc
          v₃ ⟨(2 * rSum.1) % m₁, Nat.mod_lt _ hm₁⟩
              = v₃ ⟨(r₂.1 + s.1) % m₁, Nat.mod_lt _ hm₁⟩ := by rw [hidx]
          _ ≤ v₃ r₂ + v₃ s := hsub₃ r₂ s hne2
          _ ≤ (v₃ rSum + v₃ j) + v₃ s := add_le_add (hsub₃ rSum j hr_ne_j) le_rfl
          _ = (↑w + ↑v) + ↑u := by rw [hw, ← hu, ← hv]
          _ ≤ ↑(m₁ + 2 * w) := by
              change ↑(w + v + u) ≤ (↑(m₁ + 2 * w) : ℕ∞)
              rw [ENat.natCast_le_natCast]
              omega
  · exact ⟨hres, hsub, hdbl⟩

private lemma invTriple_forbiddenVector {N : ℕ} (p : N.Partition) :
    InvRes (forbiddenVector p) ∧
      InvSubadd (forbiddenVector p) ∧
      InvDouble (forbiddenVector p) := by
  rw [forbiddenVector_def, forbiddenVectorOfList_def]
  have hall : ∀ μ ∈ sortedNonMexMissingParts p, distinctMex p < μ := by
    intro μ hμ
    obtain ⟨hmem, hne⟩ := mem_sortedNonMexMissingParts_iff.mp hμ
    exact lt_of_le_of_ne (distinctMex_le_of_mem_missingParts hmem) hne.symm
  suffices ∀ (l : List ℕ) (vec : Fin (distinctMex p) → ℕ∞),
      (∀ μ ∈ l, distinctMex p < μ) →
      InvRes vec → InvSubadd vec → InvDouble vec →
      InvRes (l.foldl (forbiddenProcessPart (distinctMex p)) vec) ∧
        InvSubadd (l.foldl (forbiddenProcessPart (distinctMex p)) vec) ∧
        InvDouble (l.foldl (forbiddenProcessPart (distinctMex p)) vec) from
    this _ (fun _ ↦ ⊤) hall
      (fun _ w h ↦ absurd h (ENat.top_ne_natCast w))
      (fun _ _ _ ↦ le_top)
      (fun _ w _ h ↦ absurd h (ENat.top_ne_natCast w))
  intro l
  induction l with
  | nil => intro _ _ hres hsub hdbl; exact ⟨hres, hsub, hdbl⟩
  | cons a l ih =>
    intro vec hl hres hsub hdbl
    obtain ⟨hres', hsub', hdbl'⟩ :=
      invTriple_processPart (hl a List.mem_cons_self) hres hsub hdbl
    exact ih _ (fun μ hμ ↦ hl μ (List.mem_cons_of_mem a hμ)) hres' hsub' hdbl'

/-- Residue and lower-bound invariant of `forbiddenVector p`: every finite entry `v` at index `r`
satisfies `v % distinctMex p = r.1` and `distinctMex p < v`. -/
theorem forbiddenVector_mod_and_gt {N : ℕ} {p : N.Partition} {r : Fin (distinctMex p)} {v : ℕ}
    (hv : forbiddenVector p r = (v : ℕ∞)) :
    v % distinctMex p = r.1 ∧ distinctMex p < v :=
  (invTriple_forbiddenVector p).1 r v hv

/-- Distinct-class subadditivity (closure) of `forbiddenVector p`. -/
theorem forbiddenVector_add_le {N : ℕ} {p : N.Partition} {s j : Fin (distinctMex p)}
    (hne : s ≠ j) :
    forbiddenVector p ⟨(s.1 + j.1) % distinctMex p, Nat.mod_lt _ s.pos⟩ ≤
      forbiddenVector p s + forbiddenVector p j :=
  (invTriple_forbiddenVector p).2.1 s j hne

/-- Double-class bound for `forbiddenVector p`: for any non-zero residue class `r` with finite
entry `w`, the entry at `(2 * r) % distinctMex p` is at most `distinctMex p + 2 * w`. -/
theorem forbiddenVector_two_mul_le {N : ℕ} {p : N.Partition} {r : Fin (distinctMex p)}
    (hr : r.1 ≠ 0) {w : ℕ} (hw : forbiddenVector p r = (w : ℕ∞)) :
    forbiddenVector p ⟨(2 * r.1) % distinctMex p, Nat.mod_lt _ r.pos⟩ ≤
      ↑(distinctMex p + 2 * w) :=
  (invTriple_forbiddenVector p).2.2 r w hr hw

end Invariants

end Papers.arxiv_2601_10227
