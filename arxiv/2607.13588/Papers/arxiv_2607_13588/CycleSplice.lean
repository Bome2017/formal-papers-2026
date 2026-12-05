module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Batteries.Data.List.Basic

import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic

/-!
# Cycle Splicing Combinators for Recursive Seed Construction

This module provides list-level `p`-way and 2-way cycle-splicing theorems preserving cyclic
adjacency chains, endpoints, permutations, and uncut pairs/triples for the recursive seed-lifting
proof in Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray Code"* (`arXiv:2607.13588v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.IsValidCycle`:
  predicate asserting that a nonempty list forms a cyclic `R`-chain including wraparound.
* `Papers.arxiv_2607_13588.exists_pWay_cycle_merge`:
  `p`-way cycle merge along matched cut edges preserving endpoints, permutations, and uncut pairs
  and triples.
* `Papers.arxiv_2607_13588.exists_twoWay_cycle_merge`:
  2-way cycle merge with cycle reversal of the attached component, preserving endpoints,
  permutations, and uncut pairs and triples.
-/

public section

namespace Papers.arxiv_2607_13588

/-- A nonempty list `C : List α` forms a valid `R`-cycle when `C.IsChain R` holds and the last
element relates to the head under `R`. -/
def IsValidCycle {α : Type*} (R : α → α → Prop) (C : List α) : Prop :=
  ∃ hne : C ≠ [], C.IsChain R ∧ R (C.getLast hne) (C.head hne)

/-- Defining equation for `IsValidCycle`. -/
theorem isValidCycle_def {α : Type*} (R : α → α → Prop) (C : List α) :
    IsValidCycle R C =
      (∃ hne : C ≠ [], C.IsChain R ∧ R (C.getLast hne) (C.head hne)) := by rfl

/-- Unfolding equivalence for `IsValidCycle`. -/
theorem isValidCycle_iff {α : Type*} {R : α → α → Prop} {C : List α} :
    IsValidCycle R C ↔ ∃ hne : C ≠ [], C.IsChain R ∧ R (C.getLast hne) (C.head hne) := by rfl

section CycleCombinators

private lemma head_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (h : l₁ = l₂) : l₁.head h₁ = l₂.head h₂ := by subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (h : l₁ = l₂) : l₁.getLast h₁ = l₂.getLast h₂ := by subst h; rfl

private lemma head_pre_cons {α : Type*} (pre : List α) (x : α) (tl₁ tl₂ : List α)
    (h₁ : pre ++ x :: tl₁ ≠ []) (h₂ : pre ++ x :: tl₂ ≠ []) :
    (pre ++ x :: tl₁).head h₁ = (pre ++ x :: tl₂).head h₂ := by cases pre <;> rfl

private lemma getLast_pre_cons {α : Type*} (pre : List α) (v : α) (suf : List α)
    (h : pre ++ v :: suf ≠ []) :
    (pre ++ v :: suf).getLast h = (v :: suf).getLast (by simp) := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append]; rw [List.getLast_cons (by simp)]; exact ih _

private def rotateAt {α : Type*} (pre : List α) (u v : α) (suf : List α) : List α :=
  (v :: suf) ++ (pre ++ [u])

private lemma rotateAt_ne_nil {α : Type*} (pre : List α) (u v : α) (suf : List α) :
    rotateAt pre u v suf ≠ [] := by simp [rotateAt]

private lemma rotateAt_head {α : Type*} (pre : List α) (u v : α) (suf : List α) :
    (rotateAt pre u v suf).head (rotateAt_ne_nil pre u v suf) = v := rfl

private lemma rotateAt_getLast {α : Type*} (pre : List α) (u v : α) (suf : List α) :
    (rotateAt pre u v suf).getLast (rotateAt_ne_nil pre u v suf) = u := by
  rw [getLast_eq_of_eq (rotateAt_ne_nil pre u v suf)
    (show (v :: suf) ++ (pre ++ [u]) ≠ [] by simp) rfl,
    List.getLast_append_of_ne_nil _ (by simp), getLast_pre_cons pre u [] (by simp)]; rfl

private lemma rotateAt_perm {α : Type*} (pre : List α) (u v : α) (suf : List α) :
    (rotateAt pre u v suf).Perm (pre ++ u :: v :: suf) := by
  rw [show pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) by simp, rotateAt]
  exact List.perm_append_comm

private lemma rotateAt_isChain {α : Type*} {R : α → α → Prop}
    {pre : List α} {u v : α} {suf : List α}
    (hC : IsValidCycle R (pre ++ u :: v :: suf)) :
    (rotateAt pre u v suf).IsChain R := by
  obtain ⟨hne, hchain, hwrap⟩ := hC
  rw [show pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) by simp,
    List.isChain_append] at hchain
  rcases hchain with ⟨h1, h2, -⟩
  unfold rotateAt; rw [List.isChain_append]
  refine ⟨h2, h1, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_eq_some_getLast (by simp)] at hx
  rw [List.head?_eq_some_head (by simp)] at hy
  have hlast : (pre ++ u :: v :: suf).getLast hne = (v :: suf).getLast (by simp) := by
    have h := getLast_pre_cons (pre ++ [u]) v suf (by simp); simp [List.append_assoc] at h ⊢
  rw [(Option.some.inj hx).symm.trans hlast.symm,
    (Option.some.inj hy).symm.trans (head_pre_cons pre u [] (v :: suf) (by simp) hne)]
  exact hwrap

private lemma infix_split_pair {α : Type*} {pre : List α} {u v x y : α} {suf : List α}
    (hinfix : [x, y] <:+: pre ++ u :: v :: suf) (hx : x ≠ u) :
    [x, y] <:+: (pre ++ [u]) ∨ [x, y] <:+: (v :: suf) := by
  obtain ⟨p, q, hpq⟩ := hinfix
  rcases lt_trichotomy p.length pre.length with hlt | heq | hgt
  · left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show p.length + 1 ≤ pre.length from hlt)
    have hpre : (pre ++ u :: v :: suf).take (pre.length + 1) = pre ++ [u] := by
      rw [show pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) by simp,
        List.take_left' (by simp)]
    have hrhs : (p ++ [x, y] ++ q).take (pre.length + 1) = p ++ [x, y] ++ q.take k := by
      rw [show pre.length + 1 = (p ++ [x, y]).length + k by simp; omega, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [← hpq, hrhs] at hpre; exact ⟨p, q.take k, hpre⟩
  · exfalso
    have htake := congrArg (List.take p.length) hpq
    rw [List.append_assoc, List.take_left, heq, List.take_left] at htake
    subst htake; rw [List.append_assoc] at hpq
    simp only [List.append_cancel_left_eq, List.cons_append, List.cons.injEq] at hpq
    exact hx hpq.1
  · right
    have hdrop := congrArg (List.drop (pre.length + 1)) hpq
    have hrhs : (pre ++ u :: v :: suf).drop (pre.length + 1) = v :: suf := by
      rw [show pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) by simp,
        List.drop_left' (by simp)]
    have hlhs : (p ++ [x, y] ++ q).drop (pre.length + 1) =
        p.drop (pre.length + 1) ++ [x, y] ++ q := by
      rw [List.append_assoc, List.drop_append_of_le_length hgt, ← List.append_assoc]
    rw [hrhs, hlhs] at hdrop; exact ⟨p.drop (pre.length + 1), q, hdrop⟩

private lemma infix_split_triple {α : Type*} {pre : List α} {u v s₀ s₁ s₂ : α} {suf : List α}
    (hinfix : [s₀, s₁, s₂] <:+: pre ++ u :: v :: suf) (hu0 : u ≠ s₀) (hu1 : u ≠ s₁) :
    [s₀, s₁, s₂] <:+: (pre ++ [u]) ∨ [s₀, s₁, s₂] <:+: (v :: suf) := by
  obtain ⟨p, q, hpq⟩ := hinfix
  by_cases hlt : p.length + 2 ≤ pre.length
  · left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
    have hpre : (pre ++ u :: v :: suf).take (pre.length + 1) = pre ++ [u] := by
      rw [show pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) by simp,
        List.take_left' (by simp)]
    have hrhs : (p ++ [s₀, s₁, s₂] ++ q).take (pre.length + 1) =
        p ++ [s₀, s₁, s₂] ++ q.take k := by
      rw [show pre.length + 1 = (p ++ [s₀, s₁, s₂]).length + k by simp; omega, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [← hpq, hrhs] at hpre; exact ⟨p, q.take k, hpre⟩
  · by_cases hgt : pre.length + 1 ≤ p.length
    · right
      have hdrop := congrArg (List.drop (pre.length + 1)) hpq
      have hrhs : (pre ++ u :: v :: suf).drop (pre.length + 1) = v :: suf := by
        rw [show pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) by simp,
          List.drop_left' (by simp)]
      have hlhs : (p ++ [s₀, s₁, s₂] ++ q).drop (pre.length + 1) =
          p.drop (pre.length + 1) ++ [s₀, s₁, s₂] ++ q := by
        rw [List.append_assoc, List.drop_append_of_le_length hgt, ← List.append_assoc]
      rw [hrhs, hlhs] at hdrop; exact ⟨p.drop (pre.length + 1), q, hdrop⟩
    · exfalso
      rcases (by omega : pre.length = p.length ∨ pre.length = p.length + 1) with heq0 | heq1
      · have hdrop := congrArg (List.drop p.length) hpq
        rw [List.append_assoc, List.drop_left, ← heq0, List.drop_left] at hdrop
        simp only [List.cons_append, List.cons.injEq] at hdrop; exact hu0 hdrop.1.symm
      · have hdrop := congrArg (List.drop p.length) hpq
        obtain ⟨x, hx⟩ : ∃ x, pre.drop p.length = [x] :=
          List.length_eq_one_iff.mp (by simp; omega)
        rw [List.append_assoc, List.drop_left,
          List.drop_append_of_le_length (by omega), hx] at hdrop
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hdrop
        exact hu1 hdrop.2.1.symm

private def pWayMerge {α : Type*} (p : ℕ) (pre : ℕ → List α) (u v : ℕ → α) (suf : ℕ → List α) :
    List α :=
  (pre 0 ++ [u 0]) ++
    ((List.range (p - 1)).map
      (fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1)))).flatten ++
    (v 0 :: suf 0)

private lemma pWayMerge_ne_nil {α : Type*} (p : ℕ) (pre : ℕ → List α) (u v : ℕ → α)
    (suf : ℕ → List α) : pWayMerge p pre u v suf ≠ [] := by simp [pWayMerge]

private lemma pWayMerge_head {α : Type*} (p : ℕ) (pre : ℕ → List α) (u v : ℕ → α)
    (suf : ℕ → List α) :
    (pWayMerge p pre u v suf).head (pWayMerge_ne_nil p pre u v suf) =
      (pre 0 ++ u 0 :: v 0 :: suf 0).head (by simp) :=
  (head_eq_of_eq (pWayMerge_ne_nil p pre u v suf) (by simp)
    (by simp only [pWayMerge, List.append_assoc, List.singleton_append]; rfl)).trans
    (head_pre_cons (pre 0) (u 0) _ _ (by simp) (by simp))

private lemma pWayMerge_getLast {α : Type*} (p : ℕ) (pre : ℕ → List α) (u v : ℕ → α)
    (suf : ℕ → List α) :
    (pWayMerge p pre u v suf).getLast (pWayMerge_ne_nil p pre u v suf) =
      (pre 0 ++ u 0 :: v 0 :: suf 0).getLast (by simp) := by
  let mid := ((List.range (p - 1)).map
    (fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1)))).flatten
  rw [getLast_eq_of_eq (pWayMerge_ne_nil p pre u v suf)
    (show ((pre 0 ++ [u 0]) ++ mid) ++ (v 0 :: suf 0) ≠ [] by simp) rfl,
    List.getLast_append_of_ne_nil _ (by simp)]
  have h := getLast_pre_cons (pre 0 ++ [u 0]) (v 0) (suf 0) (by simp)
  simp [List.append_assoc] at h ⊢

private lemma flatten_rot_isChain {α : Type*} {R : α → α → Prop}
    (pre : ℕ → List α) (u v : ℕ → α) (suf : ℕ → List α) :
    ∀ m : ℕ, 1 ≤ m →
      (∀ t : ℕ, 1 ≤ t → t ≤ m → IsValidCycle R (pre t ++ u t :: v t :: suf t)) →
      (∀ t : ℕ, 1 ≤ t → t < m → R (u t) (v (t + 1))) →
      let seg := ((List.range m).map
        (fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1)))).flatten
      ∃ hne : seg ≠ [], seg.IsChain R ∧ seg.head hne = v 1 ∧ seg.getLast hne = u m
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, hcyc, _ => by
    dsimp only; simp only [List.range_one, List.map_singleton, List.flatten_singleton]
    exact ⟨rotateAt_ne_nil _ _ _ _, rotateAt_isChain (hcyc 1 le_rfl le_rfl),
      rotateAt_head _ _ _ _, rotateAt_getLast _ _ _ _⟩
  | m + 2, _, hcyc, hjmp => by
    dsimp only
    obtain ⟨hne1, hch1, hhd1, hlst1⟩ := flatten_rot_isChain pre u v suf (m + 1) (by omega)
      (fun t ht1 htm ↦ hcyc t ht1 (by omega)) (fun t ht1 htm ↦ hjmp t ht1 (by omega))
    let lastRot := rotateAt (pre (m + 2)) (u (m + 2)) (v (m + 2)) (suf (m + 2))
    have hsplit : ((List.range (m + 2)).map
        (fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1)))).flatten =
        ((List.range (m + 1)).map
          (fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1)))).flatten ++
          lastRot := by
      rw [List.range_succ, List.map_append, List.flatten_append]; simp [lastRot]
    rw [hsplit]
    have hne : _ ++ lastRot ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 lastRot
    refine ⟨hne, List.isChain_append.mpr ⟨hch1, rotateAt_isChain (hcyc (m + 2) (by omega) le_rfl),
      fun x hx y hy ↦ ?_⟩, by rw [List.head_append_of_ne_nil hne1, hhd1], by
        rw [List.getLast_append_of_ne_nil hne (rotateAt_ne_nil _ _ _ _)]
        exact rotateAt_getLast _ _ _ _⟩
    rw [List.getLast?_eq_some_getLast hne1] at hx
    rw [List.head?_eq_some_head (rotateAt_ne_nil _ _ _ _)] at hy
    rw [(Option.some.inj hx).symm.trans hlst1,
      (Option.some.inj hy).symm.trans (rotateAt_head _ _ _ _)]
    exact hjmp (m + 1) (by omega) (by omega)

private lemma pWayMerge_validCycle {α : Type*} {R : α → α → Prop} {p : ℕ} (hp : 3 ≤ p)
    {pre : ℕ → List α} {u v : ℕ → α} {suf : ℕ → List α}
    (hcyc : ∀ t < p, IsValidCycle R (pre t ++ u t :: v t :: suf t))
    (hjmp : ∀ t < p, R (u t) (v ((t + 1) % p))) :
    IsValidCycle R (pWayMerge p pre u v suf) := by
  obtain ⟨hne_mid, hch_mid, hhd_mid, hlst_mid⟩ :=
    flatten_rot_isChain pre u v suf (p - 1) (by omega) (fun t _ _ ↦ hcyc t (by omega))
      (fun t _ _ ↦ by have h := hjmp t (by omega); rwa [Nat.mod_eq_of_lt (by omega)] at h)
  obtain ⟨_, hch0, hwrap0⟩ := hcyc 0 (by omega)
  rw [show pre 0 ++ u 0 :: v 0 :: suf 0 = (pre 0 ++ [u 0]) ++ (v 0 :: suf 0) by simp,
    List.isChain_append] at hch0
  rcases hch0 with ⟨hch_pre, hch_suf, -⟩
  refine ⟨pWayMerge_ne_nil p pre u v suf, ?_, ?_⟩
  · unfold pWayMerge; rw [List.isChain_append]
    refine ⟨List.isChain_append.mpr ⟨hch_pre, hch_mid, fun x hx y hy ↦ ?_⟩, hch_suf,
      fun x hx y hy ↦ ?_⟩
    · rw [List.getLast?_eq_some_getLast (by simp)] at hx; rw [List.head?_eq_some_head hne_mid] at hy
      rw [(Option.some.inj hx).symm.trans (getLast_pre_cons (pre 0) (u 0) [] (by simp)),
        (Option.some.inj hy).symm.trans hhd_mid]
      have h0 := hjmp 0 (by omega); rwa [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h0
    · have hne_l : (pre 0 ++ [u 0]) ++ ((List.range (p - 1)).map
          (fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1)))).flatten ≠ [] :=
        by simp
      rw [List.getLast?_eq_some_getLast hne_l] at hx; rw [List.head?_eq_some_head (by simp)] at hy
      rw [(Option.some.inj hx).symm.trans
          ((List.getLast_append_of_ne_nil hne_l hne_mid).trans hlst_mid),
        (Option.some.inj hy).symm]
      have hp_last := hjmp (p - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega), Nat.mod_self] at hp_last
  · rwa [pWayMerge_getLast, pWayMerge_head]

private lemma pWayMerge_perm {α : Type*} {p : ℕ} (hp : 1 ≤ p)
    (pre : ℕ → List α) (u v : ℕ → α) (suf : ℕ → List α) :
    (pWayMerge p pre u v suf).Perm
      (((List.range p).map (fun t ↦ pre t ++ u t :: v t :: suf t)).flatten) := by
  let f : ℕ → List α := fun t ↦ pre t ++ u t :: v t :: suf t
  let midRot := ((List.range (p - 1)).map
    (fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1)))).flatten
  let midOrig := ((List.range (p - 1)).map (fun q ↦ f (q + 1))).flatten
  have hmid : midRot.Perm midOrig := by
    dsimp [midRot, midOrig, f]; clear midRot midOrig f hp
    induction (p - 1) with
    | zero => simp
    | succ _ ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_append,
        List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton]
      exact ih.append (rotateAt_perm _ _ _ _)
  have hrange : List.range p = 0 :: (List.range (p - 1)).map (· + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp; simp [List.range_succ_eq_map]
  rw [hrange, List.map_cons, List.flatten_cons, List.map_map]
  change ((pre 0 ++ [u 0]) ++ midRot ++ (v 0 :: suf 0)).Perm (f 0 ++ midOrig)
  rw [show f 0 = (pre 0 ++ [u 0]) ++ (v 0 :: suf 0) by simp [f]]
  have h1 : ((pre 0 ++ [u 0]) ++ midRot ++ (v 0 :: suf 0)).Perm
      ((pre 0 ++ [u 0]) ++ ((v 0 :: suf 0) ++ midRot)) := by
    rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
  rw [← List.append_assoc] at h1; exact h1.trans (List.Perm.append_left _ hmid)

private lemma pWayMerge_jump_infix {α : Type*} {p : ℕ} (hp : 3 ≤ p)
    (pre : ℕ → List α) (u v : ℕ → α) (suf : ℕ → List α) :
    [u 0, v 1] <:+: pWayMerge p pre u v suf := by
  have hr : List.range (p - 1) = 0 :: (List.range (p - 2)).map (· + 1) := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.range_succ_eq_map]
  unfold pWayMerge; rw [hr, List.map_cons, List.flatten_cons]; unfold rotateAt
  refine ⟨pre 0, suf 1 ++ (pre 1 ++ [u 1]) ++
    (List.map (fun q ↦ (v (q + 1) :: suf (q + 1)) ++ (pre (q + 1) ++ [u (q + 1)]))
      (List.map (· + 1) (List.range (p - 2)))).flatten ++ (v 0 :: suf 0), ?_⟩
  simp [List.append_assoc]

private lemma infix_of_infix_branch_pWayMerge {α : Type*} {p t : ℕ} (ht : t < p)
    {pre : ℕ → List α} {u v : ℕ → α} {suf : ℕ → List α} {w : List α}
    (hbr : w <:+: (pre t ++ [u t]) ∨ w <:+: (v t :: suf t)) :
    w <:+: pWayMerge p pre u v suf := by
  let g : ℕ → List α := fun q ↦ rotateAt (pre (q + 1)) (u (q + 1)) (v (q + 1)) (suf (q + 1))
  let mid := ((List.range (p - 1)).map g).flatten
  change w <:+: (pre 0 ++ [u 0]) ++ mid ++ (v 0 :: suf 0)
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rcases hbr with hw | hw
    · exact hw.trans ⟨[], mid ++ (v 0 :: suf 0), by simp [List.append_assoc]⟩
    · exact hw.trans ⟨(pre 0 ++ [u 0]) ++ mid, [], by simp [List.append_assoc]⟩
  · obtain ⟨l₁, l₂, hrange⟩ := List.append_of_mem (List.mem_range.mpr (show t - 1 < p - 1 by omega))
    let rot_t := rotateAt (pre t) (u t) (v t) (suf t)
    have hrot_infix : rot_t <:+: mid := by
      dsimp only [mid]
      rw [hrange, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        show g (t - 1) = rot_t by dsimp [g, rot_t]; rw [Nat.sub_add_cancel ht_pos],
        ← List.append_assoc]
      exact List.infix_append _ _ _
    have hw_rot : w <:+: rot_t := by
      dsimp only [rot_t]; unfold rotateAt
      rcases hbr with hw | hw
      · exact hw.trans ⟨v t :: suf t, [], by simp⟩
      · exact hw.trans ⟨[], pre t ++ [u t], by simp⟩
    exact (hw_rot.trans hrot_infix).trans (List.infix_append _ _ _)

private def revRotateAt {α : Type*} (pre : List α) (s₀ s₁ s₂ : α) (suf : List α) : List α :=
  (pre ++ [s₀, s₁]).reverse ++ (s₂ :: suf).reverse

private lemma revRotateAt_ne_nil {α : Type*} (pre : List α) (s₀ s₁ s₂ : α) (suf : List α) :
    revRotateAt pre s₀ s₁ s₂ suf ≠ [] := by simp [revRotateAt]

private lemma revRotateAt_head {α : Type*} (pre : List α) (s₀ s₁ s₂ : α) (suf : List α) :
    (revRotateAt pre s₀ s₁ s₂ suf).head (revRotateAt_ne_nil pre s₀ s₁ s₂ suf) = s₁ := by
  simp [revRotateAt]

private lemma revRotateAt_getLast {α : Type*} (pre : List α) (s₀ s₁ s₂ : α) (suf : List α) :
    (revRotateAt pre s₀ s₁ s₂ suf).getLast (revRotateAt_ne_nil pre s₀ s₁ s₂ suf) = s₂ := by
  rw [getLast_eq_of_eq (revRotateAt_ne_nil pre s₀ s₁ s₂ suf)
    (show (pre ++ [s₀, s₁]).reverse ++ (s₂ :: suf).reverse ≠ [] by simp) rfl,
    List.getLast_append_of_ne_nil _ (by simp)]
  simp only [List.reverse_cons]
  exact getLast_pre_cons suf.reverse s₂ [] (by simp)

private lemma revRotateAt_perm {α : Type*} (pre : List α) (s₀ s₁ s₂ : α) (suf : List α) :
    (revRotateAt pre s₀ s₁ s₂ suf).Perm (pre ++ s₀ :: s₁ :: s₂ :: suf) := by
  rw [show pre ++ s₀ :: s₁ :: s₂ :: suf = (pre ++ [s₀, s₁]) ++ (s₂ :: suf) by simp, revRotateAt]
  exact (List.reverse_perm _).append (List.reverse_perm _)

private lemma revRotateAt_isChain {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x) {pre : List α} {s₀ s₁ s₂ : α} {suf : List α}
    (hC : IsValidCycle R (pre ++ s₀ :: s₁ :: s₂ :: suf)) :
    (revRotateAt pre s₀ s₁ s₂ suf).IsChain R := by
  obtain ⟨hne, hchain, hwrap⟩ := hC
  rw [show pre ++ s₀ :: s₁ :: s₂ :: suf = (pre ++ [s₀, s₁]) ++ (s₂ :: suf) by simp,
    List.isChain_append] at hchain
  rcases hchain with ⟨h1, h2, -⟩
  unfold revRotateAt; rw [List.isChain_append, List.isChain_reverse, List.isChain_reverse]
  refine ⟨h1.imp fun _ _ h ↦ hsym h, h2.imp fun _ _ h ↦ hsym h, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_reverse, List.head?_eq_some_head (by simp)] at hx
  rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp)] at hy
  have hlst : (pre ++ s₀ :: s₁ :: s₂ :: suf).getLast hne = (s₂ :: suf).getLast (by simp) := by
    have h := getLast_pre_cons (pre ++ [s₀, s₁]) s₂ suf (by simp); simp [List.append_assoc] at h ⊢
  rw [(Option.some.inj hx).symm.trans (head_pre_cons pre s₀ [s₁] (s₁ :: s₂ :: suf) (by simp) hne),
    (Option.some.inj hy).symm.trans hlst.symm]
  exact hsym hwrap

private lemma infix_pair_reverse {α : Type*} {x y : α} {L : List α} (h : [x, y] <:+: L) :
    [y, x] <:+: L.reverse := by
  obtain ⟨l₁, l₂, hl⟩ := h
  refine ⟨l₂.reverse, l₁.reverse, ?_⟩
  have hrev := congrArg List.reverse hl
  simpa [List.append_assoc] using hrev

private lemma infix_revRotateAt_of_infix_cycle {α : Type*} {pre₂ : List α}
    {s₀ s₁ s₂ x y : α} {suf₂ : List α}
    (h : [x, y] <:+: pre₂ ++ s₀ :: s₁ :: s₂ :: suf₂) (hx₁ : x ≠ s₁) :
    [y, x] <:+: revRotateAt pre₂ s₀ s₁ s₂ suf₂ := by
  rw [show pre₂ ++ s₀ :: s₁ :: s₂ :: suf₂ = (pre₂ ++ [s₀]) ++ s₁ :: s₂ :: suf₂ by simp] at h
  rcases infix_split_pair h hx₁ with hpre | hsuf
  · rw [show (pre₂ ++ [s₀]) ++ [s₁] = pre₂ ++ [s₀, s₁] by simp] at hpre
    exact (infix_pair_reverse hpre).trans ⟨[], (s₂ :: suf₂).reverse, by simp [revRotateAt]⟩
  · exact (infix_pair_reverse hsuf).trans ⟨(pre₂ ++ [s₀, s₁]).reverse, [], by simp [revRotateAt]⟩

private def twoWayMerge {α : Type*} (pre₁ : List α) (u₁ v₁ : α) (suf₁ : List α)
    (pre₂ : List α) (s₀ s₁ s₂ : α) (suf₂ : List α) : List α :=
  (pre₁ ++ [u₁]) ++ revRotateAt pre₂ s₀ s₁ s₂ suf₂ ++ (v₁ :: suf₁)

private lemma twoWayMerge_ne_nil {α : Type*} (pre₁ : List α) (u₁ v₁ : α) (suf₁ : List α)
    (pre₂ : List α) (s₀ s₁ s₂ : α) (suf₂ : List α) :
    twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂ ≠ [] := by simp [twoWayMerge]

private lemma twoWayMerge_head {α : Type*} (pre₁ : List α) (u₁ v₁ : α) (suf₁ : List α)
    (pre₂ : List α) (s₀ s₁ s₂ : α) (suf₂ : List α) :
    (twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂).head
        (twoWayMerge_ne_nil pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂) =
      (pre₁ ++ u₁ :: v₁ :: suf₁).head (by simp) :=
  (head_eq_of_eq (twoWayMerge_ne_nil _ _ _ _ _ _ _ _ _) (by simp)
    (by simp only [twoWayMerge, List.append_assoc, List.singleton_append]; rfl)).trans
    (head_pre_cons pre₁ u₁ _ _ (by simp) (by simp))

private lemma twoWayMerge_getLast {α : Type*} (pre₁ : List α) (u₁ v₁ : α) (suf₁ : List α)
    (pre₂ : List α) (s₀ s₁ s₂ : α) (suf₂ : List α) :
    (twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂).getLast
        (twoWayMerge_ne_nil pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂) =
      (pre₁ ++ u₁ :: v₁ :: suf₁).getLast (by simp) := by
  rw [getLast_eq_of_eq (twoWayMerge_ne_nil pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂)
    (show ((pre₁ ++ [u₁]) ++ revRotateAt pre₂ s₀ s₁ s₂ suf₂) ++ (v₁ :: suf₁) ≠ [] by simp) rfl,
    List.getLast_append_of_ne_nil _ (by simp)]
  have h := getLast_pre_cons (pre₁ ++ [u₁]) v₁ suf₁ (by simp); simp [List.append_assoc] at h ⊢

private lemma twoWayMerge_perm {α : Type*} (pre₁ : List α) (u₁ v₁ : α) (suf₁ : List α)
    (pre₂ : List α) (s₀ s₁ s₂ : α) (suf₂ : List α) :
    (twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂).Perm
      ((pre₁ ++ u₁ :: v₁ :: suf₁) ++ (pre₂ ++ s₀ :: s₁ :: s₂ :: suf₂)) := by
  rw [show pre₁ ++ u₁ :: v₁ :: suf₁ = (pre₁ ++ [u₁]) ++ (v₁ :: suf₁) by simp]; unfold twoWayMerge
  have h1 : ((pre₁ ++ [u₁]) ++ revRotateAt pre₂ s₀ s₁ s₂ suf₂ ++ (v₁ :: suf₁)).Perm
      ((pre₁ ++ [u₁]) ++ ((v₁ :: suf₁) ++ revRotateAt pre₂ s₀ s₁ s₂ suf₂)) := by
    rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
  rw [← List.append_assoc] at h1
  exact h1.trans (List.Perm.append_left _ (revRotateAt_perm pre₂ s₀ s₁ s₂ suf₂))

private lemma twoWayMerge_validCycle {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x)
    {pre₁ : List α} {u₁ v₁ : α} {suf₁ : List α} {pre₂ : List α} {s₀ s₁ s₂ : α} {suf₂ : List α}
    (hC₁ : IsValidCycle R (pre₁ ++ u₁ :: v₁ :: suf₁))
    (hC₂ : IsValidCycle R (pre₂ ++ s₀ :: s₁ :: s₂ :: suf₂))
    (hjmp1 : R u₁ s₁) (hjmp2 : R s₂ v₁) :
    IsValidCycle R (twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂) := by
  obtain ⟨_, hch₁, hwrap₁⟩ := hC₁
  rw [show pre₁ ++ u₁ :: v₁ :: suf₁ = (pre₁ ++ [u₁]) ++ (v₁ :: suf₁) by simp,
    List.isChain_append] at hch₁
  rcases hch₁ with ⟨hch_pre, hch_suf, -⟩
  refine ⟨twoWayMerge_ne_nil _ _ _ _ _ _ _ _ _, ?_, ?_⟩
  · unfold twoWayMerge; rw [List.isChain_append]
    refine ⟨List.isChain_append.mpr ⟨hch_pre, revRotateAt_isChain hsym hC₂, fun x hx y hy ↦ ?_⟩,
      hch_suf, fun x hx y hy ↦ ?_⟩
    · rw [List.getLast?_eq_some_getLast (by simp)] at hx
      rw [List.head?_eq_some_head (revRotateAt_ne_nil _ _ _ _ _)] at hy
      rwa [(Option.some.inj hx).symm.trans (getLast_pre_cons pre₁ u₁ [] (by simp)),
        (Option.some.inj hy).symm.trans (revRotateAt_head _ _ _ _ _)]
    · have hne_l : (pre₁ ++ [u₁]) ++ revRotateAt pre₂ s₀ s₁ s₂ suf₂ ≠ [] := by simp
      rw [List.getLast?_eq_some_getLast hne_l] at hx; rw [List.head?_eq_some_head (by simp)] at hy
      rwa [(Option.some.inj hx).symm.trans ((List.getLast_append_of_ne_nil hne_l
          (revRotateAt_ne_nil pre₂ s₀ s₁ s₂ suf₂)).trans (revRotateAt_getLast _ _ _ _ _)),
        (Option.some.inj hy).symm]
  · rwa [twoWayMerge_getLast, twoWayMerge_head]

private lemma twoWayMerge_jump_infix {α : Type*} (pre₁ : List α) (u₁ v₁ : α) (suf₁ : List α)
    (pre₂ : List α) (s₀ s₁ s₂ : α) (suf₂ : List α) :
    [u₁, s₁] <:+: twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂ ∧
      [s₁, s₀] <:+: twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂ := by
  unfold twoWayMerge revRotateAt
  exact ⟨⟨pre₁, (s₀ :: pre₂.reverse) ++ (suf₂.reverse ++ [s₂]) ++ (v₁ :: suf₁),
      by simp [List.append_assoc]⟩,
    ⟨pre₁ ++ [u₁], pre₂.reverse ++ (suf₂.reverse ++ [s₂]) ++ (v₁ :: suf₁),
      by simp [List.append_assoc]⟩⟩

private lemma infix_of_infix_branch_twoWayMerge {α : Type*}
    {pre₁ : List α} {u₁ v₁ : α} {suf₁ : List α}
    {pre₂ : List α} {s₀ s₁ s₂ : α} {suf₂ : List α} {w : List α}
    (hbr : w <:+: (pre₁ ++ [u₁]) ∨ w <:+: (v₁ :: suf₁)) :
    w <:+: twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂ := by
  unfold twoWayMerge
  rcases hbr with hw | hw
  · exact hw.trans ⟨[], revRotateAt pre₂ s₀ s₁ s₂ suf₂ ++ (v₁ :: suf₁), by simp [List.append_assoc]⟩
  · exact hw.trans
      ⟨(pre₁ ++ [u₁]) ++ revRotateAt pre₂ s₀ s₁ s₂ suf₂, [], by simp [List.append_assoc]⟩

/-- Merge `p ≥ 3` valid `R`-cycles `C 0, …, C (p - 1)` along matched cut edges `[u t, v t]`
via `u t ↦ v ((t + 1) % p)`, preserving the head and last elements of `C 0`, permutation
equivalence, `[u 0, v 1]`, and all uncut pairs and triples. -/
theorem exists_pWay_cycle_merge {α : Type*} {R : α → α → Prop} {p : ℕ} (hp : 3 ≤ p)
    (C : ℕ → List α) (u v : ℕ → α)
    (hcyc : ∀ t < p, IsValidCycle R (C t))
    (hedg : ∀ t < p, [u t, v t] <:+: C t)
    (hjmp : ∀ t < p, R (u t) (v ((t + 1) % p))) :
    ∃ C' : List α,
      (∃ (hne' : C' ≠ []) (hne0 : C 0 ≠ []),
        C'.head hne' = (C 0).head hne0 ∧ C'.getLast hne' = (C 0).getLast hne0) ∧
      IsValidCycle R C' ∧
      C'.Perm (((List.range p).map C).flatten) ∧
      [u 0, v 1] <:+: C' ∧
      (∀ {t : ℕ}, t < p → ∀ {x y : α}, [x, y] <:+: C t → x ≠ u t → [x, y] <:+: C') ∧
      (∀ {t : ℕ}, t < p → ∀ {s₀ s₁ s₂ : α},
        [s₀, s₁, s₂] <:+: C t → u t ≠ s₀ → u t ≠ s₁ → [s₀, s₁, s₂] <:+: C') := by
  classical
  have hex : ∀ t : ℕ, ∃ pre suf : List α, t < p → pre ++ u t :: v t :: suf = C t := fun t ↦ by
    by_cases ht : t < p
    · obtain ⟨pre, suf, h⟩ := hedg t ht; exact ⟨pre, suf, fun _ ↦ by simpa using h⟩
    · exact ⟨[], [], fun h ↦ absurd h ht⟩
  choose pre suf hsplit using hex
  refine ⟨pWayMerge p pre u v suf, ?_, ?_, ?_, pWayMerge_jump_infix hp pre u v suf, ?_, ?_⟩
  · obtain ⟨hne0, -, -⟩ := hcyc 0 (by omega)
    have h0 := hsplit 0 (by omega)
    exact ⟨pWayMerge_ne_nil p pre u v suf, hne0,
      (pWayMerge_head p pre u v suf).trans (head_eq_of_eq (by simp) hne0 h0),
      (pWayMerge_getLast p pre u v suf).trans (getLast_eq_of_eq (by simp) hne0 h0)⟩
  · exact pWayMerge_validCycle hp (fun t ht ↦ by rw [hsplit t ht]; exact hcyc t ht) hjmp
  · rw [← List.map_congr_left fun t ht ↦ hsplit t (List.mem_range.mp ht)]
    exact pWayMerge_perm (by omega) pre u v suf
  · intro t ht x y hxy hxu; rw [← hsplit t ht] at hxy
    exact infix_of_infix_branch_pWayMerge ht (infix_split_pair hxy hxu)
  · intro t ht s₀ s₁ s₂ hs hu0 hu1; rw [← hsplit t ht] at hs
    exact infix_of_infix_branch_pWayMerge ht (infix_split_triple hs hu0 hu1)

/-- Attach a symmetric `R`-cycle `C₂` into `C₁` across `[u₁, v₁] <:+: C₁` by reversing `C₂` at
the triple `[s₀, s₁, s₂] <:+: C₂` via `u₁ → s₁` and `s₂ → v₁`, preserving the head and last of
`C₁`, permutation equivalence, all uncut pairs and triples of `C₁`, and reversed uncut pairs of
`C₂`. -/
theorem exists_twoWay_cycle_merge {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x) {C₁ C₂ : List α} {u₁ v₁ s₀ s₁ s₂ : α}
    (hC₁ : IsValidCycle R C₁) (hC₂ : IsValidCycle R C₂)
    (hedg₁ : [u₁, v₁] <:+: C₁) (htrip₂ : [s₀, s₁, s₂] <:+: C₂)
    (hjmp1 : R u₁ s₁) (hjmp2 : R s₂ v₁) :
    ∃ C' : List α,
      (∃ (hne' : C' ≠ []) (hne₁ : C₁ ≠ []),
        C'.head hne' = C₁.head hne₁ ∧ C'.getLast hne' = C₁.getLast hne₁) ∧
      IsValidCycle R C' ∧
      C'.Perm (C₁ ++ C₂) ∧
      ([u₁, s₁] <:+: C' ∧ [s₁, s₀] <:+: C') ∧
      (∀ {x y : α}, [x, y] <:+: C₁ → x ≠ u₁ → [x, y] <:+: C') ∧
      (∀ {t₀ t₁ t₂ : α}, [t₀, t₁, t₂] <:+: C₁ → u₁ ≠ t₀ → u₁ ≠ t₁ → [t₀, t₁, t₂] <:+: C') ∧
      (∀ {x y : α}, [x, y] <:+: C₂ → x ≠ s₁ → [y, x] <:+: C') := by
  obtain ⟨pre₁, suf₁, h₁⟩ := hedg₁; obtain ⟨pre₂, suf₂, h₂⟩ := htrip₂
  have h₁' : pre₁ ++ u₁ :: v₁ :: suf₁ = C₁ := by simpa using h₁
  have h₂' : pre₂ ++ s₀ :: s₁ :: s₂ :: suf₂ = C₂ := by simpa using h₂
  subst h₁' h₂'
  refine ⟨twoWayMerge pre₁ u₁ v₁ suf₁ pre₂ s₀ s₁ s₂ suf₂,
    ⟨twoWayMerge_ne_nil _ _ _ _ _ _ _ _ _, by simp,
      twoWayMerge_head _ _ _ _ _ _ _ _ _, twoWayMerge_getLast _ _ _ _ _ _ _ _ _⟩,
    twoWayMerge_validCycle hsym hC₁ hC₂ hjmp1 hjmp2, twoWayMerge_perm _ _ _ _ _ _ _ _ _,
    twoWayMerge_jump_infix _ _ _ _ _ _ _ _ _,
    fun hxy hxu ↦ infix_of_infix_branch_twoWayMerge (infix_split_pair hxy hxu),
    fun ht hu0 hu1 ↦ infix_of_infix_branch_twoWayMerge (infix_split_triple ht hu0 hu1),
    fun hxy hx₁ ↦ (infix_revRotateAt_of_infix_cycle hxy hx₁).trans
      ⟨pre₁ ++ [u₁], v₁ :: suf₁, by simp [twoWayMerge, List.append_assoc]⟩⟩

/-- Extract adjacent element indices `(m, m + 1)` witnessing `[x, y] <:+: C`. -/
theorem getElem_of_infix_pair {α : Type*} {C : List α} {x y : α} (h : [x, y] <:+: C) :
    ∃ (m : ℕ) (hm : m + 1 < C.length), C[m]'(Nat.lt_of_succ_lt hm) = x ∧ C[m + 1]'hm = y := by
  obtain ⟨l₁, l₂, hC⟩ := h
  have hC' : C = l₁ ++ x :: y :: l₂ := by simpa [List.append_assoc] using hC.symm
  subst hC'
  exact ⟨l₁.length, by simp, by simp, by simp⟩

/-- Extract three consecutive element indices `(a, a + 1, a + 2)` witnessing
`[s₀, s₁, s₂] <:+: C`. -/
theorem getElem_of_infix_triple {α : Type*} {C : List α} {s₀ s₁ s₂ : α}
    (h : [s₀, s₁, s₂] <:+: C) :
    ∃ (a : ℕ) (ha : a + 2 < C.length),
      C[a]'(by omega) = s₀ ∧ C[a + 1]'(by omega) = s₁ ∧ C[a + 2]'ha = s₂ := by
  obtain ⟨l₁, l₂, hC⟩ := h
  have hC' : C = l₁ ++ s₀ :: s₁ :: s₂ :: l₂ := by simpa [List.append_assoc] using hC.symm
  subst hC'
  exact ⟨l₁.length, by simp, by simp, by simp, by simp⟩

end CycleCombinators

end Papers.arxiv_2607_13588
