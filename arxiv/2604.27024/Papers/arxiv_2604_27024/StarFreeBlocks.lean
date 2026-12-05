module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madina Bazarova, Faruk Alpay,
   "Finite-Horizon First-Order Rank Profiles of Regular Languages", arXiv:2604.27024,
   https://arxiv.org/abs/2604.27024. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27024.RankEquiv
public import CslibFrontier.Computability.Languages.StarFree

/-!
# Star-Free Closure and Block Decompositions for Schützenberger's Theorem

This auxiliary module provides star-free closure lemmas (subalphabet lifting, single-letter
erasure preimages, block-decoding preimages, and aperiodic letter-power fibers) together with the
two maximal-block decompositions (`blocks₂` on `validP₂` characterized by `mem_validP₂_iff`, and
`blocks₃` on `validP₃` characterized by `mem_validP₃_iff`) used in the unconditional proof of
Schützenberger's theorem in `Papers.arxiv_2604_27024.Schutzenberger`.
-/

public section

open Cslib.Language

namespace Papers.arxiv_2604_27024

universe u v

/-- Monoid power stabilization: if `m ^ k = m ^ (k + 1)`, then `m ^ n = m ^ k` for all `n ≥ k`. -/
theorem pow_eq_of_pow_eq_succ {M : Type u} [Monoid M] {m : M} {k : ℕ}
    (h : m ^ k = m ^ (k + 1)) : ∀ {n : ℕ}, k ≤ n → m ^ n = m ^ k := by
  intro n hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      m ^ (k + (d + 1)) = m ^ (k + d) * m := by rw [← Nat.add_assoc, pow_succ]
      _ = m ^ k * m := by rw [ih (Nat.le_add_right k d)]
      _ = m ^ (k + 1) := (pow_succ m k).symm
      _ = m ^ k := h.symm

/-- Free-monoid `map` on `ofList` corresponds to `List.map`. -/
theorem freeMonoid_map_ofList {α : Type u} {β : Type v} (f : α → β) (w : List α) :
    FreeMonoid.map f (FreeMonoid.ofList w) = FreeMonoid.ofList (w.map f) := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, map_mul,
      FreeMonoid.map_of, ih]

/-- Over a finite alphabet `α`, the subalphabet language `{w | ∀ a ∈ w, a ∈ S}` is star-free. -/
theorem isStarFree_setOf_forall_mem {α : Type u} [Finite α] (S : Set α) :
    IsStarFree ({w : List α | ∀ a ∈ w, a ∈ S} : _root_.Language α) := by
  have hEq : ({w : List α | ∀ a ∈ w, a ∈ S} : _root_.Language α) =
      (⨆ b : {b : α // b ∉ S}, ((⊤ : _root_.Language α) * {[b.1]} * ⊤))ᶜ := by
    ext w
    change (∀ a ∈ w, a ∈ S) ↔
      w ∉ ⨆ b : {b : α // b ∉ S}, ((⊤ : _root_.Language α) * {[b.1]} * ⊤)
    rw [Language.mem_iSup]
    push Not
    constructor
    · intro hw ⟨b, hb⟩ hmem
      obtain ⟨p, hp, q, _, rfl⟩ := Language.mem_mul.1 hmem
      obtain ⟨r, _, s, hs, rfl⟩ := Language.mem_mul.1 hp
      have hsb : s = [b] := hs
      subst hsb
      exact hb (hw b (by simp))
    · intro h a ha
      by_contra haS
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
      refine h ⟨a, haS⟩ ?_
      refine Language.mem_mul.2 ⟨p ++ [a], ?_, q, trivial, by simp [List.append_assoc]⟩
      exact Language.mem_mul.2 ⟨p, trivial, [a], rfl, rfl⟩
  rw [hEq]
  exact (IsStarFree.iSup fun b : {b : α // b ∉ S} =>
    (IsStarFree.top.mul (IsStarFree.char b.1)).mul IsStarFree.top).compl

/-- Lifting a star-free language from a subtype `{a : α // P a}` to `α` preserves star-freeness. -/
theorem isStarFree_map_subtype {α : Type u} [Finite α] {P : α → Prop}
    {L : _root_.Language {a : α // P a}} (hL : IsStarFree L) :
    IsStarFree (_root_.Language.map Subtype.val L) := by
  obtain ⟨e, rfl⟩ := hL
  induction e with
  | zero =>
    have h0 : _root_.Language.map (Subtype.val : {a : α // P a} → α) 0 = 0 := by
      ext w; simp [Language.map]
    rw [StarFreeExpression.matches'_zero, h0]
    exact IsStarFree.zero
  | char a =>
    have hc : _root_.Language.map (Subtype.val : {a : α // P a} → α) {[a]} = {[a.1]} := by
      ext w
      change (∃ x ∈ ({[a]} : _root_.Language {a : α // P a}), x.map Subtype.val = w) ↔ w = [a.1]
      exact ⟨fun ⟨u, hu, h⟩ => by rw [show u = [a] from hu] at h; exact h.symm,
        fun h => ⟨[a], rfl, h.symm⟩⟩
    rw [StarFreeExpression.matches'_char, hc]
    exact IsStarFree.char a.1
  | plus e₁ e₂ ih₁ ih₂ =>
    rw [StarFreeExpression.matches'_plus]
    have hadd : _root_.Language.map (Subtype.val : {a : α // P a} → α)
        (e₁.matches' + e₂.matches') =
        _root_.Language.map Subtype.val e₁.matches' +
          _root_.Language.map Subtype.val e₂.matches' := by
      ext w
      change (∃ x, (x ∈ e₁.matches' ∨ x ∈ e₂.matches') ∧ x.map Subtype.val = w) ↔
        (∃ x ∈ e₁.matches', x.map Subtype.val = w) ∨ (∃ x ∈ e₂.matches', x.map Subtype.val = w)
      constructor
      · rintro ⟨x, hx1 | hx2, rfl⟩
        · exact .inl ⟨x, hx1, rfl⟩
        · exact .inr ⟨x, hx2, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, .inl hx, rfl⟩
        · exact ⟨x, .inr hx, rfl⟩
    rw [hadd]
    exact ih₁.add ih₂
  | comp e₁ e₂ ih₁ ih₂ =>
    rw [StarFreeExpression.matches'_comp]
    have hmul : _root_.Language.map (Subtype.val : {a : α // P a} → α)
        (e₁.matches' * e₂.matches') =
        _root_.Language.map Subtype.val e₁.matches' *
          _root_.Language.map Subtype.val e₂.matches' := by
      ext w
      change (∃ x ∈ e₁.matches' * e₂.matches', x.map Subtype.val = w) ↔ _
      rw [Language.mem_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hx
        exact ⟨u.map Subtype.val, ⟨u, hu, rfl⟩, v.map Subtype.val, ⟨v, hv, rfl⟩,
          List.map_append.symm⟩
      · rintro ⟨u', ⟨u, hu, rfl⟩, v', ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨u ++ v, Language.mem_mul.2 ⟨u, hu, v, hv, rfl⟩, List.map_append⟩
    rw [hmul]
    exact ih₁.mul ih₂
  | compl e ih =>
    rw [StarFreeExpression.matches'_compl]
    have hEq : _root_.Language.map (Subtype.val : {a : α // P a} → α) (e.matches')ᶜ =
        ({w : List α | ∀ a ∈ w, P a} : _root_.Language α) ⊓
          (_root_.Language.map Subtype.val e.matches')ᶜ := by
      ext w
      change (∃ x, x ∉ e.matches' ∧ x.map Subtype.val = w) ↔
        (∀ a ∈ w, P a) ∧ ¬ ∃ x ∈ e.matches', x.map Subtype.val = w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun a ha => ?_, ?_⟩
        · obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
          exact b.2
        · rintro ⟨y, hy, hxy⟩
          have hyeq : y = x := List.map_injective_iff.2 Subtype.val_injective hxy
          exact hx (hyeq ▸ hy)
      · rintro ⟨hw, hnot⟩
        let x : List {a : α // P a} := w.attach.map fun a => ⟨a.1, hw a.1 a.2⟩
        have hxmap : x.map Subtype.val = w := by
          simp [x, List.map_map, Function.comp_def]
        exact ⟨x, fun hx => hnot ⟨x, hx, hxmap⟩, hxmap⟩
    rw [hEq]
    exact (isStarFree_setOf_forall_mem {a : α | P a}).inf ih.compl

/-- Erasure of a single letter `c : α` from a word `w : List α`, producing a word over
`{b : α // b ≠ c}`. -/
def eraseChar {α : Type u} [DecidableEq α] (c : α) : List α → List {b : α // b ≠ c}
  | [] => []
  | a :: w => if h : a = c then eraseChar c w else ⟨a, h⟩ :: eraseChar c w

theorem eraseChar_nil {α : Type u} [DecidableEq α] (c : α) : eraseChar c [] = [] := by
  rw [eraseChar]

theorem eraseChar_cons {α : Type u} [DecidableEq α] (c a : α) (w : List α) :
    eraseChar c (a :: w) = if h : a = c then eraseChar c w else ⟨a, h⟩ :: eraseChar c w := by
  rw [eraseChar]

theorem eraseChar_append {α : Type u} [DecidableEq α] (c : α) (u v : List α) :
    eraseChar c (u ++ v) = eraseChar c u ++ eraseChar c v := by
  induction u with
  | nil => simp [eraseChar_nil]
  | cons a u ih =>
    simp only [List.cons_append, eraseChar_cons]
    split_ifs with h
    · exact ih
    · simp only [List.cons_append, ih]

theorem eraseChar_eq_nil_iff {α : Type u} [DecidableEq α] (c : α) (w : List α) :
    eraseChar c w = [] ↔ ∀ a ∈ w, a = c := by
  induction w with
  | nil => simp [eraseChar_nil]
  | cons a w ih =>
    simp only [eraseChar_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · simp [h, ih]
    · simp [h]

theorem eraseChar_eq_append {α : Type u} [DecidableEq α] (c : α) :
    ∀ (w : List α) (u₁ u₂ : List {b : α // b ≠ c}),
      eraseChar c w = u₁ ++ u₂ →
        ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧ eraseChar c w₁ = u₁ ∧ eraseChar c w₂ = u₂
  | [], u₁, u₂, h => by
    rw [eraseChar_nil] at h
    have ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h.symm
    exact ⟨[], [], rfl, by rw [eraseChar_nil, h1], by rw [eraseChar_nil, h2]⟩
  | a :: w, u₁, u₂, h => by
    rw [eraseChar_cons] at h
    split_ifs at h with hac
    · obtain ⟨w₁, w₂, rfl, h1, h2⟩ := eraseChar_eq_append c w u₁ u₂ h
      exact ⟨a :: w₁, w₂, rfl, by rw [eraseChar_cons, dite_eq_left hac, h1], h2⟩
    · cases u₁ with
      | nil =>
        exact ⟨[], a :: w, rfl, eraseChar_nil c, by rw [eraseChar_cons, dite_eq_right hac]; exact h⟩
      | cons b u₁' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨w₁, w₂, rfl, h1, h2⟩ := eraseChar_eq_append c w u₁' u₂ hrest
        exact ⟨a :: w₁, w₂, rfl, by rw [eraseChar_cons, dite_eq_right hac, h1], h2⟩

/-- Preimage under single-letter erasure `eraseChar c` preserves star-freeness. -/
theorem isStarFree_preimage_eraseChar {α : Type u} [Finite α] [DecidableEq α] (c : α)
    {L : _root_.Language {b : α // b ≠ c}} (hL : IsStarFree L) :
    IsStarFree ({w : List α | eraseChar c w ∈ L} : _root_.Language α) := by
  obtain ⟨e, rfl⟩ := hL
  induction e with
  | zero =>
    have h0 : ({w : List α | eraseChar c w ∈ (0 : _root_.Language {b : α // b ≠ c})} :
        _root_.Language α) = (0 : _root_.Language α) := by
      ext w
      exact Iff.rfl
    rw [StarFreeExpression.matches'_zero, h0]
    exact IsStarFree.zero
  | char b =>
    rw [StarFreeExpression.matches'_char]
    let cStar : _root_.Language α := {w : List α | ∀ a ∈ w, a = c}
    let chB : _root_.Language α := {[b.1]}
    have hEq : ({w : List α | eraseChar c w ∈ ({[b]} : _root_.Language {b : α // b ≠ c})} :
        _root_.Language α) = cStar * chB * cStar := by
      ext w
      change eraseChar c w = [b] ↔ _
      constructor
      · intro h
        have hsplit : ∀ v : List α, eraseChar c v = [b] →
            ∃ p q : List α, (∀ a ∈ p, a = c) ∧ (∀ a ∈ q, a = c) ∧ v = p ++ [b.1] ++ q := by
          intro v hv
          induction v with
          | nil => rw [eraseChar_nil] at hv; exact absurd hv (by simp)
          | cons a v ih =>
            rw [eraseChar_cons] at hv
            split_ifs at hv with hac
            · obtain ⟨p, q, hp, hq, rfl⟩ := ih hv
              exact ⟨a :: p, q, fun x hx => by
                rcases List.mem_cons.1 hx with rfl | hx'
                · exact hac
                · exact hp x hx', hq, rfl⟩
            · simp only [List.cons.injEq] at hv
              obtain ⟨hb, hnil⟩ := hv
              have hab : a = b.1 := congrArg Subtype.val hb
              exact ⟨[], v, by simp, (eraseChar_eq_nil_iff c v).1 hnil, by simp [hab]⟩
        obtain ⟨p, q, hp, hq, rfl⟩ := hsplit w h
        exact Language.mem_mul.2 ⟨p ++ [b.1],
          Language.mem_mul.2 ⟨p, hp, [b.1], rfl, rfl⟩, q, hq, rfl⟩
      · intro h
        obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.1 h
        obtain ⟨r, hr, s, hs, rfl⟩ := Language.mem_mul.1 hp
        have hsb : s = [b.1] := hs
        rw [hsb, eraseChar_append, eraseChar_append, (eraseChar_eq_nil_iff c r).2 hr,
          (eraseChar_eq_nil_iff c q).2 hq]
        simp [eraseChar_cons, eraseChar_nil, b.2]
    rw [hEq]
    have hcStar : IsStarFree cStar := isStarFree_setOf_forall_mem {c}
    exact (hcStar.mul (IsStarFree.char b.1)).mul hcStar
  | plus e₁ e₂ ih₁ ih₂ =>
    rw [StarFreeExpression.matches'_plus]
    exact ih₁.add ih₂
  | compl e ih =>
    rw [StarFreeExpression.matches'_compl]
    exact ih.compl
  | comp e₁ e₂ ih₁ ih₂ =>
    rw [StarFreeExpression.matches'_comp]
    let L₁ : _root_.Language α := {w : List α | eraseChar c w ∈ e₁.matches'}
    let L₂ : _root_.Language α := {w : List α | eraseChar c w ∈ e₂.matches'}
    have hEq : ({w : List α | eraseChar c w ∈ e₁.matches' * e₂.matches'} : _root_.Language α) =
        L₁ * L₂ := by
      ext w
      change eraseChar c w ∈ e₁.matches' * e₂.matches' ↔ w ∈ L₁ * L₂
      rw [Language.mem_mul, Language.mem_mul]
      constructor
      · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
        obtain ⟨w₁, w₂, rfl, h1, h2⟩ := eraseChar_eq_append c w u₁ u₂ hEq.symm
        exact ⟨w₁, show eraseChar c w₁ ∈ e₁.matches' from h1 ▸ hu₁,
          w₂, show eraseChar c w₂ ∈ e₂.matches' from h2 ▸ hu₂, rfl⟩
      · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        exact ⟨eraseChar c w₁, hw₁, eraseChar c w₂, hw₂, (eraseChar_append c w₁ w₂).symm⟩
    rw [hEq]
    exact ih₁.mul ih₂

/-- Unified block-decoding preservation lemma: if `P` is a star-free language of valid block
sequences with a homomorphism `decode : List α → List Γ` that splits across `P` and has star-free
singleton fibers, then `{w ∈ P | decode w ∈ K}` is star-free for every star-free `K`. -/
theorem isStarFree_blockDecode_preimage {α : Type u} {Γ : Type v}
    (P : _root_.Language α) (hP : IsStarFree P) (decode : List α → List Γ)
    (h_mul : ∀ w₁ ∈ P, ∀ w₂ ∈ P, w₁ ++ w₂ ∈ P ∧ decode (w₁ ++ w₂) = decode w₁ ++ decode w₂)
    (h_split : ∀ w ∈ P, ∀ γ₁ γ₂ : List Γ, decode w = γ₁ ++ γ₂ →
      ∃ w₁ ∈ P, ∃ w₂ ∈ P, w = w₁ ++ w₂ ∧ decode w₁ = γ₁ ∧ decode w₂ = γ₂)
    (h_single : ∀ g : Γ, IsStarFree ({w : List α | w ∈ P ∧ decode w = [g]} : _root_.Language α))
    {K : _root_.Language Γ} (hK : IsStarFree K) :
    IsStarFree ({w : List α | w ∈ P ∧ decode w ∈ K} : _root_.Language α) := by
  obtain ⟨e, rfl⟩ := hK
  induction e with
  | zero =>
    have h0 : ({w : List α | w ∈ P ∧ decode w ∈ (0 : _root_.Language Γ)} :
        _root_.Language α) = (0 : _root_.Language α) := by
      ext w
      change (w ∈ P ∧ decode w ∈ (0 : _root_.Language Γ)) ↔ w ∈ (0 : _root_.Language α)
      simp [Language.notMem_zero]
    rw [StarFreeExpression.matches'_zero, h0]
    exact IsStarFree.zero
  | char g =>
    rw [StarFreeExpression.matches'_char]
    exact h_single g
  | plus e₁ e₂ ih₁ ih₂ =>
    rw [StarFreeExpression.matches'_plus]
    let L₁ : _root_.Language α := {w : List α | w ∈ P ∧ decode w ∈ e₁.matches'}
    let L₂ : _root_.Language α := {w : List α | w ∈ P ∧ decode w ∈ e₂.matches'}
    have hEq : ({w : List α | w ∈ P ∧ decode w ∈ e₁.matches' + e₂.matches'} : _root_.Language α) =
        L₁ + L₂ := by
      ext w
      change (w ∈ P ∧ (decode w ∈ e₁.matches' ∨ decode w ∈ e₂.matches')) ↔
        (w ∈ P ∧ decode w ∈ e₁.matches') ∨ (w ∈ P ∧ decode w ∈ e₂.matches')
      tauto
    rw [hEq]
    exact ih₁.add ih₂
  | compl e ih =>
    rw [StarFreeExpression.matches'_compl]
    let L₁ : _root_.Language α := {w : List α | w ∈ P ∧ decode w ∈ e.matches'}
    have hEq : ({w : List α | w ∈ P ∧ decode w ∈ (e.matches')ᶜ} : _root_.Language α) =
        P ⊓ L₁ᶜ := by
      ext w
      change (w ∈ P ∧ decode w ∉ e.matches') ↔ w ∈ P ∧ ¬ (w ∈ P ∧ decode w ∈ e.matches')
      tauto
    rw [hEq]
    exact hP.inf ih.compl
  | comp e₁ e₂ ih₁ ih₂ =>
    rw [StarFreeExpression.matches'_comp]
    let L₁ : _root_.Language α := {w : List α | w ∈ P ∧ decode w ∈ e₁.matches'}
    let L₂ : _root_.Language α := {w : List α | w ∈ P ∧ decode w ∈ e₂.matches'}
    have hEq : ({w : List α | w ∈ P ∧ decode w ∈ e₁.matches' * e₂.matches'} : _root_.Language α) =
        L₁ * L₂ := by
      ext w
      change (w ∈ P ∧ decode w ∈ e₁.matches' * e₂.matches') ↔ w ∈ L₁ * L₂
      rw [Language.mem_mul, Language.mem_mul]
      constructor
      · rintro ⟨hwP, γ₁, hγ₁, γ₂, hγ₂, hγ⟩
        obtain ⟨w₁, hw₁P, w₂, hw₂P, rfl, hd₁, hd₂⟩ := h_split w hwP γ₁ γ₂ hγ.symm
        exact ⟨w₁, ⟨hw₁P, hd₁ ▸ hγ₁⟩, w₂, ⟨hw₂P, hd₂ ▸ hγ₂⟩, rfl⟩
      · rintro ⟨w₁, ⟨hw₁P, hd₁⟩, w₂, ⟨hw₂P, hd₂⟩, rfl⟩
        obtain ⟨hP12, hdec12⟩ := h_mul w₁ hw₁P w₂ hw₂P
        exact ⟨hP12, decode w₁, hd₁, decode w₂, hd₂, hdec12.symm⟩
    rw [hEq]
    exact ih₁.mul ih₂

/-- Simple recursive prefix-suffix split while a Boolean predicate holds. -/
def splitWhile {α : Type u} (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | a :: rest =>
    if p a then
      let s := splitWhile p rest
      (a :: s.1, s.2)
    else
      ([], a :: rest)

theorem splitWhile_nil {α : Type u} (p : α → Bool) : splitWhile p [] = ([], []) := by
  rw [splitWhile]

theorem splitWhile_cons {α : Type u} (p : α → Bool) (a : α) (rest : List α) :
    splitWhile p (a :: rest) =
      if p a then (a :: (splitWhile p rest).1, (splitWhile p rest).2) else ([], a :: rest) := by
  rw [splitWhile]

theorem splitWhile_append_spec {α : Type u} (p : α → Bool) (w : List α) :
    (splitWhile p w).1 ++ (splitWhile p w).2 = w := by
  induction w with
  | nil => simp [splitWhile_nil]
  | cons a rest ih =>
    rw [splitWhile_cons]
    split_ifs
    · simpa only [List.cons_append] using congrArg (a :: ·) ih
    · rfl

theorem splitWhile_fst_forall {α : Type u} (p : α → Bool) (w : List α) :
    ∀ x ∈ (splitWhile p w).1, p x = true := by
  induction w with
  | nil => simp [splitWhile_nil]
  | cons a rest ih =>
    rw [splitWhile_cons]
    split_ifs with hpa
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hpa
      · exact ih x hx'
    · simp

theorem splitWhile_snd_head {α : Type u} (p : α → Bool) (w : List α) {a : α} {rest : List α}
    (h : (splitWhile p w).2 = a :: rest) : p a = false := by
  induction w with
  | nil => rw [splitWhile_nil] at h; exact absurd h (by simp)
  | cons b l ih =>
    rw [splitWhile_cons] at h
    split_ifs at h with hpb
    · exact ih h
    · simp only [List.cons.injEq] at h
      rw [← h.1]
      exact Bool.eq_false_iff.2 hpb

theorem splitWhile_eq_self_nil {α : Type u} (p : α → Bool) (w : List α)
    (hw : ∀ x ∈ w, p x = true) : splitWhile p w = (w, []) := by
  induction w with
  | nil => exact splitWhile_nil p
  | cons a rest ih =>
    rw [splitWhile_cons, ite_eq_left (hw a List.mem_cons_self),
      ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]

theorem splitWhile_append_of_snd_ne_nil {α : Type u} (p : α → Bool) (u v : List α)
    (hne : (splitWhile p u).2 ≠ []) :
    splitWhile p (u ++ v) = ((splitWhile p u).1, (splitWhile p u).2 ++ v) := by
  induction u with
  | nil => rw [splitWhile_nil] at hne; exact absurd rfl hne
  | cons a u ih =>
    rw [List.cons_append, splitWhile_cons, splitWhile_cons]
    split_ifs with hpa
    · rw [splitWhile_cons, ite_eq_left hpa] at hne
      rw [ih hne]
    · rfl

theorem splitWhile_append_of_snd_eq_nil_of_head_false {α : Type u} (p : α → Bool) (u v : List α)
    (hnil : (splitWhile p u).2 = []) (hv : ∀ a rest, v = a :: rest → p a = false) :
    splitWhile p (u ++ v) = (u, v) := by
  induction u with
  | nil =>
    cases v with
    | nil => exact splitWhile_nil p
    | cons a rest => simp [splitWhile_cons, hv a rest rfl]
  | cons a u ih =>
    rw [splitWhile_cons] at hnil
    split_ifs at hnil with hpa
    rw [List.cons_append, splitWhile_cons, ite_eq_left hpa, ih hnil]

theorem eq_replicate_of_forall_eq {α : Type u} {c : α} {l : List α}
    (h : ∀ x ∈ l, x = c) : l = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : a = c := h a List.mem_cons_self
    have hrest : rest = List.replicate rest.length c :=
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [ha, List.replicate_succ, ← hrest]

/-- Valid block-sequence language `P₂ c = 1 + ({c} · ⊤)`. -/
def validP₂ {α : Type u} (c : α) : _root_.Language α :=
  {w : List α | w = [] ∨ w.head? = some c}

/-- Membership characterization for `validP₂ c`. -/
theorem mem_validP₂_iff {α : Type u} {c : α} {w : List α} :
    w ∈ validP₂ c ↔ w = [] ∨ w.head? = some c := by
  rfl

theorem isStarFree_validP₂ {α : Type u} [Finite α] (c : α) : IsStarFree (validP₂ c) := by
  have hEq : validP₂ c = (1 : _root_.Language α) + ({[c]} * ⊤) := by
    ext w
    rw [mem_validP₂_iff, Language.mem_add, Language.mem_one, Language.mem_mul]
    cases w with
    | nil => simp
    | cons a rest =>
      simp only [List.cons_ne_nil, List.head?_cons, Option.some.injEq, false_or]
      constructor
      · rintro rfl
        exact ⟨[a], rfl, rest, trivial, rfl⟩
      · rintro ⟨u, hu, v, _, heq⟩
        have hua : u = [c] := hu
        rw [hua] at heq
        simp only [List.singleton_append, List.cons.injEq] at heq
        exact heq.1.symm
  rw [hEq]
  exact IsStarFree.one.add ((IsStarFree.char c).mul IsStarFree.top)

theorem validP₂_append {α : Type u} {c : α} {w₁ w₂ : List α}
    (h₁ : w₁ ∈ validP₂ c) (h₂ : w₂ ∈ validP₂ c) : w₁ ++ w₂ ∈ validP₂ c := by
  rcases mem_validP₂_iff.1 h₁ with rfl | h₁
  · simpa using h₂
  · cases w₁ with
    | nil => simp at h₁
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at h₁
      exact mem_validP₂_iff.2 (.inr (by simp [h₁]))

/-- Block decomposition `blocks₂` splitting a word in `({c} · B*)*` at each `c`. -/
def blocks₂ {α : Type u} [DecidableEq α] (c : α) : List α → List (List α)
  | [] => []
  | a :: rest =>
    let s := splitWhile (fun x => decide (x ≠ c)) rest
    (a :: s.1) :: blocks₂ c s.2
termination_by l => l.length
decreasing_by
  have h := congrArg List.length (splitWhile_append_spec (fun x => decide (x ≠ c)) rest)
  rw [List.length_append] at h
  simp only [List.length_cons]
  omega

theorem blocks₂_flatten {α : Type u} [DecidableEq α] (c : α) :
    ∀ w : List α, (blocks₂ c w).flatten = w
  | [] => by simp [blocks₂]
  | a :: rest => by
    rw [blocks₂, List.flatten_cons, List.cons_append]
    rw [blocks₂_flatten c (splitWhile (fun x => decide (x ≠ c)) rest).2]
    congr 1
    exact splitWhile_append_spec (fun x => decide (x ≠ c)) rest
termination_by w => w.length
decreasing_by
  have h := congrArg List.length (splitWhile_append_spec (fun x => decide (x ≠ c)) rest)
  rw [List.length_append] at h
  simp only [List.length_cons]
  omega

theorem blocks₂_mem_spec {α : Type u} [DecidableEq α] (c : α) :
    ∀ {w : List α}, w ∈ validP₂ c → ∀ b ∈ blocks₂ c w,
      ∃ u : List α, (∀ x ∈ u, x ≠ c) ∧ b = c :: u
  | [], _, b, hb => by simp [blocks₂] at hb
  | a :: rest, hw, b, hb => by
    have hac : a = c := by
      rcases mem_validP₂_iff.1 hw with hnil | hhead
      · exact absurd hnil (List.cons_ne_nil a rest)
      · simpa using hhead
    rw [blocks₂] at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · refine ⟨(splitWhile (fun x => decide (x ≠ c)) rest).1, ?_, by rw [hac]⟩
      intro x hx
      simpa using splitWhile_fst_forall (fun x => decide (x ≠ c)) rest x hx
    · set s := splitWhile (fun x => decide (x ≠ c)) rest
      have hs2P : s.2 ∈ validP₂ c := by
        cases h2 : s.2 with
        | nil => exact mem_validP₂_iff.2 (.inl rfl)
        | cons d ds =>
          have hd := splitWhile_snd_head (fun x => decide (x ≠ c)) rest h2
          simp only [decide_eq_false_iff_not, not_not] at hd
          exact mem_validP₂_iff.2 (.inr (by simp [hd]))
      exact blocks₂_mem_spec c hs2P b hmem
termination_by w => w.length
decreasing_by
  have h := congrArg List.length (splitWhile_append_spec (fun x => decide (x ≠ c)) rest)
  rw [List.length_append] at h
  simp only [List.length_cons]
  omega

theorem blocks₂_append {α : Type u} [DecidableEq α] (c : α) :
    ∀ {w₁ w₂ : List α}, w₁ ∈ validP₂ c → w₂ ∈ validP₂ c →
      blocks₂ c (w₁ ++ w₂) = blocks₂ c w₁ ++ blocks₂ c w₂
  | [], w₂, _, _ => by simp [blocks₂]
  | a :: rest, w₂, h₁, h₂ => by
    set p : α → Bool := fun x => decide (x ≠ c)
    rw [List.cons_append, blocks₂, blocks₂]
    by_cases hs : (splitWhile p rest).2 = []
    · have hsp : splitWhile p (rest ++ w₂) = (rest, w₂) := by
        refine splitWhile_append_of_snd_eq_nil_of_head_false p rest w₂ hs ?_
        intro d ds hw₂
        rcases mem_validP₂_iff.1 h₂ with hnil | hhead
        · rw [hw₂] at hnil; exact absurd hnil (List.cons_ne_nil d ds)
        · rw [hw₂] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp [p, hhead]
      have hfst : (splitWhile p rest).1 = rest := by
        have h := splitWhile_append_spec p rest
        rw [hs, List.append_nil] at h
        exact h
      rw [hsp, hs, hfst, blocks₂]
      simp
    · have hsp : splitWhile p (rest ++ w₂) =
          ((splitWhile p rest).1, (splitWhile p rest).2 ++ w₂) :=
        splitWhile_append_of_snd_ne_nil p rest w₂ hs
      have hs2P : (splitWhile p rest).2 ∈ validP₂ c := by
        cases h2 : (splitWhile p rest).2 with
        | nil => exact absurd h2 hs
        | cons d ds =>
          have hd := splitWhile_snd_head p rest h2
          simp only [p, decide_eq_false_iff_not, not_not] at hd
          exact mem_validP₂_iff.2 (.inr (by simp [hd]))
      rw [hsp]
      simp only [List.cons_append]
      congr 1
      exact blocks₂_append c hs2P h₂
termination_by w₁ => w₁.length
decreasing_by
  have h := congrArg List.length (splitWhile_append_spec (fun x => decide (x ≠ c)) rest)
  rw [List.length_append] at h
  simp only [List.length_cons]
  omega

theorem blocks₂_single_block {α : Type u} [DecidableEq α] (c : α) (u : List α)
    (hu : ∀ x ∈ u, x ≠ c) : blocks₂ c (c :: u) = [c :: u] := by
  have hspan : splitWhile (fun x => decide (x ≠ c)) u = (u, []) :=
    splitWhile_eq_self_nil _ u fun x hx => by simpa using hu x hx
  rw [blocks₂, hspan, blocks₂]

theorem blocks₂_flatten_eq {α : Type u} [DecidableEq α] (c : α) (bs : List (List α))
    (hbs : ∀ b ∈ bs, ∃ u : List α, (∀ x ∈ u, x ≠ c) ∧ b = c :: u) :
    bs.flatten ∈ validP₂ c ∧ blocks₂ c bs.flatten = bs := by
  induction bs with
  | nil => exact ⟨mem_validP₂_iff.2 (.inl rfl), by simp [blocks₂]⟩
  | cons b rest ih =>
    obtain ⟨u, hu, rfl⟩ := hbs b List.mem_cons_self
    obtain ⟨hrestP, hrestB⟩ := ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    have hbP : c :: u ∈ validP₂ c := mem_validP₂_iff.2 (.inr rfl)
    refine ⟨validP₂_append hbP hrestP, ?_⟩
    rw [List.flatten_cons, blocks₂_append c hbP hrestP, blocks₂_single_block c u hu, hrestB]
    rfl

/-- Valid block-sequence language `P₃ c = 1 + (({c} · ⊤) ⊓ (⊤ · B))`. -/
def validP₃ {α : Type u} (c : α) : _root_.Language α :=
  {w : List α | w = [] ∨ (w.head? = some c ∧ ∃ b : α, b ≠ c ∧ w.getLast? = some b)}

/-- Membership characterization for `validP₃ c`. -/
theorem mem_validP₃_iff {α : Type u} {c : α} {w : List α} :
    w ∈ validP₃ c ↔ w = [] ∨ (w.head? = some c ∧ ∃ b : α, b ≠ c ∧ w.getLast? = some b) := by
  rfl

theorem isStarFree_validP₃ {α : Type u} [Finite α] (c : α) : IsStarFree (validP₃ c) := by
  have hEq : validP₃ c = (1 : _root_.Language α) +
      ((({[c]} : _root_.Language α) * ⊤) ⊓
        (⊤ * ⨆ b : {b : α // b ≠ c}, ({[b.1]} : _root_.Language α))) := by
    ext w
    rw [mem_validP₃_iff]
    change (w = [] ∨ (w.head? = some c ∧ ∃ b : α, b ≠ c ∧ w.getLast? = some b)) ↔
      w ∈ (1 : _root_.Language α) ∨
        (w ∈ ({[c]} : _root_.Language α) * ⊤ ∧
          w ∈ (⊤ : _root_.Language α) * ⨆ b : {b : α // b ≠ c}, ({[b.1]} : _root_.Language α))
    rw [Language.mem_one, Language.mem_mul, Language.mem_mul]
    constructor
    · rintro (rfl | ⟨hhead, b, hbc, hlast⟩)
      · exact .inl rfl
      · right
        constructor
        · cases w with
          | nil => simp at hhead
          | cons a rest =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            exact ⟨[c], rfl, rest, trivial, by simp [hhead]⟩
        · have hne : w ≠ [] := by
            intro hnil
            rw [hnil] at hlast
            simp at hlast
          have hlast' : w.getLast hne = b := by
            rw [List.getLast?_eq_some_getLast hne] at hlast
            exact Option.some.inj hlast
          refine ⟨w.dropLast, trivial, [b], ?_, ?_⟩
          · rw [Language.mem_iSup]
            exact ⟨⟨b, hbc⟩, rfl⟩
          · rw [← hlast']
            exact List.dropLast_append_getLast hne
    · rintro (rfl | ⟨⟨u, hu, v, _, huv⟩, ⟨p, _, q, hq, hpq⟩⟩)
      · exact .inl rfl
      · right
        have huc : u = [c] := hu
        rw [huc] at huv
        rw [Language.mem_iSup] at hq
        obtain ⟨⟨b, hbc⟩, hqb⟩ := hq
        have hqb' : q = [b] := hqb
        rw [hqb'] at hpq
        refine ⟨by rw [← huv]; simp, b, hbc, ?_⟩
        rw [← hpq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]
        rfl
  rw [hEq]
  exact IsStarFree.one.add
    (((IsStarFree.char c).mul IsStarFree.top).inf
      (IsStarFree.top.mul (IsStarFree.iSup fun b : {b : α // b ≠ c} => IsStarFree.char b.1)))

theorem validP₃_append {α : Type u} {c : α} {w₁ w₂ : List α}
    (h₁ : w₁ ∈ validP₃ c) (h₂ : w₂ ∈ validP₃ c) : w₁ ++ w₂ ∈ validP₃ c := by
  rcases mem_validP₃_iff.1 h₁ with rfl | ⟨h1h, b₁, hb₁, h1l⟩
  · simpa using h₂
  · rcases mem_validP₃_iff.1 h₂ with rfl | ⟨h2h, b₂, hb₂, h2l⟩
    · simpa using mem_validP₃_iff.2 (.inr ⟨h1h, b₁, hb₁, h1l⟩)
    · have hne1 : w₁ ≠ [] := by intro h; rw [h] at h1h; simp at h1h
      have hne2 : w₂ ≠ [] := by intro h; rw [h] at h2h; simp at h2h
      exact mem_validP₃_iff.2 (.inr ⟨by rw [List.head?_append_of_ne_nil _ hne1]; exact h1h,
        b₂, hb₂, by rw [List.getLast?_append_of_ne_nil _ hne2]; exact h2l⟩)

private theorem blocks₃_dec {α : Type u} [DecidableEq α] (c a : α) (rest : List α) :
    ((splitWhile (fun x => decide (x ≠ c))
        (splitWhile (fun x => decide (x = c)) (a :: rest)).2).2).length <
      (a :: rest).length := by
  have h1 := congrArg List.length
    (splitWhile_append_spec (fun x => decide (x = c)) (a :: rest))
  have h2 := congrArg List.length
    (splitWhile_append_spec (fun x => decide (x ≠ c))
      (splitWhile (fun x => decide (x = c)) (a :: rest)).2)
  rw [List.length_append] at h1 h2
  by_cases hac : a = c
  · have hpos : 0 < (splitWhile (fun x => decide (x = c)) (a :: rest)).1.length := by
      simp [splitWhile_cons, hac]
    omega
  · have hs1 : splitWhile (fun x => decide (x = c)) (a :: rest) = ([], a :: rest) := by
      simp [splitWhile_cons, hac]
    have hpos : 0 < (splitWhile (fun x => decide (x ≠ c))
        (splitWhile (fun x => decide (x = c)) (a :: rest)).2).1.length := by
      rw [hs1]
      simp [splitWhile_cons, hac]
    omega

/-- Block decomposition `blocks₃` splitting a word in `(c^+ · B^+)*` into maximal `c^+ · B^+`
blocks. -/
def blocks₃ {α : Type u} [DecidableEq α] (c : α) : List α → List (List α)
  | [] => []
  | a :: rest =>
    let s₁ := splitWhile (fun x => decide (x = c)) (a :: rest)
    let s₂ := splitWhile (fun x => decide (x ≠ c)) s₁.2
    (s₁.1 ++ s₂.1) :: blocks₃ c s₂.2
termination_by l => l.length
decreasing_by exact blocks₃_dec c a rest

theorem blocks₃_flatten {α : Type u} [DecidableEq α] (c : α) :
    ∀ w : List α, (blocks₃ c w).flatten = w
  | [] => by simp [blocks₃]
  | a :: rest => by
    rw [blocks₃, List.flatten_cons, List.append_assoc]
    set s₁ := splitWhile (fun x => decide (x = c)) (a :: rest)
    set s₂ := splitWhile (fun x => decide (x ≠ c)) s₁.2
    rw [blocks₃_flatten c s₂.2, splitWhile_append_spec (fun x => decide (x ≠ c)) s₁.2,
      splitWhile_append_spec (fun x => decide (x = c)) (a :: rest)]
termination_by w => w.length
decreasing_by exact blocks₃_dec c a rest

theorem blocks₃_mem_spec {α : Type u} [DecidableEq α] (c : α) :
    ∀ {w : List α}, w ∈ validP₃ c → ∀ b ∈ blocks₃ c w,
      ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ u ≠ [] ∧ (∀ x ∈ u, x ≠ c) ∧
        b = List.replicate j c ++ u
  | [], _, b, hb => by simp [blocks₃] at hb
  | a :: rest, hw, b, hb => by
    rcases mem_validP₃_iff.1 hw with hnil | ⟨hhead, blast, hblast, hlast⟩
    · exact absurd hnil (List.cons_ne_nil a rest)
    have hac : a = c := by simpa using hhead
    rw [blocks₃] at hb
    set s₁ := splitWhile (fun x => decide (x = c)) (a :: rest)
    set s₂ := splitWhile (fun x => decide (x ≠ c)) s₁.2
    have hs1_ne : s₁.1 ≠ [] := by
      simp [s₁, splitWhile_cons, hac]
    have hs1_all : ∀ x ∈ s₁.1, x = c := fun x hx => by
      simpa using splitWhile_fst_forall (fun x => decide (x = c)) (a :: rest) x hx
    have hs1_snd_ne : s₁.2 ≠ [] := by
      intro hnil
      have heq : s₁.1 = a :: rest := by
        have h := splitWhile_append_spec (fun x => decide (x = c)) (a :: rest)
        rw [hnil, List.append_nil] at h
        exact h
      have hmem : blast ∈ a :: rest := List.mem_of_getLast? hlast
      rw [← heq] at hmem
      exact hblast (hs1_all blast hmem)
    have hs2_fst_ne : s₂.1 ≠ [] := by
      cases hs12 : s₁.2 with
      | nil => exact absurd hs12 hs1_snd_ne
      | cons d ds =>
        have hd := splitWhile_snd_head (fun x => decide (x = c)) (a :: rest) hs12
        simp only [decide_eq_false_iff_not] at hd
        simp [s₂, hs12, splitWhile_cons, hd]
    have hs2_all : ∀ x ∈ s₂.1, x ≠ c := fun x hx => by
      simpa using splitWhile_fst_forall (fun x => decide (x ≠ c)) s₁.2 x hx
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · refine ⟨s₁.1.length, s₂.1, List.length_pos_of_ne_nil hs1_ne, hs2_fst_ne, hs2_all, ?_⟩
      rw [← eq_replicate_of_forall_eq hs1_all]
    · have hs2P : s₂.2 ∈ validP₃ c := by
        cases h2 : s₂.2 with
        | nil => exact mem_validP₃_iff.2 (.inl rfl)
        | cons d ds =>
          have hd := splitWhile_snd_head (fun x => decide (x ≠ c)) s₁.2 h2
          simp only [decide_eq_false_iff_not, not_not] at hd
          have hlast2 : (d :: ds).getLast? = some blast := by
            have htot : (s₁.1 ++ s₂.1) ++ s₂.2 = a :: rest := by
              rw [List.append_assoc, splitWhile_append_spec (fun x => decide (x ≠ c)) s₁.2,
                splitWhile_append_spec (fun x => decide (x = c)) (a :: rest)]
            rw [← htot, List.getLast?_append_of_ne_nil _ (by rw [h2]; exact List.cons_ne_nil d ds),
              h2] at hlast
            exact hlast
          exact mem_validP₃_iff.2 (.inr ⟨by simp [hd], blast, hblast, hlast2⟩)
      exact blocks₃_mem_spec c hs2P b hmem
termination_by w => w.length
decreasing_by exact blocks₃_dec c a rest

theorem blocks₃_append {α : Type u} [DecidableEq α] (c : α) :
    ∀ {w₁ w₂ : List α}, w₁ ∈ validP₃ c → w₂ ∈ validP₃ c →
      blocks₃ c (w₁ ++ w₂) = blocks₃ c w₁ ++ blocks₃ c w₂
  | [], w₂, _, _ => by simp [blocks₃]
  | a :: rest, w₂, h₁, h₂ => by
    rcases mem_validP₃_iff.1 h₁ with hnil | ⟨hhead, blast, hblast, hlast⟩
    · exact absurd hnil (List.cons_ne_nil a rest)
    set pEq : α → Bool := fun x => decide (x = c)
    set pNe : α → Bool := fun x => decide (x ≠ c)
    set s₁ := splitWhile pEq (a :: rest)
    set s₂ := splitWhile pNe s₁.2
    have hs1_snd_ne : s₁.2 ≠ [] := by
      intro hnil
      have heq : s₁.1 = a :: rest := by
        have h := splitWhile_append_spec pEq (a :: rest)
        rw [hnil, List.append_nil] at h
        exact h
      have hmem : blast ∈ a :: rest := List.mem_of_getLast? hlast
      rw [← heq] at hmem
      have hxc := splitWhile_fst_forall pEq (a :: rest) blast hmem
      simp only [pEq, decide_eq_true_eq] at hxc
      exact hblast hxc
    have hsp1 : splitWhile pEq ((a :: rest) ++ w₂) = (s₁.1, s₁.2 ++ w₂) :=
      splitWhile_append_of_snd_ne_nil pEq (a :: rest) w₂ hs1_snd_ne
    rw [List.cons_append, blocks₃, blocks₃]
    change ((splitWhile pEq ((a :: rest) ++ w₂)).1 ++
        (splitWhile pNe (splitWhile pEq ((a :: rest) ++ w₂)).2).1) ::
        blocks₃ c (splitWhile pNe (splitWhile pEq ((a :: rest) ++ w₂)).2).2 =
      ((s₁.1 ++ s₂.1) :: blocks₃ c s₂.2) ++ blocks₃ c w₂
    rw [hsp1]
    by_cases hs2nil : s₂.2 = []
    · have hsp2 : splitWhile pNe (s₁.2 ++ w₂) = (s₁.2, w₂) := by
        refine splitWhile_append_of_snd_eq_nil_of_head_false pNe s₁.2 w₂ hs2nil ?_
        intro d ds hw₂
        rcases mem_validP₃_iff.1 h₂ with hnil2 | ⟨hhead2, _, _, _⟩
        · rw [hw₂] at hnil2; exact absurd hnil2 (List.cons_ne_nil d ds)
        · rw [hw₂] at hhead2
          simp only [List.head?_cons, Option.some.injEq] at hhead2
          simp [pNe, hhead2]
      have hs2fst : s₂.1 = s₁.2 := by
        have h := splitWhile_append_spec pNe s₁.2
        rw [hs2nil, List.append_nil] at h
        exact h
      rw [hsp2, hs2nil, hs2fst, blocks₃]
      simp
    · have hsp2 : splitWhile pNe (s₁.2 ++ w₂) = (s₂.1, s₂.2 ++ w₂) :=
        splitWhile_append_of_snd_ne_nil pNe s₁.2 w₂ hs2nil
      have hs2P : s₂.2 ∈ validP₃ c := by
        cases h2c : s₂.2 with
        | nil => exact absurd h2c hs2nil
        | cons d ds =>
          have hd := splitWhile_snd_head pNe s₁.2 h2c
          simp only [pNe, decide_eq_false_iff_not, not_not] at hd
          have hlast2 : (d :: ds).getLast? = some blast := by
            have htot : (s₁.1 ++ s₂.1) ++ s₂.2 = a :: rest := by
              rw [List.append_assoc, splitWhile_append_spec pNe s₁.2,
                splitWhile_append_spec pEq (a :: rest)]
            rw [← htot, List.getLast?_append_of_ne_nil _ hs2nil, h2c] at hlast
            exact hlast
          exact mem_validP₃_iff.2 (.inr ⟨by simp [hd], blast, hblast, hlast2⟩)
      rw [hsp2]
      simp only [List.cons_append]
      congr 1
      exact blocks₃_append c hs2P h₂
termination_by w₁ => w₁.length
decreasing_by exact blocks₃_dec c a rest

theorem blocks₃_single_block {α : Type u} [DecidableEq α] (c : α) {j : ℕ} {u : List α}
    (hj : 1 ≤ j) (hu : ∀ x ∈ u, x ≠ c) :
    blocks₃ c (List.replicate j c ++ u) = [List.replicate j c ++ u] := by
  cases j with
  | zero => exact absurd hj (by omega)
  | succ j =>
    set pEq : α → Bool := fun x => decide (x = c)
    set pNe : α → Bool := fun x => decide (x ≠ c)
    have hsp1 : splitWhile pEq (List.replicate (j + 1) c ++ u) = (List.replicate (j + 1) c, u) := by
      refine splitWhile_append_of_snd_eq_nil_of_head_false pEq (List.replicate (j + 1) c) u ?_ ?_
      · rw [splitWhile_eq_self_nil pEq (List.replicate (j + 1) c)
          fun x hx => by simp [pEq, List.eq_of_mem_replicate hx]]
      · intro a rest hua
        have ha : a ∈ u := hua ▸ List.mem_cons_self
        simp [pEq, hu a ha]
    have hsp2 : splitWhile pNe u = (u, []) :=
      splitWhile_eq_self_nil pNe u fun x hx => by simpa [pNe] using hu x hx
    rw [List.replicate_succ, List.cons_append, blocks₃]
    change ((splitWhile pEq (List.replicate (j + 1) c ++ u)).1 ++
        (splitWhile pNe (splitWhile pEq (List.replicate (j + 1) c ++ u)).2).1) ::
        blocks₃ c (splitWhile pNe (splitWhile pEq (List.replicate (j + 1) c ++ u)).2).2 =
      [c :: (List.replicate j c ++ u)]
    rw [hsp1, hsp2, blocks₃, List.replicate_succ, List.cons_append]

theorem blocks₃_flatten_eq {α : Type u} [DecidableEq α] (c : α) (bs : List (List α))
    (hbs : ∀ b ∈ bs, ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ u ≠ [] ∧ (∀ x ∈ u, x ≠ c) ∧
      b = List.replicate j c ++ u) :
    bs.flatten ∈ validP₃ c ∧ blocks₃ c bs.flatten = bs := by
  induction bs with
  | nil => exact ⟨mem_validP₃_iff.2 (.inl rfl), by simp [blocks₃]⟩
  | cons b rest ih =>
    obtain ⟨j, u, hj, hu_ne, hu, rfl⟩ := hbs b List.mem_cons_self
    obtain ⟨hrestP, hrestB⟩ := ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    have hbP : List.replicate j c ++ u ∈ validP₃ c := by
      cases j with
      | zero => exact absurd hj (by omega)
      | succ j =>
        refine mem_validP₃_iff.2 (.inr ⟨by simp [List.replicate_succ], u.getLast hu_ne,
          hu _ (List.getLast_mem hu_ne), ?_⟩)
        rw [List.getLast?_append_of_ne_nil _ hu_ne, List.getLast?_eq_some_getLast hu_ne]
    refine ⟨validP₃_append hbP hrestP, ?_⟩
    rw [List.flatten_cons, blocks₃_append c hbP hrestP, blocks₃_single_block c hj hu, hrestB]
    rfl

/-- Star-freeness of `{c^j | j ≥ 0 ∧ a^j = z}` and `{c^j | j ≥ 1 ∧ a^j = z}` for an aperiodic
element `a` (`a ^ ω = a ^ (ω + 1)`). -/
theorem isStarFree_replicate_fiber {α : Type u} [Finite α] {M : Type u} [Monoid M]
    (c : α) (a : M) {ω : ℕ} (hω : a ^ ω = a ^ (ω + 1)) (z : M) :
    IsStarFree ({v : List α | (∀ x ∈ v, x = c) ∧ a ^ v.length = z} : _root_.Language α) ∧
      IsStarFree
        ({v : List α | v ≠ [] ∧ (∀ x ∈ v, x = c) ∧ a ^ v.length = z} : _root_.Language α) := by
  classical
  let cStar : _root_.Language α := {v : List α | ∀ x ∈ v, x = c}
  have hcStar : IsStarFree cStar := isStarFree_setOf_forall_mem {c}
  have h1 : IsStarFree
      ({v : List α | (∀ x ∈ v, x = c) ∧ a ^ v.length = z} : _root_.Language α) := by
    let tailLang : _root_.Language α :=
      if a ^ ω = z then ({List.replicate ω c} : _root_.Language α) * cStar
      else (0 : _root_.Language α)
    have hEq : ({v : List α | (∀ x ∈ v, x = c) ∧ a ^ v.length = z} : _root_.Language α) =
        (⨆ j : {j : Fin ω // a ^ j.1 = z}, ({List.replicate j.1.1 c} : _root_.Language α)) +
          tailLang := by
      ext v
      change ((∀ x ∈ v, x = c) ∧ a ^ v.length = z) ↔
        v ∈ (⨆ j : {j : Fin ω // a ^ j.1 = z}, ({List.replicate j.1.1 c} : _root_.Language α)) ∨
          v ∈ tailLang
      rw [Language.mem_iSup]
      constructor
      · rintro ⟨hvall, hpow⟩
        by_cases hlt : v.length < ω
        · left
          refine ⟨⟨⟨v.length, hlt⟩, hpow⟩, ?_⟩
          exact eq_replicate_of_forall_eq hvall
        · right
          have hge : ω ≤ v.length := by omega
          have hz : a ^ ω = z := (pow_eq_of_pow_eq_succ hω hge).symm.trans hpow
          simp only [tailLang, ite_eq_left hz]
          refine Language.mem_mul.2 ⟨List.replicate ω c, rfl, List.replicate (v.length - ω) c,
            fun x hx => List.eq_of_mem_replicate hx, ?_⟩
          rw [← List.replicate_add, Nat.add_sub_cancel' hge]
          exact (eq_replicate_of_forall_eq hvall).symm
      · rintro (⟨⟨⟨j, hj⟩, hpow⟩, hv⟩ | htail)
        · have hv' : v = List.replicate j c := hv
          subst hv'
          exact ⟨fun x hx => List.eq_of_mem_replicate hx, by simpa using hpow⟩
        · by_cases hz : a ^ ω = z
          · simp only [tailLang, ite_eq_left hz] at htail
            obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.1 htail
            have hp' : p = List.replicate ω c := hp
            subst hp'
            have hall : ∀ x ∈ List.replicate ω c ++ q, x = c := by
              intro x hx
              rcases List.mem_append.1 hx with hx1 | hx2
              · exact List.eq_of_mem_replicate hx1
              · exact hq x hx2
            have hge : ω ≤ (List.replicate ω c ++ q).length := by simp
            exact ⟨hall, (pow_eq_of_pow_eq_succ hω hge).trans hz⟩
          · simp only [tailLang, ite_eq_right hz] at htail
            exact absurd htail (Language.notMem_zero v)
    rw [hEq]
    refine (IsStarFree.iSup fun j : {j : Fin ω // a ^ j.1 = z} => IsStarFree.singleton _).add ?_
    by_cases hz : a ^ ω = z
    · simp only [tailLang, ite_eq_left hz]
      exact (IsStarFree.singleton _).mul hcStar
    · simp only [tailLang, ite_eq_right hz]
      exact IsStarFree.zero
  have h2 : IsStarFree
      ({v : List α | v ≠ [] ∧ (∀ x ∈ v, x = c) ∧ a ^ v.length = z} : _root_.Language α) := by
    have hEq :
        ({v : List α | v ≠ [] ∧ (∀ x ∈ v, x = c) ∧ a ^ v.length = z} : _root_.Language α) =
        ({v : List α | (∀ x ∈ v, x = c) ∧ a ^ v.length = z} : _root_.Language α) ⊓
          (1 : _root_.Language α)ᶜ := by
      ext v
      change (v ≠ [] ∧ (∀ x ∈ v, x = c) ∧ a ^ v.length = z) ↔
        ((∀ x ∈ v, x = c) ∧ a ^ v.length = z) ∧ v ∉ (1 : _root_.Language α)
      rw [Language.mem_one]
      tauto
    rw [hEq]
    exact h1.inf IsStarFree.one.compl
  exact ⟨h1, h2⟩

end Papers.arxiv_2604_27024
