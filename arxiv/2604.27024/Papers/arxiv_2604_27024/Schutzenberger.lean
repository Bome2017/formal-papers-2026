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

public import Papers.arxiv_2604_27024.StarFreeBlocks
public import Cslib.Computability.Languages.SyntacticMonoid
public import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# Aperiodic Monoids and the Schützenberger–McNaughton–Papert Theorem

This module formalizes Section 2.2 of Madina Bazarova and Faruk Alpay, *Finite-Horizon First-Order
Rank Profiles of Regular Languages* (`arXiv:2604.27024`), including an unconditional proof of
Schützenberger's theorem under standard Lean axioms.

Combining Schützenberger's theorem (every language recognized by a finite aperiodic monoid over a
finite alphabet is star-free) with McNaughton–Papert
(`Cslib.Logic.WordMSO.foDefinable_iff_isStarFree`) and the block-power congruence
(`Papers.arxiv_2604_27024.foEquiv_context_wordPow_of_two_pow_le`) yields the full equivalence
`FODefinable L ↔ IsStarFree L ↔ IsAperiodic L.SyntacticMonoid` for regular languages `L` over a
finite alphabet.

## Main definitions

* `Papers.arxiv_2604_27024.IsAperiodic`: aperiodicity of a monoid (`∃ ω ≥ 1, ∀ m, m^ω = m^(ω+1)`).

## Main results

* `Papers.arxiv_2604_27024.isAperiodic_iff_forall_exists_pow_eq_succ`: pointwise power
  stabilization characterization for finite monoids.
* `Papers.arxiv_2604_27024.isAperiodic_iff_subgroups_trivial`: equivalence with triviality of
  all subgroups of a finite monoid (Section 2.2).
* `Papers.arxiv_2604_27024.isStarFree_preimage_of_isAperiodic`: Schützenberger's theorem.
* `Papers.arxiv_2604_27024.foDefinable_iff_isAperiodic_syntacticMonoid` and
  `Papers.arxiv_2604_27024.isStarFree_iff_isAperiodic_syntacticMonoid`: the
  Schützenberger–McNaughton–Papert theorem (Section 2.2).
-/

public section

open Cslib.Logic Cslib.Language

namespace Papers.arxiv_2604_27024

universe u v

section AperiodicMonoids

/-- A monoid `M` is aperiodic if there exists `ω ≥ 1` such that `m ^ ω = m ^ (ω + 1)` for all
`m : M` (Section 2.2). -/
def IsAperiodic (M : Type u) [Monoid M] : Prop :=
  ∃ ω : ℕ, 1 ≤ ω ∧ ∀ m : M, m ^ ω = m ^ (ω + 1)

/-- Semantic characterization of `IsAperiodic` (Section 2.2). -/
theorem isAperiodic_iff (M : Type u) [Monoid M] :
    IsAperiodic M ↔ ∃ ω : ℕ, 1 ≤ ω ∧ ∀ m : M, m ^ ω = m ^ (ω + 1) := by
  rfl

/-- For a finite monoid, uniform aperiodicity is equivalent to pointwise power stabilization. -/
theorem isAperiodic_iff_forall_exists_pow_eq_succ {M : Type u} [Monoid M] [Finite M] :
    IsAperiodic M ↔ ∀ m : M, ∃ k : ℕ, m ^ k = m ^ (k + 1) := by
  constructor
  · rintro ⟨ω, _, hω⟩ m
    exact ⟨ω, hω m⟩
  · intro h
    classical
    choose k hk using h
    let : Fintype M := Fintype.ofFinite M
    let ω := max 1 (Finset.univ.sup k)
    refine ⟨ω, le_max_left _ _, fun m => ?_⟩
    have hkm : k m ≤ ω := (Finset.le_sup (Finset.mem_univ m)).trans (le_max_right _ _)
    have h1 := pow_eq_of_pow_eq_succ (hk m) hkm
    have h2 := pow_eq_of_pow_eq_succ (hk m) (hkm.trans (Nat.le_succ ω))
    exact h1.trans h2.symm

/-- Every submonoid of an aperiodic monoid is aperiodic. -/
theorem IsAperiodic.submonoid {M : Type u} [Monoid M] (hM : IsAperiodic M) (N : Submonoid M) :
    IsAperiodic N := by
  obtain ⟨ω, hω1, hω⟩ := hM
  refine ⟨ω, hω1, fun m => Subtype.ext ?_⟩
  simpa using hω m.1

/-- Transport of aperiodicity along a monoid equivalence. -/
theorem IsAperiodic.of_mulEquiv {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (e : M ≃* N) (hM : IsAperiodic M) : IsAperiodic N := by
  obtain ⟨ω, hω1, hω⟩ := hM
  refine ⟨ω, hω1, fun n => ?_⟩
  have h := congrArg e (hω (e.symm n))
  simpa [map_pow] using h

/-- In a finite aperiodic monoid, the identity has no nontrivial factorizations:
`u * v = 1 → u = 1 ∧ v = 1`. -/
theorem eq_one_of_mul_eq_one {M : Type u} [Monoid M] [Finite M] (hM : IsAperiodic M)
    {u v : M} (huv : u * v = 1) : u = 1 ∧ v = 1 := by
  have hsurj : Function.Surjective (fun x : M => u * x) :=
    fun y => ⟨v * y, by dsimp only; rw [← mul_assoc, huv, one_mul]⟩
  have hinj : Function.Injective (fun x : M => u * x) :=
    Finite.injective_iff_surjective.2 hsurj
  have hvu : v * u = 1 := hinj (by dsimp only; rw [← mul_assoc, huv, one_mul, mul_one])
  have hpow : ∀ k : ℕ, v ^ k * u ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        v ^ (k + 1) * u ^ (k + 1) = v ^ k * (v * u) * u ^ k := by
          rw [pow_succ, pow_succ']
          simp only [mul_assoc]
        _ = v ^ k * u ^ k := by rw [hvu, mul_one]
        _ = 1 := ih
  obtain ⟨ω, _, hω⟩ := hM
  have hu : u = 1 := by
    calc
      u = 1 * u := (one_mul u).symm
      _ = (v ^ ω * u ^ ω) * u := by rw [hpow ω]
      _ = v ^ ω * u ^ (ω + 1) := by rw [mul_assoc, ← pow_succ]
      _ = v ^ ω * u ^ ω := by rw [← hω u]
      _ = 1 := hpow ω
  have hv : v = 1 := by
    rw [hu, one_mul] at huv
    exact huv
  exact ⟨hu, hv⟩

/-- Section 2.2: a finite monoid `M` is aperiodic if and only if every subgroup of `M`
(elements invertible around an idempotent `e`) is trivial. -/
theorem isAperiodic_iff_subgroups_trivial {M : Type u} [Monoid M] [Finite M] :
    IsAperiodic M ↔
      ∀ e g h : M, e * e = e → e * g = g → g * e = g → e * h = h → h * e = h →
        g * h = e → h * g = e → g = e := by
  constructor
  · rintro ⟨ω, hω1, hω⟩ e g h he heg hge heh hhe hgh hhg
    have hg_pow_e : ∀ k : ℕ, 1 ≤ k → e * g ^ k = g ^ k := by
      intro k hk
      cases k with
      | zero => exact absurd hk (by omega)
      | succ k => rw [pow_succ', ← mul_assoc, heg]
    have hpow : ∀ k : ℕ, 1 ≤ k → h ^ k * g ^ k = e := by
      intro k hk
      induction k with
      | zero => exact absurd hk (by omega)
      | succ k ih =>
        cases k with
        | zero => simpa using hhg
        | succ k =>
          calc
            h ^ (k + 2) * g ^ (k + 2) = h ^ (k + 1) * (h * g) * g ^ (k + 1) := by
              rw [pow_succ h (k + 1), pow_succ' g (k + 1)]
              simp only [mul_assoc]
            _ = h ^ (k + 1) * (e * g ^ (k + 1)) := by rw [hhg, mul_assoc]
            _ = h ^ (k + 1) * g ^ (k + 1) := by rw [hg_pow_e (k + 1) (Nat.succ_pos k)]
            _ = e := ih (Nat.succ_pos k)
    calc
      g = e * g := heg.symm
      _ = (h ^ ω * g ^ ω) * g := by rw [hpow ω hω1]
      _ = h ^ ω * g ^ (ω + 1) := by rw [mul_assoc, ← pow_succ]
      _ = h ^ ω * g ^ ω := by rw [← hω g]
      _ = e := hpow ω hω1
  · intro htriv
    rw [isAperiodic_iff_forall_exists_pow_eq_succ]
    intro a
    by_contra hno
    push Not at hno
    obtain ⟨h₁, h₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
    wlog hlt : h₁ < h₂ generalizing h₁ h₂
    · exact this h₂ h₁ hne.symm heq.symm (by omega)
    set p := h₂ - h₁
    have hp1 : 1 ≤ p := by omega
    have hper : a ^ (h₁ + p) = a ^ h₁ := by
      have : h₁ + p = h₂ := by omega
      rw [this, heq.symm]
    have hper_ge : ∀ k : ℕ, h₁ ≤ k → a ^ (k + p) = a ^ k := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      calc
        a ^ (h₁ + d + p) = a ^ (h₁ + p) * a ^ d := by
          rw [show h₁ + d + p = h₁ + p + d by omega, pow_add]
        _ = a ^ h₁ * a ^ d := by rw [hper]
        _ = a ^ (h₁ + d) := (pow_add a h₁ d).symm
    have hper_mul : ∀ k t : ℕ, h₁ ≤ k → a ^ (k + t * p) = a ^ k := by
      intro k t hk
      induction t with
      | zero => simp
      | succ t ih =>
        calc
          a ^ (k + (t + 1) * p) = a ^ ((k + t * p) + p) := by
            congr 1; rw [Nat.succ_mul]; omega
          _ = a ^ (k + t * p) := hper_ge (k + t * p) (hk.trans (Nat.le_add_right k _))
          _ = a ^ k := ih
    have hp2 : 2 ≤ p := by
      by_contra hlt2
      have hp_eq : p = 1 := by omega
      rw [hp_eq] at hper
      exact hno h₁ hper.symm
    set m := h₁ + 1
    have hmp : h₁ ≤ m * p := by
      have : m ≤ m * p := Nat.le_mul_of_pos_right m (by omega)
      omega
    have hmp_succ : (m + 1) * p = m * p + p := Nat.succ_mul m p
    set e := a ^ (m * p)
    set g := a ^ (m * p + 1)
    set inv := a ^ (m * p + (p - 1))
    have hee : e * e = e := by
      dsimp only [e]
      rw [← pow_add]
      exact hper_mul (m * p) m hmp
    have heg : e * g = g := by
      dsimp only [e, g]
      rw [← pow_add, show m * p + (m * p + 1) = (m * p + 1) + m * p by omega]
      exact hper_mul (m * p + 1) m (by omega)
    have hge : g * e = g := by
      dsimp only [e, g]
      rw [← pow_add]
      exact hper_mul (m * p + 1) m (by omega)
    have heinv : e * inv = inv := by
      dsimp only [e, inv]
      rw [← pow_add, show m * p + (m * p + (p - 1)) = (m * p + (p - 1)) + m * p by omega]
      exact hper_mul (m * p + (p - 1)) m (by omega)
    have hinve : inv * e = inv := by
      dsimp only [e, inv]
      rw [← pow_add]
      exact hper_mul (m * p + (p - 1)) m (by omega)
    have hginv : g * inv = e := by
      dsimp only [e, g, inv]
      rw [← pow_add, show (m * p + 1) + (m * p + (p - 1)) = m * p + (m + 1) * p by omega]
      exact hper_mul (m * p) (m + 1) hmp
    have hinvg : inv * g = e := by
      dsimp only [e, g, inv]
      rw [← pow_add, show (m * p + (p - 1)) + (m * p + 1) = m * p + (m + 1) * p by omega]
      exact hper_mul (m * p) (m + 1) hmp
    have hgeq := htriv e g inv hee heg hge heinv hinve hginv hinvg
    exact hno (m * p) hgeq.symm

end AperiodicMonoids

section SchutzenbergerProof

/-- Functorial action on `StarFreeExpression` along a bijection (used for universe lifting). -/
private def mapStarFreeExpr {α : Type u} {β : Type v} (f : α → β) :
    StarFreeExpression α → StarFreeExpression β
  | .zero => .zero
  | .char a => .char (f a)
  | .plus e₁ e₂ => .plus (mapStarFreeExpr f e₁) (mapStarFreeExpr f e₂)
  | .compl e₁ => .compl (mapStarFreeExpr f e₁)
  | .comp e₁ e₂ => .comp (mapStarFreeExpr f e₁) (mapStarFreeExpr f e₂)

private theorem natCard_subtype_lt {α : Type u} [Finite α] (p : α → Prop) {x : α} (hx : ¬ p x) :
    Nat.card {a : α // p a} < Nat.card α := by
  classical
  let : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩)
  have hmem : x ∈ Finset.univ.filter p := h.symm ▸ Finset.mem_univ x
  exact hx (Finset.mem_filter.1 hmem).2

private theorem mem_matches'_mapStarFreeExpr {α : Type u} {β : Type v} (e : α ≃ β) :
    ∀ (r : StarFreeExpression α) (w : List β),
      w ∈ (mapStarFreeExpr e r).matches' ↔ w.map e.symm ∈ r.matches'
  | .zero, w => by
    simp only [mapStarFreeExpr, StarFreeExpression.matches'_zero]
    exact iff_of_false (Language.notMem_zero w) (Language.notMem_zero _)
  | .char a, w => by
    simp only [mapStarFreeExpr, StarFreeExpression.matches'_char]
    change w = [e a] ↔ w.map e.symm = [a]
    cases w with
    | nil => simp
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        exact ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩
      | cons _ _ => simp
  | .plus r₁ r₂, w => by
    simp only [mapStarFreeExpr, StarFreeExpression.matches'_plus, Language.mem_add,
      mem_matches'_mapStarFreeExpr e r₁, mem_matches'_mapStarFreeExpr e r₂]
  | .compl r₁, w => by
    simp only [mapStarFreeExpr, StarFreeExpression.matches'_compl]
    change w ∉ (mapStarFreeExpr e r₁).matches' ↔ w.map e.symm ∉ r₁.matches'
    rw [mem_matches'_mapStarFreeExpr e r₁ w]
  | .comp r₁ r₂, w => by
    simp only [mapStarFreeExpr, StarFreeExpression.matches'_comp, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨u.map e.symm, (mem_matches'_mapStarFreeExpr e r₁ u).1 hu,
        v.map e.symm, (mem_matches'_mapStarFreeExpr e r₂ v).1 hv, by simp⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      have hup : u.map e ++ v.map e = w := by
        have := congrArg (List.map e) huv
        simpa [List.map_append, List.map_map, Function.comp_def] using this
      have hu' : (u.map e).map e.symm = u := by simp [List.map_map, Function.comp_def]
      have hv' : (v.map e).map e.symm = v := by simp [List.map_map, Function.comp_def]
      exact ⟨u.map e, (mem_matches'_mapStarFreeExpr e r₁ (u.map e)).2 (by rwa [hu']),
        v.map e, (mem_matches'_mapStarFreeExpr e r₂ (v.map e)).2 (by rwa [hv']), hup⟩

/-- Main induction for Schützenberger's theorem (same-universe version): for any finite aperiodic
monoid `M`, finite alphabet `α`, homomorphism `φ : FreeMonoid α →* M`, and `m : M`, the fiber
`(φ ∘ ofList) ⁻¹' {m}` is star-free. -/
private theorem isStarFree_preimage_sameUniv :
    ∀ (cardM : ℕ) {M : Type u} [Monoid M] [Finite M], Nat.card M = cardM → IsAperiodic M →
      ∀ (cardA : ℕ) {α : Type u} [Finite α], Nat.card α = cardA →
        ∀ (φ : FreeMonoid α →* M) (m : M), IsStarFree ((φ ∘ FreeMonoid.ofList) ⁻¹' {m}) := by
  intro cardM
  induction cardM using Nat.strong_induction_on with
  | ind cardM ihM =>
    intro M _ _ hcardM hAper cardA
    induction cardA using Nat.strong_induction_on with
    | ind cardA ihA =>
      intro α _ hcardA φ m
      classical
      by_cases hEmpty : IsEmpty α
      · -- Base case: empty alphabet `α`, so every word is `[]`.
        by_cases hm : m = 1
        · subst hm
          have hEq : (φ ∘ FreeMonoid.ofList) ⁻¹' {1} = (1 : _root_.Language α) := by
            ext w
            cases w with
            | nil =>
              change φ (FreeMonoid.ofList []) = 1 ↔ [] ∈ (1 : _root_.Language α)
              rw [Language.mem_one]
              simp
            | cons a _ => exact hEmpty.elim a
          rw [hEq]
          exact IsStarFree.one
        · have hEq : (φ ∘ FreeMonoid.ofList) ⁻¹' {m} = (0 : _root_.Language α) := by
            ext w
            cases w with
            | nil =>
              change φ (FreeMonoid.ofList []) = m ↔ [] ∈ (0 : _root_.Language α)
              exact iff_of_false (by simpa using Ne.symm hm) (Language.notMem_zero [])
            | cons a _ => exact hEmpty.elim a
          rw [hEq]
          exact IsStarFree.zero
      · rw [not_isEmpty_iff] at hEmpty
        -- Helper: inner induction on `B = {b : α // b ≠ c}` for any `c : α`.
        have hSubA : ∀ (c : α) (x : M),
            IsStarFree
              (((φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α))) ∘
                FreeMonoid.ofList) ⁻¹' {x}) := by
          intro c x
          let B := {b : α // b ≠ c}
          have hltB : Nat.card B < cardA := by
            rw [← hcardA]
            exact natCard_subtype_lt (fun b : α => b ≠ c) (not_not.2 rfl)
          exact ihA (Nat.card B) hltB rfl _ x
        have hSubALift : ∀ (c : α) (x : M),
            IsStarFree ({u : List α | (∀ b ∈ u, b ≠ c) ∧ φ (FreeMonoid.ofList u) = x} :
              _root_.Language α) := by
          intro c x
          have hEq : ({u : List α | (∀ b ∈ u, b ≠ c) ∧ φ (FreeMonoid.ofList u) = x} :
              _root_.Language α) =
              _root_.Language.map (Subtype.val : {b : α // b ≠ c} → α)
                (((φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α))) ∘
                  FreeMonoid.ofList) ⁻¹' {x}) := by
            ext u
            change ((∀ b ∈ u, b ≠ c) ∧ φ (FreeMonoid.ofList u) = x) ↔
              ∃ u' : List {b : α // b ≠ c},
                φ (FreeMonoid.map Subtype.val (FreeMonoid.ofList u')) = x ∧
                  u'.map Subtype.val = u
            constructor
            · rintro ⟨hu, hφu⟩
              let u' : List {b : α // b ≠ c} := u.attach.map fun b => ⟨b.1, hu b.1 b.2⟩
              have hu' : u'.map Subtype.val = u := by
                simp [u', List.map_map, Function.comp_def]
              exact ⟨u', by rw [freeMonoid_map_ofList, hu']; exact hφu, hu'⟩
            · rintro ⟨u', hφu', rfl⟩
              rw [freeMonoid_map_ofList] at hφu'
              refine ⟨fun b hb => ?_, hφu'⟩
              obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
              exact y.2
          rw [hEq]
          exact isStarFree_map_subtype (hSubA c x)
        -- Case 1: some letter `c : α` maps to `1`.
        by_cases hOne : ∃ c : α, φ (FreeMonoid.of c) = 1
        · obtain ⟨c, hc1⟩ := hOne
          have hφ_erase : ∀ w : List α,
              φ (FreeMonoid.ofList w) =
                (φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α)))
                  (FreeMonoid.ofList (eraseChar c w)) := by
            intro w
            induction w with
            | nil => simp [eraseChar_nil]
            | cons b rest ih =>
              simp only [eraseChar_cons, FreeMonoid.ofList_cons, map_mul]
              split_ifs with hbc
              · rw [hbc, hc1, one_mul, ih]
              · simp [ih]
          have hEq : (φ ∘ FreeMonoid.ofList) ⁻¹' {m} =
              ({w : List α | eraseChar c w ∈
                (((φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α))) ∘
                  FreeMonoid.ofList) ⁻¹' {m})} : _root_.Language α) := by
            ext w
            change φ (FreeMonoid.ofList w) = m ↔
              (φ.comp (FreeMonoid.map Subtype.val)) (FreeMonoid.ofList (eraseChar c w)) = m
            rw [hφ_erase w]
          rw [hEq]
          exact isStarFree_preimage_eraseChar c (hSubA c m)
        · -- Case 2 / Case 3: no letter maps to `1`.
          push Not at hOne
          have hne1_nonempty : ∀ w : List α, w ≠ [] → φ (FreeMonoid.ofList w) ≠ 1 := by
            intro w hw
            cases w with
            | nil => exact absurd rfl hw
            | cons b rest =>
              intro h1
              rw [FreeMonoid.ofList_cons, map_mul] at h1
              exact hOne b (eq_one_of_mul_eq_one hAper h1).1
          obtain ⟨c⟩ := hEmpty
          set a := φ (FreeMonoid.of c)
          have ha1 : a ≠ 1 := hOne c
          -- Split on whether `a * M = M \ {1}`.
          by_cases hRight : ∀ x : M, x ≠ 1 → ∃ y : M, a * y = x
          · -- Case 3: `a * M = M \ {1}`. Split on whether `a ∈ a ^ 2 * M`.
            by_cases hIdem : ∃ y : M, a * a * y = a
            · -- Subcase 3a: `a` is an idempotent left identity on `M \ {1}`.
              obtain ⟨y, hy⟩ := hIdem
              have hpow_y : ∀ j : ℕ, a = a ^ (j + 1) * y ^ j := by
                intro j
                induction j with
                | zero => simp
                | succ j ih =>
                  calc
                    a = a ^ (j + 1) * y ^ j := ih
                    _ = a ^ j * a * y ^ j := by rw [pow_succ]
                    _ = a ^ j * (a * a * y) * y ^ j := by rw [hy]
                    _ = a ^ (j + 2) * y ^ (j + 1) := by
                      rw [show j + 2 = (j + 1) + 1 by rfl, pow_succ a (j + 1), pow_succ a j,
                        pow_succ' y j]
                      simp only [mul_assoc]
              obtain ⟨ω, _, hω⟩ := hAper
              have ha2 : a * a = a := by
                have h1 := hpow_y ω
                have h2 : a ^ (ω + 2) = a ^ (ω + 1) := by
                  calc
                    a ^ (ω + 2) = a ^ (ω + 1) * a := pow_succ a (ω + 1)
                    _ = a ^ ω * a := by rw [← hω a]
                    _ = a ^ (ω + 1) := (pow_succ a ω).symm
                calc
                  a * a = a * (a ^ (ω + 1) * y ^ ω) := by nth_rw 2 [h1]
                  _ = a ^ (ω + 2) * y ^ ω := by rw [← mul_assoc, ← pow_succ']
                  _ = a ^ (ω + 1) * y ^ ω := by rw [h2]
                  _ = a := h1.symm
              have ha_left : ∀ x : M, x ≠ 1 → a * x = x := by
                intro x hx
                obtain ⟨z, rfl⟩ := hRight x hx
                rw [← mul_assoc, ha2]
              have hφ_lastc : ∀ p q : List α,
                  φ (FreeMonoid.ofList (p ++ [c] ++ q)) =
                    (φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α)))
                      (FreeMonoid.ofList (eraseChar c p)) * a * φ (FreeMonoid.ofList q) := by
                intro p q
                induction p with
                | nil => simp [eraseChar_nil, a]
                | cons b rest ih =>
                  simp only [List.cons_append, FreeMonoid.ofList_cons, map_mul, eraseChar_cons]
                  split_ifs with hbc
                  · rw [hbc]
                    have hrest_ne1 : φ (FreeMonoid.ofList (rest ++ [c] ++ q)) ≠ 1 :=
                      hne1_nonempty _ (by simp)
                    have hstep := ha_left _ hrest_ne1
                    simpa only [a, List.append_assoc] using hstep.trans ih
                  · calc
                      φ (FreeMonoid.of b) * φ (FreeMonoid.ofList (rest ++ [c] ++ q))
                        = φ (FreeMonoid.of b) *
                            ((φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α)))
                              (FreeMonoid.ofList (eraseChar c rest)) * a *
                              φ (FreeMonoid.ofList q)) := by rw [ih]
                      _ = (φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α)))
                            (FreeMonoid.ofList (⟨b, hbc⟩ :: eraseChar c rest)) * a *
                            φ (FreeMonoid.ofList q) := by
                          simp only [FreeMonoid.ofList_cons, map_mul, MonoidHom.comp_apply,
                            FreeMonoid.map_of, mul_assoc]
              let noC_m : _root_.Language α :=
                {u : List α | (∀ b ∈ u, b ≠ c) ∧ φ (FreeMonoid.ofList u) = m}
              let chC : _root_.Language α := {[c]}
              let preErase : M → _root_.Language α := fun x =>
                {u : List α | eraseChar c u ∈
                  (((φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α))) ∘
                    FreeMonoid.ofList) ⁻¹' {x})}
              let sufNoC : M → _root_.Language α := fun y =>
                {v : List α | (∀ b ∈ v, b ≠ c) ∧ φ (FreeMonoid.ofList v) = y}
              have hEq : (φ ∘ FreeMonoid.ofList) ⁻¹' {m} =
                  noC_m +
                  ⨆ p : {p : M × M // p.1 * a * p.2 = m},
                    preErase p.1.1 * chC * sufNoC p.1.2 := by
                ext w
                change φ (FreeMonoid.ofList w) = m ↔
                  w ∈ noC_m + ⨆ p : {p : M × M // p.1 * a * p.2 = m},
                    preErase p.1.1 * chC * sufNoC p.1.2
                rw [Language.mem_add, Language.mem_iSup]
                constructor
                · intro hφw
                  by_cases hc : c ∈ w
                  · right
                    have hlast : ∀ v : List α, c ∈ v →
                        ∃ p q : List α, (∀ b ∈ q, b ≠ c) ∧ v = p ++ [c] ++ q := by
                      intro v hv
                      induction v with
                      | nil => simp at hv
                      | cons b rest ih =>
                        by_cases hcr : c ∈ rest
                        · obtain ⟨p, q, hq, hreq⟩ := ih hcr
                          exact ⟨b :: p, q, hq, by simp [hreq]⟩
                        · have hbc : b = c := by
                            rcases List.mem_cons.1 hv with rfl | hmem
                            · rfl
                            · exact absurd hmem hcr
                          exact ⟨[], rest, fun x hx hxc => hcr (hxc ▸ hx), by simp [hbc]⟩
                    obtain ⟨p, q, hq, rfl⟩ := hlast w hc
                    set x := (φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α)))
                      (FreeMonoid.ofList (eraseChar c p))
                    set y := φ (FreeMonoid.ofList q)
                    have hxy : x * a * y = m := by rw [← hφ_lastc p q, hφw]
                    refine ⟨⟨(x, y), hxy⟩, Language.mem_mul.2 ⟨p ++ [c], ?_, q, ⟨hq, rfl⟩, rfl⟩⟩
                    exact Language.mem_mul.2 ⟨p, rfl, [c], rfl, rfl⟩
                  · left
                    exact ⟨fun b hb hbc => hc (hbc ▸ hb), hφw⟩
                · rintro (⟨_, hφw⟩ | ⟨⟨⟨x, y⟩, hxy⟩, hmem⟩)
                  · exact hφw
                  · obtain ⟨pq, hpq, q, ⟨_, hφq⟩, rfl⟩ := Language.mem_mul.1 hmem
                    obtain ⟨p, hp, s, hs, rfl⟩ := Language.mem_mul.1 hpq
                    have hsc : s = [c] := hs
                    rw [hsc, hφ_lastc p q]
                    have hp' : (φ.comp (FreeMonoid.map (Subtype.val : {b : α // b ≠ c} → α)))
                        (FreeMonoid.ofList (eraseChar c p)) = x := hp
                    rw [hp', hφq, hxy]
              rw [hEq]
              refine (hSubALift c m).add
                (IsStarFree.iSup fun p : {p : M × M // p.1 * a * p.2 = m} => ?_)
              exact ((isStarFree_preimage_eraseChar c (hSubA c p.1.1)).mul (IsStarFree.char c)).mul
                (hSubALift c p.1.2)
            · -- Subcase 3b: `a ∉ a ^ 2 * M`, so `N = M \ {a}` is a proper submonoid of `M`.
              push Not at hIdem
              have hno_factor : ∀ x y : M, x ≠ 1 → y ≠ 1 → x * y ≠ a := by
                intro x y hx hy hxy
                obtain ⟨u, rfl⟩ := hRight x hx
                obtain ⟨v, rfl⟩ := hRight y hy
                by_cases hu1 : u = 1
                · rw [hu1, mul_one, ← mul_assoc] at hxy
                  exact hIdem v hxy
                · obtain ⟨u', rfl⟩ := hRight u hu1
                  rw [← mul_assoc, ← mul_assoc] at hxy
                  exact hIdem (u' * (a * v)) (by simpa [mul_assoc] using hxy)
              let N : Submonoid M :=
                { carrier := {x : M | x ≠ a}
                  one_mem' := ha1.symm
                  mul_mem' := fun {x y} hx hy => by
                    by_cases hx1 : x = 1
                    · simpa [hx1] using hy
                    · by_cases hy1 : y = 1
                      · simpa [hy1] using hx
                      · exact hno_factor x y hx1 hy1 }
              have hcardN : Nat.card N < cardM := by
                rw [← hcardM]
                exact natCard_subtype_lt (fun x : M => x ∈ N) (fun h => h rfl)
              have hN_sf : ∀ n : N, IsStarFree
                  (((FreeMonoid.lift (id : N → N)) ∘ FreeMonoid.ofList) ⁻¹' {n}) :=
                fun n => ihM (Nat.card N) hcardN rfl (hAper.submonoid N) (Nat.card N) rfl _ n
              let blockVal : List α → N := fun b =>
                if h : φ (FreeMonoid.ofList b) ≠ a then ⟨φ (FreeMonoid.ofList b), h⟩ else 1
              let decode₃ : List α → List N := fun w => (blocks₃ c w).map blockVal
              have hblockVal_eq : ∀ b : List α,
                  (∃ (j : ℕ) (u : List α), 1 ≤ j ∧ u ≠ [] ∧ (∀ x ∈ u, x ≠ c) ∧
                    b = List.replicate j c ++ u) →
                  (blockVal b : M) = φ (FreeMonoid.ofList b) := by
                rintro b ⟨j, u, hj, hu_ne, _, rfl⟩
                have hne : φ (FreeMonoid.ofList (List.replicate j c ++ u)) ≠ a := by
                  rw [FreeMonoid.ofList_append, map_mul]
                  exact hno_factor _ _
                    (hne1_nonempty _ (by simp [List.replicate_eq_nil_iff]; omega))
                    (hne1_nonempty _ hu_ne)
                dsimp only [blockVal]
                rw [dite_eq_left hne]
              have hφ_decode₃ : ∀ w ∈ validP₃ c,
                  ((FreeMonoid.lift (id : N → N)) (FreeMonoid.ofList (decode₃ w)) : M) =
                    φ (FreeMonoid.ofList w) := by
                intro w hw
                have hspec := blocks₃_mem_spec c hw
                have hflat := blocks₃_flatten c w
                have haux : ∀ bs : List (List α),
                    (∀ b ∈ bs, ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ u ≠ [] ∧ (∀ x ∈ u, x ≠ c) ∧
                      b = List.replicate j c ++ u) →
                    ((FreeMonoid.lift (id : N → N))
                      (FreeMonoid.ofList (bs.map blockVal)) : M) =
                      φ (FreeMonoid.ofList bs.flatten) := by
                  intro bs hbs
                  induction bs with
                  | nil => simp
                  | cons b rest ih =>
                    simp only [List.map_cons, List.flatten_cons, FreeMonoid.ofList_cons,
                      FreeMonoid.ofList_append, map_mul, FreeMonoid.lift_eval_of, id_eq,
                      Submonoid.coe_mul]
                    rw [hblockVal_eq b (hbs b List.mem_cons_self),
                      ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')]
                rw [haux (blocks₃ c w) hspec, hflat]
              obtain ⟨ω, _, hω⟩ := hAper
              have hsingle₃ : ∀ g : N,
                  IsStarFree ({w : List α | w ∈ validP₃ c ∧ decode₃ w = [g]} :
                    _root_.Language α) := by
                intro g
                let cPosFiber : M → _root_.Language α := fun x =>
                  {v : List α | v ≠ [] ∧ (∀ z ∈ v, z = c) ∧ a ^ v.length = x}
                let bPosFiber : M → _root_.Language α := fun y =>
                  {u : List α | u ≠ [] ∧ (∀ z ∈ u, z ≠ c) ∧ φ (FreeMonoid.ofList u) = y}
                have hEq : ({w : List α | w ∈ validP₃ c ∧ decode₃ w = [g]} : _root_.Language α) =
                    ⨆ p : {p : M × M // p.1 * p.2 = g.1},
                      cPosFiber p.1.1 * bPosFiber p.1.2 := by
                  ext w
                  change (w ∈ validP₃ c ∧ decode₃ w = [g]) ↔
                    w ∈ ⨆ p : {p : M × M // p.1 * p.2 = g.1}, cPosFiber p.1.1 * bPosFiber p.1.2
                  rw [Language.mem_iSup]
                  constructor
                  · rintro ⟨hwP, hdec⟩
                    have hlen1 : (blocks₃ c w).length = 1 := by
                      have := congrArg List.length hdec
                      simpa [decode₃] using this
                    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hlen1
                    have hbw : b = w := by
                      have := blocks₃_flatten c w
                      rw [hb] at this
                      simpa using this
                    subst hbw
                    have hbmem : b ∈ blocks₃ c b := hb ▸ List.mem_cons_self
                    obtain ⟨j, u, hj, hu_ne, hu, hbu⟩ := blocks₃_mem_spec c hwP b hbmem
                    have hval : φ (FreeMonoid.ofList b) = g.1 := by
                      have hg : blockVal b = g := by
                        simp only [decode₃, hb, List.map_cons, List.map_nil, List.cons.injEq,
                          and_true] at hdec
                        exact hdec
                      rw [← hg]
                      exact (hblockVal_eq b ⟨j, u, hj, hu_ne, hu, hbu⟩).symm
                    have hrep : φ (FreeMonoid.ofList (List.replicate j c)) = a ^ j := by
                      rw [← wordPow_singleton, ofList_wordPow, map_pow]
                      rfl
                    have hprod : a ^ j * φ (FreeMonoid.ofList u) = g.1 := by
                      rw [← hval, hbu, FreeMonoid.ofList_append, map_mul, hrep]
                    refine ⟨⟨(a ^ j, φ (FreeMonoid.ofList u)), hprod⟩, Language.mem_mul.2 ?_⟩
                    refine ⟨List.replicate j c,
                      ⟨by simp [List.replicate_eq_nil_iff]; omega,
                        fun x hx => List.eq_of_mem_replicate hx, by simp⟩,
                      u, ⟨hu_ne, hu, rfl⟩, hbu.symm⟩
                  · rintro ⟨⟨⟨x, y⟩, hxy⟩, hmem⟩
                    obtain ⟨v, ⟨hv_ne, hv_all, hv_pow⟩, u, ⟨hu_ne, hu_all, hφu⟩, rfl⟩ :=
                      Language.mem_mul.1 hmem
                    have hv_rep : v = List.replicate v.length c := eq_replicate_of_forall_eq hv_all
                    have hv_pos : 1 ≤ v.length := List.length_pos_of_ne_nil hv_ne
                    have hblk : blocks₃ c (v ++ u) = [v ++ u] := by
                      rw [hv_rep]
                      exact blocks₃_single_block c hv_pos hu_all
                    have hwP : v ++ u ∈ validP₃ c := by
                      have h := (blocks₃_flatten_eq c [v ++ u] (by
                        intro b hb
                        simp only [List.mem_singleton] at hb
                        exact ⟨v.length, u, hv_pos, hu_ne, hu_all, hb ▸ hv_rep ▸ rfl⟩)).1
                      simpa using h
                    have hφvu : φ (FreeMonoid.ofList (v ++ u)) = g.1 := by
                      rw [FreeMonoid.ofList_append, map_mul, hv_rep, ← wordPow_singleton,
                        ofList_wordPow, map_pow]
                      change a ^ v.length * φ (FreeMonoid.ofList u) = g.1
                      rw [hv_pow, hφu, hxy]
                    refine ⟨hwP, ?_⟩
                    simp only [decode₃, hblk, List.map_cons, List.map_nil, List.cons.injEq,
                      and_true]
                    apply Subtype.ext
                    rw [hblockVal_eq (v ++ u) ⟨v.length, u, hv_pos, hu_ne, hu_all, hv_rep ▸ rfl⟩,
                      hφvu]
                rw [hEq]
                refine IsStarFree.iSup fun p : {p : M × M // p.1 * p.2 = g.1} => ?_
                have h1 := (isStarFree_replicate_fiber c a (hω a) p.1.1).2
                have h2 : IsStarFree
                    ({u : List α | u ≠ [] ∧ (∀ x ∈ u, x ≠ c) ∧
                      φ (FreeMonoid.ofList u) = p.1.2} : _root_.Language α) := by
                  have hEq2 : ({u : List α | u ≠ [] ∧ (∀ x ∈ u, x ≠ c) ∧
                      φ (FreeMonoid.ofList u) = p.1.2} : _root_.Language α) =
                      ({u : List α | (∀ x ∈ u, x ≠ c) ∧ φ (FreeMonoid.ofList u) = p.1.2} :
                        _root_.Language α) ⊓ (1 : _root_.Language α)ᶜ := by
                    ext u
                    change (u ≠ [] ∧ (∀ x ∈ u, x ≠ c) ∧ φ (FreeMonoid.ofList u) = p.1.2) ↔
                      ((∀ x ∈ u, x ≠ c) ∧ φ (FreeMonoid.ofList u) = p.1.2) ∧
                        u ∉ (1 : _root_.Language α)
                    rw [Language.mem_one]
                    tauto
                  rw [hEq2]
                  exact (hSubALift c p.1.2).inf IsStarFree.one.compl
                exact h1.mul h2
              have hP₃_fiber : ∀ n : N,
                  IsStarFree ({w : List α | w ∈ validP₃ c ∧ φ (FreeMonoid.ofList w) = n.1} :
                    _root_.Language α) := by
                intro n
                have hEq : ({w : List α | w ∈ validP₃ c ∧ φ (FreeMonoid.ofList w) = n.1} :
                    _root_.Language α) =
                    {w : List α | w ∈ validP₃ c ∧
                      decode₃ w ∈
                        (((FreeMonoid.lift (id : N → N)) ∘ FreeMonoid.ofList) ⁻¹' {n})} := by
                  ext w
                  change (w ∈ validP₃ c ∧ φ (FreeMonoid.ofList w) = n.1) ↔
                    (w ∈ validP₃ c ∧
                      (FreeMonoid.lift (id : N → N)) (FreeMonoid.ofList (decode₃ w)) = n)
                  refine and_congr_right fun hwP => ?_
                  rw [Subtype.ext_iff, hφ_decode₃ w hwP]
                rw [hEq]
                refine isStarFree_blockDecode_preimage (validP₃ c) (isStarFree_validP₃ c) decode₃
                  ?_ ?_ hsingle₃ (hN_sf n)
                · intro w₁ hw₁ w₂ hw₂
                  refine ⟨validP₃_append hw₁ hw₂, ?_⟩
                  simp only [decode₃, blocks₃_append c hw₁ hw₂, List.map_append]
                · intro w hw γ₁ γ₂ hdec
                  have hlen : (blocks₃ c w).length = γ₁.length + γ₂.length := by
                    have := congrArg List.length hdec
                    simpa [decode₃] using this
                  set bs₁ := (blocks₃ c w).take γ₁.length
                  set bs₂ := (blocks₃ c w).drop γ₁.length
                  have hcat : bs₁ ++ bs₂ = blocks₃ c w := List.take_append_drop _ _
                  have hbs₁_spec : ∀ b ∈ bs₁, ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ u ≠ [] ∧
                      (∀ x ∈ u, x ≠ c) ∧ b = List.replicate j c ++ u :=
                    fun b hb => blocks₃_mem_spec c hw b (List.mem_of_mem_take hb)
                  have hbs₂_spec : ∀ b ∈ bs₂, ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ u ≠ [] ∧
                      (∀ x ∈ u, x ≠ c) ∧ b = List.replicate j c ++ u :=
                    fun b hb => blocks₃_mem_spec c hw b (List.mem_of_mem_drop hb)
                  obtain ⟨hw₁P, hw₁B⟩ := blocks₃_flatten_eq c bs₁ hbs₁_spec
                  obtain ⟨hw₂P, hw₂B⟩ := blocks₃_flatten_eq c bs₂ hbs₂_spec
                  have hwcat : w = bs₁.flatten ++ bs₂.flatten := by
                    rw [← List.flatten_append, hcat, blocks₃_flatten c w]
                  have hmap : bs₁.map blockVal ++ bs₂.map blockVal = γ₁ ++ γ₂ := by
                    rw [← List.map_append, hcat]
                    exact hdec
                  have hlen₁ : (bs₁.map blockVal).length = γ₁.length := by
                    simp [bs₁]
                    omega
                  have ⟨hm₁, hm₂⟩ := List.append_inj hmap hlen₁
                  exact ⟨bs₁.flatten, hw₁P, bs₂.flatten, hw₂P, hwcat,
                    by simp [decode₃, hw₁B, hm₁], by simp [decode₃, hw₂B, hm₂]⟩
              let noC_m : _root_.Language α :=
                {u : List α | (∀ b ∈ u, b ≠ c) ∧ φ (FreeMonoid.ofList u) = m}
              let noCFiber : M → _root_.Language α := fun x =>
                {u : List α | (∀ b ∈ u, b ≠ c) ∧ φ (FreeMonoid.ofList u) = x}
              let midFiber : N → _root_.Language α := fun n =>
                {w : List α | w ∈ validP₃ c ∧ φ (FreeMonoid.ofList w) = n.1}
              let cStarFiber : M → _root_.Language α := fun z =>
                {v : List α | (∀ x ∈ v, x = c) ∧ a ^ v.length = z}
              have hEqAll : (φ ∘ FreeMonoid.ofList) ⁻¹' {m} =
                  noC_m +
                  ⨆ t : {t : M × N × M // t.1 * t.2.1.1 * t.2.2 = m},
                    noCFiber t.1.1 * midFiber t.1.2.1 * cStarFiber t.1.2.2 := by
                ext w
                change φ (FreeMonoid.ofList w) = m ↔
                  w ∈ noC_m + ⨆ t : {t : M × N × M // t.1 * t.2.1.1 * t.2.2 = m},
                    noCFiber t.1.1 * midFiber t.1.2.1 * cStarFiber t.1.2.2
                rw [Language.mem_add, Language.mem_iSup]
                constructor
                · intro hφw
                  set s := splitWhile (fun x => decide (x ≠ c)) w
                  by_cases hs2 : s.2 = []
                  · left
                    have hsfst : s.1 = w := by
                      have h := splitWhile_append_spec (fun x => decide (x ≠ c)) w
                      rw [hs2, List.append_nil] at h
                      exact h
                    refine ⟨fun b hb => ?_, hφw⟩
                    rw [← hsfst] at hb
                    simpa using splitWhile_fst_forall (fun x => decide (x ≠ c)) w b hb
                  · right
                    set r := splitWhile (fun x => decide (x = c)) s.2.reverse
                    set mid := r.2.reverse
                    set suf := r.1.reverse
                    have hs2_eq : mid ++ suf = s.2 := by
                      have h := congrArg List.reverse
                        (splitWhile_append_spec (fun x => decide (x = c)) s.2.reverse)
                      simpa [mid, suf, List.reverse_append] using h
                    have hw_eq : s.1 ++ mid ++ suf = w := by
                      rw [List.append_assoc, hs2_eq,
                        splitWhile_append_spec (fun x => decide (x ≠ c)) w]
                    have hs1_all : ∀ b ∈ s.1, b ≠ c := fun b hb => by
                      simpa using splitWhile_fst_forall (fun x => decide (x ≠ c)) w b hb
                    have hsuf_all : ∀ x ∈ suf, x = c := fun x hx => by
                      have hx' : x ∈ r.1 := by simpa [suf] using hx
                      simpa using splitWhile_fst_forall (fun x => decide (x = c)) s.2.reverse x hx'
                    have hmidP : mid ∈ validP₃ c := by
                      cases hmid : mid with
                      | nil => exact mem_validP₃_iff.2 (.inl rfl)
                      | cons d ds =>
                        have hhead_s2 : s.2.head? = some c := by
                          cases hs2c : s.2 with
                          | nil => exact absurd hs2c hs2
                          | cons e es =>
                            have he := splitWhile_snd_head (fun x => decide (x ≠ c)) w hs2c
                            simp only [decide_eq_false_iff_not, not_not] at he
                            simp [he]
                        have hhead_mid : (d :: ds).head? = some c := by
                          rw [← hs2_eq, hmid, List.head?_append_of_ne_nil _ (List.cons_ne_nil d ds)]
                            at hhead_s2
                          exact hhead_s2
                        have hr2_ne : r.2 ≠ [] := by
                          intro hnil
                          simp [mid, hnil] at hmid
                        cases hr2c : r.2 with
                        | nil => exact absurd hr2c hr2_ne
                        | cons b bs =>
                          have hb := splitWhile_snd_head (fun x => decide (x = c)) s.2.reverse hr2c
                          simp only [decide_eq_false_iff_not] at hb
                          have hlast_mid : (d :: ds).getLast? = some b := by
                            rw [← hmid]
                            simp [mid, hr2c]
                          exact mem_validP₃_iff.2 (.inr ⟨hhead_mid, b, hb, hlast_mid⟩)
                    have hmidN : φ (FreeMonoid.ofList mid) ∈ N := by
                      cases hmid : mid with
                      | nil => simp
                      | cons d ds =>
                        have hmidP' : d :: ds ∈ validP₃ c := hmid ▸ hmidP
                        have hblk := blocks₃_mem_spec c hmidP'
                        have hprodN : ∀ bs : List (List α),
                            (∀ b ∈ bs, ∃ (j : ℕ) (u : List α), 1 ≤ j ∧ u ≠ [] ∧
                              (∀ x ∈ u, x ≠ c) ∧ b = List.replicate j c ++ u) →
                            φ (FreeMonoid.ofList bs.flatten) ∈ N := by
                          intro bs hbs
                          induction bs with
                          | nil => simp
                          | cons b rest ih =>
                            rw [List.flatten_cons, FreeMonoid.ofList_append, map_mul]
                            refine N.mul_mem ?_
                              (ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
                            obtain ⟨j, u, hj, hu_ne, _, rfl⟩ := hbs b List.mem_cons_self
                            rw [FreeMonoid.ofList_append, map_mul]
                            exact hno_factor _ _
                              (hne1_nonempty _ (by simp [List.replicate_eq_nil_iff]; omega))
                              (hne1_nonempty _ hu_ne)
                        have hfl := blocks₃_flatten c (d :: ds)
                        simpa [hfl] using hprodN (blocks₃ c (d :: ds)) hblk
                    have hsuf_val : φ (FreeMonoid.ofList suf) = a ^ suf.length := by
                      nth_rw 1 [eq_replicate_of_forall_eq hsuf_all]
                      rw [← wordPow_singleton, ofList_wordPow, map_pow]
                      rfl
                    have hprod : φ (FreeMonoid.ofList s.1) *
                        (⟨φ (FreeMonoid.ofList mid), hmidN⟩ : N).1 * a ^ suf.length = m := by
                      rw [← hsuf_val, ← map_mul, ← map_mul, ← FreeMonoid.ofList_append,
                        ← FreeMonoid.ofList_append, hw_eq, hφw]
                    refine ⟨⟨(φ (FreeMonoid.ofList s.1),
                      ⟨φ (FreeMonoid.ofList mid), hmidN⟩, a ^ suf.length), hprod⟩, ?_⟩
                    refine Language.mem_mul.2 ⟨s.1 ++ mid, ?_, suf, ⟨hsuf_all, rfl⟩, hw_eq⟩
                    exact Language.mem_mul.2 ⟨s.1, ⟨hs1_all, rfl⟩, mid, ⟨hmidP, rfl⟩, rfl⟩
                · rintro (⟨_, hφw⟩ | ⟨⟨⟨x, n, z⟩, hprod⟩, hmem⟩)
                  · exact hφw
                  · obtain ⟨um, hum, suf, ⟨hsuf_all, hsuf_pow⟩, rfl⟩ := Language.mem_mul.1 hmem
                    obtain ⟨u, ⟨_, hφu⟩, mid, ⟨_, hφmid⟩, rfl⟩ := Language.mem_mul.1 hum
                    rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul,
                      hφu, hφmid]
                    have hsuf_val : φ (FreeMonoid.ofList suf) = z := by
                      rw [eq_replicate_of_forall_eq hsuf_all, ← wordPow_singleton,
                        ofList_wordPow, map_pow]
                      exact hsuf_pow
                    rw [hsuf_val, hprod]
              rw [hEqAll]
              refine (hSubALift c m).add
                (IsStarFree.iSup fun t : {t : M × N × M // t.1 * t.2.1.1 * t.2.2 = m} => ?_)
              exact ((hSubALift c t.1.1).mul (hP₃_fiber t.1.2.1)).mul
                (isStarFree_replicate_fiber c a (hω a) t.1.2.2).1
          · -- Case 2: `a * M ⊊ M \ {1}`, so `N = {1} ∪ a * M` is a proper submonoid of `M`.
            push Not at hRight
            obtain ⟨z₀, hz₀1, hz₀_not⟩ := hRight
            let N : Submonoid M :=
              { carrier := {x : M | x = 1 ∨ ∃ y : M, a * y = x}
                one_mem' := .inl rfl
                mul_mem' := by
                  rintro x y (rfl | ⟨u, rfl⟩) hy
                  · simpa using hy
                  · exact .inr ⟨u * y, (mul_assoc a u y).symm⟩ }
            have hcardN : Nat.card N < cardM := by
              rw [← hcardM]
              refine natCard_subtype_lt (fun x : M => x ∈ N) (x := z₀) fun h => ?_
              rcases h with rfl | ⟨y, hy⟩
              · exact hz₀1 rfl
              · exact hz₀_not y hy
            have hN_sf : ∀ n : N, IsStarFree
                (((FreeMonoid.lift (id : N → N)) ∘ FreeMonoid.ofList) ⁻¹' {n}) :=
              fun n => ihM (Nat.card N) hcardN rfl (hAper.submonoid N) (Nat.card N) rfl _ n
            let blockVal : List α → N := fun b =>
              if h : φ (FreeMonoid.ofList b) ∈ N then ⟨φ (FreeMonoid.ofList b), h⟩ else 1
            let decode₂ : List α → List N := fun w => (blocks₂ c w).map blockVal
            have hblockVal_eq : ∀ b : List α,
                (∃ u : List α, (∀ x ∈ u, x ≠ c) ∧ b = c :: u) →
                (blockVal b : M) = φ (FreeMonoid.ofList b) := by
              rintro b ⟨u, _, rfl⟩
              have hmemN : φ (FreeMonoid.ofList (c :: u)) ∈ N :=
                .inr ⟨φ (FreeMonoid.ofList u), by simp [a]⟩
              dsimp only [blockVal]
              rw [dite_eq_left hmemN]
            have hφ_decode₂ : ∀ w ∈ validP₂ c,
                ((FreeMonoid.lift (id : N → N)) (FreeMonoid.ofList (decode₂ w)) : M) =
                  φ (FreeMonoid.ofList w) := by
              intro w hw
              have hspec := blocks₂_mem_spec c hw
              have hflat := blocks₂_flatten c w
              have haux : ∀ bs : List (List α),
                  (∀ b ∈ bs, ∃ u : List α, (∀ x ∈ u, x ≠ c) ∧ b = c :: u) →
                  ((FreeMonoid.lift (id : N → N))
                    (FreeMonoid.ofList (bs.map blockVal)) : M) =
                    φ (FreeMonoid.ofList bs.flatten) := by
                intro bs hbs
                induction bs with
                | nil => simp
                | cons b rest ih =>
                  simp only [List.map_cons, List.flatten_cons, FreeMonoid.ofList_cons,
                    FreeMonoid.ofList_append, map_mul, FreeMonoid.lift_eval_of, id_eq,
                    Submonoid.coe_mul]
                  rw [hblockVal_eq b (hbs b List.mem_cons_self),
                    ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')]
              rw [haux (blocks₂ c w) hspec, hflat]
            have hsingle₂ : ∀ g : N,
                IsStarFree ({w : List α | w ∈ validP₂ c ∧ decode₂ w = [g]} :
                  _root_.Language α) := by
              intro g
              let chC : _root_.Language α := {[c]}
              let noCFiber : M → _root_.Language α := fun y =>
                {u : List α | (∀ x ∈ u, x ≠ c) ∧ φ (FreeMonoid.ofList u) = y}
              have hEq : ({w : List α | w ∈ validP₂ c ∧ decode₂ w = [g]} : _root_.Language α) =
                  ⨆ y : {y : M // a * y = g.1}, chC * noCFiber y.1 := by
                ext w
                change (w ∈ validP₂ c ∧ decode₂ w = [g]) ↔
                  w ∈ ⨆ y : {y : M // a * y = g.1}, chC * noCFiber y.1
                rw [Language.mem_iSup]
                constructor
                · rintro ⟨hwP, hdec⟩
                  have hlen1 : (blocks₂ c w).length = 1 := by
                    have := congrArg List.length hdec
                    simpa [decode₂] using this
                  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hlen1
                  have hbw : b = w := by
                    have := blocks₂_flatten c w
                    rw [hb] at this
                    simpa using this
                  subst hbw
                  have hbmem : b ∈ blocks₂ c b := hb ▸ List.mem_cons_self
                  obtain ⟨u, hu, hbu⟩ := blocks₂_mem_spec c hwP b hbmem
                  have hval : φ (FreeMonoid.ofList b) = g.1 := by
                    have hg : blockVal b = g := by
                      simp only [decode₂, hb, List.map_cons, List.map_nil, List.cons.injEq,
                        and_true] at hdec
                      exact hdec
                    rw [← hg]
                    exact (hblockVal_eq b ⟨u, hu, hbu⟩).symm
                  have hay : a * φ (FreeMonoid.ofList u) = g.1 := by
                    rw [← hval, hbu, FreeMonoid.ofList_cons, map_mul]
                  refine ⟨⟨φ (FreeMonoid.ofList u), hay⟩, Language.mem_mul.2 ?_⟩
                  exact ⟨[c], rfl, u, ⟨hu, rfl⟩, by simpa using hbu.symm⟩
                · rintro ⟨⟨y, hay⟩, hmem⟩
                  obtain ⟨s, hs, u, ⟨hu, hφu⟩, rfl⟩ := Language.mem_mul.1 hmem
                  have hsc : s = [c] := hs
                  rw [hsc, List.singleton_append]
                  have hwP : c :: u ∈ validP₂ c := mem_validP₂_iff.2 (.inr rfl)
                  have hblk : blocks₂ c (c :: u) = [c :: u] := blocks₂_single_block c u hu
                  refine ⟨hwP, ?_⟩
                  simp only [decode₂, hblk, List.map_cons, List.map_nil, List.cons.injEq,
                    and_true]
                  apply Subtype.ext
                  rw [hblockVal_eq (c :: u) ⟨u, hu, rfl⟩, FreeMonoid.ofList_cons, map_mul, hφu]
                  exact hay
              rw [hEq]
              exact IsStarFree.iSup fun y : {y : M // a * y = g.1} =>
                (IsStarFree.char c).mul (hSubALift c y.1)
            have hP₂_fiber : ∀ n : N,
                IsStarFree ({w : List α | w ∈ validP₂ c ∧ φ (FreeMonoid.ofList w) = n.1} :
                  _root_.Language α) := by
              intro n
              have hEq : ({w : List α | w ∈ validP₂ c ∧ φ (FreeMonoid.ofList w) = n.1} :
                  _root_.Language α) =
                  {w : List α | w ∈ validP₂ c ∧
                    decode₂ w ∈
                      (((FreeMonoid.lift (id : N → N)) ∘ FreeMonoid.ofList) ⁻¹' {n})} := by
                ext w
                change (w ∈ validP₂ c ∧ φ (FreeMonoid.ofList w) = n.1) ↔
                  (w ∈ validP₂ c ∧
                    (FreeMonoid.lift (id : N → N)) (FreeMonoid.ofList (decode₂ w)) = n)
                refine and_congr_right fun hwP => ?_
                rw [Subtype.ext_iff, hφ_decode₂ w hwP]
              rw [hEq]
              refine isStarFree_blockDecode_preimage (validP₂ c) (isStarFree_validP₂ c) decode₂
                ?_ ?_ hsingle₂ (hN_sf n)
              · intro w₁ hw₁ w₂ hw₂
                refine ⟨validP₂_append hw₁ hw₂, ?_⟩
                simp only [decode₂, blocks₂_append c hw₁ hw₂, List.map_append]
              · intro w hw γ₁ γ₂ hdec
                have hlen : (blocks₂ c w).length = γ₁.length + γ₂.length := by
                  have := congrArg List.length hdec
                  simpa [decode₂] using this
                set bs₁ := (blocks₂ c w).take γ₁.length
                set bs₂ := (blocks₂ c w).drop γ₁.length
                have hcat : bs₁ ++ bs₂ = blocks₂ c w := List.take_append_drop _ _
                have hbs₁_spec : ∀ b ∈ bs₁, ∃ u : List α, (∀ x ∈ u, x ≠ c) ∧ b = c :: u :=
                  fun b hb => blocks₂_mem_spec c hw b (List.mem_of_mem_take hb)
                have hbs₂_spec : ∀ b ∈ bs₂, ∃ u : List α, (∀ x ∈ u, x ≠ c) ∧ b = c :: u :=
                  fun b hb => blocks₂_mem_spec c hw b (List.mem_of_mem_drop hb)
                obtain ⟨hw₁P, hw₁B⟩ := blocks₂_flatten_eq c bs₁ hbs₁_spec
                obtain ⟨hw₂P, hw₂B⟩ := blocks₂_flatten_eq c bs₂ hbs₂_spec
                have hwcat : w = bs₁.flatten ++ bs₂.flatten := by
                  rw [← List.flatten_append, hcat, blocks₂_flatten c w]
                have hmap : bs₁.map blockVal ++ bs₂.map blockVal = γ₁ ++ γ₂ := by
                  rw [← List.map_append, hcat]
                  exact hdec
                have hlen₁ : (bs₁.map blockVal).length = γ₁.length := by
                  simp [bs₁]
                  omega
                have ⟨hm₁, hm₂⟩ := List.append_inj hmap hlen₁
                exact ⟨bs₁.flatten, hw₁P, bs₂.flatten, hw₂P, hwcat,
                  by simp [decode₂, hw₁B, hm₁], by simp [decode₂, hw₂B, hm₂]⟩
            let noCFiber : M → _root_.Language α := fun x =>
              {u : List α | (∀ b ∈ u, b ≠ c) ∧ φ (FreeMonoid.ofList u) = x}
            let p2Fiber : N → _root_.Language α := fun n =>
              {v : List α | v ∈ validP₂ c ∧ φ (FreeMonoid.ofList v) = n.1}
            have hEqAll : (φ ∘ FreeMonoid.ofList) ⁻¹' {m} =
                ⨆ p : {p : M × N // p.1 * p.2.1 = m},
                  noCFiber p.1.1 * p2Fiber p.1.2 := by
              ext w
              change φ (FreeMonoid.ofList w) = m ↔
                w ∈ ⨆ p : {p : M × N // p.1 * p.2.1 = m}, noCFiber p.1.1 * p2Fiber p.1.2
              rw [Language.mem_iSup]
              constructor
              · intro hφw
                set s := splitWhile (fun x => decide (x ≠ c)) w
                have hs1_all : ∀ b ∈ s.1, b ≠ c := fun b hb => by
                  simpa using splitWhile_fst_forall (fun x => decide (x ≠ c)) w b hb
                have hs2P : s.2 ∈ validP₂ c := by
                  cases hs2c : s.2 with
                  | nil => exact mem_validP₂_iff.2 (.inl rfl)
                  | cons d ds =>
                    have hd := splitWhile_snd_head (fun x => decide (x ≠ c)) w hs2c
                    simp only [decide_eq_false_iff_not, not_not] at hd
                    exact mem_validP₂_iff.2 (.inr (by simp [hd]))
                have hs2N : φ (FreeMonoid.ofList s.2) ∈ N := by
                  cases hs2c : s.2 with
                  | nil => simp
                  | cons d ds =>
                    have hd : d = c := by
                      rcases mem_validP₂_iff.1 hs2P with hnil | hhead
                      · rw [hs2c] at hnil; exact absurd hnil (List.cons_ne_nil d ds)
                      · rw [hs2c] at hhead; simpa using hhead
                    exact .inr ⟨φ (FreeMonoid.ofList ds), by simp [hd, a]⟩
                have hprod : φ (FreeMonoid.ofList s.1) *
                    (⟨φ (FreeMonoid.ofList s.2), hs2N⟩ : N).1 = m := by
                  rw [← map_mul, ← FreeMonoid.ofList_append,
                    splitWhile_append_spec (fun x => decide (x ≠ c)) w, hφw]
                refine ⟨⟨(φ (FreeMonoid.ofList s.1), ⟨φ (FreeMonoid.ofList s.2), hs2N⟩), hprod⟩,
                  Language.mem_mul.2 ?_⟩
                exact ⟨s.1, ⟨hs1_all, rfl⟩, s.2, ⟨hs2P, rfl⟩,
                  splitWhile_append_spec (fun x => decide (x ≠ c)) w⟩
              · rintro ⟨⟨⟨x, n⟩, hprod⟩, hmem⟩
                obtain ⟨u, ⟨_, hφu⟩, v, ⟨_, hφv⟩, rfl⟩ := Language.mem_mul.1 hmem
                rw [FreeMonoid.ofList_append, map_mul, hφu, hφv, hprod]
            rw [hEqAll]
            exact IsStarFree.iSup fun p : {p : M × N // p.1 * p.2.1 = m} =>
              (hSubALift c p.1.1).mul (hP₂_fiber p.1.2)

/-- **Schützenberger's Theorem (1965)**: over a finite alphabet, every language recognized by a
finite aperiodic monoid is star-free. Proved unconditionally under standard Lean axioms. -/
theorem isStarFree_preimage_of_isAperiodic {α : Type u} [Finite α] {M : Type v} [Monoid M]
    [Finite M] (hAper : IsAperiodic M) (φ : FreeMonoid α →* M) (F : Set M) :
    IsStarFree ((φ ∘ FreeMonoid.ofList) ⁻¹' F) := by
  have hsingle : ∀ m : M, IsStarFree ((φ ∘ FreeMonoid.ofList) ⁻¹' {m}) := by
    intro m
    let φ' : FreeMonoid (ULift.{v} α) →* ULift.{u} M :=
      (MulEquiv.ulift.symm.toMonoidHom).comp
        (φ.comp (FreeMonoid.map (ULift.down : ULift.{v} α → α)))
    have hAper' : IsAperiodic (ULift.{u} M) := hAper.of_mulEquiv MulEquiv.ulift.symm
    have hsf := isStarFree_preimage_sameUniv (Nat.card (ULift.{u} M)) rfl hAper'
      (Nat.card (ULift.{v} α)) rfl φ' (ULift.up m)
    obtain ⟨e, he⟩ := hsf
    refine ⟨mapStarFreeExpr Equiv.ulift e, ?_⟩
    ext w
    rw [mem_matches'_mapStarFreeExpr Equiv.ulift e w, he]
    change ULift.up (φ (FreeMonoid.map ULift.down (FreeMonoid.ofList (w.map ULift.up)))) =
      ULift.up m ↔ φ (FreeMonoid.ofList w) = m
    rw [freeMonoid_map_ofList, List.map_map]
    have hid : w.map (ULift.down ∘ ULift.up) = w := by
      simp [Function.comp_def]
    rw [hid]
    exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩
  have hEq : (φ ∘ FreeMonoid.ofList) ⁻¹' F =
      ⨆ m : {m : M // m ∈ F}, ((φ ∘ FreeMonoid.ofList) ⁻¹' {m.1} : _root_.Language α) := by
    ext w
    simp
  rw [hEq]
  exact IsStarFree.iSup fun m : {m : M // m ∈ F} => hsingle m.1

/-- If `L` is `FO[<]`-definable, then its syntactic monoid `L.SyntacticMonoid` is aperiodic
(easy direction of Schützenberger–McNaughton–Papert, proved via Corollary 6.2). -/
theorem isAperiodic_syntacticMonoid_of_foDefinable {α : Type} {L : _root_.Language α}
    (hFO : WordMSO.FODefinable L) : IsAperiodic L.SyntacticMonoid := by
  obtain ⟨φ, rfl⟩ := WordMSO.foDefinable_iff_exists_sentence.1 hFO
  set q := FO.quantifierRank φ
  refine ⟨2 ^ q, Nat.one_le_two_pow, fun a => ?_⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep a
  change ((WordMSO.WordFO.language φ).homSyntacticMonoid (FreeMonoid.ofList w.toList)) ^ (2 ^ q) =
    ((WordMSO.WordFO.language φ).homSyntacticMonoid (FreeMonoid.ofList w.toList)) ^ (2 ^ q + 1)
  rw [← map_pow, ← map_pow, ← ofList_wordPow, ← ofList_wordPow,
    Language.homSyntacticMonoid_iff_myhillCongruence]
  intro r s
  exact (foEquiv_context_wordPow_of_two_pow_le r s w.toList le_rfl (Nat.le_succ _)).mem_language_iff
    le_rfl

/-- **Schützenberger–McNaughton–Papert Theorem** (Section 2.2): for a regular language `L` over a
finite alphabet `α`, `L` is `FO[<]`-definable if and only if its syntactic monoid `Syn(L)` is
aperiodic. -/
theorem foDefinable_iff_isAperiodic_syntacticMonoid {α : Type} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) : WordMSO.FODefinable L ↔ IsAperiodic L.SyntacticMonoid := by
  constructor
  · exact isAperiodic_syntacticMonoid_of_foDefinable
  · intro hAper
    have : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).1 hreg
    have hrec : (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
        ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L) = L := by
      refine le_antisymm ?_ (Set.subset_preimage_image _ _)
      rintro x ⟨y, hy, heq⟩
      have hcong := Language.homSyntacticMonoid_iff_myhillCongruence.1 heq
      have h0 := hcong [] []
      have hy' : [] ++ y ++ [] ∈ L := by simpa using (show y ∈ L from hy)
      have hx' : [] ++ x ++ [] ∈ L := h0.1 hy'
      exact show x ∈ L by simpa using hx'
    have hsf : IsStarFree L :=
      hrec ▸ isStarFree_preimage_of_isAperiodic hAper L.homSyntacticMonoid _
    exact WordMSO.foDefinable_iff_isStarFree.2 hsf

/-- **Schützenberger's Theorem (syntactic monoid form)** (Section 2.2): for a regular language `L`
over a finite alphabet `α`, `L` is star-free if and only if `Syn(L)` is aperiodic. -/
theorem isStarFree_iff_isAperiodic_syntacticMonoid {α : Type} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) : IsStarFree L ↔ IsAperiodic L.SyntacticMonoid :=
  (WordMSO.foDefinable_iff_isStarFree (L := L)).symm.trans
    (foDefinable_iff_isAperiodic_syntacticMonoid hreg)

end SchutzenbergerProof

end Papers.arxiv_2604_27024
