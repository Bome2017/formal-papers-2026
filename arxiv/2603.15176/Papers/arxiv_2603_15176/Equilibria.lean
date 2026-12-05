module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Nhat-Minh Nguyen,
   Mélissa Setbel, Sébastien Tixeuil, Yukiko Yamauchi, "The Price of Universal Temporal
   Reachability", arXiv:2603.15176, https://arxiv.org/abs/2603.15176. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15176.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Equilibrium Properties, Social-Cost Lower Bounds, and All-Zero Complete Profile

This module proves the structural observations of Section 2 (`main.tex:322-345`) and the universal
social-cost lower bound (`main.tex:550-558`) of `arXiv:2603.15176`.

## Main results

- `Papers.«arxiv-2603.15176».optSocialECost_ne_top`: optimal social cost is finite.
- `Papers.«arxiv-2603.15176».IsOutNash.temporallyConnected`,
  `Papers.«arxiv-2603.15176».IsInNash.temporallyConnected`: every Nash equilibrium is temporally
  connected and has finite social cost.
- `Papers.«arxiv-2603.15176».IsOutNash.noSelfLoops`,
  `Papers.«arxiv-2603.15176».IsOutNash.noDoubleBought`,
  `Papers.«arxiv-2603.15176».IsOutNash.isSimpleLabelling` (and `IsInNash` counterparts): every
  Nash equilibrium for `α > 0` has no self-loops, no double-bought edge-time labels, and simple
  labelling (`|λ(e)| = 1`).
- `Papers.«arxiv-2603.15176».sum_temporalDist_ge`,
  `Papers.«arxiv-2603.15176».sum_temporalDist_eq_iff_diam_le_two`,
  `Papers.«arxiv-2603.15176».graphCost_ge_two_mul_add`,
  `Papers.«arxiv-2603.15176».graphCost_ge_two_mul_add_totalLabels`: universal lower bound
  `2 n (n - 1) + (α - 2) |E|` and its diameter-`≤ 2` tightness characterization.
- `Papers.«arxiv-2603.15176».allZeroCompleteProfile`,
  `Papers.«arxiv-2603.15176».isOutNash_allZeroComplete`: the all-zero complete graph is an
  out-Nash equilibrium for every `α ≥ 0` and every `n`, yielding unconditional finiteness and
  `1 ≤ PoS⁺(α, n) ≤ PoA⁺(α, n)`.
- `Papers.«arxiv-2603.15176».optSocialECost_congr`: vertex-bijection invariance of optimal social
  cost.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph
open scoped BigOperators ENNReal

section StructuralProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strategy in which player `v` buys an edge at time `t` to every other vertex. -/
def fullStrategy (v : V) (t : ℕ) : Strategy V :=
  (Finset.univ.erase v).image (fun w ↦ (w, t))

/-- Every vertex is at temporal distance `≤ 1` from `v` when `v` plays `fullStrategy v t`. -/
lemma nonempty_temporalPath_of_fullStrategy (s : Profile V) (v : V) (t : ℕ) (w : V) :
    Nonempty (TemporalPath (commTemporalGraph (Function.update s v (fullStrategy v t))) v w) := by
  by_cases hvw : v = w
  · subst hvw; exact ⟨TemporalPath.nil _ v⟩
  · refine ⟨TemporalPath.single (t := t) ?_⟩
    rw [mem_commTemporalGraph_labels]
    refine ⟨hvw, Or.inl ?_⟩
    rw [Function.update_self]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_univ w⟩, rfl⟩

/-- Every vertex reaches `v` in at most `1` hop when `v` plays `fullStrategy v t`. -/
lemma nonempty_temporalPath_to_fullStrategy (s : Profile V) (v : V) (t : ℕ) (u : V) :
    Nonempty (TemporalPath (commTemporalGraph (Function.update s v (fullStrategy v t))) u v) := by
  by_cases huv : u = v
  · subst huv; exact ⟨TemporalPath.nil _ u⟩
  · refine ⟨TemporalPath.single (t := t) ?_⟩
    rw [mem_commTemporalGraph_labels]
    refine ⟨huv, Or.inr ?_⟩
    rw [Function.update_self]
    exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩, rfl⟩

/-- The profile in which every vertex buys an edge to every other vertex at time `0` has finite
social cost, hence `optSocialECost α V ≠ ⊤` (`main.tex:326-327`). -/
theorem optSocialECost_ne_top (α : ℝ) : optSocialECost α V ≠ ⊤ := by
  let s₀ : Profile V := fun v ↦ fullStrategy v 0
  have hconn : (commTemporalGraph s₀).TemporallyConnected := by
    intro u v
    by_cases huv : u = v
    · subst huv; exact ⟨TemporalPath.nil _ u⟩
    · refine ⟨TemporalPath.single (t := 0) ?_⟩
      rw [mem_commTemporalGraph_labels]
      exact ⟨huv, Or.inl (Finset.mem_image.mpr
        ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩, rfl⟩)⟩
  have hfin : socialECost α s₀ ≠ ⊤ := by
    rw [socialECost_eq, ENNReal.sum_ne_top]
    intro v _
    exact outPlayerECost_ne_top_iff.mpr (hconn v)
  exact ne_top_of_le_ne_top hfin (optSocialECost_le α s₀)

/-- Every out-Nash equilibrium is temporally connected and has finite social cost
(`main.tex:328-331`). -/
theorem IsOutNash.temporallyConnected {α : ℝ} {s : Profile V} (hne : IsOutNash α s) :
    (commTemporalGraph s).TemporallyConnected := by
  intro v w
  have hle := hne v (fullStrategy v 0)
  have hfin : outPlayerECost α (Function.update s v (fullStrategy v 0)) v ≠ ⊤ :=
    outPlayerECost_ne_top_iff.mpr (nonempty_temporalPath_of_fullStrategy s v 0)
  exact (outPlayerECost_ne_top_iff.mp (ne_top_of_le_ne_top hfin hle)) w

/-- Every in-Nash equilibrium is temporally connected and has finite social cost
(`main.tex:328-331`). -/
theorem IsInNash.temporallyConnected {α : ℝ} {s : Profile V} (hne : IsInNash α s) :
    (commTemporalGraph s).TemporallyConnected := by
  intro u v
  have hle := hne v (fullStrategy v 0)
  have hfin : inPlayerECost α (Function.update s v (fullStrategy v 0)) v ≠ ⊤ :=
    inPlayerECost_ne_top_iff.mpr (nonempty_temporalPath_to_fullStrategy s v 0)
  exact (inPlayerECost_ne_top_iff.mp (ne_top_of_le_ne_top hfin hle)) u

/-- Every socially optimal profile is temporally connected (`main.tex:335`). -/
theorem IsSocialOptimum.temporallyConnected {α : ℝ} {s : Profile V} (hopt : IsSocialOptimum α s) :
    (commTemporalGraph s).TemporallyConnected := by
  by_contra hnc
  have htop := socialECost_eq_top_of_not_temporallyConnected α hnc
  have hle : socialECost α s ≤ optSocialECost α V := le_optSocialECost hopt
  rw [htop] at hle
  exact optSocialECost_ne_top α (top_unique hle)

private lemma card_erase_add_one_real {W : Type*} [DecidableEq W] {s : Strategy W} {p : W × ℕ}
    (hp : p ∈ s) : ((s.erase p).card : ℝ) + 1 = (s.card : ℝ) := by
  exact_mod_cast Finset.card_erase_add_one hp

private lemma commTemporalGraph_erase_selfLoop {W : Type*} [DecidableEq W] (s : Profile W)
    (v : W) (t : ℕ) :
    commTemporalGraph (Function.update s v ((s v).erase (v, t))) = commTemporalGraph s := by
  refine TemporalGraph.ext_labels fun e ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    ext k
    simp only [mem_commTemporalGraph_labels]
    constructor <;> rintro ⟨hxy, h1 | h2⟩
    · refine ⟨hxy, Or.inl ?_⟩
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self] at h1; exact Finset.mem_of_mem_erase h1
      · rwa [Function.update_of_ne hxv] at h1
    · refine ⟨hxy, Or.inr ?_⟩
      by_cases hyv : y = v
      · subst hyv; rw [Function.update_self] at h2; exact Finset.mem_of_mem_erase h2
      · rwa [Function.update_of_ne hyv] at h2
    · refine ⟨hxy, Or.inl ?_⟩
      by_cases hxv : x = v
      · subst hxv
        rw [Function.update_self]
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hxy (congrArg Prod.fst heq).symm, h1⟩
      · rwa [Function.update_of_ne hxv]
    · refine ⟨hxy, Or.inr ?_⟩
      by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self]
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hxy (congrArg Prod.fst heq), h2⟩
      · rwa [Function.update_of_ne hyv]

private lemma commTemporalGraph_erase_doubleBought {W : Type*} [DecidableEq W] (s : Profile W)
    {u v : W} {t : ℕ} (huv : u ≠ v) (hvu : (u, t) ∈ s v) :
    commTemporalGraph (Function.update s u ((s u).erase (v, t))) = commTemporalGraph s := by
  refine TemporalGraph.ext_labels fun e ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    ext k
    simp only [mem_commTemporalGraph_labels]
    constructor <;> rintro ⟨hxy, h1 | h2⟩
    · refine ⟨hxy, Or.inl ?_⟩
      by_cases hxu : x = u
      · subst hxu; rw [Function.update_self] at h1; exact Finset.mem_of_mem_erase h1
      · rwa [Function.update_of_ne hxu] at h1
    · refine ⟨hxy, Or.inr ?_⟩
      by_cases hyu : y = u
      · subst hyu; rw [Function.update_self] at h2; exact Finset.mem_of_mem_erase h2
      · rwa [Function.update_of_ne hyu] at h2
    · refine ⟨hxy, ?_⟩
      by_cases hxu : x = u
      · subst hxu
        by_cases hpk : (y, k) = (v, t)
        · rcases Prod.mk.inj hpk with ⟨rfl, rfl⟩
          right; rwa [Function.update_of_ne (Ne.symm huv)]
        · left; rw [Function.update_self]; exact Finset.mem_erase.mpr ⟨hpk, h1⟩
      · left; rwa [Function.update_of_ne hxu]
    · refine ⟨hxy, ?_⟩
      by_cases hyu : y = u
      · subst hyu
        by_cases hpk : (x, k) = (v, t)
        · rcases Prod.mk.inj hpk with ⟨rfl, rfl⟩
          left; rwa [Function.update_of_ne (Ne.symm huv)]
        · right; rw [Function.update_self]; exact Finset.mem_erase.mpr ⟨hpk, h2⟩
      · right; rwa [Function.update_of_ne hyu]

/-- In any out-Nash equilibrium with `α > 0`, no player buys a self-loop. -/
theorem IsOutNash.noSelfLoops {α : ℝ} (hα : 0 < α) {s : Profile V} (hne : IsOutNash α s) :
    s.NoSelfLoops := by
  intro v t hmem
  have hle := hne v ((s v).erase (v, t))
  have hsame := commTemporalGraph_erase_selfLoop s v t
  have hconn := hne.temporallyConnected
  rw [outPlayerECost_eq_ofReal hα.le (hconn v),
    outPlayerECost_eq_ofReal hα.le (by rw [hsame]; exact hconn v),
    ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα.le _ _),
    outPlayerCost_eq, outPlayerCost_eq, hsame, Function.update_self] at hle
  have hcard : (((s v).erase (v, t)).card : ℝ) + 1 = ((s v).card : ℝ) :=
    card_erase_add_one_real hmem
  nlinarith

/-- In any in-Nash equilibrium with `α > 0`, no player buys a self-loop. -/
theorem IsInNash.noSelfLoops {α : ℝ} (hα : 0 < α) {s : Profile V} (hne : IsInNash α s) :
    s.NoSelfLoops := by
  intro v t hmem
  have hle := hne v ((s v).erase (v, t))
  have hsame := commTemporalGraph_erase_selfLoop s v t
  have hconn := hne.temporallyConnected
  rw [inPlayerECost_eq_ofReal hα.le (fun u ↦ hconn u v),
    inPlayerECost_eq_ofReal hα.le (fun u ↦ by rw [hsame]; exact hconn u v),
    ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα.le _ _),
    inPlayerCost_eq, inPlayerCost_eq, hsame, Function.update_self] at hle
  have hcard : (((s v).erase (v, t)).card : ℝ) + 1 = ((s v).card : ℝ) :=
    card_erase_add_one_real hmem
  nlinarith

/-- In any out-Nash equilibrium with `α > 0`, no edge-time pair is bought by both endpoints
(`main.tex:338`). -/
theorem IsOutNash.noDoubleBought {α : ℝ} (hα : 0 < α) {s : Profile V} (hne : IsOutNash α s) :
    s.NoDoubleBought := by
  intro u v t huv hvu
  by_cases heq : u = v
  · subst heq; exact hne.noSelfLoops hα u t huv
  have hle := hne u ((s u).erase (v, t))
  have hsame := commTemporalGraph_erase_doubleBought s heq hvu
  have hconn := hne.temporallyConnected
  rw [outPlayerECost_eq_ofReal hα.le (hconn u),
    outPlayerECost_eq_ofReal hα.le (by rw [hsame]; exact hconn u),
    ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα.le _ _),
    outPlayerCost_eq, outPlayerCost_eq, hsame, Function.update_self] at hle
  have hcard : (((s u).erase (v, t)).card : ℝ) + 1 = ((s u).card : ℝ) :=
    card_erase_add_one_real huv
  nlinarith

/-- In any in-Nash equilibrium with `α > 0`, no edge-time pair is bought by both endpoints
(`main.tex:338`). -/
theorem IsInNash.noDoubleBought {α : ℝ} (hα : 0 < α) {s : Profile V} (hne : IsInNash α s) :
    s.NoDoubleBought := by
  intro u v t huv hvu
  by_cases heq : u = v
  · subst heq; exact hne.noSelfLoops hα u t huv
  have hle := hne u ((s u).erase (v, t))
  have hsame := commTemporalGraph_erase_doubleBought s heq hvu
  have hconn := hne.temporallyConnected
  rw [inPlayerECost_eq_ofReal hα.le (fun w ↦ hconn w u),
    inPlayerECost_eq_ofReal hα.le (fun w ↦ by rw [hsame]; exact hconn w u),
    ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα.le _ _),
    inPlayerCost_eq, inPlayerCost_eq, hsame, Function.update_self] at hle
  have hcard : (((s u).erase (v, t)).card : ℝ) + 1 = ((s u).card : ℝ) :=
    card_erase_add_one_real huv
  nlinarith

/-- Every out-Nash equilibrium with `α > 0` has simple labelling (`|λ(e)| = 1` on every edge). -/
theorem IsOutNash.isSimpleLabelling {α : ℝ} (hα : 0 < α) {s : Profile V} (hne : IsOutNash α s) :
    (commTemporalGraph s).IsSimpleLabelling := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have hpos : 0 < ((commTemporalGraph s).labels s(u, v)).card :=
      Finset.card_pos.mpr ((commTemporalGraph s).adj_iff_labels_nonempty.mp he).2
    by_contra hne1
    have htwo : 1 < ((commTemporalGraph s).labels s(u, v)).card := by omega
    obtain ⟨t₁, ht₁, t₂, ht₂, hne12⟩ := Finset.one_lt_card.mp htwo
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ ht₂ t₁ ht₁ hne12.symm (lt_of_le_of_ne (not_lt.mp hlt) hne12.symm)
    have ht₂' := (mem_commTemporalGraph_labels s).mp ht₂
    have ht₁' := (mem_commTemporalGraph_labels s).mp ht₁
    wlog hbuy : (v, t₂) ∈ s u generalizing u v
    · exact this v u (by simpa [Sym2.eq_swap] using he)
        (by simpa [Sym2.eq_swap] using hpos) (by simpa [Sym2.eq_swap] using hne1)
        (by simpa [Sym2.eq_swap] using htwo) (by simpa [Sym2.eq_swap] using ht₁)
        (by simpa [Sym2.eq_swap] using ht₂)
        ⟨ht₂'.1.symm, ht₂'.2.symm⟩ ⟨ht₁'.1.symm, ht₁'.2.symm⟩
        (ht₂'.2.resolve_left hbuy)
    let s' := Function.update s u ((s u).erase (v, t₂))
    have hagree : ∀ x y : V, x ≠ u → y ≠ u →
        (commTemporalGraph s).labels s(x, y) = (commTemporalGraph s').labels s(x, y) := by
      intro x y hx hy
      ext k
      simp [s', mem_commTemporalGraph_labels, Function.update_of_ne hx, Function.update_of_ne hy]
    have ht₁_s' : t₁ ∈ (commTemporalGraph s').labels s(u, v) := by
      rw [mem_commTemporalGraph_labels]
      refine ⟨ht₁'.1, ?_⟩
      rcases ht₁'.2 with h1 | h2
      · left
        simp only [s', Function.update_self, Finset.mem_erase]
        exact ⟨fun heq ↦ hne12 (congrArg Prod.snd heq), h1⟩
      · right
        simp only [s', Function.update_of_ne ht₁'.1.symm]
        exact h2
    have hdist_le : ∀ w : V,
        temporalEDist (commTemporalGraph s') u w ≤ temporalEDist (commTemporalGraph s) u w := by
      intro w
      refine le_temporalEDist fun p ↦ ?_
      cases hsteps : p.steps with
      | nil =>
        have heq : u = w := by simpa [hsteps] using p.end_eq
        subst heq; simp
      | cons hd tl =>
        rcases hd with ⟨b, tb⟩
        by_cases hbt : b = v ∧ tb = t₂
        · rcases hbt with ⟨rfl, rfl⟩
          obtain ⟨q, hqlen⟩ := p.replace_first_time hsteps hlt.le ht₁_s' hagree
          rw [← hqlen]
          exact temporalEDist_le_length q
        · have htb_s' : tb ∈ (commTemporalGraph s').labels s(u, b) := by
            have hval := p.valid; rw [hsteps] at hval
            have hv' := (mem_commTemporalGraph_labels s).mp hval.1
            rw [mem_commTemporalGraph_labels]
            refine ⟨hv'.1, ?_⟩
            rcases hv'.2 with h1 | h2
            · left
              simp only [s', Function.update_self, Finset.mem_erase]
              exact ⟨fun heq ↦ hbt ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩, h1⟩
            · right
              simp only [s', Function.update_of_ne hv'.1.symm]
              exact h2
          obtain ⟨q, hqlen⟩ := p.replace_first_time hsteps le_rfl htb_s' hagree
          rw [← hqlen]
          exact temporalEDist_le_length q
    have hconn := hne.temporallyConnected
    have hreach' : ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s') u w) := fun w ↦
      temporalEDist_ne_top_iff.mp
        (ne_top_of_le_ne_top (temporalEDist_ne_top_iff.mpr (hconn u w)) (hdist_le w))
    have hle := hne u ((s u).erase (v, t₂))
    change outPlayerECost α s u ≤ outPlayerECost α s' u at hle
    rw [outPlayerECost_eq_ofReal hα.le (hconn u),
      outPlayerECost_eq_ofReal hα.le hreach',
      ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα.le _ _),
      outPlayerCost_eq, outPlayerCost_eq] at hle
    have hsum_le : ∑ w : V, (temporalDist (commTemporalGraph s') u w : ℝ) ≤
        ∑ w : V, (temporalDist (commTemporalGraph s) u w : ℝ) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hd := hdist_le w
      rw [← coe_temporalDist_of_nonempty (hreach' w),
        ← coe_temporalDist_of_nonempty (hconn u w)] at hd
      exact_mod_cast (Nat.cast_le (α := ℕ∞)).mp hd
    have hcard : (((s u).erase (v, t₂)).card : ℝ) + 1 = ((s u).card : ℝ) :=
      card_erase_add_one_real hbuy
    rw [show s' u = (s u).erase (v, t₂) from Function.update_self ..] at hle
    nlinarith

/-- Every in-Nash equilibrium with `α > 0` has simple labelling (`|λ(e)| = 1` on every edge). -/
theorem IsInNash.isSimpleLabelling {α : ℝ} (hα : 0 < α) {s : Profile V} (hne : IsInNash α s) :
    (commTemporalGraph s).IsSimpleLabelling := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have hpos : 0 < ((commTemporalGraph s).labels s(u, v)).card :=
      Finset.card_pos.mpr ((commTemporalGraph s).adj_iff_labels_nonempty.mp he).2
    by_contra hne1
    have htwo : 1 < ((commTemporalGraph s).labels s(u, v)).card := by omega
    obtain ⟨t₁, ht₁, t₂, ht₂, hne12⟩ := Finset.one_lt_card.mp htwo
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ ht₂ t₁ ht₁ hne12.symm (lt_of_le_of_ne (not_lt.mp hlt) hne12.symm)
    have ht₂' := (mem_commTemporalGraph_labels s).mp ht₂
    have ht₁' := (mem_commTemporalGraph_labels s).mp ht₁
    wlog hbuy : (v, t₁) ∈ s u generalizing u v
    · exact this v u (by simpa [Sym2.eq_swap] using he)
        (by simpa [Sym2.eq_swap] using hpos) (by simpa [Sym2.eq_swap] using hne1)
        (by simpa [Sym2.eq_swap] using htwo) (by simpa [Sym2.eq_swap] using ht₁)
        (by simpa [Sym2.eq_swap] using ht₂)
        ⟨ht₂'.1.symm, ht₂'.2.symm⟩ ⟨ht₁'.1.symm, ht₁'.2.symm⟩
        (ht₁'.2.resolve_left hbuy)
    let s' := Function.update s u ((s u).erase (v, t₁))
    have hagree : ∀ x y : V, x ≠ u → y ≠ u →
        (commTemporalGraph s).labels s(x, y) = (commTemporalGraph s').labels s(x, y) := by
      intro x y hx hy
      ext k
      simp [s', mem_commTemporalGraph_labels, Function.update_of_ne hx, Function.update_of_ne hy]
    have ht₂_s' : t₂ ∈ (commTemporalGraph s').labels s(v, u) := by
      rw [mem_commTemporalGraph_labels]
      refine ⟨ht₂'.1.symm, ?_⟩
      rcases ht₂'.2 with h1 | h2
      · right
        simp only [s', Function.update_self, Finset.mem_erase]
        exact ⟨fun heq ↦ hne12 (congrArg Prod.snd heq).symm, h1⟩
      · left
        simp only [s', Function.update_of_ne ht₂'.1.symm]
        exact h2
    have hdist_le : ∀ w : V,
        temporalEDist (commTemporalGraph s') w u ≤ temporalEDist (commTemporalGraph s) w u := by
      intro w
      refine le_temporalEDist fun p ↦ ?_
      cases hsteps : p.steps using List.reverseRecOn with
      | nil =>
        have heq : w = u := by simpa [hsteps] using p.end_eq
        subst heq; simp
      | append_singleton pre last =>
        rcases last with ⟨lu, tl⟩
        have hlu : lu = u := by
          have := p.end_eq; rw [hsteps, endVertex_append_singleton] at this; exact this
        rcases hlu with rfl
        let b := endVertex w pre
        by_cases hbt : b = v ∧ tl = t₁
        · rcases hbt with ⟨rfl, rfl⟩
          obtain ⟨q, hqlen⟩ := p.replace_last_time hsteps hlt.le ht₂_s' hagree
          rw [← hqlen]
          exact temporalEDist_le_length q
        · have htl_val : tl ∈ (commTemporalGraph s).labels s(b, lu) := by
            have hv := p.valid; rw [hsteps] at hv
            change tl ∈ (commTemporalGraph s).labels s(endVertex w pre, lu)
            clear * - hv
            induction pre generalizing w with
            | nil => exact hv.1
            | cons hd tl' ih => exact ih hd.1 hv.2
          have htl_s' : tl ∈ (commTemporalGraph s').labels s(b, lu) := by
            have hv' := (mem_commTemporalGraph_labels s).mp htl_val
            rw [mem_commTemporalGraph_labels]
            refine ⟨hv'.1, ?_⟩
            rcases hv'.2 with h1 | h2
            · left
              simp only [s', Function.update_of_ne hv'.1]
              exact h1
            · right
              simp only [s', Function.update_self, Finset.mem_erase]
              exact ⟨fun heq ↦ hbt ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩, h2⟩
          obtain ⟨q, hqlen⟩ := p.replace_last_time hsteps le_rfl htl_s' hagree
          rw [← hqlen]
          exact temporalEDist_le_length q
    have hconn := hne.temporallyConnected
    have hreach' : ∀ w : V, Nonempty (TemporalPath (commTemporalGraph s') w u) := fun w ↦
      temporalEDist_ne_top_iff.mp
        (ne_top_of_le_ne_top (temporalEDist_ne_top_iff.mpr (hconn w u)) (hdist_le w))
    have hle := hne u ((s u).erase (v, t₁))
    change inPlayerECost α s u ≤ inPlayerECost α s' u at hle
    rw [inPlayerECost_eq_ofReal hα.le (fun w ↦ hconn w u),
      inPlayerECost_eq_ofReal hα.le hreach',
      ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα.le _ _),
      inPlayerCost_eq, inPlayerCost_eq] at hle
    have hsum_le : ∑ w : V, (temporalDist (commTemporalGraph s') w u : ℝ) ≤
        ∑ w : V, (temporalDist (commTemporalGraph s) w u : ℝ) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hd := hdist_le w
      rw [← coe_temporalDist_of_nonempty (hreach' w),
        ← coe_temporalDist_of_nonempty (hconn w u)] at hd
      exact_mod_cast (Nat.cast_le (α := ℕ∞)).mp hd
    have hcard : (((s u).erase (v, t₁)).card : ℝ) + 1 = ((s u).card : ℝ) :=
      card_erase_add_one_real hbuy
    rw [show s' u = (s u).erase (v, t₁) from Function.update_self ..] at hle
    nlinarith

/-! ### Universal Social-Cost Lower Bound (`main.tex:550-558`) -/

private lemma sum_diamLowerTerm {W : Type*} [Fintype W] [DecidableEq W]
    (G : TemporalGraph W) [DecidableRel G.graph.Adj] :
    (∑ u : W, ∑ v : W,
        ((if u = v then (0 : ℝ) else 2) - if G.graph.Adj u v then 1 else 0)) =
      2 * (Fintype.card W : ℝ) * ((Fintype.card W - 1 : ℕ) : ℝ) -
        2 * (G.graph.edgeSet.ncard : ℝ) := by
  simp only [Finset.sum_sub_distrib]
  have h1 : (∑ u : W, ∑ v : W, if u = v then (0 : ℝ) else 2) =
      2 * (Fintype.card W : ℝ) * ((Fintype.card W - 1 : ℕ) : ℝ) := by
    have hinner : ∀ u : W, (∑ v : W, if u = v then (0 : ℝ) else 2) =
        2 * ((Fintype.card W - 1 : ℕ) : ℝ) := fun u ↦ by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), ite_eq_left rfl, add_zero,
        Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.ne_of_mem_erase hv).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        nsmul_eq_mul, mul_comm]
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 : (∑ u : W, ∑ v : W, if G.graph.Adj u v then (1 : ℝ) else 0) =
      2 * (G.graph.edgeSet.ncard : ℝ) := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← G.graph.neighborFinset_eq_filter, G.graph.card_neighborFinset_eq_degree]
    rw [← G.graph.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast G.graph.sum_degrees_eq_twice_card_edges
  rw [h1, h2]

omit [DecidableEq V] in
/-- Exact pairwise distance sum lower bound for any temporally connected temporal graph:
`2 n (n - 1) - 2 |E| ≤ ∑_{u, v} d_𝒢(u, v)` (`main.tex:550-558`). -/
theorem sum_temporalDist_ge {G : TemporalGraph V} (hconn : G.TemporallyConnected) :
    2 * (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) -
        2 * (G.graph.edgeSet.ncard : ℝ) ≤
      ∑ u : V, ∑ v : V, (temporalDist G u v : ℝ) := by
  classical
  rw [← sum_diamLowerTerm G]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.graph.Adj u v
    · norm_num [huv, hadj, temporalDist_eq_one_of_adj hadj]
    · simp only [huv, ↓reduceIte, hadj, sub_zero]
      exact_mod_cast two_le_temporalDist_of_not_adj (hconn u v) huv hadj

omit [DecidableEq V] in
/-- Equality characterization in `sum_temporalDist_ge`: the pairwise distance sum equals
`2 n (n - 1) - 2 |E|` iff `temporalDist G u v ≤ 2` for all `u, v` (`main.tex:558`). -/
theorem sum_temporalDist_eq_iff_diam_le_two {G : TemporalGraph V} (hconn : G.TemporallyConnected) :
    (∑ u : V, ∑ v : V, (temporalDist G u v : ℝ)) =
        2 * (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) -
          2 * (G.graph.edgeSet.ncard : ℝ) ↔
      ∀ u v : V, temporalDist G u v ≤ 2 := by
  classical
  let term : V → V → ℝ := fun u v ↦ (if u = v then 0 else 2) - if G.graph.Adj u v then 1 else 0
  have hle : ∀ u v : V, term u v ≤ (temporalDist G u v : ℝ) := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [term]
    · by_cases hadj : G.graph.Adj u v
      · norm_num [term, huv, hadj, temporalDist_eq_one_of_adj hadj]
      · simp only [term, huv, ↓reduceIte, hadj, sub_zero]
        exact_mod_cast two_le_temporalDist_of_not_adj (hconn u v) huv hadj
  rw [← sum_diamLowerTerm G, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle u v]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_sum_iff_of_le fun v _ ↦ hle _ v]
  refine forall₂_congr fun u v ↦ ?_
  rw [le_antisymm_iff]
  simp only [hle u v, true_and]
  by_cases huv : u = v
  · subst huv; simp [term]
  · by_cases hadj : G.graph.Adj u v
    · norm_num [term, huv, hadj, temporalDist_eq_one_of_adj hadj]
    · simp only [term, huv, ↓reduceIte, hadj, sub_zero]
      exact_mod_cast Iff.rfl

omit [DecidableEq V] in
/-- Universal social cost lower bound (`main.tex:554-555`):
for any temporally connected temporal graph `G` and `0 ≤ α`,
`2 n (n - 1) + (α - 2) |E| ≤ graphCost α G`. -/
theorem graphCost_ge_two_mul_add {α : ℝ} (hα : 0 ≤ α) {G : TemporalGraph V}
    (hconn : G.TemporallyConnected) :
    2 * (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) +
        (α - 2) * (G.graph.edgeSet.ncard : ℝ) ≤
      graphCost α G := by
  classical
  have hd := sum_temporalDist_ge hconn
  have hl : (G.graph.edgeSet.ncard : ℝ) ≤ (G.totalLabels : ℝ) := by
    rw [← G.graph.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast G.card_edgeFinset_le_totalLabels
  rw [graphCost_eq]
  nlinarith

omit [DecidableEq V] in
/-- For any `α : ℝ`, `2 n (n - 1) + (α - 2) * totalLabels ≤ graphCost α G` even without simple
labelling (since `|E| ≤ totalLabels`). -/
theorem graphCost_ge_two_mul_add_totalLabels (α : ℝ) {G : TemporalGraph V}
    (hconn : G.TemporallyConnected) :
    2 * (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) +
        (α - 2) * (G.totalLabels : ℝ) ≤
      graphCost α G := by
  classical
  have hd := sum_temporalDist_ge hconn
  have hl : (G.graph.edgeSet.ncard : ℝ) ≤ (G.totalLabels : ℝ) := by
    rw [← G.graph.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast G.card_edgeFinset_le_totalLabels
  rw [graphCost_eq]
  nlinarith

/-! ### All-Zero Complete Profile, Finiteness of `PoA`/`PoS`, and Equiv Invariance -/

/-- Oriented all-zero complete profile on `Fin n`: player `i` buys `(j, 0)` for every `j > i`. -/
def allZeroCompleteProfile (n : ℕ) : Profile (Fin n) :=
  fun i ↦ (Finset.univ.filter (fun j : Fin n ↦ i < j)).image (fun j ↦ (j, 0))

/-- In `allZeroCompleteProfile n`, every edge between distinct vertices has unique label `0`. -/
lemma mem_labels_allZeroComplete (n : ℕ) {i j : Fin n} {t : ℕ} :
    t ∈ (commTemporalGraph (allZeroCompleteProfile n)).labels s(i, j) ↔ i ≠ j ∧ t = 0 := by
  rw [mem_commTemporalGraph_labels]
  constructor
  · rintro ⟨hij, h1 | h2⟩
    · simp only [allZeroCompleteProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1
      rcases h1 with ⟨_, _, heq⟩
      exact ⟨hij, (congrArg Prod.snd heq).symm⟩
    · simp only [allZeroCompleteProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at h2
      rcases h2 with ⟨_, _, heq⟩
      exact ⟨hij, (congrArg Prod.snd heq).symm⟩
  · rintro ⟨hij, rfl⟩
    refine ⟨hij, ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · left
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, rfl⟩
    · right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩, rfl⟩

/-- `allZeroCompleteProfile n` has no self-loops. -/
lemma noSelfLoops_allZeroComplete (n : ℕ) : (allZeroCompleteProfile n).NoSelfLoops := by
  intro i t hmem
  simp only [allZeroCompleteProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hmem
  rcases hmem with ⟨j, hlt, heq⟩
  have hij : j = i := congrArg Prod.fst heq
  subst hij
  exact lt_irrefl _ hlt

/-- `allZeroCompleteProfile n` has no double-bought edge-time labels. -/
lemma noDoubleBought_allZeroComplete (n : ℕ) : (allZeroCompleteProfile n).NoDoubleBought := by
  intro i j t h1 h2
  simp only [allZeroCompleteProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at h1 h2
  rcases h1 with ⟨j', hlt1, heq1⟩
  rcases h2 with ⟨i', hlt2, heq2⟩
  have h1' : j' = j := congrArg Prod.fst heq1
  have h2' : i' = i := congrArg Prod.fst heq2
  subst h1'; subst h2'
  exact lt_asymm hlt1 hlt2

/-- The communication graph of `allZeroCompleteProfile n` is the complete graph `⊤`. -/
lemma commGraph_allZeroComplete (n : ℕ) :
    (commTemporalGraph (allZeroCompleteProfile n)).graph = ⊤ := by
  ext i j
  simp only [SimpleGraph.top_adj]
  constructor
  · intro h; exact ((commTemporalGraph _).adj_iff_labels_nonempty.mp h).1
  · intro hij
    exact (commTemporalGraph _).adj_of_mem_labels ((mem_labels_allZeroComplete n).mpr ⟨hij, rfl⟩)

/-- `allZeroCompleteProfile n` has simple labelling. -/
lemma isSimpleLabelling_allZeroComplete (n : ℕ) :
    (commTemporalGraph (allZeroCompleteProfile n)).IsSimpleLabelling := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := ((commTemporalGraph _).adj_iff_labels_nonempty.mp he).1
    have hset : (commTemporalGraph (allZeroCompleteProfile n)).labels s(i, j) = {0} := by
      ext t; simp [mem_labels_allZeroComplete, hij]
    rw [hset, Finset.card_singleton]

/-- `allZeroCompleteProfile n` is temporally connected. -/
lemma temporallyConnected_allZeroComplete (n : ℕ) :
    (commTemporalGraph (allZeroCompleteProfile n)).TemporallyConnected := by
  intro u v
  by_cases huv : u = v
  · subst huv; exact ⟨TemporalPath.nil _ u⟩
  · exact ⟨TemporalPath.single ((mem_labels_allZeroComplete n).mpr ⟨huv, rfl⟩)⟩

/-- Exact social cost of `allZeroCompleteProfile n`:
`(α / 2 + 1) * n * (n - 1)` (`main.tex:554`). -/
theorem socialCost_allZeroComplete (α : ℝ) (n : ℕ) :
    socialCost α (allZeroCompleteProfile n) =
      (α / 2 + 1) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
  rw [socialCost_eq_graphCost (noSelfLoops_allZeroComplete n) (noDoubleBought_allZeroComplete n),
    graphCost_eq]
  have hsimple := isSimpleLabelling_allZeroComplete n
  have htot : (commTemporalGraph (allZeroCompleteProfile n)).totalLabels = n.choose 2 := by
    classical
    rw [TemporalGraph.totalLabels_eq_card_edgeFinset_of_simple hsimple]
    have hcard : (commTemporalGraph (allZeroCompleteProfile n)).graph.edgeFinset.card =
        (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
      congr 1; ext e; simp [commGraph_allZeroComplete]
    rw [hcard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2R : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hdist : (∑ u : Fin n, ∑ v : Fin n,
      (temporalDist (commTemporalGraph (allZeroCompleteProfile n)) u v : ℝ)) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have hinner : ∀ u : Fin n, (∑ v : Fin n,
        (temporalDist (commTemporalGraph (allZeroCompleteProfile n)) u v : ℝ)) =
        ((n - 1 : ℕ) : ℝ) := by
      intro u
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), temporalDist_self, Nat.cast_zero,
        add_zero]
      have hcongr : ∀ v ∈ Finset.univ.erase u,
          (temporalDist (commTemporalGraph (allZeroCompleteProfile n)) u v : ℝ) = 1 := by
        intro v hv
        have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        have hadj : (commTemporalGraph (allZeroCompleteProfile n)).graph.Adj u v := by
          rw [commGraph_allZeroComplete]; exact huv
        simp [temporalDist_eq_one_of_adj hadj]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htot, hchoose, hdist]
  ring

/-- **All-zero complete graph is an out-Nash equilibrium for every `α ≥ 0` and `n`**:
because every edge bought by other players has time label `0`, no strictly increasing temporal path
of length `≥ 2` from `i` can traverse an edge not touching `i`; hence `i` must buy an edge to every
`j > i` to maintain finite out-reachability cost. -/
theorem isOutNash_allZeroComplete {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    IsOutNash α (allZeroCompleteProfile n) := by
  intro i a
  let s := allZeroCompleteProfile n
  let s' := Function.update s i a
  by_cases hreach : ∀ j : Fin n, Nonempty (TemporalPath (commTemporalGraph s') i j)
  · have hmust : ∀ j : Fin n, i < j → ∃ t : ℕ, (j, t) ∈ a := by
      intro j hij
      obtain ⟨p⟩ := hreach j
      cases hsteps : p.steps with
      | nil =>
        have heq := p.end_eq; rw [hsteps] at heq; exact absurd heq (ne_of_lt hij)
      | cons hd tl =>
        rcases hd with ⟨w, t₁⟩
        cases tl with
        | nil =>
          have heq := p.end_eq; rw [hsteps] at heq
          change w = j at heq; subst heq
          have hv := p.valid; rw [hsteps] at hv
          have hm := (mem_commTemporalGraph_labels s').mp hv.1
          rcases hm.2 with h1 | h2
          · simp only [s', Function.update_self] at h1; exact ⟨t₁, h1⟩
          · simp only [s', Function.update_of_ne (ne_of_gt hij)] at h2
            simp only [s, allZeroCompleteProfile, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at h2
            rcases h2 with ⟨k, hjk, heq⟩
            have hki : k = i := congrArg Prod.fst heq
            subst hki
            exact absurd (lt_trans hij hjk) (lt_irrefl _)
        | cons hd2 tl2 =>
          rcases hd2 with ⟨w₂, t₂⟩
          have hst := p.strict_times
          rw [hsteps, walkTimes_cons, walkTimes_cons, List.pairwise_cons] at hst
          have hlt12 : t₁ < t₂ := hst.1 t₂ List.mem_cons_self
          have hu_not : i ∉ walkVertices w ((w₂, t₂) :: tl2) :=
            not_mem_tail_of_temporalPath p hsteps
          rw [walkVertices_cons, walkVertices_eq_cons_map] at hu_not
          simp only [List.mem_cons, not_or] at hu_not
          have hw_ne : w ≠ i := Ne.symm hu_not.1
          have hw2_ne : w₂ ≠ i := Ne.symm hu_not.2.1
          have hv := p.valid; rw [hsteps] at hv
          have ht2_mem := (mem_commTemporalGraph_labels s').mp hv.2.1
          have ht2_s : t₂ ∈ (commTemporalGraph s).labels s(w, w₂) := by
            rw [mem_commTemporalGraph_labels]
            refine ⟨ht2_mem.1, ?_⟩
            simpa [s', Function.update_of_ne hw_ne, Function.update_of_ne hw2_ne] using ht2_mem.2
          have ht2_zero : t₂ = 0 := ((mem_labels_allZeroComplete n).mp ht2_s).2
          omega
    have hcard : (s i).card ≤ a.card := by
      have hsub : (Finset.univ.filter (fun j : Fin n ↦ i < j)) ⊆ a.image Prod.fst := by
        intro j hj
        rw [Finset.mem_filter] at hj
        obtain ⟨t, ht⟩ := hmust j hj.2
        exact Finset.mem_image.mpr ⟨(j, t), ht, rfl⟩
      have hs_card : (s i).card = (Finset.univ.filter (fun j : Fin n ↦ i < j)).card := by
        unfold s allZeroCompleteProfile
        exact Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)
      rw [hs_card]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hconn_s := temporallyConnected_allZeroComplete n
    rw [outPlayerECost_eq_ofReal hα (hconn_s i), outPlayerECost_eq_ofReal hα hreach,
      ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα _ _),
      outPlayerCost_eq, outPlayerCost_eq]
    have hsum_le : ∑ j : Fin n, (temporalDist (commTemporalGraph s) i j : ℝ) ≤
        ∑ j : Fin n, (temporalDist (commTemporalGraph s') i j : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hadj : (commTemporalGraph s).graph.Adj i j := by
          rw [commGraph_allZeroComplete]; exact hij
        rw [temporalDist_eq_one_of_adj hadj]
        exact_mod_cast one_le_temporalDist_of_ne (hreach j) hij
    have hcardR : ((s i).card : ℝ) ≤ ((s' i).card : ℝ) := by
      simp only [s', Function.update_self]; exact_mod_cast hcard
    nlinarith
  · have htop : outPlayerECost α s' i = ⊤ := by
      by_contra hne
      exact hreach (outPlayerECost_ne_top_iff.mp hne)
    rw [htop]
    exact le_top

private lemma socialCost_le_cubic_of_simple {α : ℝ} (hα : 0 < α) {s : Profile V}
    (hconn : (commTemporalGraph s).TemporallyConnected) (hloop : s.NoSelfLoops)
    (hdbl : s.NoDoubleBought) (hsimp : (commTemporalGraph s).IsSimpleLabelling) :
    socialCost α s ≤ α * ((Fintype.card V : ℝ) ^ 2) + (Fintype.card V : ℝ) ^ 3 := by
  rw [socialCost_eq_graphCost hloop hdbl, graphCost_eq]
  have htot : (commTemporalGraph s).totalLabels ≤ Fintype.card V * Fintype.card V := by
    classical
    rw [TemporalGraph.totalLabels_eq_card_edgeFinset_of_simple hsimp]
    have h1 : (commTemporalGraph s).graph.edgeFinset.card ≤
        (⊤ : SimpleGraph V).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
    have h2 : (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 :=
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two
    have h3 : (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    exact h1.trans (h2.le.trans h3)
  have hdist : ∑ u : V, ∑ v : V, (temporalDist (commTemporalGraph s) u v : ℝ) ≤
      (Fintype.card V : ℝ) ^ 3 := by
    calc ∑ u : V, ∑ v : V, (temporalDist (commTemporalGraph s) u v : ℝ)
        ≤ ∑ _u : V, ∑ _v : V, (Fintype.card V : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          exact_mod_cast (temporalDist_lt_card (hconn u v)).le
      _ = (Fintype.card V : ℝ) ^ 3 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have htotR : ((commTemporalGraph s).totalLabels : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have : ((commTemporalGraph s).totalLabels : ℝ) ≤
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast htot
    linarith [sq (Fintype.card V : ℝ)]
  nlinarith

/-- Uniform upper bound on the social cost of any out-Nash equilibrium (`α > 0`), hence
`worstOutNashECost ≠ ⊤`. -/
theorem worstOutNashECost_ne_top {α : ℝ} (hα : 0 < α) :
    worstOutNashECost α V ≠ ⊤ := by
  let B : ℝ := α * ((Fintype.card V : ℝ) ^ 2) + (Fintype.card V : ℝ) ^ 3
  have hle : worstOutNashECost α V ≤ ENNReal.ofReal B := by
    refine worstOutNashECost_le fun s hs ↦ ?_
    rw [socialECost_eq_ofReal hα.le hs.temporallyConnected]
    exact ENNReal.ofReal_le_ofReal (socialCost_le_cubic_of_simple hα hs.temporallyConnected
      (hs.noSelfLoops hα) (hs.noDoubleBought hα) (hs.isSimpleLabelling hα))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Uniform upper bound on the social cost of any in-Nash equilibrium (`α > 0`), hence
`worstInNashECost ≠ ⊤`. -/
theorem worstInNashECost_ne_top {α : ℝ} (hα : 0 < α) :
    worstInNashECost α V ≠ ⊤ := by
  let B : ℝ := α * ((Fintype.card V : ℝ) ^ 2) + (Fintype.card V : ℝ) ^ 3
  have hle : worstInNashECost α V ≤ ENNReal.ofReal B := by
    refine worstInNashECost_le fun s hs ↦ ?_
    rw [socialECost_eq_ofReal hα.le hs.temporallyConnected]
    exact ENNReal.ofReal_le_ofReal (socialCost_le_cubic_of_simple hα hs.temporallyConnected
      (hs.noSelfLoops hα) (hs.noDoubleBought hα) (hs.isSimpleLabelling hα))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Optimal social cost is strictly positive whenever `2 ≤ |V|` and `0 < α`. -/
theorem optSocialCost_pos {α : ℝ} (hα : 0 < α) (hn : 2 ≤ Fintype.card V) :
    0 < optSocialCost α V := by
  have hlb : ENNReal.ofReal 2 ≤ optSocialECost α V := by
    refine le_optSocialECost fun s ↦ ?_
    by_cases hconn : (commTemporalGraph s).TemporallyConnected
    · rw [socialECost_eq_ofReal hα.le hconn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge := graphCost_le_socialCost hα.le s
      have h2 : (2 : ℝ) ≤ graphCost α (commTemporalGraph s) := by
        rw [graphCost_eq]
        obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
        have hduv : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) u v : ℝ) := by
          exact_mod_cast one_le_temporalDist_of_ne (hconn u v) huv
        have hdvu : (1 : ℝ) ≤ (temporalDist (commTemporalGraph s) v u : ℝ) := by
          exact_mod_cast one_le_temporalDist_of_ne (hconn v u) huv.symm
        have hsum_u : (1 : ℝ) ≤ ∑ w : V, (temporalDist (commTemporalGraph s) u w : ℝ) :=
          hduv.trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ v))
        have hsum_v : (1 : ℝ) ≤ ∑ w : V, (temporalDist (commTemporalGraph s) v w : ℝ) :=
          hdvu.trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ u))
        have hpair : ∑ x ∈ ({u, v} : Finset V),
            ∑ w : V, (temporalDist (commTemporalGraph s) x w : ℝ) ≤
            ∑ x : V, ∑ w : V, (temporalDist (commTemporalGraph s) x w : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        rw [Finset.sum_pair huv] at hpair
        have h1 : 0 ≤ α * ((commTemporalGraph s).totalLabels : ℝ) := by positivity
        linarith
      linarith
    · rw [socialECost_eq_top_of_not_temporallyConnected α hconn]
      exact le_top
  rw [optSocialCost_eq_toReal]
  have hpos : (2 : ℝ) ≤ (optSocialECost α V).toReal := by
    have := ENNReal.toReal_mono (optSocialECost_ne_top α) hlb
    simpa using this
  linarith

/-- Whenever an out-Nash equilibrium exists and `2 ≤ |V|`, `1 ≤ PoS⁺(α, V) ≤ PoA⁺(α, V)`
(`main.tex:332`). -/
theorem one_le_poS_le_poA_out {α : ℝ} (hα : 0 < α) (hn : 2 ≤ Fintype.card V)
    (hex : ∃ s : Profile V, IsOutNash α s) :
    1 ≤ priceOfStabilityOut α V ∧ priceOfStabilityOut α V ≤ priceOfAnarchyOut α V := by
  rcases hex with ⟨s₀, hs₀⟩
  have hopt_pos : 0 < optSocialCost α V := optSocialCost_pos hα hn
  have h1 : optSocialECost α V ≤ bestOutNashECost α V :=
    le_bestOutNashECost fun s _ ↦ optSocialECost_le α s
  have h2 : bestOutNashECost α V ≤ worstOutNashECost α V :=
    (bestOutNashECost_le hs₀).trans (le_worstOutNashECost hs₀)
  have htop_worst : worstOutNashECost α V ≠ ⊤ := worstOutNashECost_ne_top hα
  have htop_best : bestOutNashECost α V ≠ ⊤ := ne_top_of_le_ne_top htop_worst h2
  have hr1 : optSocialCost α V ≤ (bestOutNashECost α V).toReal := by
    rw [optSocialCost_eq_toReal]
    exact ENNReal.toReal_mono htop_best h1
  have hr2 : (bestOutNashECost α V).toReal ≤ (worstOutNashECost α V).toReal :=
    ENNReal.toReal_mono htop_worst h2
  rw [priceOfStabilityOut_eq, priceOfAnarchyOut_eq]
  exact ⟨(one_le_div hopt_pos).mpr hr1, div_le_div_of_nonneg_right hr2 hopt_pos.le⟩

/-- On `Fin n` with `2 ≤ n` and `0 < α`, `1 ≤ PoS⁺(α, n) ≤ PoA⁺(α, n)` holds unconditionally
(`main.tex:332`). -/
theorem one_le_poS_le_poA_out_fin {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ priceOfStabilityOut α (Fin n) ∧
      priceOfStabilityOut α (Fin n) ≤ priceOfAnarchyOut α (Fin n) :=
  one_le_poS_le_poA_out hα (by simpa using hn)
    ⟨allZeroCompleteProfile n, isOutNash_allZeroComplete hα.le n⟩

/-- Whenever an in-Nash equilibrium exists and `2 ≤ |V|`, `1 ≤ PoS⁻(α, V) ≤ PoA⁻(α, V)`
(`main.tex:332`). -/
theorem one_le_poS_le_poA_in {α : ℝ} (hα : 0 < α) (hn : 2 ≤ Fintype.card V)
    (hex : ∃ s : Profile V, IsInNash α s) :
    1 ≤ priceOfStabilityIn α V ∧ priceOfStabilityIn α V ≤ priceOfAnarchyIn α V := by
  rcases hex with ⟨s₀, hs₀⟩
  have hopt_pos : 0 < optSocialCost α V := optSocialCost_pos hα hn
  have h1 : optSocialECost α V ≤ bestInNashECost α V :=
    le_bestInNashECost fun s _ ↦ optSocialECost_le α s
  have h2 : bestInNashECost α V ≤ worstInNashECost α V :=
    (bestInNashECost_le hs₀).trans (le_worstInNashECost hs₀)
  have htop_worst : worstInNashECost α V ≠ ⊤ := worstInNashECost_ne_top hα
  have htop_best : bestInNashECost α V ≠ ⊤ := ne_top_of_le_ne_top htop_worst h2
  have hr1 : optSocialCost α V ≤ (bestInNashECost α V).toReal := by
    rw [optSocialCost_eq_toReal]
    exact ENNReal.toReal_mono htop_best h1
  have hr2 : (bestInNashECost α V).toReal ≤ (worstInNashECost α V).toReal :=
    ENNReal.toReal_mono htop_worst h2
  rw [priceOfStabilityIn_eq, priceOfAnarchyIn_eq]
  exact ⟨(one_le_div hopt_pos).mpr hr1, div_le_div_of_nonneg_right hr2 hopt_pos.le⟩

private lemma endVertex_map {A B : Type*} (f : A → B) (u : A) (steps : List (A × ℕ)) :
    endVertex (f u) (steps.map (fun q ↦ (f q.1, q.2))) = f (endVertex u steps) := by
  induction steps generalizing u with
  | nil => rfl
  | cons hd tl ih => exact ih hd.1

private lemma validSteps_map {A B : Type*} {G₁ : TemporalGraph A} {G₂ : TemporalGraph B}
    (f : A → B) (hlab : ∀ x y t, t ∈ G₁.labels s(x, y) → t ∈ G₂.labels s(f x, f y))
    (u : A) (steps : List (A × ℕ)) (hv : ValidSteps G₁ u steps) :
    ValidSteps G₂ (f u) (steps.map (fun q ↦ (f q.1, q.2))) := by
  induction steps generalizing u with
  | nil => trivial
  | cons hd tl ih => exact ⟨hlab u hd.1 hd.2 hv.1, ih hd.1 hv.2⟩

private lemma optSocialECost_le_of_equiv {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (α : ℝ) (f : A ≃ B) :
    optSocialECost α B ≤ optSocialECost α A := by
  refine le_optSocialECost fun s ↦ ?_
  let ms : Profile B := fun b ↦ (s (f.symm b)).image (fun p ↦ (f p.1, p.2))
  refine (optSocialECost_le α ms).trans ?_
  rw [socialECost_eq, socialECost_eq, ← Equiv.sum_comp f]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [outPlayerECost_eq, outPlayerECost_eq]
  refine add_le_add ?_ ?_
  · have hcard : (ms (f a)).card = (s a).card := by
      simp only [ms, Equiv.symm_apply_apply]
      exact Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (f.injective h1) h2)
    rw [hcard]
  · rw [← Equiv.sum_comp f]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hlab : ∀ x y t, t ∈ (commTemporalGraph s).labels s(x, y) →
        t ∈ (commTemporalGraph ms).labels s(f x, f y) := by
      intro x y t ht
      rw [mem_commTemporalGraph_labels] at ht ⊢
      refine ⟨f.injective.ne ht.1, ?_⟩
      rcases ht.2 with h1 | h2
      · left
        simp only [ms, Equiv.symm_apply_apply]
        exact Finset.mem_image.mpr ⟨(y, t), h1, rfl⟩
      · right
        simp only [ms, Equiv.symm_apply_apply]
        exact Finset.mem_image.mpr ⟨(x, t), h2, rfl⟩
    have hd : temporalEDist (commTemporalGraph ms) (f a) (f b) ≤
        temporalEDist (commTemporalGraph s) a b := by
      refine le_temporalEDist fun p ↦ ?_
      let steps' := p.steps.map (fun q ↦ (f q.1, q.2))
      have hend' : endVertex (f a) steps' = f b := by
        rw [endVertex_map, p.end_eq]
      have hval' : ValidSteps (commTemporalGraph ms) (f a) steps' :=
        validSteps_map f hlab a p.steps p.valid
      have hst' : (walkTimes steps').Pairwise (· < ·) := by
        have : walkTimes steps' = walkTimes p.steps := by
          simp [walkTimes_eq_map, steps', List.map_map, Function.comp_def]
        rw [this]; exact p.strict_times
      have hnd' : (walkVertices (f a) steps').Nodup := by
        have : walkVertices (f a) steps' = (walkVertices a p.steps).map f := by
          simp [walkVertices_eq_cons_map, steps', List.map_map, Function.comp_def]
        rw [this]; exact p.nodup_verts.map f.injective
      have hlen : steps'.length = p.length := by
        simp [steps', TemporalPath.length_eq_steps_length]
      rw [← hlen]
      exact temporalEDist_le_length ⟨⟨steps', hend', hval', hst'⟩, hnd'⟩
    exact ENat.toENNReal_le.mpr hd

/-- Vertex-bijection invariance of optimal extended social cost. -/
theorem optSocialECost_congr {W : Type*} [Fintype W] [DecidableEq W] (α : ℝ) (e : V ≃ W) :
    optSocialECost α V = optSocialECost α W :=
  le_antisymm (optSocialECost_le_of_equiv α e.symm) (optSocialECost_le_of_equiv α e)

/-- Vertex-bijection invariance of optimal real-valued social cost. -/
theorem optSocialCost_congr {W : Type*} [Fintype W] [DecidableEq W] (α : ℝ) (e : V ≃ W) :
    optSocialCost α V = optSocialCost α W := by
  rw [optSocialCost_eq_toReal, optSocialCost_eq_toReal, optSocialECost_congr α e]

end StructuralProperties

end Papers.arxiv_2603_15176
