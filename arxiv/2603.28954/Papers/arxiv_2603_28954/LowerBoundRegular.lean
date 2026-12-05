module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28954.Defs
import Mathlib.Tactic.Push

/-!
# Generalized `P`-Encodings and Regular Form Reduction

This module formalizes Part 1 and `lem-weaker-lb` of Appendix B
(`appendix/amo_lower_bound_fixed.tex:1-96`) of *Near-Optimal Encodings of Cardinality Constraints*
(`arXiv:2603.28954`): generalized $P$-encodings, regular form, primality, minimum-size encodings,
the reduction to regular form (`lem-regular`), and the `min (2n) (3n - 6)` lower bound
(`lem-weaker-lb`).

## Main definitions

* `Papers.arxiv_2603_28954.IsGeneralizedPEncoding`: generalized $P$-encodings
  (`appendix/amo_lower_bound_fixed.tex:1-7`).
* `Papers.arxiv_2603_28954.qClauses`, `edgeLiterals`, `IsRegularForm`, `IsPrime`, `IsMinSize`:
  regular form and prime minimum-size generalized $P$-encodings
  (`appendix/amo_lower_bound_fixed.tex:13-24`).

## Main results

* `Papers.arxiv_2603_28954.isGeneralizedPEncoding_iff_amo_or_eo`
* `Papers.arxiv_2603_28954.lemma_no_single_clause` (`lemma:no-single-clause`)
* `Papers.arxiv_2603_28954.lem_regular_1` (`lem-regular-1`)
* `Papers.arxiv_2603_28954.lem_regular_2` (`lem-regular-2`)
* `Papers.arxiv_2603_28954.lem_regular` (`lem-regular`)
* `Papers.arxiv_2603_28954.lem_weaker_lb` (`lem-weaker-lb`)
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Generalized `P`-Encodings, Regular Form, and Primality -/

/-- A clause set `φ` over `Fin n ⊕ Y` is a *generalized `P`-encoding on `n` input variables*
(`appendix/amo_lower_bound_fixed.tex:1-7`) if:
(a) `φ ∧ xᵢ` is satisfiable for every `i : Fin n`, and
(b) `φ ⊨ ¬xᵢ ∨ ¬xⱼ` for all distinct `i, j : Fin n`. -/
@[expose] def IsGeneralizedPEncoding {n : ℕ} {Y : Type*} (φ : ClauseSet (Fin n ⊕ Y)) : Prop :=
  (∀ i : Fin n, ∃ σ : Fin n ⊕ Y → Bool, φ.Sat σ ∧ σ (Sum.inl i) = true) ∧
  (∀ i j : Fin n, i ≠ j → ∀ σ : Fin n ⊕ Y → Bool, φ.Sat σ →
    ¬(σ (Sum.inl i) = true ∧ σ (Sum.inl j) = true))

/-- Characterization remark (`appendix/amo_lower_bound_fixed.tex:11`): a clause set `φ` is a
generalized `P`-encoding iff it encodes `AtMostOne` or `ExactlyOne`. -/
theorem isGeneralizedPEncoding_iff_amo_or_eo {n : ℕ} {Y : Type*} (φ : ClauseSet (Fin n ⊕ Y)) :
    IsGeneralizedPEncoding φ ↔
      ClauseSetEncodes (atMostOne n) φ ∨ ClauseSetEncodes (exactlyOne n) φ := by
  constructor
  · rintro ⟨hsat, hpair⟩
    by_cases hzero : ∃ σ : Y → Bool, φ.Sat (Sum.elim (fun _ => false) σ)
    · left
      rw [clauseSetEncodes_iff]
      intro τ
      rw [atMostOne_eq_true_iff]
      constructor
      · intro hamo
        by_cases hone : ∃ i : Fin n, τ i = true
        · obtain ⟨i, hi⟩ := hone
          obtain ⟨σ, hσ, hσi⟩ := hsat i
          refine ⟨σ ∘ Sum.inr, ?_⟩
          have heq : Sum.elim τ (σ ∘ Sum.inr) = σ := by
            funext v
            cases v with
            | inl j =>
              by_cases hji : j = i
              · subst hji; simp [hi, hσi]
              · have hτj : τ j = false := by
                  cases h : τ j
                  · rfl
                  · exact absurd (hamo j i h hi) hji
                have hσj : σ (Sum.inl j) = false := by
                  cases h : σ (Sum.inl j)
                  · rfl
                  · exact absurd ⟨hσi, h⟩ (hpair i j (Ne.symm hji) σ hσ)
                simp [hτj, hσj]
            | inr y => rfl
          rwa [heq]
        · push Not at hone
          have hτf : τ = fun _ => false := funext fun j => Bool.eq_false_iff.mpr (hone j)
          rw [hτf]
          exact hzero
      · rintro ⟨σ, hσ⟩ i j hi hj
        by_contra hij
        exact hpair i j hij (Sum.elim τ σ) hσ ⟨hi, hj⟩
    · right
      rw [clauseSetEncodes_iff]
      intro τ
      rw [exactlyOne_eq_true_iff]
      constructor
      · rintro ⟨⟨i, hi⟩, hamo⟩
        obtain ⟨σ, hσ, hσi⟩ := hsat i
        refine ⟨σ ∘ Sum.inr, ?_⟩
        have heq : Sum.elim τ (σ ∘ Sum.inr) = σ := by
          funext v
          cases v with
          | inl j =>
            by_cases hji : j = i
            · subst hji; simp [hi, hσi]
            · have hτj : τ j = false := by
                cases h : τ j
                · rfl
                · exact absurd (hamo j i h hi) hji
              have hσj : σ (Sum.inl j) = false := by
                cases h : σ (Sum.inl j)
                · rfl
                · exact absurd ⟨hσi, h⟩ (hpair i j (Ne.symm hji) σ hσ)
              simp [hτj, hσj]
          | inr y => rfl
        rwa [heq]
      · rintro ⟨σ, hσ⟩
        refine ⟨?_, fun i j hi hj => ?_⟩
        · by_contra hno
          push Not at hno
          have hτf : τ = fun _ => false := funext fun j => Bool.eq_false_iff.mpr (hno j)
          exact hzero ⟨σ, hτf ▸ hσ⟩
        · by_contra hij
          exact hpair i j hij (Sum.elim τ σ) hσ ⟨hi, hj⟩
  · rintro (hamo | heo)
    · rw [clauseSetEncodes_iff] at hamo
      refine ⟨fun i => ?_, fun i j hij σ hσ ⟨hi, hj⟩ => ?_⟩
      · obtain ⟨σ, hσ⟩ := (hamo (fun k => decide (k = i))).mp (atMostOne_single i)
        exact ⟨Sum.elim (fun k => decide (k = i)) σ, hσ, by simp⟩
      · have hok : atMostOne n (σ ∘ Sum.inl) = true :=
          (hamo (σ ∘ Sum.inl)).mpr ⟨σ ∘ Sum.inr, by simpa [Sum.elim_comp_inl_inr] using hσ⟩
        exact hij ((atMostOne_eq_true_iff.mp hok) i j hi hj)
    · rw [clauseSetEncodes_iff] at heo
      refine ⟨fun i => ?_, fun i j hij σ hσ ⟨hi, hj⟩ => ?_⟩
      · have heo1 : exactlyOne n (fun k => decide (k = i)) = true := by
          rw [exactlyOne_eq_true_iff]
          refine ⟨⟨i, by simp⟩, fun a b ha hb => ?_⟩
          simp only [decide_eq_true_eq] at ha hb
          exact ha.trans hb.symm
        obtain ⟨σ, hσ⟩ := (heo (fun k => decide (k = i))).mp heo1
        exact ⟨Sum.elim (fun k => decide (k = i)) σ, hσ, by simp⟩
      · have hok : exactlyOne n (σ ∘ Sum.inl) = true :=
          (heo (σ ∘ Sum.inl)).mpr ⟨σ ∘ Sum.inr, by simpa [Sum.elim_comp_inl_inr] using hσ⟩
        exact hij ((exactlyOne_eq_true_iff.mp hok).2 i j hi hj)

/-- Every `ClauseSet` encoding of `atMostOne n` is a generalized `P`-encoding. -/
theorem isGeneralizedPEncoding_of_encodes_amo {n : ℕ} {Y : Type*} {φ : ClauseSet (Fin n ⊕ Y)}
    (h : ClauseSetEncodes (atMostOne n) φ) : IsGeneralizedPEncoding φ :=
  (isGeneralizedPEncoding_iff_amo_or_eo φ).mpr (Or.inl h)

/-- `Q_{φ, i} := { C ∈ φ | ¬xᵢ ∈ C }` (`appendix/amo_lower_bound_fixed.tex:13`). -/
@[expose] def qClauses {n : ℕ} {Y : Type*} [DecidableEq Y] (φ : ClauseSet (Fin n ⊕ Y))
    (i : Fin n) : ClauseSet (Fin n ⊕ Y) :=
  φ.filter fun C => (Sum.inl i, false) ∈ C

/-- `L_{φ, i} := { e ∈ lit(Y) | (¬xᵢ ∨ e) ∈ φ }` (`appendix/amo_lower_bound_fixed.tex:98`). -/
def edgeLiterals {n : ℕ} {Y : Type*} [DecidableEq Y] (φ : ClauseSet (Fin n ⊕ Y)) (i : Fin n) :
    Finset (Literal Y) :=
  (qClauses φ i).biUnion fun C =>
    C.biUnion fun l =>
      match l.1 with
      | Sum.inl _ => ∅
      | Sum.inr y => if C = {(Sum.inl i, false), (Sum.inr y, l.2)} then {(y, l.2)} else ∅

/-- Membership characterization of `edgeLiterals φ i`. -/
theorem mem_edgeLiterals_iff {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} {i : Fin n} {e : Literal Y} :
    e ∈ edgeLiterals φ i ↔
      ({(Sum.inl i, false), (Sum.inr e.1, e.2)} : Finset (Literal (Fin n ⊕ Y))) ∈ φ := by
  rcases e with ⟨y, b⟩
  simp only [edgeLiterals, qClauses, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨C, ⟨hCφ, -⟩, ⟨v, p⟩, -, hv⟩
    cases v with
    | inl _ => simp at hv
    | inr y' =>
      dsimp only at hv
      split_ifs at hv with hCeq
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        exact hCeq ▸ hCφ
      · simp at hv
  · intro hmem
    refine ⟨{(Sum.inl i, false), (Sum.inr y, b)}, ⟨hmem, by simp⟩,
      (Sum.inr y, b), by simp, by simp⟩

/-- A generalized `P`-encoding `φ` is in *regular form* (`appendix/amo_lower_bound_fixed.tex:15-22`)
if for every `i : Fin n`:
(a) `|Q_{φ, i}| = 2`,
(b) `xᵢ` is the only input variable appearing in clauses of `Q_{φ, i}` (and only negatively), and
(c) every clause in `Q_{φ, i}` is binary. -/
@[expose] def IsRegularForm {n : ℕ} {Y : Type*} [DecidableEq Y]
    (φ : ClauseSet (Fin n ⊕ Y)) : Prop :=
  IsGeneralizedPEncoding φ ∧
  ∀ i : Fin n,
    (qClauses φ i).card = 2 ∧
    ∀ C ∈ qClauses φ i, C.card = 2 ∧
      ∀ l ∈ C, ∀ j : Fin n, l.1 = Sum.inl j → l = (Sum.inl i, false)

/-- A generalized `P`-encoding `φ` is *prime* (`appendix/amo_lower_bound_fixed.tex:24`) if removing
any literal from any clause of `φ` yields a clause set that is no longer a generalized
`P`-encoding. -/
@[expose] def IsPrime {n : ℕ} {Y : Type*} [DecidableEq Y] (φ : ClauseSet (Fin n ⊕ Y)) : Prop :=
  IsGeneralizedPEncoding φ ∧
  ∀ C ∈ φ, ∀ l ∈ C, ¬IsGeneralizedPEncoding (insert (C.erase l) (φ.erase C))

/-- A generalized `P`-encoding `φ` on `n` inputs has *minimum size* if `|φ| ≤ |ψ|` for every
generalized `P`-encoding `ψ` on `n` inputs over `ℕ`-indexed auxiliary variables (which is equivalent
to minimizing over all auxiliary types `Z`, since every finite clause set relabels into `ℕ`). -/
@[expose] def IsMinSize {n : ℕ} {Y : Type*} (φ : ClauseSet (Fin n ⊕ Y)) : Prop :=
  IsGeneralizedPEncoding φ ∧
  ∀ ψ : ClauseSet (Fin n ⊕ ℕ), IsGeneralizedPEncoding ψ → φ.card ≤ ψ.card

/-! ### Helper Operations on Clause Sets -/

/-- Relabel variables of a clause set along `f : V → W`. -/
private def relabelCS {V W : Type*} [DecidableEq W] (f : V → W) (φ : ClauseSet V) : ClauseSet W :=
  φ.image fun C => C.image (Prod.map f id)

private theorem card_relabelCS_le {V W : Type*} [DecidableEq W] (f : V → W) (φ : ClauseSet V) :
    (relabelCS f φ).card ≤ φ.card :=
  Finset.card_image_le

private theorem sat_relabelCS_iff {V W : Type*} [DecidableEq W] (f : V → W) (φ : ClauseSet V)
    (σ : W → Bool) : (relabelCS f φ).Sat σ ↔ φ.Sat (σ ∘ f) := by
  simp only [ClauseSet.Sat, relabelCS, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h C hC
    obtain ⟨l', ⟨l, hl, rfl⟩, hσ⟩ := h C hC
    exact ⟨l, hl, hσ⟩
  · intro h C hC
    obtain ⟨l, hl, hσ⟩ := h C hC
    exact ⟨Prod.map f id l, ⟨l, hl, rfl⟩, hσ⟩

/-- Every finite clause set over `Fin n ⊕ Y` can be relabeled to `Fin n ⊕ ℕ` preserving
`IsGeneralizedPEncoding` without increasing cardinality. -/
theorem exists_natAux_of_isGeneralizedPEncoding {n : ℕ} {Y : Type*}
    {φ : ClauseSet (Fin n ⊕ Y)} (hφ : IsGeneralizedPEncoding φ) :
    ∃ ψ : ClauseSet (Fin n ⊕ ℕ), IsGeneralizedPEncoding ψ ∧ ψ.card ≤ φ.card := by
  classical
  let usedY : Finset Y :=
    φ.biUnion fun C => C.biUnion fun l =>
      match l.1 with
      | Sum.inl _ => ∅
      | Sum.inr y => {y}
  let e := usedY.equivFin
  let g : Y → ℕ := fun y => if h : y ∈ usedY then (e ⟨y, h⟩).val else 0
  let f : Fin n ⊕ Y → Fin n ⊕ ℕ := Sum.map id g
  let ψ := relabelCS f φ
  have hsat_fwd : ∀ σ : Fin n ⊕ Y → Bool, φ.Sat σ →
      ∃ τ : Fin n ⊕ ℕ → Bool, ψ.Sat τ ∧ ∀ i : Fin n, τ (Sum.inl i) = σ (Sum.inl i) := by
    intro σ hσ
    let τ : Fin n ⊕ ℕ → Bool := fun v =>
      match v with
      | Sum.inl i => σ (Sum.inl i)
      | Sum.inr k => if h : k < usedY.card then σ (Sum.inr (e.symm ⟨k, h⟩).1) else false
    refine ⟨τ, ?_, fun _ => rfl⟩
    rw [sat_relabelCS_iff]
    intro C hC
    obtain ⟨l, hl, hσl⟩ := hσ C hC
    refine ⟨l, hl, ?_⟩
    cases hv : l.1 with
    | inl i => simpa [f, τ, hv] using hσl
    | inr y =>
      have hy : y ∈ usedY := by
        simp only [usedY, Finset.mem_biUnion]
        exact ⟨C, hC, l, hl, by simp [hv]⟩
      have hlt : (e ⟨y, hy⟩).val < usedY.card := (e ⟨y, hy⟩).isLt
      have hsym : (e.symm ⟨(e ⟨y, hy⟩).val, hlt⟩).1 = y := by
        have := e.symm_apply_apply ⟨y, hy⟩
        exact congrArg Subtype.val this
      simpa [f, g, τ, hv, hy, hlt, hsym] using hσl
  have hsat_bwd : ∀ τ : Fin n ⊕ ℕ → Bool, ψ.Sat τ → φ.Sat (τ ∘ f) := fun τ hτ =>
    (sat_relabelCS_iff f φ τ).mp hτ
  refine ⟨ψ, ⟨fun i => ?_, fun i j hij τ hτ hboth => ?_⟩, card_relabelCS_le f φ⟩
  · obtain ⟨σ, hσ, hσi⟩ := hφ.1 i
    obtain ⟨τ, hτ, hagree⟩ := hsat_fwd σ hσ
    exact ⟨τ, hτ, (hagree i).trans hσi⟩
  · exact hφ.2 i j hij (τ ∘ f) (hsat_bwd τ hτ) hboth

/-- Any minimum-size generalized `P`-encoding has size at most that of any generalized
`P`-encoding over any auxiliary type `Z`. -/
theorem IsMinSize.card_le {n : ℕ} {Y Z : Type*}
    {φ : ClauseSet (Fin n ⊕ Y)} (hmin : IsMinSize φ)
    {ψ : ClauseSet (Fin n ⊕ Z)} (hψ : IsGeneralizedPEncoding ψ) :
    φ.card ≤ ψ.card := by
  obtain ⟨ψ', hψ', hcard⟩ := exists_natAux_of_isGeneralizedPEncoding hψ
  exact (hmin.2 ψ' hψ').trans hcard

/-- Existence of a generalized `P`-encoding on `n` input variables (the pairwise encoding). -/
private theorem exists_isGeneralizedPEncoding (n : ℕ) :
    ∃ φ : ClauseSet (Fin n ⊕ ℕ), IsGeneralizedPEncoding φ := by
  let φ : ClauseSet (Fin n ⊕ ℕ) :=
    ((Finset.univ : Finset (Fin n)).offDiag).image fun ab =>
      {(Sum.inl ab.1, false), (Sum.inl ab.2, false)}
  refine ⟨φ, fun i => ?_, fun i j hij σ hσ ⟨hi, hj⟩ => ?_⟩
  · refine ⟨fun v => match v with | Sum.inl k => decide (k = i) | Sum.inr _ => false, ?_, by simp⟩
    intro C hC
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hC
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hab
    by_cases hai : a = i
    · have hbi : b ≠ i := fun h => hab (hai.trans h.symm)
      exact ⟨(Sum.inl b, false), by simp, by simp [hbi]⟩
    · exact ⟨(Sum.inl a, false), by simp, by simp [hai]⟩
  · have hmem : ({(Sum.inl i, false), (Sum.inl j, false)} : Finset (Literal (Fin n ⊕ ℕ))) ∈ φ :=
      Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, rfl⟩
    obtain ⟨l, hl, hσl⟩ := hσ _ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp_all

/-- Any minimum-size generalized `P`-encoding can be tightened (by removing redundant literals) to a
prime minimum-size generalized `P`-encoding of the exact same size. -/
private theorem exists_prime_of_isMinSize {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} (hmin : IsMinSize φ) :
    ∃ φ' : ClauseSet (Fin n ⊕ Y), IsPrime φ' ∧ IsMinSize φ' ∧ φ'.card = φ.card ∧
      ∀ i : Fin n, (qClauses φ' i).card ≤ (qClauses φ i).card := by
  induction htot : ∑ C ∈ φ, C.card using Nat.strong_induction_on generalizing φ with
  | ind tot ih =>
    by_cases hprime : IsPrime φ
    · exact ⟨φ, hprime, hmin, rfl, fun _ => le_rfl⟩
    · simp only [IsPrime, hmin.1, true_and, not_forall, not_not] at hprime
      obtain ⟨C, hC, l, hl, hgen'⟩ := hprime
      set φ' : ClauseSet (Fin n ⊕ Y) := insert (C.erase l) (φ.erase C)
      have hcard_le : φ'.card ≤ φ.card := by
        have h1 : φ'.card ≤ (φ.erase C).card + 1 := Finset.card_insert_le _ _
        have h2 : (φ.erase C).card + 1 = φ.card := Finset.card_erase_add_one hC
        omega
      have hcard_ge : φ.card ≤ φ'.card := hmin.card_le hgen'
      have hcard_eq : φ'.card = φ.card := le_antisymm hcard_le hcard_ge
      have hnotmem : C.erase l ∉ φ.erase C := by
        intro hmem
        have h1 : φ'.card = (φ.erase C).card := Finset.card_insert_of_mem hmem
        have h2 : (φ.erase C).card + 1 = φ.card := Finset.card_erase_add_one hC
        omega
      have htot_lt : ∑ D ∈ φ', D.card < tot := by
        subst htot
        rw [Finset.sum_insert hnotmem]
        have hsum_eq : ∑ D ∈ φ, D.card = C.card + ∑ D ∈ φ.erase C, D.card :=
          (Finset.add_sum_erase φ Finset.card hC).symm
        have her : (C.erase l).card < C.card := Finset.card_erase_lt_of_mem hl
        omega
      have hmin' : IsMinSize φ' := ⟨hgen', fun ψ hψ => hcard_eq ▸ hmin.2 ψ hψ⟩
      have hq_le : ∀ i : Fin n, (qClauses φ' i).card ≤ (qClauses φ i).card := by
        intro i
        have hsub : qClauses φ' i ⊆ insert (C.erase l) ((qClauses φ i).erase C) := by
          intro D hD
          simp only [qClauses, Finset.mem_filter, φ', Finset.mem_insert, Finset.mem_erase] at hD ⊢
          rcases hD.1 with rfl | ⟨hDC, hDφ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hDC, hDφ, hD.2⟩
        by_cases hCi : (Sum.inl i, false) ∈ C
        · have hCqi : C ∈ qClauses φ i := Finset.mem_filter.mpr ⟨hC, hCi⟩
          calc
            (qClauses φ' i).card ≤ (insert (C.erase l) ((qClauses φ i).erase C)).card :=
              Finset.card_le_card hsub
            _ ≤ ((qClauses φ i).erase C).card + 1 := Finset.card_insert_le _ _
            _ = (qClauses φ i).card := Finset.card_erase_add_one hCqi
        · have hsub2 : qClauses φ' i ⊆ qClauses φ i := by
            intro D hD
            simp only [qClauses, Finset.mem_filter, φ', Finset.mem_insert, Finset.mem_erase] at hD ⊢
            rcases hD.1 with rfl | ⟨-, hDφ⟩
            · exact absurd (Finset.mem_of_mem_erase hD.2) hCi
            · exact ⟨hDφ, hD.2⟩
          exact Finset.card_le_card hsub2
      obtain ⟨φ'', hpr'', hmin'', hcard'', hq''⟩ := ih _ htot_lt hmin' rfl
      exact ⟨φ'', hpr'', hmin'', hcard''.trans hcard_eq, fun i => (hq'' i).trans (hq_le i)⟩

/-- For every `n : ℕ`, there exists a prime minimum-size generalized `P`-encoding on `n` inputs
over `ℕ`-indexed auxiliary variables. -/
theorem exists_prime_isMinSize (n : ℕ) :
    ∃ φ : ClauseSet (Fin n ⊕ ℕ), IsPrime φ ∧ IsMinSize φ := by
  classical
  have hex : ∃ k : ℕ, ∃ φ : ClauseSet (Fin n ⊕ ℕ), IsGeneralizedPEncoding φ ∧ φ.card = k := by
    obtain ⟨φ, hφ⟩ := exists_isGeneralizedPEncoding n
    exact ⟨φ.card, φ, hφ, rfl⟩
  let kMin := Nat.find hex
  obtain ⟨φ, hφ, hcard⟩ := Nat.find_spec hex
  have hmin : IsMinSize φ := ⟨hφ, fun ψ hψ => hcard ▸ Nat.find_min' hex ⟨ψ, hψ, rfl⟩⟩
  obtain ⟨φ', hpr', hmin', -, -⟩ := exists_prime_of_isMinSize hmin
  exact ⟨φ', hpr', hmin'⟩

/-- Restrict a clause set over `Fin (n + 1) ⊕ Y` by setting input variable `i` to `false`,
reindexing the remaining `n` input variables via `Fin.succAbove i`. -/
private def restrictInputFalse {n : ℕ} {Y : Type*} [DecidableEq Y]
    (φ : ClauseSet (Fin (n + 1) ⊕ Y)) (i : Fin (n + 1)) : ClauseSet (Fin n ⊕ Y) :=
  let unSucc (k : Fin (n + 1)) : Option (Fin n) :=
    if hlt : k.val < i.val then some ⟨k.val, by omega⟩
    else if hgt : i.val < k.val then some ⟨k.val - 1, by omega⟩
    else none
  let projClause (C : Finset (Literal (Fin (n + 1) ⊕ Y))) : Finset (Literal (Fin n ⊕ Y)) :=
    C.biUnion fun l =>
      match l.1 with
      | Sum.inl k =>
        match unSucc k with
        | some j => {(Sum.inl j, l.2)}
        | none => ∅
      | Sum.inr y => {(Sum.inr y, l.2)}
  (φ.filter fun C => (Sum.inl i, false) ∉ C).image projClause

private theorem restrictInputFalse_spec {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin (n + 1) ⊕ Y)} (hφ : IsGeneralizedPEncoding φ) (i : Fin (n + 1)) :
    IsGeneralizedPEncoding (restrictInputFalse φ i) ∧
    (restrictInputFalse φ i).card + (qClauses φ i).card ≤ φ.card ∧
    ∀ j : Fin n,
      (qClauses (restrictInputFalse φ i) j).card ≤
        ((qClauses φ (i.succAbove j)).filter fun C => (Sum.inl i, false) ∉ C).card := by
  let unSucc (k : Fin (n + 1)) : Option (Fin n) :=
    if hlt : k.val < i.val then some ⟨k.val, by omega⟩
    else if hgt : i.val < k.val then some ⟨k.val - 1, by omega⟩
    else none
  have hunSucc_succAbove : ∀ j : Fin n, unSucc (i.succAbove j) = some j := by
    intro j
    by_cases h : j.castSucc < i
    · have h1 : i.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt i j h
      rw [h1]
      have hlt : j.val < i.val := h
      simp only [unSucc, Fin.val_castSucc, hlt, ↓reduceDIte]
    · have hge : i ≤ j.castSucc := le_of_not_gt h
      have h1 : i.succAbove j = j.succ := Fin.succAbove_of_le_castSucc i j hge
      rw [h1]
      have hgt : i.val < j.val + 1 := by
        have : i.val ≤ j.val := hge
        omega
      have hnlt : ¬(j.val + 1 < i.val) := by omega
      simp only [unSucc, Fin.val_succ, hnlt, hgt, ↓reduceDIte]
      congr 1
  have hunSucc_self : unSucc i = none := by simp [unSucc]
  have hunSucc_eq_some : ∀ (k : Fin (n + 1)) (j : Fin n),
      unSucc k = some j ↔ k = i.succAbove j := by
    intro k j
    constructor
    · intro h
      by_cases hki : k = i
      · subst hki; simp [hunSucc_self] at h
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hki
        rw [hunSucc_succAbove] at h
        exact congrArg i.succAbove (Option.some.inj h)
    · rintro rfl
      exact hunSucc_succAbove j
  let projClause (C : Finset (Literal (Fin (n + 1) ⊕ Y))) : Finset (Literal (Fin n ⊕ Y)) :=
    C.biUnion fun l =>
      match l.1 with
      | Sum.inl k =>
        match unSucc k with
        | some j => {(Sum.inl j, l.2)}
        | none => ∅
      | Sum.inr y => {(Sum.inr y, l.2)}
  have hmem_proj : ∀ {C : Finset (Literal (Fin (n + 1) ⊕ Y))} {l : Literal (Fin n ⊕ Y)},
      l ∈ projClause C ↔
        match l.1 with
        | Sum.inl j => (Sum.inl (i.succAbove j), l.2) ∈ C
        | Sum.inr y => (Sum.inr y, l.2) ∈ C := by
    intro C ⟨v, b⟩
    simp only [projClause, Finset.mem_biUnion]
    cases v with
    | inl j =>
      constructor
      · rintro ⟨⟨w, p⟩, hmem, hl⟩
        cases w with
        | inl k =>
          cases hk : unSucc k with
          | none => simp [hk] at hl
          | some j' =>
            simp only [hk, Finset.mem_singleton, Prod.mk.injEq, Sum.inl.injEq] at hl
            rcases hl with ⟨rfl, rfl⟩
            have hkeq := (hunSucc_eq_some k j).mp hk
            dsimp only
            rwa [← hkeq]
        | inr _ => simp at hl
      · intro hmem
        exact ⟨(Sum.inl (i.succAbove j), b), hmem, by simp [hunSucc_succAbove]⟩
    | inr y =>
      constructor
      · rintro ⟨⟨w, p⟩, hmem, hl⟩
        cases w with
        | inl k => cases hk : unSucc k <;> simp [hk] at hl
        | inr y' =>
          simp only [Finset.mem_singleton, Prod.mk.injEq, Sum.inr.injEq] at hl
          rcases hl with ⟨rfl, rfl⟩
          exact hmem
      · intro hmem
        exact ⟨(Sum.inr y, b), hmem, by simp⟩
  have hcard : (restrictInputFalse φ i).card + (qClauses φ i).card ≤ φ.card := by
    have h1 : (restrictInputFalse φ i).card ≤ (φ.filter fun C => (Sum.inl i, false) ∉ C).card :=
      Finset.card_image_le
    have hdisj : Disjoint (φ.filter fun C => (Sum.inl i, false) ∉ C) (qClauses φ i) := by
      rw [Finset.disjoint_left]
      intro C h1C h2C
      exact (Finset.mem_filter.mp h1C).2 (Finset.mem_filter.mp h2C).2
    have hunion : (φ.filter fun C => (Sum.inl i, false) ∉ C) ∪ qClauses φ i = φ := by
      ext C
      simp only [Finset.mem_union, qClauses, Finset.mem_filter]
      by_cases hC : (Sum.inl i, false) ∈ C <;> simp [hC]
    have h2 : (φ.filter fun C => (Sum.inl i, false) ∉ C).card + (qClauses φ i).card = φ.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact (Nat.add_le_add_right h1 _).trans (le_of_eq h2)
  have hgen : IsGeneralizedPEncoding (restrictInputFalse φ i) := by
    refine ⟨fun j => ?_, fun j₁ j₂ hjne σ hσ ⟨h1, h2⟩ => ?_⟩
    · obtain ⟨σ, hσ, hσj⟩ := hφ.1 (i.succAbove j)
      have hσi : σ (Sum.inl i) = false := by
        cases hi : σ (Sum.inl i)
        · rfl
        · exact absurd ⟨hi, hσj⟩ (hφ.2 i (i.succAbove j) (Fin.succAbove_ne i j).symm σ hσ)
      let τ : Fin n ⊕ Y → Bool := fun v =>
        match v with
        | Sum.inl r => σ (Sum.inl (i.succAbove r))
        | Sum.inr y => σ (Sum.inr y)
      refine ⟨τ, ?_, hσj⟩
      intro D hD
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨hCφ, hCni⟩ := Finset.mem_filter.mp hC
      obtain ⟨⟨v, b⟩, hvb, hσvb⟩ := hσ C hCφ
      cases v with
      | inl k =>
        by_cases hki : k = i
        · subst hki
          cases b with
          | false => exact absurd hvb hCni
          | true => simp [hσi] at hσvb
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
          exact ⟨(Sum.inl r, b), hmem_proj.mpr hvb, hσvb⟩
      | inr y =>
        exact ⟨(Sum.inr y, b), hmem_proj.mpr hvb, hσvb⟩
    · let τ : Fin (n + 1) ⊕ Y → Bool := fun v =>
        match v with
        | Sum.inl k =>
          match unSucc k with
          | some r => σ (Sum.inl r)
          | none => false
        | Sum.inr y => σ (Sum.inr y)
      have hτsat : φ.Sat τ := by
        intro C hC
        by_cases hCi : (Sum.inl i, false) ∈ C
        · exact ⟨(Sum.inl i, false), hCi, by simp [τ, hunSucc_self]⟩
        · have hmem : projClause C ∈ restrictInputFalse φ i :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hCi⟩)
          obtain ⟨⟨v, b⟩, hvb, hσvb⟩ := hσ _ hmem
          cases v with
          | inl r =>
            exact ⟨(Sum.inl (i.succAbove r), b), hmem_proj.mp hvb, by
              simpa [τ, hunSucc_succAbove] using hσvb⟩
          | inr y =>
            exact ⟨(Sum.inr y, b), hmem_proj.mp hvb, hσvb⟩
      have hne' : i.succAbove j₁ ≠ i.succAbove j₂ := fun h => hjne (Fin.succAbove_right_injective h)
      exact hφ.2 _ _ hne' τ hτsat
        ⟨by simpa [τ, hunSucc_succAbove] using h1, by simpa [τ, hunSucc_succAbove] using h2⟩
  have hq : ∀ j : Fin n,
      (qClauses (restrictInputFalse φ i) j).card ≤
        ((qClauses φ (i.succAbove j)).filter fun C => (Sum.inl i, false) ∉ C).card := by
    intro j
    have hsub : qClauses (restrictInputFalse φ i) j ⊆
        ((qClauses φ (i.succAbove j)).filter fun C => (Sum.inl i, false) ∉ C).image projClause := by
      intro D hD
      simp only [qClauses, Finset.mem_filter, restrictInputFalse, Finset.mem_image] at hD ⊢
      obtain ⟨⟨C, ⟨hCφ, hCni⟩, rfl⟩, hDj⟩ := hD
      refine ⟨C, ⟨⟨hCφ, ?_⟩, hCni⟩, rfl⟩
      exact hmem_proj.mp hDj
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ⟨hgen, hcard, hq⟩

/-! ### Part 1: Proof of `lem-regular` (`appendix/amo_lower_bound_fixed.tex:26-86`) -/

/-- **Lemma `lemma:no-single-clause`** (`appendix/amo_lower_bound_fixed.tex:35-56`):
If `φ` is a prime minimum-size generalized `P`-encoding on `n ≥ 3` input variables, then
`|Q_{φ, i}| > 1` for every `i : Fin n`. -/
theorem lemma_no_single_clause {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin n ⊕ Y)} (hn : 3 ≤ n) (hprime : IsPrime φ) (hmin : IsMinSize φ)
    (i : Fin n) : 1 < (qClauses φ i).card := by
  by_contra hle
  push Not at hle
  -- First rule out `|Q_{φ, i}| = 0`.
  by_cases h0 : (qClauses φ i).card = 0
  · have hno : ∀ C ∈ φ, (Sum.inl i, false) ∉ C := by
      intro C hC hmem
      have : C ∈ qClauses φ i := Finset.mem_filter.mpr ⟨hC, hmem⟩
      rw [Finset.card_eq_zero] at h0
      simp [h0] at this
    obtain ⟨j, hij⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hval : (1 : ℕ) = i.val := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hval : (0 : ℕ) = i.val := congrArg Fin.val h; omega⟩
    obtain ⟨σ, hσ, hσj⟩ := hmin.1.1 j
    let σ' : Fin n ⊕ Y → Bool := Function.update σ (Sum.inl i) true
    have hσ' : φ.Sat σ' := by
      intro C hC
      obtain ⟨l, hl, hσl⟩ := hσ C hC
      refine ⟨l, hl, ?_⟩
      by_cases hli : l.1 = Sum.inl i
      · cases l with
        | mk v b =>
          simp only at hli
          subst hli
          cases b with
          | false => exact absurd hl (hno C hC)
          | true => simp [σ']
      · simp [σ', hli, hσl]
    exact hmin.1.2 i j hij.symm σ' hσ' ⟨by simp [σ'], by simp [σ', hij, hσj]⟩
  · -- Remaining case: `|Q_{φ, i}| = 1`, say `Q_{φ, i} = {C'}`.
    have h1 : (qClauses φ i).card = 1 := by omega
    obtain ⟨C', hC'eq⟩ := Finset.card_eq_one.mp h1
    have hC'mem : C' ∈ qClauses φ i := hC'eq ▸ Finset.mem_singleton_self C'
    have hC'φ : C' ∈ φ := (Finset.mem_filter.mp hC'mem).1
    have hC'neg : (Sum.inl i, false) ∈ C' := (Finset.mem_filter.mp hC'mem).2
    have huniq : ∀ D ∈ φ, (Sum.inl i, false) ∈ D → D = C' := by
      intro D hD hneg
      have : D ∈ qClauses φ i := Finset.mem_filter.mpr ⟨hD, hneg⟩
      rw [hC'eq, Finset.mem_singleton] at this
      exact this
    let rest := C'.erase (Sum.inl i, false)
    -- Step 1: No input literal can appear in `rest`.
    have hno_in : ∀ l ∈ rest, ∀ j : Fin n, l.1 ≠ Sum.inl j := by
      rintro ⟨v, b⟩ hl j hv
      simp only at hv
      subst hv
      have hlC' : (Sum.inl j, b) ∈ C' := Finset.mem_of_mem_erase hl
      have hlne : (Sum.inl j, b) ≠ (Sum.inl i, false) := (Finset.mem_erase.mp hl).1
      cases b with
      | true =>
        by_cases hji : j = i
        · subst hji
          have hgen' : IsGeneralizedPEncoding (φ.erase C') := by
            refine ⟨fun r => ?_, fun a b hab σ hσ hboth => ?_⟩
            · obtain ⟨σ, hσ, hσr⟩ := hmin.1.1 r
              exact ⟨σ, fun D hD => hσ D (Finset.mem_of_mem_erase hD), hσr⟩
            · have hσC' : ∃ l ∈ C', σ l.1 = l.2 := by
                cases hσj : σ (Sum.inl j)
                · exact ⟨(Sum.inl j, false), hC'neg, hσj⟩
                · exact ⟨(Sum.inl j, true), hlC', hσj⟩
              have hσφ : φ.Sat σ := fun D hD =>
                if hDC : D = C' then hDC ▸ hσC' else hσ D (Finset.mem_erase.mpr ⟨hDC, hD⟩)
              exact hmin.1.2 a b hab σ hσφ hboth
          have hle' := hmin.card_le hgen'
          have hlt' : (φ.erase C').card < φ.card := Finset.card_erase_lt_of_mem hC'φ
          omega
        · obtain ⟨σ, hσ, hσj⟩ := hmin.1.1 j
          let σ' := Function.update σ (Sum.inl i) true
          have hσ' : φ.Sat σ' := by
            intro D hD
            by_cases hDC : D = C'
            · subst hDC
              exact ⟨(Sum.inl j, true), hlC', by simp [σ', hji, hσj]⟩
            · obtain ⟨l, hlD, hσl⟩ := hσ D hD
              refine ⟨l, hlD, ?_⟩
              by_cases hli : l.1 = Sum.inl i
              · cases l with
                | mk w p =>
                  simp only at hli; subst hli
                  cases p with
                  | false => exact absurd (huniq D hD hlD) hDC
                  | true => simp [σ']
              · simp [σ', hli, hσl]
          exact hmin.1.2 i j (Ne.symm hji) σ' hσ' ⟨by simp [σ'], by simp [σ', hji, hσj]⟩
      | false =>
        have hji : j ≠ i := fun h => hlne (by simp [h])
        have hk_ex : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
          have hcard : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
            simp; omega
          obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact ⟨k, hk.1, hk.2⟩
        obtain ⟨k, hki, hkj⟩ := hk_ex
        obtain ⟨σ, hσ, hσk⟩ := hmin.1.1 k
        have hσj : σ (Sum.inl j) = false := by
          cases hj : σ (Sum.inl j)
          · rfl
          · exact absurd ⟨hσk, hj⟩ (hmin.1.2 k j hkj σ hσ)
        let σ' := Function.update σ (Sum.inl i) true
        have hσ' : φ.Sat σ' := by
          intro D hD
          by_cases hDC : D = C'
          · subst hDC
            exact ⟨(Sum.inl j, false), hlC', by simp [σ', hji, hσj]⟩
          · obtain ⟨l, hlD, hσl⟩ := hσ D hD
            refine ⟨l, hlD, ?_⟩
            by_cases hli : l.1 = Sum.inl i
            · cases l with
              | mk w p =>
                simp only at hli; subst hli
                cases p with
                | false => exact absurd (huniq D hD hlD) hDC
                | true => simp [σ']
            · simp [σ', hli, hσl]
        exact hmin.1.2 i k hki.symm σ' hσ' ⟨by simp [σ'], by simp [σ', hki, hσk]⟩
    -- Step 2: `rest` is nonempty, so it contains an auxiliary literal `(y, b)`.
    have hrest_ne : rest.Nonempty := by
      obtain ⟨σ, hσ, hσi⟩ := hmin.1.1 i
      obtain ⟨l, hlC', hσl⟩ := hσ C' hC'φ
      have hlne : l ≠ (Sum.inl i, false) := by
        rintro rfl; simp [hσi] at hσl
      exact ⟨l, Finset.mem_erase.mpr ⟨hlne, hlC'⟩⟩
    obtain ⟨lAux, hlAux⟩ := hrest_ne
    obtain ⟨y, b, rfl⟩ : ∃ (y : Y) (b : Bool), lAux = (Sum.inr y, b) := by
      cases lAux with
      | mk v b =>
        cases v with
        | inl j => exact absurd rfl (hno_in (Sum.inl j, b) hlAux j)
        | inr y => exact ⟨y, b, rfl⟩
    have hlyC' : (Sum.inr y, b) ∈ C' := Finset.mem_of_mem_erase hlAux
    -- Step 3: Remove `C'`, substitute positive occurrences of `x_i` by `(y, b)`, and swap `(y, b)`
    -- into slot `x_i`.
    let mapLit (m : Literal (Fin n ⊕ Y)) : Literal (Fin n ⊕ Y) :=
      match m.1 with
      | Sum.inl k => if k = i then (Sum.inl i, true) else m
      | Sum.inr y' => if y' = y then (Sum.inl i, if b then m.2 else !m.2) else m
    let φ' : ClauseSet (Fin n ⊕ Y) := (φ.erase C').image (fun D => D.image mapLit)
    have hcard_φ' : φ'.card < φ.card :=
      (Finset.card_image_le).trans_lt (Finset.card_erase_lt_of_mem hC'φ)
    have hmap_eval : ∀ (D : Finset (Literal (Fin n ⊕ Y))) (τ : Fin n ⊕ Y → Bool),
        D ∈ φ.erase C' →
        ((∃ m ∈ D.image mapLit, τ m.1 = m.2) ↔
          ∃ m ∈ D,
            (Function.update
              (Function.update τ (Sum.inr y) (if b then τ (Sum.inl i) else !τ (Sum.inl i)))
              (Sum.inl i) (τ (Sum.inl i))) m.1 = m.2) := by
      intro D τ hD
      have hDφ : D ∈ φ := Finset.mem_of_mem_erase hD
      have hDC' : D ≠ C' := (Finset.mem_erase.mp hD).1
      set σ : Fin n ⊕ Y → Bool :=
        Function.update
          (Function.update τ (Sum.inr y) (if b then τ (Sum.inl i) else !τ (Sum.inl i)))
          (Sum.inl i) (τ (Sum.inl i))
      simp only [Finset.mem_image, exists_exists_and_eq_and]
      refine exists_congr fun m => and_congr_right fun hm => ?_
      cases m with
      | mk v p =>
        cases v with
        | inl k =>
          by_cases hki : k = i
          · subst hki
            cases p with
            | false => exact absurd (huniq D hDφ hm) hDC'
            | true => simp [mapLit, σ]
          · simp [mapLit, σ, hki]
        | inr y' =>
          by_cases hy' : y' = y
          · subst hy'
            simp only [mapLit, ↓reduceIte, σ,
              Function.update_of_ne (by simp : (Sum.inr y' : Fin n ⊕ Y) ≠ Sum.inl i)]
            simp only [Function.update_self]
            cases b <;> cases p <;> cases hti : τ (Sum.inl i) <;> simp
          · simp [mapLit, σ, hy']
    have hsat_φ'_iff : ∀ τ : Fin n ⊕ Y → Bool,
        φ'.Sat τ ↔
          ClauseSet.Sat (φ.erase C')
            (Function.update
              (Function.update τ (Sum.inr y) (if b then τ (Sum.inl i) else !τ (Sum.inl i)))
              (Sum.inl i) (τ (Sum.inl i))) := by
      intro τ
      constructor
      · intro h D hD
        exact (hmap_eval D τ hD).mp (h (D.image mapLit) (Finset.mem_image_of_mem _ hD))
      · intro h E hE
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
        exact (hmap_eval D τ hD).mpr (h D hD)
    have hgen_φ' : IsGeneralizedPEncoding φ' := by
      constructor
      · intro r
        by_cases hri : r = i
        · subst hri
          by_contra hunsat
          have hno_yb : ∀ σ : Fin n ⊕ Y → Bool, φ.Sat σ → σ (Sum.inr y) ≠ b := by
            intro σ hσ hσy
            let τ : Fin n ⊕ Y → Bool := Function.update σ (Sum.inl r) true
            have hτsat : φ'.Sat τ := by
              rw [hsat_φ'_iff]
              intro D hD
              have hDφ : D ∈ φ := Finset.mem_of_mem_erase hD
              have hDC' : D ≠ C' := (Finset.mem_erase.mp hD).1
              obtain ⟨m, hm, hσm⟩ := hσ D hDφ
              refine ⟨m, hm, ?_⟩
              cases m with
              | mk v p =>
                cases v with
                | inl k =>
                  by_cases hkr : k = r
                  · subst hkr
                    cases p with
                    | false => exact absurd (huniq D hDφ hm) hDC'
                    | true => simp [τ]
                  · simp [τ, hkr, hσm]
                | inr y' =>
                  by_cases hy' : y' = y
                  · subst hy'
                    simp [τ, hσy ▸ hσm]
                  · simp [τ, hy', hσm]
            exact hunsat ⟨τ, hτsat, by simp [τ]⟩
          have htrim : IsGeneralizedPEncoding (insert (C'.erase (Sum.inr y, b)) (φ.erase C')) := by
            refine ⟨fun k => ?_, fun a c hac σ hσ hboth => ?_⟩
            · obtain ⟨σ, hσ, hσk⟩ := hmin.1.1 k
              refine ⟨σ, ?_, hσk⟩
              intro D hD
              simp only [Finset.mem_insert, Finset.mem_erase] at hD
              rcases hD with rfl | ⟨-, hDφ⟩
              · obtain ⟨m, hm, hσm⟩ := hσ C' hC'φ
                have hne : m ≠ (Sum.inr y, b) := by
                  rintro rfl; exact hno_yb σ hσ hσm
                exact ⟨m, Finset.mem_erase.mpr ⟨hne, hm⟩, hσm⟩
              · exact hσ D hDφ
            · have hσφ : φ.Sat σ := by
                intro D hD
                by_cases hDC : D = C'
                · subst hDC
                  obtain ⟨m, hm, hσm⟩ := hσ _ (Finset.mem_insert_self _ _)
                  exact ⟨m, Finset.mem_of_mem_erase hm, hσm⟩
                · exact hσ D (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDC, hD⟩))
              exact hmin.1.2 a c hac σ hσφ hboth
          exact hprime.2 C' hC'φ (Sum.inr y, b) hlyC' htrim
        · obtain ⟨σ, hσ, hσr⟩ := hmin.1.1 r
          have hσi : σ (Sum.inl i) = false := by
            cases hi : σ (Sum.inl i)
            · rfl
            · exact absurd ⟨hi, hσr⟩ (hmin.1.2 i r (Ne.symm hri) σ hσ)
          let τ : Fin n ⊕ Y → Bool := Function.update σ (Sum.inl i) (σ (Sum.inr y) == b)
          refine ⟨τ, ?_, by simp [τ, hri, hσr]⟩
          rw [hsat_φ'_iff]
          intro D hD
          have hDφ : D ∈ φ := Finset.mem_of_mem_erase hD
          have hDC' : D ≠ C' := (Finset.mem_erase.mp hD).1
          obtain ⟨m, hm, hσm⟩ := hσ D hDφ
          refine ⟨m, hm, ?_⟩
          cases m with
          | mk v p =>
            cases v with
            | inl k =>
              by_cases hki : k = i
              · subst hki
                cases p with
                | false => exact absurd (huniq D hDφ hm) hDC'
                | true => simp [hσi] at hσm
              · simp [τ, hki, hσm]
            | inr y' =>
              by_cases hy' : y' = y
              · subst hy'
                simp only [Function.update_of_ne (by simp : (Sum.inr y' : Fin n ⊕ Y) ≠ Sum.inl i),
                  Function.update_self, τ]
                cases b <;> cases hsy : σ (Sum.inr y') <;> simp_all
              · simp [τ, hy', hσm]
      · intro a c hac τ hτ ⟨ha, hc⟩
        have hsat_er := (hsat_φ'_iff τ).mp hτ
        set σ : Fin n ⊕ Y → Bool :=
          Function.update
            (Function.update τ (Sum.inr y) (if b then τ (Sum.inl i) else !τ (Sum.inl i)))
            (Sum.inl i) (τ (Sum.inl i))
        have hσ_sat_φ : φ.Sat σ := by
          intro D hD
          by_cases hDC : D = C'
          · subst hDC
            cases hi : τ (Sum.inl i) with
            | false => exact ⟨(Sum.inl i, false), hC'neg, by simp [σ, hi]⟩
            | true =>
              refine ⟨(Sum.inr y, b), hlyC', ?_⟩
              simp only [σ, Function.update_of_ne (by simp : (Sum.inr y : Fin n ⊕ Y) ≠ Sum.inl i),
                Function.update_self, hi]
              cases b <;> decide
          · exact hsat_er D (Finset.mem_erase.mpr ⟨hDC, hD⟩)
        have hσ_in : ∀ k : Fin n, σ (Sum.inl k) = τ (Sum.inl k) := fun k => by
          by_cases hki : k = i <;> simp [σ, hki]
        exact hmin.1.2 a c hac σ hσ_sat_φ ⟨(hσ_in a).trans ha, (hσ_in c).trans hc⟩
    have hle' := hmin.card_le hgen_φ'
    omega

/-- **Lemma `lem-regular-1`** (`appendix/amo_lower_bound_fixed.tex:58-63`):
If `φ` is a prime minimum-size generalized `P`-encoding on `n ≥ 3` inputs and `|Q_{φ, i}| ≠ 2`
for some `i`, then there is a generalized `P`-encoding `φ'` on `n - 1` inputs with
`|φ| ≥ |φ'| + 3`. -/
theorem lem_regular_1 {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin (n + 1) ⊕ Y)} (hn : 3 ≤ n + 1) (hprime : IsPrime φ) (hmin : IsMinSize φ)
    {i : Fin (n + 1)} (hne2 : (qClauses φ i).card ≠ 2) :
    ∃ φ' : ClauseSet (Fin n ⊕ Y), IsGeneralizedPEncoding φ' ∧ φ'.card + 3 ≤ φ.card := by
  have hgt1 : 1 < (qClauses φ i).card := lemma_no_single_clause hn hprime hmin i
  have hge3 : 3 ≤ (qClauses φ i).card := by omega
  obtain ⟨hgen, hcard, -⟩ := restrictInputFalse_spec hmin.1 i
  exact ⟨restrictInputFalse φ i, hgen, by omega⟩

/-- **Lemma `lem-regular-2`** (`appendix/amo_lower_bound_fixed.tex:65-70`):
If `φ` is a prime minimum-size generalized `P`-encoding on `n ≥ 4` inputs with `|Q_{φ, k}| = 2` for
all `k`, and some `C ∈ Q_{φ, i}` contains an input variable `x_j` (`j ≠ i`), then there is a
generalized `P`-encoding `φ'` on `n - 1` inputs with `|φ| ≥ |φ'| + 3`. -/
theorem lem_regular_2 {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin (n + 1) ⊕ Y)} (hn : 4 ≤ n + 1) (hprime : IsPrime φ) (hmin : IsMinSize φ)
    (hq2 : ∀ k : Fin (n + 1), (qClauses φ k).card = 2)
    {i j : Fin (n + 1)} (hij : j ≠ i) {C : Finset (Literal (Fin (n + 1) ⊕ Y))}
    (hC : C ∈ qClauses φ i) {b : Bool} (hl : (Sum.inl j, b) ∈ C) :
    ∃ φ' : ClauseSet (Fin n ⊕ ℕ), IsGeneralizedPEncoding φ' ∧ φ'.card + 3 ≤ φ.card := by
  have hCφ : C ∈ φ := (Finset.mem_filter.mp hC).1
  have hCi : (Sum.inl i, false) ∈ C := (Finset.mem_filter.mp hC).2
  cases b with
  | true =>
    exfalso
    have htrim : IsGeneralizedPEncoding (insert (C.erase (Sum.inl j, true)) (φ.erase C)) := by
      refine ⟨fun r => ?_, fun a c hac σ hσ hboth => ?_⟩
      · obtain ⟨σ, hσ, hσr⟩ := hmin.1.1 r
        refine ⟨σ, fun D hD => ?_, hσr⟩
        simp only [Finset.mem_insert, Finset.mem_erase] at hD
        rcases hD with rfl | ⟨-, hDφ⟩
        · by_cases hri : r = i
          · subst hri
            have hσj : σ (Sum.inl j) = false := by
              cases hj : σ (Sum.inl j)
              · rfl
              · exact absurd ⟨hσr, hj⟩ (hmin.1.2 r j hij.symm σ hσ)
            obtain ⟨m, hm, hσm⟩ := hσ C hCφ
            have hne : m ≠ (Sum.inl j, true) := by rintro rfl; simp [hσj] at hσm
            exact ⟨m, Finset.mem_erase.mpr ⟨hne, hm⟩, hσm⟩
          · have hσi : σ (Sum.inl i) = false := by
              cases hi : σ (Sum.inl i)
              · rfl
              · exact absurd ⟨hσr, hi⟩ (hmin.1.2 r i hri σ hσ)
            exact ⟨(Sum.inl i, false), Finset.mem_erase.mpr ⟨by simp, hCi⟩, hσi⟩
        · exact hσ D hDφ
      · have hσφ : φ.Sat σ := fun D hD =>
          if hDC : D = C then
            let ⟨m, hm, hσm⟩ := hσ _ (Finset.mem_insert_self _ _)
            hDC ▸ ⟨m, Finset.mem_of_mem_erase hm, hσm⟩
          else hσ D (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDC, hD⟩))
        exact hmin.1.2 a c hac σ hσφ hboth
    exact hprime.2 C hCφ (Sum.inl j, true) hl htrim
  | false =>
    obtain ⟨hgen1, hcard1, hq1⟩ := restrictInputFalse_spec hmin.1 j
    set φ₁ := restrictInputFalse φ j
    have hcard1_le : φ₁.card + 2 ≤ φ.card := by rw [hq2 j] at hcard1; exact hcard1
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij.symm
    have hq1_le1 : (qClauses φ₁ i').card ≤ 1 := by
      have h := hq1 i'
      rw [hi'] at h
      have hlt : ((qClauses φ i).filter fun D => (Sum.inl j, false) ∉ D).card <
          (qClauses φ i).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨C, hC, by simp [hl]⟩
      rw [hq2 i] at hlt
      omega
    obtain ⟨φStar, hprStar, hminStar⟩ := exists_prime_isMinSize n
    by_cases hlt : φStar.card < φ₁.card
    · exact ⟨φStar, hminStar.1, by omega⟩
    · exfalso
      have hmin1 : IsMinSize φ₁ := ⟨hgen1, fun ψ hψ => by
        have := hminStar.2 ψ hψ; omega⟩
      obtain ⟨φ₁', hpr1', hmin1', -, hq1'⟩ := exists_prime_of_isMinSize hmin1
      have hgt1 := lemma_no_single_clause (by omega : 3 ≤ n) hpr1' hmin1' i'
      have := hq1' i'
      omega

/-- **Lemma `lem-regular`** (`appendix/amo_lower_bound_fixed.tex:26-28, 72-86`):
If `φ` is a prime minimum-size generalized `P`-encoding on `n ≥ 4` input variables, then either
there is a generalized `P`-encoding `φ'` on `n` inputs in regular form with `|φ'| = |φ|`, or
there is a generalized `P`-encoding `φ'` on `n - 1` inputs with `|φ| ≥ |φ'| + 3`. -/
theorem lem_regular {n : ℕ} {Y : Type*} [DecidableEq Y]
    {φ : ClauseSet (Fin (n + 1) ⊕ Y)} (hn : 4 ≤ n + 1) (hprime : IsPrime φ) (hmin : IsMinSize φ) :
    (∃ φ' : ClauseSet (Fin (n + 1) ⊕ Y), IsRegularForm φ' ∧ φ'.card = φ.card) ∨
    (∃ φ' : ClauseSet (Fin n ⊕ ℕ), IsGeneralizedPEncoding φ' ∧ φ'.card + 3 ≤ φ.card) := by
  by_cases hq2 : ∀ k : Fin (n + 1), (qClauses φ k).card = 2
  · by_cases hother : ∃ (i j : Fin (n + 1)), j ≠ i ∧
        ∃ C ∈ qClauses φ i, ∃ b : Bool, (Sum.inl j, b) ∈ C
    · right
      obtain ⟨i, j, hij, C, hC, b, hb⟩ := hother
      exact lem_regular_2 hn hprime hmin hq2 hij hC hb
    · left
      push Not at hother
      have hno_taut : ∀ {ψ : ClauseSet (Fin (n + 1) ⊕ Y)}, IsMinSize ψ →
          ∀ i : Fin (n + 1), ∀ C ∈ qClauses ψ i, (Sum.inl i, true) ∉ C := by
        intro ψ hminψ i C hC hpos
        have hCψ : C ∈ ψ := (Finset.mem_filter.mp hC).1
        have hCneg : (Sum.inl i, false) ∈ C := (Finset.mem_filter.mp hC).2
        have hgen' : IsGeneralizedPEncoding (ψ.erase C) := by
          refine ⟨fun r => ?_, fun a b hab σ hσ hboth => ?_⟩
          · obtain ⟨σ, hσ, hσr⟩ := hminψ.1.1 r
            exact ⟨σ, fun D hD => hσ D (Finset.mem_of_mem_erase hD), hσr⟩
          · have hσC : ∃ l ∈ C, σ l.1 = l.2 := by
              cases hi : σ (Sum.inl i)
              · exact ⟨(Sum.inl i, false), hCneg, hi⟩
              · exact ⟨(Sum.inl i, true), hpos, hi⟩
            have hσψ : ψ.Sat σ := fun D hD =>
              if hDC : D = C then hDC ▸ hσC else hσ D (Finset.mem_erase.mpr ⟨hDC, hD⟩)
            exact hminψ.1.2 a b hab σ hσψ hboth
        have hle' := hminψ.card_le hgen'
        have hlt' : (ψ.erase C).card < ψ.card := Finset.card_erase_lt_of_mem hCψ
        omega
      let nonBin (ψ : ClauseSet (Fin (n + 1) ⊕ Y)) : ℕ :=
        ((Finset.univ : Finset (Fin (n + 1))).biUnion (qClauses ψ) |>.filter
          fun C => C.card ≠ 2).card
      have hloop : ∀ (k : ℕ) (ψ : ClauseSet (Fin (n + 1) ⊕ Y)),
          nonBin ψ = k →
          IsMinSize ψ →
          ψ.card = φ.card →
          (∀ i : Fin (n + 1), (qClauses ψ i).card = 2) →
          (∀ i : Fin (n + 1), ∀ C ∈ qClauses ψ i,
            ∀ l ∈ C, ∀ j : Fin (n + 1), l.1 = Sum.inl j → l = (Sum.inl i, false)) →
          ∃ φ' : ClauseSet (Fin (n + 1) ⊕ Y), IsRegularForm φ' ∧ φ'.card = φ.card := by
        intro k
        induction k with
        | zero =>
          intro ψ hnb hminψ hcardψ hq2ψ honly
          refine ⟨ψ, ⟨hminψ.1, fun i => ⟨hq2ψ i, fun C hC => ⟨?_, honly i C hC⟩⟩⟩, hcardψ⟩
          by_contra hne2
          have hmem : C ∈ ((Finset.univ : Finset (Fin (n + 1))).biUnion (qClauses ψ)).filter
              fun D => D.card ≠ 2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hC⟩, hne2⟩
          have hpos : 0 < nonBin ψ := Finset.card_pos.mpr ⟨C, hmem⟩
          omega
        | succ k ih =>
          intro ψ hnb hminψ hcardψ hq2ψ honly
          have hpos : 0 < nonBin ψ := by omega
          obtain ⟨C, hCmem⟩ := Finset.card_pos.mp hpos
          obtain ⟨hCu, hCne2⟩ := Finset.mem_filter.mp hCmem
          obtain ⟨i, -, hCi⟩ := Finset.mem_biUnion.mp hCu
          have hCψ : C ∈ ψ := (Finset.mem_filter.mp hCi).1
          have hCneg : (Sum.inl i, false) ∈ C := (Finset.mem_filter.mp hCi).2
          obtain ⟨σ, hσ, hσi⟩ := hminψ.1.1 i
          obtain ⟨l, hlC, hσl⟩ := hσ C hCψ
          have hl_ne : l ≠ (Sum.inl i, false) := by rintro rfl; simp [hσi] at hσl
          have hl_aux : ∀ j : Fin (n + 1), l.1 ≠ Sum.inl j := fun j hj =>
            hl_ne (honly i C hCi l hlC j hj)
          let Cnew : Finset (Literal (Fin (n + 1) ⊕ Y)) := {(Sum.inl i, false), l}
          have hCnew_card : Cnew.card = 2 := Finset.card_pair hl_ne.symm
          have hCnew_sub : Cnew ⊆ C := by
            intro m hm
            simp only [Cnew, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact hCneg
            · exact hlC
          let ψ' : ClauseSet (Fin (n + 1) ⊕ Y) := insert Cnew (ψ.erase C)
          have hgen' : IsGeneralizedPEncoding ψ' := by
            refine ⟨fun r => ?_, fun a b hab τ hτ hboth => ?_⟩
            · by_cases hri : r = i
              · subst hri
                refine ⟨σ, fun D hD => ?_, hσi⟩
                simp only [ψ', Finset.mem_insert, Finset.mem_erase] at hD
                rcases hD with rfl | ⟨-, hDψ⟩
                · exact ⟨l, by simp [Cnew], hσl⟩
                · exact hσ D hDψ
              · obtain ⟨τ, hτ, hτr⟩ := hminψ.1.1 r
                have hτi : τ (Sum.inl i) = false := by
                  cases hi : τ (Sum.inl i)
                  · rfl
                  · exact absurd ⟨hτr, hi⟩ (hminψ.1.2 r i hri τ hτ)
                refine ⟨τ, fun D hD => ?_, hτr⟩
                simp only [ψ', Finset.mem_insert, Finset.mem_erase] at hD
                rcases hD with rfl | ⟨-, hDψ⟩
                · exact ⟨(Sum.inl i, false), by simp [Cnew], hτi⟩
                · exact hτ D hDψ
            · have hτψ : ψ.Sat τ := fun D hD =>
                if hDC : D = C then
                  let ⟨m, hm, hτm⟩ := hτ Cnew (Finset.mem_insert_self _ _)
                  hDC ▸ ⟨m, hCnew_sub hm, hτm⟩
                else hτ D (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDC, hD⟩))
              exact hminψ.1.2 a b hab τ hτψ hboth
          have hcard'_le : ψ'.card ≤ ψ.card :=
            (Finset.card_insert_le _ _).trans (le_of_eq (Finset.card_erase_add_one hCψ))
          have hcard'_ge : ψ.card ≤ ψ'.card := hminψ.card_le hgen'
          have hcard'_eq : ψ'.card = ψ.card := le_antisymm hcard'_le hcard'_ge
          have hCnew_notmem : Cnew ∉ ψ.erase C := by
            intro hm
            have h1 : ψ'.card = (ψ.erase C).card := Finset.card_insert_of_mem hm
            have h2 : (ψ.erase C).card + 1 = ψ.card := Finset.card_erase_add_one hCψ
            omega
          have hC_only_i : ∀ r : Fin (n + 1), r ≠ i → (Sum.inl r, false) ∉ C := fun r hri hm => by
            have := honly i C hCi (Sum.inl r, false) hm r rfl
            exact hri (Sum.inl.inj (Prod.mk.inj this).1)
          have hCnew_only_i : ∀ r : Fin (n + 1), r ≠ i → (Sum.inl r, false) ∉ Cnew := by
            intro r hri hm
            simp only [Cnew, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2
            · exact hri (Sum.inl.inj (Prod.mk.inj h1).1)
            · exact hl_aux r (congrArg Prod.fst h2.symm)
          have hq_eq_other : ∀ r : Fin (n + 1), r ≠ i → qClauses ψ' r = qClauses ψ r := by
            intro r hri
            ext D
            simp only [qClauses, Finset.mem_filter, ψ', Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨-, hDψ⟩, hDr⟩
              · exact absurd hDr (hCnew_only_i r hri)
              · exact ⟨hDψ, hDr⟩
            · rintro ⟨hDψ, hDr⟩
              refine ⟨Or.inr ⟨?_, hDψ⟩, hDr⟩
              rintro rfl
              exact hC_only_i r hri hDr
          have hq_eq_i : qClauses ψ' i = insert Cnew ((qClauses ψ i).erase C) := by
            ext D
            simp only [qClauses, Finset.mem_filter, ψ', Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hDC, hDψ⟩, hDi⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hDC, hDψ, hDi⟩
            · rintro (rfl | ⟨hDC, hDψ, hDi⟩)
              · exact ⟨Or.inl rfl, by simp [Cnew]⟩
              · exact ⟨Or.inr ⟨hDC, hDψ⟩, hDi⟩
          have hq2ψ' : ∀ r : Fin (n + 1), (qClauses ψ' r).card = 2 := by
            intro r
            by_cases hri : r = i
            · subst hri
              rw [hq_eq_i, Finset.card_insert_of_notMem, Finset.card_erase_add_one hCi]
              · exact hq2ψ r
              · intro hm
                exact hCnew_notmem (Finset.mem_erase.mpr
                  ⟨(Finset.mem_erase.mp hm).1,
                    (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1⟩)
            · rw [hq_eq_other r hri, hq2ψ r]
          have honly' : ∀ r : Fin (n + 1), ∀ D ∈ qClauses ψ' r,
              ∀ m ∈ D, ∀ j : Fin (n + 1), m.1 = Sum.inl j → m = (Sum.inl r, false) := by
            intro r D hD m hm j hj
            by_cases hri : r = i
            · subst hri
              rw [hq_eq_i, Finset.mem_insert, Finset.mem_erase] at hD
              rcases hD with rfl | ⟨-, hDold⟩
              · simp only [Cnew, Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl
                · rfl
                · exact absurd hj (hl_aux j)
              · exact honly r D hDold m hm j hj
            · rw [hq_eq_other r hri] at hD
              exact honly r D hD m hm j hj
          have hnb' : nonBin ψ' = k := by
            have hset : ((Finset.univ : Finset (Fin (n + 1))).biUnion (qClauses ψ')).filter
                  (fun D => D.card ≠ 2) =
                (((Finset.univ : Finset (Fin (n + 1))).biUnion (qClauses ψ)).filter
                  (fun D => D.card ≠ 2)).erase C := by
              ext D
              simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.mem_erase]
              constructor
              · rintro ⟨⟨r, hDr⟩, hDne2⟩
                by_cases hri : r = i
                · subst hri
                  rw [hq_eq_i, Finset.mem_insert, Finset.mem_erase] at hDr
                  rcases hDr with rfl | ⟨hDC, hDold⟩
                  · exact absurd hCnew_card hDne2
                  · exact ⟨hDC, ⟨r, hDold⟩, hDne2⟩
                · rw [hq_eq_other r hri] at hDr
                  refine ⟨?_, ⟨r, hDr⟩, hDne2⟩
                  rintro rfl
                  exact hC_only_i r hri (Finset.mem_filter.mp hDr).2
              · rintro ⟨hDC, ⟨r, hDr⟩, hDne2⟩
                refine ⟨⟨r, ?_⟩, hDne2⟩
                by_cases hri : r = i
                · subst hri
                  rw [hq_eq_i]
                  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDC, hDr⟩)
                · rw [hq_eq_other r hri]
                  exact hDr
            have hcard_er : nonBin ψ' + 1 = nonBin ψ := by
              simp only [nonBin, hset]
              exact Finset.card_erase_add_one hCmem
            omega
          exact ih ψ' hnb' ⟨hgen', fun χ hχ => hcard'_eq ▸ hminψ.2 χ hχ⟩ (hcard'_eq.trans hcardψ)
            hq2ψ' honly'
      refine hloop (nonBin φ) φ rfl hmin rfl hq2 fun i C hC l hl j hj => ?_
      cases l with
      | mk v b =>
        simp only at hj
        subst hj
        by_cases hji : j = i
        · subst hji
          cases b with
          | false => rfl
          | true => exact absurd hl (hno_taut hmin j C hC)
        · exact absurd hl (hother i j hji C hC b)
  · right
    push Not at hq2
    obtain ⟨i, hne2⟩ := hq2
    obtain ⟨φ₁, hgen1, hcard1⟩ := lem_regular_1 (by omega) hprime hmin hne2
    obtain ⟨φ', hgen', hcard'⟩ := exists_natAux_of_isGeneralizedPEncoding hgen1
    exact ⟨φ', hgen', by omega⟩

/-! ### Lemma `lem-weaker-lb` (`appendix/amo_lower_bound_fixed.tex:90-96`) -/

private theorem lem_weaker_lb_nat : ∀ {n : ℕ} {φ : ClauseSet (Fin n ⊕ ℕ)},
    3 ≤ n → IsGeneralizedPEncoding φ → min (2 * n) (3 * n - 6) ≤ φ.card := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ m ih =>
    intro φ hn hφ
    obtain ⟨φStar, hpr, hmin⟩ := exists_prime_isMinSize (m + 1)
    have hle_star : φStar.card ≤ φ.card := hmin.card_le hφ
    suffices h : min (2 * (m + 1)) (3 * (m + 1) - 6) ≤ φStar.card by omega
    by_cases hm3 : m + 1 = 3
    · by_contra hlt
      have hcard_le2 : φStar.card ≤ 2 := by omega
      have hq_ge2 : ∀ i : Fin (m + 1), 2 ≤ (qClauses φStar i).card := fun i =>
        lemma_no_single_clause hn hpr hmin i
      have hall_neg : ∀ i : Fin (m + 1), ∀ C ∈ φStar, (Sum.inl i, false) ∈ C := by
        intro i
        have hsub : qClauses φStar i ⊆ φStar := Finset.filter_subset _ _
        have heq : qClauses φStar i = φStar :=
          Finset.eq_of_subset_of_card_le hsub (by have := hq_ge2 i; omega)
        intro C hC
        rw [← heq] at hC
        exact (Finset.mem_filter.mp hC).2
      let i0 : Fin (m + 1) := ⟨0, by omega⟩
      let i1 : Fin (m + 1) := ⟨1, by omega⟩
      let i2 : Fin (m + 1) := ⟨2, by omega⟩
      let σ : Fin (m + 1) ⊕ ℕ → Bool := fun v =>
        match v with
        | Sum.inl k => decide (k = i0 ∨ k = i1)
        | Sum.inr _ => false
      have hσ : φStar.Sat σ := fun C hC =>
        ⟨(Sum.inl i2, false), hall_neg i2 C hC, by simp [σ, i0, i1, i2]⟩
      exact hmin.1.2 i0 i1 (by simp [i0, i1]) σ hσ ⟨by simp [σ], by simp [σ]⟩
    · have hm4 : 4 ≤ m + 1 := by omega
      rcases lem_regular hm4 hpr hmin with ⟨φ', hreg', hcard'⟩ | ⟨φ', hgen', hcard'⟩
      · have hdisj :
            ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
              (qClauses φ') := by
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro C hCi hCj
          have h1 := (hreg'.2 i).2 C hCi |>.2 (Sum.inl j, false) (Finset.mem_filter.mp hCj).2 j rfl
          exact hij (Sum.inl.inj (Prod.mk.inj h1).1).symm
        have hsub : (Finset.univ : Finset (Fin (m + 1))).biUnion (qClauses φ') ⊆ φ' := by
          intro C hC
          obtain ⟨i, -, hCi⟩ := Finset.mem_biUnion.mp hC
          exact (Finset.mem_filter.mp hCi).1
        have hge2n : 2 * (m + 1) ≤ φ'.card := by
          calc
            2 * (m + 1) = ∑ i : Fin (m + 1), (qClauses φ' i).card := by
              simp [fun i => (hreg'.2 i).1, mul_comm]
            _ = ((Finset.univ : Finset (Fin (m + 1))).biUnion (qClauses φ')).card :=
              (Finset.card_biUnion hdisj).symm
            _ ≤ φ'.card := Finset.card_le_card hsub
        omega
      · have hih := ih (by omega : 3 ≤ m) hgen'
        omega

/-- **Lemma `lem-weaker-lb`** (`appendix/amo_lower_bound_fixed.tex:90-96`):
Every generalized `P`-encoding `φ` on `n ≥ 3` inputs has `|φ| ≥ min (2 * n) (3 * n - 6)`. -/
theorem lem_weaker_lb {n : ℕ} {Y : Type*} {φ : ClauseSet (Fin n ⊕ Y)}
    (hn : 3 ≤ n) (hφ : IsGeneralizedPEncoding φ) :
    min (2 * n) (3 * n - 6) ≤ φ.card := by
  obtain ⟨ψ, hψ, hcard⟩ := exists_natAux_of_isGeneralizedPEncoding hφ
  exact (lem_weaker_lb_nat hn hψ).trans hcard

end Papers.arxiv_2603_28954
