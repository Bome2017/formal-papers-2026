module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "On minimal
   pattern-containing inversion sequences", arXiv:2602.12130, https://arxiv.org/abs/2602.12130.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12130.Basic
public import Papers.arxiv_2602_12130.MinimalStructure
public import Papers.arxiv_2602_12130.RgfMinimal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Minimal Ascent Sequences

This module formalizes the ascent-sequence part of Section 7 (,
lines 851–862) of Benjamin Testart, *On minimal pattern-containing inversion sequences*
(`arXiv:2602.12130`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ascCount`, `IsLiteralPaperAscentSeq`, `literalPaperAscentSeq_errata`, `IsAscentSeq`,
  `IsRGF.isAscentSeq`, `IsAscentSeq.isInvSeq`, `isAscentSeq_red`, `IsMinimalAscentSeq`: ascent
  count, refutation of the literal definition omitting `+ 1`, and the standard definition from
  Bousquet-Mélou et al. (2010).
- `minimalAscentSeq_10_unique`, `avoidsPattern_10_iff_avoidsPattern_010_of_isAscentSeq`,
  `card_ascentSeq_avoiding_10_eq_010`: uniqueness of `[0, 1, 0]` as a `[1, 0]`-minimal ascent
  sequence and the resulting ascent-sequence Wilf-equivalence of `[1, 0]` and `[0, 1, 0]`.
- `decPattern`, `ascentFactor`, `blockStart`, `decAscentWitness`,
  `isMinimalAscentSeq_decAscentWitness`: quadratic `k^2 + 2 * k - 2` construction of minimal
  ascent sequences for decreasing patterns `decPattern k` (`k ≥ 3`).
- `decAscentWitness_four_eq`, `minimalAscentSeq_3210_witness`, `decAscentWitness_three_eq`,
  `minimalAscentSeq_210_len13`, `minimalAscentSeq_210_len11`: concrete witnesses for
  `[3, 2, 1, 0]` (length 22) and `[2, 1, 0]` (lengths 11 and 13).

## Source correspondence

- `main.tex` (Section 7, , lines 851–862):
  - Lines 851–852: `ascCount`, `IsLiteralPaperAscentSeq`, `literalPaperAscentSeq_errata`,
    `IsAscentSeq`, `IsRGF.isAscentSeq`, `IsAscentSeq.isInvSeq`, `isAscentSeq_red`.
  - Line 856: `minimalAscentSeq_10_unique`, `avoidsPattern_10_iff_avoidsPattern_010_of_isAscentSeq`,
    `card_ascentSeq_avoiding_10_eq_010`.
  - Line 857: `minimalAscentSeq_210_len11`, `minimalAscentSeq_210_len13`.
  - Lines 858–861: `decPattern`, `ascentFactor`, `blockStart`, `decAscentWitness`,
    `isMinimalAscentSeq_decAscentWitness`, `decAscentWitness_four_eq`,
    `minimalAscentSeq_3210_witness`.

## Formalization Notes

- **Line 852 (missing `+ 1` in ascent sequence definition)**: The compiled text states
  `σ_i ≤ asc((σ_j)_{j < i})` for all `i`, omitting `+ 1` for `i ≥ 2`. Under the literal
  inequality, induction forces every entry to equal `0`, contradicting the paper's claims that
  ascent sequences contain RGFs (`[0, 1]`), that `[0, 1, 0]` is `[1, 0]`-minimal, and that the
  length-22 sequence on line 861 is an ascent sequence (`literalPaperAscentSeq_errata`).
-/

public section

namespace Papers.arxiv_2602_12130

/-! ### Ascent Count and Ascent Sequences -/

/-- The number of ascents (indices `i` with `σ[i] < σ[i + 1]`) in `σ`. -/
@[expose] def ascCount : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a < b then 1 else 0) + ascCount (b :: t)

@[simp] theorem ascCount_nil : ascCount [] = 0 := rfl

@[simp] theorem ascCount_singleton (a : ℕ) : ascCount [a] = 0 := rfl

@[simp] theorem ascCount_cons_cons (a b : ℕ) (t : List ℕ) :
    ascCount (a :: b :: t) = (if a < b then 1 else 0) + ascCount (b :: t) := rfl

private lemma sum_fin_congr {n m : ℕ} (h : n = m) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = ∑ j : Fin m, f (Fin.cast h.symm j) := by subst h; rfl

theorem ascCount_eq_card_filter (σ : List ℕ) :
    ascCount σ =
      (Finset.univ.filter fun i : Fin (σ.length - 1) ↦
        σ[i.1]'(by omega) < σ[i.1 + 1]'(by omega)).card := by
  induction σ with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [ascCount_cons_cons, ih, Finset.card_filter, Finset.card_filter,
        sum_fin_congr (by simp : (a :: b :: s).length - 1 = ((b :: s).length - 1) + 1),
        Fin.sum_univ_succ]; simp

theorem ascCount_le_length_sub_one (σ : List ℕ) : ascCount σ ≤ σ.length - 1 := by
  induction σ with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s => rw [ascCount_cons_cons]; simp only [List.length_cons] at ih ⊢; split_ifs <;> omega

theorem ascCount_append_cons (l r : List ℕ) (x : ℕ) :
    ascCount (l ++ x :: r) = ascCount (l ++ [x]) + ascCount (x :: r) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s => simp only [List.cons_append, ascCount_cons_cons] at ih ⊢; omega

private lemma ascCount_append_singleton_ne_nil {l : List ℕ} (hl : l ≠ []) (x : ℕ) :
    ascCount (l ++ [x]) = ascCount l + if l.getLast hl < x then 1 else 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp [ascCount]; rfl
    | cons b s =>
      have ih' := ih (List.cons_ne_nil b s)
      simp only [List.cons_append, ascCount_cons_cons,
        List.getLast_cons (List.cons_ne_nil b s)] at ih' ⊢; omega

theorem ascCount_take_mono {σ : List ℕ} {i j : ℕ} (hij : i ≤ j) :
    ascCount (σ.take i) ≤ ascCount (σ.take j) := by
  rw [ascCount_eq_card_filter, ascCount_eq_card_filter]
  have hlen : (σ.take i).length - 1 ≤ (σ.take j).length - 1 := by
    simp only [List.length_take]; exact Nat.sub_le_sub_right (min_le_min_right _ hij) 1
  rw [← Finset.card_image_of_injective _ (Fin.castLE_injective hlen)]
  refine Finset.card_le_card fun q hq ↦ ?_
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  rw [Finset.mem_filter] at hp ⊢; refine ⟨Finset.mem_univ _, ?_⟩
  have hlt := hp.2; have hp1 : p.1 + 1 < (σ.take j).length := by have := p.2; omega
  have hp0 : p.1 < (σ.take j).length := by omega
  simp only [List.getElem_take] at hlt
  change (σ.take j)[p.1]'hp0 < (σ.take j)[p.1 + 1]'hp1; simp only [List.getElem_take]; exact hlt

theorem ascCount_append_le (l r : List ℕ) :
    ascCount (l ++ r) ≤ ascCount l + ascCount r + 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => cases r with
      | nil => simp
      | cons b s => simp only [List.singleton_append, ascCount_cons_cons, ascCount_singleton];
                    split_ifs <;> omega
    | cons b s => simp only [List.cons_append, ascCount_cons_cons] at ih ⊢; omega

private lemma ascCount_take_red (σ : List ℕ) (i : ℕ) :
    ascCount ((red σ).take i) = ascCount (σ.take i) := by
  rw [ascCount_eq_card_filter, ascCount_eq_card_filter]
  have hlen : ((red σ).take i).length - 1 = (σ.take i).length - 1 := by simp [length_red]
  have hset : (Finset.univ.filter fun j : Fin (((red σ).take i).length - 1) ↦
      ((red σ).take i)[j.1]'(by omega) < ((red σ).take i)[j.1 + 1]'(by omega)) =
      (Finset.univ.filter fun j : Fin ((σ.take i).length - 1) ↦
        (σ.take i)[j.1]'(by omega) < (σ.take i)[j.1 + 1]'(by omega)).image
          (Fin.cast hlen.symm) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have hq1 : q.1 < ((red σ).take i).length - 1 := q.2
    have hqσ : q.1 + 1 < σ.length := by simp only [List.length_take, length_red] at hq1; omega
    refine ⟨fun hlt ↦ ⟨Fin.cast hlen q, by
        simp only [Fin.val_cast, List.getElem_take] at hlt ⊢
        exact (red_lt_red_iff σ (Nat.lt_of_succ_lt hqσ) hqσ).mp hlt, Fin.ext rfl⟩,
      fun ⟨j, hj, hq⟩ ↦ by
        subst hq; simp only [Fin.val_cast, List.getElem_take] at hj ⊢
        exact (red_lt_red_iff σ (Nat.lt_of_succ_lt hqσ) hqσ).mpr hj⟩
  rw [hset, Finset.card_image_of_injective _ (Fin.cast_injective _)]

theorem ascCount_red (σ : List ℕ) : ascCount (red σ) = ascCount σ := by
  have h := ascCount_take_red σ σ.length
  rwa [List.take_of_length_le (by rw [length_red]), List.take_of_length_le le_rfl] at h

/-- Literal formalization of the ascent-sequence condition omitting `+ 1`:
`σ[i] ≤ ascCount (σ.take i)` for all `i < σ.length`. -/
def IsLiteralPaperAscentSeq (σ : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < σ.length), σ[i] ≤ ascCount (σ.take i)

theorem isLiteralPaperAscentSeq_def (σ : List ℕ) :
    IsLiteralPaperAscentSeq σ ↔ ∀ (i : ℕ) (hi : i < σ.length), σ[i] ≤ ascCount (σ.take i) :=
  Iff.rfl

theorem isLiteralPaperAscentSeq_iff_all_zero (σ : List ℕ) :
    IsLiteralPaperAscentSeq σ ↔ ∀ (i : ℕ) (hi : i < σ.length), σ[i] = 0 := by
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ by rw [h i hi]; exact Nat.zero_le _⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have htake : ascCount (σ.take i) = 0 := by
      rw [ascCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      have hj0 : j.1 < (σ.take i).length - 1 := j.2
      have hj_lt : j.1 + 1 < i := by simp only [List.length_take] at hj0; omega
      have h1 : (σ.take i)[j.1]'(by omega) = σ[j.1]'(lt_trans (Nat.lt_of_succ_lt hj_lt) hi) :=
        List.getElem_take
      have h2 : (σ.take i)[j.1 + 1]'(by omega) = σ[j.1 + 1]'(lt_trans hj_lt hi) :=
        List.getElem_take
      rw [h1, h2, ih j.1 (Nat.lt_of_succ_lt hj_lt) (lt_trans (Nat.lt_of_succ_lt hj_lt) hi),
        ih (j.1 + 1) hj_lt (lt_trans hj_lt hi)]
      exact lt_irrefl 0
    have hle := h i hi; omega

instance instDecidableIsLiteralPaperAscentSeq (σ : List ℕ) :
    Decidable (IsLiteralPaperAscentSeq σ) :=
  decidable_of_iff (∀ i : Fin σ.length, σ[i.1] = 0)
    ⟨fun h ↦ (isLiteralPaperAscentSeq_iff_all_zero σ).mpr fun i hi ↦ h ⟨i, hi⟩,
     fun h i ↦ (isLiteralPaperAscentSeq_iff_all_zero σ).mp h i.1 i.2⟩

/-- Refutation of the literal ascent-sequence inequality omitting `+ 1`. -/
theorem literalPaperAscentSeq_errata :
    (IsRGF [0, 1] ∧ ¬ IsLiteralPaperAscentSeq [0, 1]) ∧
      ¬ IsLiteralPaperAscentSeq [0, 1, 0] ∧
      ¬ IsLiteralPaperAscentSeq
        [0, 1, 0, 1, 3, 4, 2, 4, 2, 3, 7, 8, 6, 8, 5, 7, 5, 6, 12, 11, 10, 9] := by
  decide

/-- Standard definition of an *ascent sequence* (Bousquet-Mélou et al., 2010): `σ[0] = 0` and
`σ[i] ≤ 1 + ascCount (σ.take i)` for `1 ≤ i < σ.length`. -/
def IsAscentSeq (σ : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < σ.length), σ[i] ≤ if i = 0 then 0 else 1 + ascCount (σ.take i)

theorem isAscentSeq_def (σ : List ℕ) :
    IsAscentSeq σ ↔
      ∀ (i : ℕ) (hi : i < σ.length), σ[i] ≤ if i = 0 then 0 else 1 + ascCount (σ.take i) :=
  Iff.rfl

instance instDecidableIsAscentSeq (σ : List ℕ) : Decidable (IsAscentSeq σ) :=
  decidable_of_iff
    (∀ i : Fin σ.length, σ[i.1] ≤ if i.1 = 0 then 0 else 1 + ascCount (σ.take i.1))
    ⟨fun h ↦ (isAscentSeq_def σ).mpr fun i hi ↦ h ⟨i, hi⟩,
     fun h i ↦ (isAscentSeq_def σ).mp h i.1 i.2⟩

@[simp] theorem isAscentSeq_nil : IsAscentSeq [] := by intro i hi; simp at hi

theorem isAscentSeq_take {σ : List ℕ} (hσ : IsAscentSeq σ) (k : ℕ) :
    IsAscentSeq (σ.take k) := by
  intro i hi
  have hi' : i < k := by simp only [List.length_take] at hi; omega
  have hiσ : i < σ.length := by simp only [List.length_take] at hi; omega
  rw [List.getElem_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hi')]
  exact hσ i hiσ

/-- Every restricted growth function is an ascent sequence. -/
theorem IsRGF.isAscentSeq {σ : List ℕ} (hσ : IsRGF σ) : IsAscentSeq σ := by
  intro i hi; have hinv := (isInvSeq_def σ).mp hσ.isInvSeq
  split_ifs with hi0
  · subst hi0; exact hinv 0 hi
  · by_cases hle : σ[i] ≤ 1
    · omega
    · have hσ0 : σ[0]'(Nat.pos_of_ne_zero hi0 |>.trans hi) = 0 :=
        Nat.eq_zero_of_le_zero (hinv 0 _)
      have hi_ge2 : 2 ≤ i := by have := hinv i hi; omega
      have hlen_take : (σ.take i).length = i := by simp [Nat.le_of_lt hi]
      have hrec : ∀ v ∈ Finset.Ico 1 σ[i], ∃ p : Fin ((σ.take i).length - 1),
          (σ.take i)[p.1]'(by omega) < (σ.take i)[p.1 + 1]'(by omega) ∧
          σ[p.1 + 1]'(by have hp := p.2; omega) = v := fun v hv ↦ by
        rw [Finset.mem_Ico] at hv
        have hv_mem : v ∈ recValues σ := by
          rcases ((isRGF_def σ).mp hσ).2 with rfl | hEq
          · simp at hi
          · rw [← hEq, Finset.mem_range, Nat.lt_succ_iff]
            exact le_trans (Nat.le_of_lt hv.2) (le_seqMax_of_mem (List.getElem_mem hi))
        rcases mem_recValues_iff.mp hv_mem with ⟨p, hp, hpv, hprec⟩
        have hp_pos : 0 < p := by
          by_contra h0; have hp0 : p = 0 := by omega
          subst hp0; rw [hσ0] at hpv; exact absurd hpv (by omega)
        have hp_lt : p < i := by
          by_contra hge; rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hgt
          · omega
          · have := hprec i hgt; omega
        refine ⟨⟨p - 1, by omega⟩, ?_, by simpa [Nat.sub_add_cancel hp_pos] using hpv⟩
        have h1 : (σ.take i)[p - 1]'(by omega) = σ[p - 1]'(by omega) := List.getElem_take
        have h2 : (σ.take i)[p - 1 + 1]'(by omega) = σ[p]'hp := by
          rw [List.getElem_take]; congr 1; omega
        rw [h1, h2]; exact hprec (p - 1) (by omega)
      classical
      have hsub : ((Finset.Ico 1 σ[i]).attach.image fun v ↦ (hrec v.1 v.2).choose) ⊆
          Finset.univ.filter fun p : Fin ((σ.take i).length - 1) ↦
            (σ.take i)[p.1]'(by omega) < (σ.take i)[p.1 + 1]'(by omega) := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrec v.1 v.2).choose_spec.1⟩
      have hinj : Function.Injective fun v : ↑(Finset.Ico 1 σ[i]) ↦ (hrec v.1 v.2).choose :=
        fun v₁ v₂ heq ↦ by
          have h1 := (hrec v₁.1 v₁.2).choose_spec.2; have h2 := (hrec v₂.1 v₂.2).choose_spec.2
          have hv_eq : (hrec v₁.1 v₁.2).choose.1 = (hrec v₂.1 v₂.2).choose.1 := congrArg Fin.val heq
          exact Subtype.ext (by rw [← h1, ← h2]; congr 1; omega)
      have hcard : (Finset.Ico 1 σ[i]).card ≤ ascCount (σ.take i) := by
        rw [ascCount_eq_card_filter, ← Finset.card_attach, ← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard; omega

/-- Every ascent sequence is an inversion sequence. -/
theorem IsAscentSeq.isInvSeq {σ : List ℕ} (hσ : IsAscentSeq σ) : IsInvSeq σ := by
  rw [isInvSeq_def]; intro i hi; have hle := hσ i hi
  split_ifs at hle with hi0
  · subst hi0; exact hle
  · have htake := ascCount_le_length_sub_one (σ.take i)
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at htake; omega

/-- The reduction `red(σ)` of an ascent sequence `σ` is an ascent sequence. -/
theorem isAscentSeq_red {σ : List ℕ} (hσ : IsAscentSeq σ) : IsAscentSeq (red σ) := by
  intro i hi; have hiσ : i < σ.length := by simpa [length_red] using hi
  have hle := hσ i hiσ; have hred := red_getElem_le σ hiσ
  rw [← ascCount_take_red σ i] at hle; split_ifs at hle ⊢ <;> omega

private lemma containsPattern_red_self' (σ : List ℕ) : ContainsPattern (red σ) σ :=
  (containsPattern_red_iff (red σ) σ).mp (containsPattern_refl (red σ))

/-- `σ` is a `ρ`-minimal ascent sequence if `σ` is a minimal element of the ascent sequences
that are Cayley permutations containing `ρ` under pattern containment. -/
def IsMinimalAscentSeq (ρ σ : List ℕ) : Prop :=
  IsAscentSeq σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ ∧
    ∀ τ, IsAscentSeq τ → IsCayleyPerm τ → ContainsPattern ρ τ → ContainsPattern τ σ → τ = σ

theorem isMinimalAscentSeq_def (ρ σ : List ℕ) :
    IsMinimalAscentSeq ρ σ ↔
      IsAscentSeq σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ ∧
        ∀ τ, IsAscentSeq τ → IsCayleyPerm τ → ContainsPattern ρ τ → ContainsPattern τ σ → τ = σ :=
  Iff.rfl

theorem isMinimalAscentSeq_iff_minimal_length {ρ σ : List ℕ} (hσ : IsAscentSeq σ)
    (hσ_cp : IsCayleyPerm σ) :
    IsMinimalAscentSeq ρ σ ↔
      ContainsPattern ρ σ ∧
        ¬ ∃ τ : List ℕ,
          IsAscentSeq τ ∧ τ.length < σ.length ∧ ContainsPattern ρ τ ∧ ContainsPattern τ σ := by
  refine ⟨fun ⟨_, _, hρσ, hmin⟩ ↦ ⟨hρσ, fun ⟨τ, hτ, hlen, hρτ, hτσ⟩ ↦ ?_⟩,
    fun ⟨hρσ, hno⟩ ↦ ⟨hσ, hσ_cp, hρσ, fun τ hτ hτ_cp hρτ hτσ ↦ ?_⟩⟩
  · have hlen' : (red τ).length = σ.length := congrArg List.length
      (hmin (red τ) (isAscentSeq_red hτ) (isCayleyPerm_red τ)
        ((containsPattern_red_iff ρ τ).mpr hρτ)
        (containsPattern_trans (containsPattern_red_self' τ) hτσ))
    rw [length_red] at hlen'; omega
  · rcases eq_or_lt_of_le (length_le_of_containsPattern hτσ) with hlen | hlt
    · exact eq_of_containsPattern_of_length_eq hτ_cp hσ_cp hτσ hlen
    · exact absurd ⟨τ, hτ, hlt, hρτ, hτσ⟩ hno

/-! ### Uniqueness of `[0, 1, 0]` and Ascent Wilf-Equivalence -/

private lemma exists_first_descent {σ : List ℕ} (hpat : ContainsPattern [1, 0] σ) :
    ∃ (j : ℕ) (h : j + 1 < σ.length),
      σ[j + 1]'h < σ[j]'(Nat.lt_of_succ_lt h) ∧
      ∀ t < j, ∀ ht : t + 1 < σ.length, σ[t]'(Nat.lt_of_succ_lt ht) ≤ σ[t + 1]'ht := by
  classical
  have hex : ∃ j : ℕ, ∃ h : j + 1 < σ.length, σ[j + 1]'h < σ[j]'(Nat.lt_of_succ_lt h) := by
    by_contra hnone; push Not at hnone
    have hmono : ∀ a b : ℕ, (ha : a < σ.length) → (hb : b < σ.length) → a ≤ b → σ[a] ≤ σ[b] := by
      intro a b ha hb hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih => exact le_trans (ih (by omega) (by omega)) (hnone (a + d) hb)
    rcases (containsPattern_def [1, 0] σ).mp hpat with ⟨r, hr⟩
    have hlt_r : (r 0).1 < (r 1).1 := r.lt_iff_lt.mpr (by decide)
    have hlt_val : σ[(r 1).1] < σ[(r 0).1] :=
      ((isPatternOccurrence_def [1, 0] σ r).mp hr 1 0).mp (by decide)
    have hle_val := hmono (r 0).1 (r 1).1 (r 0).2 (r 1).2 (Nat.le_of_lt hlt_r); omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun t ht ht1 ↦ ?_⟩
  exact Nat.not_lt.mp fun hlt ↦ Nat.find_min hex ht ⟨ht1, hlt⟩

private lemma ascCount_take_le_of_nondec {σ : List ℕ} {t : ℕ} (ht : t < σ.length)
    (hnondec : ∀ u < t, ∀ hu : u + 1 < σ.length, σ[u]'(Nat.lt_of_succ_lt hu) ≤ σ[u + 1]'hu) :
    ascCount (σ.take (t + 1)) ≤ σ[t] := by
  induction t with
  | zero =>
    have h := ascCount_le_length_sub_one (σ.take (0 + 1))
    simp only [List.length_take] at h; omega
  | succ t ih =>
    have hih := ih (Nat.lt_of_succ_lt ht) (fun u hu hu1 ↦ hnondec u (Nat.lt_succ_of_lt hu) hu1)
    have htake : σ.take (t + 1 + 1) = σ.take (t + 1) ++ [σ[t + 1]] :=
      List.take_succ_eq_append_getElem ht
    have hne : σ.take (t + 1) ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this; omega
    have hlast : (σ.take (t + 1)).getLast hne = σ[t] := by
      rw [List.getLast_eq_getElem]; simp only [List.getElem_take, List.length_take]; congr 1; omega
    rw [htake, ascCount_append_singleton_ne_nil hne, hlast]
    have hle := hnondec t (Nat.lt_succ_self t) ht; split_ifs <;> omega

private lemma containsPattern_010_of_containsPattern_10_of_isAscentSeq {σ : List ℕ}
    (hσ : IsAscentSeq σ) (h10 : ContainsPattern [1, 0] σ) : ContainsPattern [0, 1, 0] σ := by
  obtain ⟨j, hj_lt, hj_desc, hj_min⟩ := exists_first_descent h10
  have hcov : ∀ (t : ℕ) (ht : t ≤ j), ∀ v ≤ σ[t]'(by omega),
      ∃ (i : ℕ) (hi : i ≤ t), σ[i]'(by omega) = v := by
    intro t ht
    induction t with
    | zero =>
      intro v hv
      have h0 : σ[0]'(by omega) = 0 := Nat.eq_zero_of_le_zero (hσ 0 (by omega))
      exact ⟨0, le_rfl, by omega⟩
    | succ t ih =>
      intro v hv
      have hle_step := hj_min t (by omega) (by omega)
      have hasc := ascCount_take_le_of_nondec (t := t) (by omega)
        (fun u hu hu1 ↦ hj_min u (by omega) hu1)
      have hbd := hσ (t + 1) (by omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero t))] at hbd
      rcases eq_or_lt_of_le hv with rfl | hlt
      · exact ⟨t + 1, le_rfl, rfl⟩
      · obtain ⟨i, hi_le, hi_eq⟩ := ih (by omega) v (by omega)
        exact ⟨i, Nat.le_succ_of_le hi_le, hi_eq⟩
  obtain ⟨i, hi_le, hi_eq⟩ := hcov j le_rfl (σ[j + 1]'hj_lt) (Nat.le_of_lt hj_desc)
  have hi_lt : i < j := lt_of_le_of_ne hi_le fun h ↦ by subst h; omega
  let r : Fin 3 ↪o Fin σ.length :=
    OrderEmbedding.ofStrictMono
      (fun k : Fin 3 ↦ match k.1 with
        | 0 => ⟨i, by omega⟩ | 1 => ⟨j, by omega⟩ | _ => ⟨j + 1, hj_lt⟩)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab ⊢ <;> omega)
  have hr0 : (r 0).1 = i := rfl; have hr1 : (r 1).1 = j := rfl; have hr2 : (r 2).1 = j + 1 := rfl
  refine (containsPattern_def [0, 1, 0] σ).mpr
    ⟨r, (isPatternOccurrence_def [0, 1, 0] σ r).mpr fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> simp [hr0, hr1, hr2, hi_eq, hj_desc, lt_asymm hj_desc]

/-- An ascent sequence avoids `[1, 0]` if and only if it avoids `[0, 1, 0]`. -/
theorem avoidsPattern_10_iff_avoidsPattern_010_of_isAscentSeq {σ : List ℕ} (hσ : IsAscentSeq σ) :
    AvoidsPattern [1, 0] σ ↔ AvoidsPattern [0, 1, 0] σ := by
  rw [avoidsPattern_def, avoidsPattern_def]
  exact not_congr ⟨containsPattern_010_of_containsPattern_10_of_isAscentSeq hσ,
    fun h010 ↦ containsPattern_trans (by decide) h010⟩

/-- `[1, 0]` and `[0, 1, 0]` are Wilf-equivalent for ascent sequences. -/
theorem card_ascentSeq_avoiding_10_eq_010 (n : ℕ) :
    Fintype.card {σ : InvSeq n // IsAscentSeq σ.1 ∧ AvoidsPattern [1, 0] σ.1} =
      Fintype.card {σ : InvSeq n // IsAscentSeq σ.1 ∧ AvoidsPattern [0, 1, 0] σ.1} :=
  Fintype.card_congr <|
    Equiv.subtypeEquivRight fun _ ↦
      and_congr_right fun hσ ↦ avoidsPattern_10_iff_avoidsPattern_010_of_isAscentSeq hσ

/-- `[0, 1, 0]` is the unique `[1, 0]`-minimal ascent sequence. -/
theorem minimalAscentSeq_10_unique (σ : List ℕ) :
    IsMinimalAscentSeq [1, 0] σ ↔ σ = [0, 1, 0] := by
  constructor
  · rintro ⟨hσ, _, h10, hmin⟩
    exact (hmin [0, 1, 0] (by decide) (by decide) (by decide)
      (containsPattern_010_of_containsPattern_10_of_isAscentSeq hσ h10)).symm
  · rintro rfl
    rw [isMinimalAscentSeq_iff_minimal_length (by decide) (by decide)]
    refine ⟨by decide, ?_⟩
    rintro ⟨τ, hτ_asc, hτ_lt, h10, _⟩
    have hle := length_le_of_containsPattern
      (containsPattern_010_of_containsPattern_10_of_isAscentSeq hτ_asc h10)
    simp only [List.length_cons, List.length_nil] at hτ_lt hle; omega

/-! ### Quadratic-Length Minimal Ascent Sequences for Decreasing Patterns -/

/-- The strictly decreasing pattern `[k - 1, k - 2, ..., 0]` of length `k`. -/
@[expose] def decPattern (k : ℕ) : List ℕ :=
  List.ofFn fun i : Fin k ↦ k - 1 - i.1

@[simp] theorem length_decPattern (k : ℕ) : (decPattern k).length = k := by simp [decPattern]

theorem getElem_decPattern {k i : ℕ} (hi : i < (decPattern k).length) :
    (decPattern k)[i] = k - 1 - i := by simp [decPattern]

/-- Entry `i` of the interleaved ascent factor on `[a, a + s - 1]`. -/
@[expose] def ascentFactorVal (a s i : ℕ) : ℕ :=
  if i % 2 = 0 then
    if i / 2 + 1 < s then a + s - 2 - i / 2 else a
  else
    if i / 2 = 0 then a + s - 1 else a + s - i / 2

/-- The length-`2 * s` factor on `[a, a + s - 1]` obtained by interleaving
`[a + s - 2, ..., a + 1, a, a]` and `[a + s - 1, a + s - 1, a + s - 2, ..., a + 1]`. -/
@[expose] def ascentFactor (a s : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (2 * s) ↦ ascentFactorVal a s i.1

@[simp] theorem length_ascentFactor (a s : ℕ) : (ascentFactor a s).length = 2 * s := by
  simp [ascentFactor]

/-- Starting value `j * (j + 3) / 2` of the `j`-th interleaved block in `decAscentWitness`. -/
@[expose] def blockStart (j : ℕ) : ℕ :=
  j * (j + 3) / 2

/-- Concatenation of interleaved factors with block sizes `sizes` starting at value offset `a`. -/
@[expose] def ascentBlockPrefix : List ℕ → ℕ → List ℕ
  | [], _ => []
  | s :: rest, a => ascentFactor a s ++ ascentBlockPrefix rest (a + s)

/-- The quadratic-length (`k^2 + 2 * k - 2`) minimal ascent sequence for `decPattern k` (`k ≥ 3`),
formed by concatenating `k - 1` interleaved factors of sizes `2, 3, ..., k` followed by a shifted
occurrence of `decPattern k`. -/
@[expose] def decAscentWitness (k : ℕ) : List ℕ :=
  ((List.range (k - 1)).flatMap fun j ↦ ascentFactor (blockStart j) (j + 2)) ++
    (decPattern k).map (· + blockStart (k - 1))

private lemma orderEmbedding_add_le {n N : ℕ} (f : Fin n ↪o Fin N) {a d : ℕ} (h : a + d < n) :
    (f ⟨a, by omega⟩).1 + d ≤ (f ⟨a + d, h⟩).1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : (f ⟨a + d, by omega⟩).1 < (f ⟨a + (d + 1), h⟩).1 :=
      f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
    have ih' := ih (by omega); omega

private lemma ascentFactorVal_bounds {a s i : ℕ} (hs : 2 ≤ s) (hi : i < 2 * s) :
    a ≤ ascentFactorVal a s i ∧ ascentFactorVal a s i < a + s := by
  unfold ascentFactorVal; split_ifs <;> omega

private lemma ascentFactorVal_lt_imp_parity {a s i j : ℕ} (hs : 2 ≤ s) (hij : i < j)
    (hj : j < 2 * s) (hlt : ascentFactorVal a s i < ascentFactorVal a s j) :
    i % 2 = 0 ∧ j % 2 = 1 := by
  unfold ascentFactorVal at hlt; split_ifs at hlt <;> omega

private lemma ascentFactorVal_eq_a_iff {a s i : ℕ} (hs : 2 ≤ s) (hi : i < 2 * s) :
    ascentFactorVal a s i = a ↔ i = 2 * (s - 2) ∨ i = 2 * (s - 1) := by
  unfold ascentFactorVal; split_ifs <;> omega

private lemma ascentFactorVal_eq_top_iff {a s i : ℕ} (hs : 2 ≤ s) (hi : i < 2 * s) :
    ascentFactorVal a s i = a + s - 1 ↔ i = 1 ∨ i = 3 := by
  unfold ascentFactorVal; split_ifs <;> omega

private lemma ascentFactorVal_eq_mid_iff {a s i w : ℕ} (hs : 2 ≤ s) (hi : i < 2 * s)
    (ha : a < w) (hb : w < a + s - 1) :
    ascentFactorVal a s i = w ↔ i = 2 * (a + s - 2 - w) ∨ i = 2 * (a + s - w) + 1 := by
  unfold ascentFactorVal; split_ifs <;> omega

private lemma mem_ascentFactor_iff {a s w : ℕ} (hs : 2 ≤ s) :
    w ∈ ascentFactor a s ↔ a ≤ w ∧ w < a + s := by
  rw [ascentFactor, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ascentFactorVal_bounds hs i.2
  · rintro ⟨ha, hb⟩
    by_cases h1 : w = a
    · rw [h1]; exact ⟨⟨2 * (s - 1), by omega⟩,
        (ascentFactorVal_eq_a_iff hs (by omega)).mpr (Or.inr rfl)⟩
    · by_cases h2 : w = a + s - 1
      · rw [h2]; exact ⟨⟨1, by omega⟩, (ascentFactorVal_eq_top_iff hs (by omega)).mpr (Or.inl rfl)⟩
      · exact ⟨⟨2 * (a + s - 2 - w), by omega⟩,
          (ascentFactorVal_eq_mid_iff hs (by omega) (by omega) (by omega)).mpr (Or.inl rfl)⟩

private lemma ascCount_ascentFactor {a s : ℕ} (hs : 2 ≤ s) :
    ascCount (ascentFactor a s) = s := by
  rw [ascCount_eq_card_filter]
  let f : Fin s → Fin ((ascentFactor a s).length - 1) :=
    fun t ↦ ⟨2 * t.1, by rw [length_ascentFactor]; omega⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [f] at this; omega)
  have hset : (Finset.univ.filter fun i : Fin ((ascentFactor a s).length - 1) ↦
      (ascentFactor a s)[i.1]'(by omega) < (ascentFactor a s)[i.1 + 1]'(by omega)) =
      Finset.univ.image f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have hi : i.1 < 2 * s - 1 := by simpa [length_ascentFactor] using i.2
    simp only [ascentFactor, List.getElem_ofFn]
    constructor
    · intro hlt
      have hpar := ascentFactorVal_lt_imp_parity hs (Nat.lt_succ_self i.1) (by omega) hlt
      exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨t, rfl⟩; dsimp [f]; unfold ascentFactorVal; split_ifs <;> omega
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma ascentFactor_fiber_props {a s w : ℕ} (hs : 2 ≤ s) (ha : a ≤ w) (hb : w < a + s) :
    let F := Finset.univ.filter fun i : Fin (2 * s) ↦ ascentFactorVal a s i.1 = w
    F.card = 2 ∧
      (∑ i ∈ F.filter (·.1 % 2 = 0), i.1 / 2) + 2 =
        (∑ i ∈ F.filter (·.1 % 2 = 1), i.1 / 2) +
          if w = a then 2 * s - 1 else if w = a + s - 1 then 1 else 0 := by
  intro F
  by_cases h1 : w = a
  · have hF : F = {⟨2 * (s - 2), by omega⟩, ⟨2 * (s - 1), by omega⟩} := by
      ext i; simp only [F, h1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; exact ascentFactorVal_eq_a_iff hs i.2
    have hne : (⟨2 * (s - 2), by omega⟩ : Fin (2 * s)) ≠ ⟨2 * (s - 1), by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hFe : F.filter (·.1 % 2 = 0) = F := Finset.filter_true_of_mem fun i hi ↦ by
      have := (ascentFactorVal_eq_a_iff hs i.2).mp ((Finset.mem_filter.mp hi).2.trans h1); omega
    have hFo : F.filter (·.1 % 2 = 1) = ∅ := Finset.filter_false_of_mem fun i hi ↦ by
      have := (ascentFactorVal_eq_a_iff hs i.2).mp ((Finset.mem_filter.mp hi).2.trans h1); omega
    rw [hFe, hFo, hF, Finset.card_pair hne, Finset.sum_pair hne, Finset.sum_empty]
    exact ⟨rfl, by dsimp only; split_ifs; omega⟩
  · by_cases h2 : w = a + s - 1
    · have hF : F = {⟨1, by omega⟩, ⟨3, by omega⟩} := by
        ext i; simp only [F, h2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; exact ascentFactorVal_eq_top_iff hs i.2
      have hne : (⟨1, by omega⟩ : Fin (2 * s)) ≠ ⟨3, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hFe : F.filter (·.1 % 2 = 0) = ∅ := Finset.filter_false_of_mem fun i hi ↦ by
        have := (ascentFactorVal_eq_top_iff hs i.2).mp ((Finset.mem_filter.mp hi).2.trans h2); omega
      have hFo : F.filter (·.1 % 2 = 1) = F := Finset.filter_true_of_mem fun i hi ↦ by
        have := (ascentFactorVal_eq_top_iff hs i.2).mp ((Finset.mem_filter.mp hi).2.trans h2); omega
      rw [hFe, hFo, hF, Finset.card_pair hne, Finset.sum_pair hne, Finset.sum_empty]
      exact ⟨rfl, by dsimp only; split_ifs; omega⟩
    · have hF : F = {⟨2 * (a + s - 2 - w), by omega⟩, ⟨2 * (a + s - w) + 1, by omega⟩} := by
        ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        exact ascentFactorVal_eq_mid_iff hs i.2 (by omega) (by omega)
      have hne : (⟨2 * (a + s - 2 - w), by omega⟩ : Fin (2 * s)) ≠
          ⟨2 * (a + s - w) + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hFe : F.filter (·.1 % 2 = 0) = {⟨2 * (a + s - 2 - w), by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, F, Finset.mem_univ,
          true_and, ascentFactorVal_eq_mid_iff (a := a) (w := w) hs i.2 (by omega) (by omega)]
        omega
      have hFo : F.filter (·.1 % 2 = 1) = {⟨2 * (a + s - w) + 1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, F, Finset.mem_univ,
          true_and, ascentFactorVal_eq_mid_iff (a := a) (w := w) hs i.2 (by omega) (by omega)]
        omega
      rw [hFe, hFo, hF, Finset.card_pair hne, Finset.sum_singleton, Finset.sum_singleton]
      exact ⟨rfl, by dsimp only; split_ifs; omega⟩

private lemma ascentFactor_subseq_ascCount_bound {a s m : ℕ} (hs : 2 ≤ s)
    (g : Fin m ↪o Fin (2 * s)) :
    let S := List.ofFn fun i : Fin m ↦ ascentFactorVal a s (g i).1
    ascCount S ≤ distCount S ∧ (0 < m → m < 2 * s → ascCount S < distCount S) := by
  classical
  intro S
  have hSlen : S.length = m := by simp [S]
  have hSget : ∀ (k : ℕ) (hk : k < m), S[k]'(by omega) = ascentFactorVal a s (g ⟨k, hk⟩).1 :=
    fun k hk ↦ by simp [S]
  let A : Finset (Fin m) := Finset.univ.filter fun p : Fin m ↦
    ∃ hp : p.1 + 1 < m, ascentFactorVal a s (g p).1 < ascentFactorVal a s (g ⟨p.1 + 1, hp⟩).1
  let B : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦
    ∃ hq : 0 < q.1, ascentFactorVal a s (g ⟨q.1 - 1, by omega⟩).1 < ascentFactorVal a s (g q).1
  have hA_even : ∀ p ∈ A, (g p).1 % 2 = 0 := fun p hp ↦ by
    rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hlt⟩
    exact (ascentFactorVal_lt_imp_parity hs
      (g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.1))) (g ⟨p.1 + 1, hp1⟩).2 hlt).1
  have hB_odd : ∀ q ∈ B, (g q).1 % 2 = 1 := fun q hq ↦ by
    rcases (Finset.mem_filter.mp hq).2 with ⟨hq0, hlt⟩
    exact (ascentFactorVal_lt_imp_parity hs
      (g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))) (g q).2 hlt).2
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    have h1 := hA_even p hpA; have h2 := hB_odd p hpB; omega
  have hA_card : A.card = ascCount S := by
    rw [ascCount_eq_card_filter]
    let embA : Fin (S.length - 1) → Fin m := fun i ↦ ⟨i.1, by omega⟩
    have hembA_inj : Function.Injective embA := fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    have hbij : A = (Finset.univ.filter fun i : Fin (S.length - 1) ↦
        S[i.1]'(by omega) < S[i.1 + 1]'(by omega)).image embA := by
      ext p; simp only [A, embA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hp1, hlt⟩ ↦ ⟨⟨p.1, by omega⟩, by
          rw [hSget p.1 p.2, hSget (p.1 + 1) hp1]; exact hlt, Fin.ext rfl⟩,
        fun ⟨i, hi, hp⟩ ↦ by
          subst hp; have hi1 : i.1 + 1 < m := by have := i.2; omega
          rw [hSget i.1 (by omega), hSget (i.1 + 1) hi1] at hi; exact ⟨hi1, hi⟩⟩
    rw [hbij, Finset.card_image_of_injective _ hembA_inj]
  let stepAB : {p : Fin m // p ∈ A} → Fin m :=
    fun p ↦ ⟨p.1.1 + 1, (Finset.mem_filter.mp p.2).2.choose⟩
  have hstepAB_inj : Function.Injective stepAB := fun _ _ h ↦ Subtype.ext (Fin.ext (by
    have := congrArg Fin.val h; dsimp [stepAB] at this; omega))
  have hB_eq_img : B = A.attach.image stepAB := by
    ext q; simp only [B, stepAB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    refine ⟨fun ⟨hq0, hlt⟩ ↦ ?_, fun ⟨p, hpA, hq⟩ ↦ ?_⟩
    · have hpA : (⟨q.1 - 1, by omega⟩ : Fin m) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by
          have heq : (⟨(⟨q.1 - 1, by omega⟩ : Fin m).1 + 1, by dsimp only; omega⟩ : Fin m) = q :=
            Fin.ext (by dsimp only; omega)
          rwa [heq]⟩⟩
      exact ⟨⟨q.1 - 1, by omega⟩, hpA, Fin.ext (by dsimp only; omega)⟩
    · subst hq; refine ⟨by dsimp only; omega, ?_⟩
      rcases (Finset.mem_filter.mp hpA).2 with ⟨hp1, hlt⟩
      have heq : (⟨(⟨p.1 + 1, hp1⟩ : Fin m).1 - 1, by dsimp only; omega⟩ : Fin m) = p :=
        Fin.ext (by dsimp only; omega)
      rwa [heq]
  have hB_card : B.card = A.card := by
    rw [hB_eq_img, Finset.card_image_of_injective _ hstepAB_inj, Finset.card_attach]
  have h2asc_le : 2 * ascCount S ≤ m := by
    have hle : (A ∪ B).card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj, hB_card, hA_card] at hle; omega
  let U : Finset ℕ := S.toFinset
  have hU_card : distCount S = U.card := rfl
  have hU_sub : ∀ w ∈ U, a ≤ w ∧ w < a + s := fun w hw ↦ by
    rw [List.mem_toFinset, List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩; exact ascentFactorVal_bounds hs (g i).2
  let fiberU : Finset (Fin (2 * s)) :=
    Finset.univ.filter fun i : Fin (2 * s) ↦ ascentFactorVal a s i.1 ∈ U
  have hfiber_disj : Set.PairwiseDisjoint (U : Set ℕ) fun w ↦
      Finset.univ.filter fun i : Fin (2 * s) ↦ ascentFactorVal a s i.1 = w := fun x _ y _ hxy ↦
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rw [Finset.mem_filter] at hi1 hi2; exact hxy (hi1.2.symm.trans hi2.2)
  have hfiberU_card : fiberU.card = 2 * U.card := by
    have hbi : fiberU = U.biUnion fun w ↦
        Finset.univ.filter fun i : Fin (2 * s) ↦ ascentFactorVal a s i.1 = w := by
      ext i; simp [fiberU]
    rw [hbi, Finset.card_biUnion hfiber_disj, Finset.sum_congr rfl fun w hw ↦
      (ascentFactor_fiber_props hs (hU_sub w hw).1 (hU_sub w hw).2).1]; simp [Nat.mul_comm]
  have himg_sub : Finset.univ.image g ⊆ fiberU := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)⟩
  have hm_le_2U : m ≤ 2 * U.card := by
    have hc := Finset.card_le_card himg_sub
    rwa [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin,
      hfiberU_card] at hc
  refine ⟨by omega, fun hm_pos hm_lt ↦ ?_⟩
  by_cases hmlt : m < 2 * U.card
  · omega
  have hm_eq : m = 2 * U.card := by omega
  have himg_eq : Finset.univ.image g = fiberU := Finset.eq_of_subset_of_card_le himg_sub (by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin,
      hfiberU_card, hm_eq])
  have hU_ne : U.Nonempty := by rw [← Finset.card_pos]; omega
  have hU_lt : U.card < s := by omega
  have hmiss_lt : ∀ k₀ : Fin m, k₀ ∉ A → k₀ ∉ B → ascCount S < U.card := fun k₀ hA hB ↦ by
    have hc := Finset.card_le_card (show A ∪ B ⊆ Finset.univ.erase k₀ from fun x hx ↦
      Finset.mem_erase.mpr
        ⟨(by rintro rfl; exact (Finset.mem_union.mp hx).elim hA hB), Finset.mem_univ _⟩)
    rw [Finset.card_union_of_disjoint hdisj, hB_card, hA_card,
      Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin] at hc
    omega
  by_cases htop : a + s - 1 ∉ U
  · let wmax := U.max' hU_ne
    have hwmax_mem : wmax ∈ U := Finset.max'_mem U hU_ne
    have hwmax_b : a ≤ wmax ∧ wmax < a + s - 1 :=
      ⟨(hU_sub wmax hwmax_mem).1, lt_of_le_of_ne (by have := (hU_sub wmax hwmax_mem).2; omega)
        (fun h ↦ htop (h ▸ hwmax_mem))⟩
    obtain ⟨i₀, hi₀_val, hi₀_even⟩ : ∃ i₀ : Fin (2 * s),
        ascentFactorVal a s i₀.1 = wmax ∧ i₀.1 % 2 = 0 := by
      by_cases hwa : wmax = a
      · exact ⟨⟨2 * (s - 1), by omega⟩,
          ((ascentFactorVal_eq_a_iff hs (by omega)).mpr (Or.inr rfl)).trans hwa.symm,
          by dsimp; omega⟩
      · exact ⟨⟨2 * (a + s - 2 - wmax), by omega⟩,
          (ascentFactorVal_eq_mid_iff hs (by omega) (by omega) hwmax_b.2).mpr (Or.inl rfl),
          by dsimp; omega⟩
    have hi₀_mem : i₀ ∈ fiberU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_val ▸ hwmax_mem⟩
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hi₀_mem)
    exact hmiss_lt k₀ (fun hmem ↦ by
        rcases (Finset.mem_filter.mp hmem).2 with ⟨hk1, hlt⟩
        have hle_max : ascentFactorVal a s (g ⟨k₀.1 + 1, hk1⟩).1 ≤ wmax :=
          Finset.le_max' U _ (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨⟨k₀.1 + 1, hk1⟩, rfl⟩))
        rw [hk₀, hi₀_val] at hlt; omega)
      (fun hmem ↦ by have := hB_odd k₀ hmem; rw [hk₀] at this; omega)
  · push Not at htop
    by_cases hbot : a ∉ U
    · let wmin := U.min' hU_ne
      have hwmin_mem : wmin ∈ U := Finset.min'_mem U hU_ne
      have hwmin_b : a < wmin ∧ wmin < a + s :=
        ⟨lt_of_le_of_ne (hU_sub wmin hwmin_mem).1 (fun h ↦ hbot (h ▸ hwmin_mem)),
          (hU_sub wmin hwmin_mem).2⟩
      obtain ⟨i₀, hi₀_val, hi₀_odd⟩ : ∃ i₀ : Fin (2 * s),
          ascentFactorVal a s i₀.1 = wmin ∧ i₀.1 % 2 = 1 := by
        by_cases hwt : wmin = a + s - 1
        · exact ⟨⟨1, by omega⟩,
            (ascentFactorVal_eq_top_iff hs (by omega)).mpr (Or.inl rfl) |>.trans hwt.symm, rfl⟩
        · exact ⟨⟨2 * (a + s - wmin) + 1, by omega⟩,
            (ascentFactorVal_eq_mid_iff hs (by omega) hwmin_b.1 (by omega)).mpr (Or.inr rfl),
            by dsimp; omega⟩
      have hi₀_mem : i₀ ∈ fiberU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_val ▸ hwmin_mem⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hi₀_mem)
      exact hmiss_lt k₀ (fun hmem ↦ by have := hA_even k₀ hmem; rw [hk₀] at this; omega)
        (fun hmem ↦ by
          rcases (Finset.mem_filter.mp hmem).2 with ⟨hk0, hlt⟩
          have hge_min : wmin ≤ ascentFactorVal a s (g ⟨k₀.1 - 1, by omega⟩).1 :=
            Finset.min'_le U _ (by rw [List.mem_toFinset, List.mem_ofFn]; exact ⟨_, rfl⟩)
          rw [hk₀, hi₀_val] at hlt; omega)
    · push Not at hbot; by_contra hge
      have hasc_eq : ascCount S = U.card := by omega
      have hunion_eq : A ∪ B = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_union_of_disjoint hdisj, hB_card, hA_card, hasc_eq,
          Finset.card_univ, Fintype.card_fin, hm_eq]; omega)
      have hsum_le : ∑ p ∈ A, (g p).1 / 2 ≤ ∑ q ∈ B, (g q).1 / 2 := by
        rw [hB_eq_img, Finset.sum_image (fun _ _ _ _ h ↦ hstepAB_inj h), ← Finset.sum_attach A]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hlt_g : (g p.1).1 < (g (stepAB p)).1 :=
          g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.1.1))
        have heven := hA_even p.1 p.2; omega
      let EvenU : Finset (Fin (2 * s)) := fiberU.filter fun i ↦ i.1 % 2 = 0
      let OddU : Finset (Fin (2 * s)) := fiberU.filter fun i ↦ i.1 % 2 = 1
      have hA_img : A.image g = EvenU := by
        ext i; simp only [EvenU, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ ⟨himg_sub (Finset.mem_image_of_mem _
            (Finset.mem_univ _)), hA_even p hp⟩, fun ⟨hiU, heven⟩ ↦ ?_⟩
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hiU)
        rcases Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_univ p) with hpA | hpB
        · exact ⟨p, hpA, rfl⟩
        · have := hB_odd p hpB; omega
      have hB_img : B.image g = OddU := by
        ext i; simp only [OddU, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨q, hq, hqeq⟩ ↦ hqeq ▸ ⟨himg_sub (Finset.mem_image_of_mem _
            (Finset.mem_univ _)), hB_odd q hq⟩, fun ⟨hiU, hodd⟩ ↦ ?_⟩
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hiU)
        rcases Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_univ q) with hqA | hqB
        · have := hA_even q hqA; omega
        · exact ⟨q, hqB, rfl⟩
      have hsum_img_le : ∑ i ∈ EvenU, i.1 / 2 ≤ ∑ i ∈ OddU, i.1 / 2 := by
        rw [← hA_img, ← hB_img, Finset.sum_image (fun _ _ _ _ h ↦ g.injective h),
          Finset.sum_image (fun _ _ _ _ h ↦ g.injective h)]; exact hsum_le
      have hEven_bi : EvenU = U.biUnion fun w ↦
          (Finset.univ.filter fun i : Fin (2 * s) ↦ ascentFactorVal a s i.1 = w).filter
            (·.1 % 2 = 0) := by ext i; simp [EvenU, fiberU]
      have hOdd_bi : OddU = U.biUnion fun w ↦
          (Finset.univ.filter fun i : Fin (2 * s) ↦ ascentFactorVal a s i.1 = w).filter
            (·.1 % 2 = 1) := by ext i; simp [OddU, fiberU]
      have hbal : (∑ i ∈ EvenU, i.1 / 2) + 2 * U.card = (∑ i ∈ OddU, i.1 / 2) + 2 * s := by
        rw [hEven_bi, hOdd_bi,
          Finset.sum_biUnion (fun x hx y hy hxy ↦
            (hfiber_disj hx hy hxy).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.sum_biUnion (fun x hx y hy hxy ↦
            (hfiber_disj hx hy hxy).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hsum_eq : ∑ w ∈ U, ((∑ i ∈ (Finset.univ.filter fun i : Fin (2 * s) ↦
            ascentFactorVal a s i.1 = w).filter (·.1 % 2 = 0), i.1 / 2) + 2) =
            ∑ w ∈ U, ((∑ i ∈ (Finset.univ.filter fun i : Fin (2 * s) ↦
            ascentFactorVal a s i.1 = w).filter (·.1 % 2 = 1), i.1 / 2) +
              if w = a then 2 * s - 1 else if w = a + s - 1 then 1 else 0) :=
          Finset.sum_congr rfl fun w hw ↦
            (ascentFactor_fiber_props hs (hU_sub w hw).1 (hU_sub w hw).2).2
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Nat.mul_comm U.card 2] at hsum_eq
        have hbonus : (∑ w ∈ U, if w = a then 2 * s - 1 else if w = a + s - 1 then 1 else 0) =
            2 * s := by
          have hsplit : ∀ w ∈ U, (if w = a then 2 * s - 1 else if w = a + s - 1 then 1 else 0) =
              (if w = a then 2 * s - 1 else 0) + (if w = a + s - 1 then 1 else 0) := fun w _ ↦ by
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hbot h),
            ite_eq_left_iff.mpr (fun h ↦ absurd htop h)]; omega
        rwa [hbonus] at hsum_eq
      omega

private lemma not_containsPattern_decPattern_ascentFactor {a s k : ℕ} (hk : 3 ≤ k)
    (hs2 : 2 ≤ s) (hsk : s ≤ k) : ¬ ContainsPattern (decPattern k) (ascentFactor a s) := by
  intro hpat; rcases (containsPattern_def _ _).mp hpat with ⟨r, hr⟩
  have hdec : ∀ i j : Fin (decPattern k).length, i < j →
      (ascentFactor a s)[(r j).1] < (ascentFactor a s)[(r i).1] := fun i j hij ↦ by
    refine ((isPatternOccurrence_def _ _ r).mp hr j i).mp ?_
    rw [getElem_decPattern j.2, getElem_decPattern i.2]
    have hi : i.1 < k := Nat.lt_of_lt_of_eq i.2 (length_decPattern k)
    have hj : j.1 < k := Nat.lt_of_lt_of_eq j.2 (length_decPattern k)
    have : i.1 < j.1 := hij; omega
  have hdrop : ∀ m d : ℕ, (h : m + d < (decPattern k).length) →
      (ascentFactor a s)[(r ⟨m + d, h⟩).1] + d ≤ (ascentFactor a s)[(r ⟨m, by omega⟩).1] := by
    intro m d h; induction d with
    | zero => simp
    | succ d ih =>
      have hlt := hdec ⟨m + d, by omega⟩ ⟨m + (d + 1), h⟩ (Fin.mk_lt_mk.mpr (by omega))
      have ih' := ih (by omega); omega
  have hlast_lt : k - 1 < (decPattern k).length := by rw [length_decPattern]; omega
  have h0_lt : 0 < (decPattern k).length := by rw [length_decPattern]; omega
  have hbounds0 := ascentFactorVal_bounds (a := a) hs2
    (by simpa [length_ascentFactor] using (r ⟨0, h0_lt⟩).2)
  have hboundsL := ascentFactorVal_bounds (a := a) hs2
    (by simpa [length_ascentFactor] using (r ⟨k - 1, hlast_lt⟩).2)
  have hdropL := hdrop 0 (k - 1) (by simpa using hlast_lt)
  simp only [Nat.zero_add, ascentFactor, List.getElem_ofFn] at hdropL
  have hks : s = k := by omega
  subst hks
  have hval_exact : ∀ m : ℕ, (hm : m < (decPattern s).length) →
      ascentFactorVal a s (r ⟨m, hm⟩).1 = a + s - 1 - m := fun m hm ↦ by
    have hm_s : m < s := Nat.lt_of_lt_of_eq hm (length_decPattern s)
    have hd1 := hdrop 0 m (by simpa using hm)
    have hd2 := hdrop m (s - 1 - m) (by rw [length_decPattern]; omega)
    simp only [Nat.zero_add, ascentFactor, List.getElem_ofFn] at hd1 hd2
    have hlast_eq : (⟨m + (s - 1 - m), by rw [length_decPattern]; omega⟩ :
        Fin (decPattern s).length) = ⟨s - 1, hlast_lt⟩ := Fin.ext (by dsimp; omega)
    rw [hlast_eq] at hd2; omega
  have hr0_ge : 1 ≤ (r ⟨0, h0_lt⟩).1 := by
    have hor := (ascentFactorVal_eq_top_iff hs2
      (by simpa [length_ascentFactor] using (r ⟨0, h0_lt⟩).2)).mp
        (by simpa using hval_exact 0 h0_lt)
    omega
  have hpos : ∀ d : ℕ, (hd : 1 + d ≤ s - 2) →
      (r ⟨1 + d, by rw [length_decPattern]; omega⟩).1 = 2 * (d + 2) + 1 := by
    intro d; induction d with
    | zero =>
      intro hd; have h1_lt : 1 + 0 < (decPattern s).length := by rw [length_decPattern]; omega
      let w := a + s - 1 - (1 + 0)
      have hor := (ascentFactorVal_eq_mid_iff (w := w) hs2
        (by simpa [length_ascentFactor] using (r ⟨1 + 0, h1_lt⟩).2) (by omega) (by omega)).mp
        (hval_exact (1 + 0) h1_lt)
      have hlt01 : (r ⟨0, h0_lt⟩).1 < (r ⟨1 + 0, h1_lt⟩).1 :=
        r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
      omega
    | succ d ih =>
      intro hd; have hd_lt : 1 + d < (decPattern s).length := by rw [length_decPattern]; omega
      have hd1_lt : 1 + (d + 1) < (decPattern s).length := by rw [length_decPattern]; omega
      have hprev := ih (by omega)
      let w := a + s - 1 - (1 + (d + 1))
      have hor := (ascentFactorVal_eq_mid_iff (w := w) hs2
        (by simpa [length_ascentFactor] using (r ⟨1 + (d + 1), hd1_lt⟩).2) (by omega) (by omega)).mp
        (hval_exact (1 + (d + 1)) hd1_lt)
      have hlt_step : (r ⟨1 + d, hd_lt⟩).1 < (r ⟨1 + (d + 1), hd1_lt⟩).1 :=
        r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hpen := hpos (s - 3) (by omega)
  have hlt_end : (r ⟨1 + (s - 3), by rw [length_decPattern]; omega⟩).1 < (r ⟨s - 1, hlast_lt⟩).1 :=
    r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
  have hlast_bd : (r ⟨s - 1, hlast_lt⟩).1 < 2 * s := by
    simpa [length_ascentFactor] using (r ⟨s - 1, hlast_lt⟩).2
  omega

private lemma length_ascentBlockPrefix (sizes : List ℕ) (a : ℕ) :
    (ascentBlockPrefix sizes a).length = 2 * sizes.sum := by
  induction sizes generalizing a with
  | nil => simp [ascentBlockPrefix]
  | cons s rest ih => simp [ascentBlockPrefix, ih, Nat.mul_add]

private lemma mem_ascentBlockPrefix_iff {sizes : List ℕ} {a w : ℕ}
    (hs : ∀ s ∈ sizes, 2 ≤ s) :
    w ∈ ascentBlockPrefix sizes a ↔ a ≤ w ∧ w < a + sizes.sum := by
  induction sizes generalizing a with
  | nil => simp [ascentBlockPrefix]
  | cons s rest ih =>
    have hs0 : 2 ≤ s := hs s (by simp)
    have hsr : ∀ t ∈ rest, 2 ≤ t := fun t ht ↦ hs t (by simp [ht])
    rw [ascentBlockPrefix, List.mem_append, mem_ascentFactor_iff hs0, ih hsr]
    simp only [List.sum_cons]; omega

private lemma ascCount_ascentBlockPrefix {sizes : List ℕ} {a : ℕ} (hne : sizes ≠ [])
    (hs : ∀ s ∈ sizes, 2 ≤ s) :
    ascCount (ascentBlockPrefix sizes a) = sizes.sum + sizes.length - 1 := by
  induction sizes generalizing a with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
    have hs0 : 2 ≤ s := hs s (by simp)
    cases rest with
    | nil => simp [ascentBlockPrefix, ascCount_ascentFactor hs0]
    | cons s' rest' =>
      have hsr : ∀ t ∈ s' :: rest', 2 ≤ t := fun t ht ↦ hs t (by simp [ht])
      have ih' := ih (a := a + s) (List.cons_ne_nil s' rest') hsr
      have hne_f : ascentFactor a s ≠ [] := by
        intro h; have := congrArg List.length h; rw [length_ascentFactor] at this
        simp only [List.length_nil] at this; omega
      have hne_r : ascentBlockPrefix (s' :: rest') (a + s) ≠ [] := by
        intro h; have := congrArg List.length h
        rw [length_ascentBlockPrefix] at this; simp at this
        have := hsr s' (by simp); omega
      obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne_r
      have hx_ge : a + s ≤ x := ((mem_ascentBlockPrefix_iff hsr).mp (by rw [hxs]; simp)).1
      have hlast_lt : (ascentFactor a s).getLast hne_f < a + s := by
        rw [List.getLast_eq_getElem]; simp only [ascentFactor, List.length_ofFn, List.getElem_ofFn]
        unfold ascentFactorVal; split_ifs <;> omega
      rw [ascentBlockPrefix, hxs, ascCount_append_cons, ascCount_append_singleton_ne_nil hne_f,
        ascCount_ascentFactor hs0, ← hxs, ih']
      have hlt : (ascentFactor a s).getLast hne_f < x := lt_of_lt_of_le hlast_lt hx_ge
      simp only [hlt, ↓reduceIte, List.sum_cons, List.length_cons]; omega

private lemma isAscentSeq_append_ascentBlockPrefix {pref : List ℕ} {sizes : List ℕ} {a j : ℕ}
    (hpref : IsAscentSeq pref)
    (hlink : (pref = [] ∧ a = 0 ∧ j = 0) ∨
      (∃ hne : pref ≠ [], pref.getLast hne < a ∧ ascCount pref = a + j - 1 ∧ 1 ≤ a + j))
    (hsizes : ∀ (t : ℕ) (ht : t < sizes.length), 2 ≤ sizes[t] ∧ sizes[t] ≤ j + t + 2) :
    IsAscentSeq (pref ++ ascentBlockPrefix sizes a) := by
  induction sizes generalizing pref a j with
  | nil => simpa [ascentBlockPrefix] using hpref
  | cons s rest ih =>
    have hs0 : 2 ≤ s ∧ s ≤ j + 2 := hsizes 0 (by simp)
    have hstep : IsAscentSeq (pref ++ ascentFactor a s) := by
      rcases hlink with ⟨rfl, rfl, rfl⟩ | ⟨hne, hlast_lt, hasc_eq, hpos⟩
      · have hs2 : s = 2 := by omega
        subst hs2; decide
      · intro i hi
        by_cases hip : i < pref.length
        · rw [List.getElem_append_left hip, List.take_append_of_le_length (Nat.le_of_lt hip)]
          exact hpref i hip
        · have hi_ge : pref.length ≤ i := Nat.not_lt.mp hip
          have hi_pos : i ≠ 0 := by have := List.length_pos_of_ne_nil hne; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_pos), List.getElem_append_right hi_ge]
          have hidx : i - pref.length < 2 * s := by
            simp only [List.length_append, length_ascentFactor] at hi; omega
          have htake_eq : (pref ++ ascentFactor a s).take i =
              pref ++ (ascentFactor a s).take (i - pref.length) := by
            rw [List.take_append, List.take_of_length_le hi_ge]
          rw [htake_eq]
          by_cases hi0 : i - pref.length = 0
          · simp only [hi0, List.take_zero, List.append_nil, ascentFactor, List.getElem_ofFn]
            unfold ascentFactorVal; split_ifs <;> omega
          · have hmono : ascCount (pref ++ (ascentFactor a s).take 1) ≤
                ascCount (pref ++ (ascentFactor a s).take (i - pref.length)) := by
              have hm := ascCount_take_mono (σ := pref ++ ascentFactor a s)
                (show pref.length + 1 ≤ pref.length + (i - pref.length) by omega)
              rwa [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, List.take_append,
                List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hm
            have htake1 : (ascentFactor a s).take 1 = [a + s - 2] := by
              apply List.ext_getElem (by simp; omega)
              intro k hk1 hk2; have hk0 : k = 0 := by simp at hk2; omega
              subst hk0
              simp only [List.getElem_take, ascentFactor, List.getElem_ofFn, List.getElem_singleton]
              unfold ascentFactorVal; split_ifs <;> omega
            rw [htake1, ascCount_append_singleton_ne_nil hne] at hmono
            have hlt_b : pref.getLast hne < a + s - 2 := by omega
            simp only [hlt_b, ↓reduceIte] at hmono
            have hbd := ascentFactorVal_bounds (a := a) hs0.1 hidx
            have hval : (ascentFactor a s)[i - pref.length]'(by
                rw [length_ascentFactor]; exact hidx) =
                ascentFactorVal a s (i - pref.length) := by simp [ascentFactor]
            rw [hval]; omega
    have hne_f : ascentFactor a s ≠ [] := by
      intro h; have := congrArg List.length h; simp [length_ascentFactor] at this; omega
    have hne_next : pref ++ ascentFactor a s ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne_f
    have hlast_next : (pref ++ ascentFactor a s).getLast hne_next < a + s := by
      rw [List.getLast_append_of_ne_nil _ hne_f, List.getLast_eq_getElem]
      simp only [ascentFactor, List.length_ofFn, List.getElem_ofFn]
      unfold ascentFactorVal; split_ifs <;> omega
    have hasc_next : ascCount (pref ++ ascentFactor a s) = (a + s) + (j + 1) - 1 := by
      rcases hlink with ⟨rfl, rfl, rfl⟩ | ⟨hne, hlast_lt, hasc_eq, hpos⟩
      · have hs2 : s = 2 := by omega
        subst hs2; decide
      · obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne_f
        have hx_ge : a ≤ x := ((mem_ascentFactor_iff hs0.1).mp (by rw [hxs]; simp)).1
        rw [hxs, ascCount_append_cons, ascCount_append_singleton_ne_nil hne, ← hxs,
          ascCount_ascentFactor hs0.1]
        have hlt : pref.getLast hne < x := lt_of_lt_of_le hlast_lt hx_ge
        simp only [hlt, ↓reduceIte]; omega
    rw [ascentBlockPrefix, ← List.append_assoc]
    exact ih hstep (Or.inr ⟨hne_next, hlast_next, hasc_next, by omega⟩) fun t ht ↦ by
      have h := hsizes (t + 1) (by simp [ht]); simp only [List.getElem_cons_succ] at h; omega

private lemma not_containsPattern_decPattern_ascentBlockPrefix {sizes : List ℕ} {a k : ℕ}
    (hk : 3 ≤ k) (hs : ∀ s ∈ sizes, 2 ≤ s ∧ s ≤ k) :
    ¬ ContainsPattern (decPattern k) (ascentBlockPrefix sizes a) := by
  induction sizes generalizing a with
  | nil =>
    intro hpat; have hle := length_le_of_containsPattern hpat
    simp [ascentBlockPrefix] at hle; omega
  | cons s rest ih =>
    intro hpat; have hs0 := hs s (by simp)
    have hsr : ∀ t ∈ rest, 2 ≤ t ∧ t ≤ k := fun t ht ↦ hs t (by simp [ht])
    rcases (containsPattern_def _ _).mp hpat with ⟨r, hr⟩
    have h0_lt : 0 < (decPattern k).length := by rw [length_decPattern]; omega
    by_cases hr0 : (r ⟨0, h0_lt⟩).1 < (ascentFactor a s).length
    · have hall : ∀ i : Fin (decPattern k).length, (r i).1 < (ascentFactor a s).length := fun i ↦ by
        by_contra hge; have hge' : (ascentFactor a s).length ≤ (r i).1 := Nat.not_lt.mp hge
        have hi_pos : 0 < i.1 := by
          by_contra h0; have : i = ⟨0, h0_lt⟩ := Fin.ext (by dsimp; omega); subst this; omega
        have hdec : (ascentBlockPrefix (s :: rest) a)[(r i).1] <
            (ascentBlockPrefix (s :: rest) a)[(r ⟨0, h0_lt⟩).1] :=
          ((isPatternOccurrence_def _ _ r).mp hr i ⟨0, h0_lt⟩).mp (by
            rw [getElem_decPattern i.2, getElem_decPattern h0_lt]
            have hi : i.1 < k := Nat.lt_of_lt_of_eq i.2 (length_decPattern k); omega)
        have hlt_len : (r i).1 < (ascentFactor a s).length +
            (ascentBlockPrefix rest (a + s)).length := by simpa [ascentBlockPrefix] using (r i).2
        have h0_eq : (ascentBlockPrefix (s :: rest) a)[(r ⟨0, h0_lt⟩).1] =
            (ascentFactor a s)[(r ⟨0, h0_lt⟩).1]'hr0 := List.getElem_append_left hr0
        have hi_eq : (ascentBlockPrefix (s :: rest) a)[(r i).1] =
            (ascentBlockPrefix rest (a + s))[(r i).1 - (ascentFactor a s).length]'(by omega) :=
          List.getElem_append_right hge'
        rw [h0_eq, hi_eq] at hdec
        have hb0 := (mem_ascentFactor_iff hs0.1).mp (List.getElem_mem hr0)
        have hb1 := (mem_ascentBlockPrefix_iff (fun t ht ↦ (hsr t ht).1)).mp
          (List.getElem_mem (l := ascentBlockPrefix rest (a + s))
            (n := (r i).1 - (ascentFactor a s).length) (by omega))
        omega
      let r' : Fin (decPattern k).length ↪o Fin (ascentFactor a s).length :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(r i).1, hall i⟩) (fun _ _ h ↦ r.lt_iff_lt.mpr h)
      refine not_containsPattern_decPattern_ascentFactor hk hs0.1 hs0.2
        ((containsPattern_def _ _).mpr ⟨r', (isPatternOccurrence_def _ _ r').mpr fun x y ↦ ?_⟩)
      have hx := (isPatternOccurrence_def _ _ r).mp hr x y
      have h1 : (ascentBlockPrefix (s :: rest) a)[(r x).1] = (ascentFactor a s)[(r' x).1] :=
        List.getElem_append_left (hall x)
      have h2 : (ascentBlockPrefix (s :: rest) a)[(r y).1] = (ascentFactor a s)[(r' y).1] :=
        List.getElem_append_left (hall y)
      rwa [h1, h2] at hx
    · have hr0_ge : (ascentFactor a s).length ≤ (r ⟨0, h0_lt⟩).1 := Nat.not_lt.mp hr0
      have hall : ∀ i : Fin (decPattern k).length, (ascentFactor a s).length ≤ (r i).1 := fun i ↦
        le_trans hr0_ge (r.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      let r' : Fin (decPattern k).length ↪o Fin (ascentBlockPrefix rest (a + s)).length :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(r i).1 - (ascentFactor a s).length, by
            have hlt : (r i).1 < (ascentFactor a s).length +
                (ascentBlockPrefix rest (a + s)).length := by
              simpa [ascentBlockPrefix] using (r i).2
            have := hall i; omega⟩)
          (fun x y hxy ↦ Fin.mk_lt_mk.mpr (by
            have hx := hall x; have hy := hall y; have := r.lt_iff_lt.mpr hxy; omega))
      refine ih hsr ((containsPattern_def _ _).mpr
        ⟨r', (isPatternOccurrence_def _ _ r').mpr fun x y ↦ ?_⟩)
      have hx := (isPatternOccurrence_def _ _ r).mp hr x y
      have h1 : (ascentBlockPrefix (s :: rest) a)[(r x).1] =
          (ascentBlockPrefix rest (a + s))[(r' x).1] := List.getElem_append_right (hall x)
      have h2 : (ascentBlockPrefix (s :: rest) a)[(r y).1] =
          (ascentBlockPrefix rest (a + s))[(r' y).1] := List.getElem_append_right (hall y)
      rwa [h1, h2] at hx

private lemma ascentBlockPrefix_subseq_ascCount_bound {sizes : List ℕ} {a m : ℕ}
    (hs : ∀ s ∈ sizes, 2 ≤ s)
    (g : Fin m ↪o Fin (ascentBlockPrefix sizes a).length) :
    let S := List.ofFn fun i : Fin m ↦ (ascentBlockPrefix sizes a)[(g i).1]
    0 < m →
      ascCount S + 1 ≤ distCount S + sizes.length ∧
      (m < (ascentBlockPrefix sizes a).length → ascCount S + 2 ≤ distCount S + sizes.length) := by
  induction sizes generalizing a m with
  | nil => intro S hm; have := (g ⟨0, hm⟩).2; simp [ascentBlockPrefix] at this
  | cons s rest ih =>
    intro S hm
    have hs0 : 2 ≤ s := hs s (by simp)
    have hsr : ∀ t ∈ rest, 2 ≤ t := fun t ht ↦ hs t (by simp [ht])
    let cutSet : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (g i).1 < 2 * s
    let cut : ℕ := cutSet.card
    have hcut_le : cut ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ cutSet
    have hcut_iff : ∀ i : Fin m, (g i).1 < 2 * s ↔ i.1 < cut := fun i ↦ by
      constructor
      · intro hi
        have hsub : Finset.Iic i ⊆ cutSet := fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_lt (g.monotone (Finset.mem_Iic.mp hj)) hi⟩
        have hc := Finset.card_le_card hsub; rw [Fin.card_Iic] at hc; exact hc
      · intro hi; by_contra hge
        have hsub : cutSet ⊆ Finset.Iio i := fun j hj ↦ by
          rw [Finset.mem_Iio]; by_contra hle; rw [not_lt] at hle
          exact hge (lt_of_le_of_lt (g.monotone hle) (Finset.mem_filter.mp hj).2)
        have hc := Finset.card_le_card hsub; rw [Fin.card_Iio] at hc; omega
    let g₁ : Fin cut ↪o Fin (2 * s) :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(g ⟨i.1, lt_of_lt_of_le i.2 hcut_le⟩).1, (hcut_iff _).mpr i.2⟩)
        (fun _ _ hxy ↦ g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hxy))
    let g₂ : Fin (m - cut) ↪o Fin (ascentBlockPrefix rest (a + s)).length :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(g ⟨cut + i.1, by omega⟩).1 - 2 * s, by
          have hge : 2 * s ≤ (g ⟨cut + i.1, by omega⟩).1 :=
            Nat.not_lt.mp fun hlt ↦ by have := (hcut_iff _).mp hlt; dsimp at this; omega
          have hlt := (g ⟨cut + i.1, by omega⟩).2
          simp only [ascentBlockPrefix, List.length_append, length_ascentFactor] at hlt; omega⟩)
        (fun x y hxy ↦ by
          have hx : 2 * s ≤ (g ⟨cut + x.1, by omega⟩).1 :=
            Nat.not_lt.mp fun hlt ↦ by have := (hcut_iff _).mp hlt; dsimp at this; omega
          have hy : 2 * s ≤ (g ⟨cut + y.1, by omega⟩).1 :=
            Nat.not_lt.mp fun hlt ↦ by have := (hcut_iff _).mp hlt; dsimp at this; omega
          have hlt : (g ⟨cut + x.1, by omega⟩).1 < (g ⟨cut + y.1, by omega⟩).1 :=
            g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
          exact Fin.mk_lt_mk.mpr (by omega))
    let S₁ := List.ofFn fun i : Fin cut ↦ ascentFactorVal a s (g₁ i).1
    let S₂ := List.ofFn fun i : Fin (m - cut) ↦ (ascentBlockPrefix rest (a + s))[(g₂ i).1]
    have hS_eq : S = S₁ ++ S₂ := by
      apply List.ext_getElem (by simp [S, S₁, S₂]; omega)
      intro k hk1 hk2
      have hkm : k < m := by simpa [S] using hk1
      simp only [S, List.getElem_ofFn]
      by_cases hkc : k < cut
      · rw [List.getElem_append_left (by simp [S₁, hkc])]
        have hlt2s : (g ⟨k, hkm⟩).1 < (ascentFactor a s).length := by
          rw [length_ascentFactor]; exact (hcut_iff _).mpr hkc
        have hleft : (ascentBlockPrefix (s :: rest) a)[(g ⟨k, hkm⟩).1] =
            (ascentFactor a s)[(g ⟨k, hkm⟩).1]'hlt2s := List.getElem_append_left hlt2s
        have hg1 : (g₁ ⟨k, hkc⟩).1 = (g ⟨k, hkm⟩).1 := rfl
        rw [hleft]; simp only [S₁, List.getElem_ofFn, ascentFactor, hg1]
      · rw [List.getElem_append_right (by simp only [S₁, List.length_ofFn]; omega)]
        have hge2s : (ascentFactor a s).length ≤ (g ⟨k, hkm⟩).1 := by
          rw [length_ascentFactor]; exact Nat.not_lt.mp fun hlt ↦ hkc ((hcut_iff _).mp hlt)
        have hright : (ascentBlockPrefix (s :: rest) a)[(g ⟨k, hkm⟩).1] =
            (ascentBlockPrefix rest (a + s))[(g ⟨k, hkm⟩).1 - (ascentFactor a s).length]'(by
              have := (g ⟨k, hkm⟩).2
              simp only [ascentBlockPrefix, List.length_append] at this; omega) :=
          List.getElem_append_right hge2s
        have hS1_len : S₁.length = cut := by simp [S₁]
        have hg2 : (g₂ ⟨k - S₁.length, by omega⟩).1 = (g ⟨k, hkm⟩).1 - 2 * s := by
          change (g ⟨cut + (k - S₁.length), by omega⟩).1 - 2 * s = _
          have heq : (⟨cut + (k - S₁.length), by omega⟩ : Fin m) = ⟨k, hkm⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]
        rw [hright]; simp only [S₂, List.getElem_ofFn, length_ascentFactor, hg2]
    have hdist_add : distCount S = distCount S₁ + distCount S₂ := by
      rw [hS_eq, distCount_def, distCount_def, distCount_def, List.toFinset_append,
        Finset.card_union_of_disjoint]
      refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      rcases List.mem_ofFn.mp (List.mem_toFinset.mp hw1) with ⟨i, rfl⟩
      rcases List.mem_ofFn.mp (List.mem_toFinset.mp hw2) with ⟨j, hj⟩
      have hb1 := ascentFactorVal_bounds (a := a) hs0 (g₁ i).2
      have hb2 := (mem_ascentBlockPrefix_iff hsr).mp (hj ▸ List.getElem_mem _); omega
    have hB1 : ascCount S₁ ≤ distCount S₁ ∧ (0 < cut → cut < 2 * s → ascCount S₁ < distCount S₁) :=
      ascentFactor_subseq_ascCount_bound (a := a) hs0 g₁
    have h2_of : cut < m → ascCount S₂ + 1 ≤ distCount S₂ + rest.length ∧
        (m - cut < (ascentBlockPrefix rest (a + s)).length →
          ascCount S₂ + 2 ≤ distCount S₂ + rest.length) := fun h ↦ ih hsr g₂ (by omega)
    by_cases hc0 : cut = 0
    · have hS1_nil : S₁ = [] := by simp [S₁, hc0]
      have hS_S2 : S = S₂ := by rw [hS_eq, hS1_nil, List.nil_append]
      have h2 := h2_of (by omega); have hd1 : distCount S₁ = 0 := by simp [hS1_nil]
      rw [hS_S2] at hdist_add ⊢; simp only [List.length_cons]; omega
    · by_cases hcm : cut = m
      · have hS2_nil : S₂ = [] := by simp [S₂, hcm]
        have hS_S1 : S = S₁ := by rw [hS_eq, hS2_nil, List.append_nil]
        have hd2 : distCount S₂ = 0 := by simp [hS2_nil]
        rw [hS_S1] at hdist_add ⊢; simp only [List.length_cons]; refine ⟨by omega, fun hmlt ↦ ?_⟩
        cases rest with
        | nil =>
          have hlt2s : cut < 2 * s := by simp [ascentBlockPrefix] at hmlt; omega
          have := hB1.2 (by omega) hlt2s; omega
        | cons _ _ => simp only [List.length_cons]; omega
      · have h2 := h2_of (by omega)
        have happ : ascCount S ≤ ascCount S₁ + ascCount S₂ + 1 := hS_eq ▸ ascCount_append_le S₁ S₂
        simp only [List.length_cons]; refine ⟨by omega, fun hmlt ↦ ?_⟩
        simp only [ascentBlockPrefix, List.length_append, length_ascentFactor] at hmlt
        by_cases hlt1 : cut < 2 * s
        · have := hB1.2 (by omega) hlt1; omega
        · have := h2.2 (by omega); omega

private lemma isMinimalAscentSeq_blockWitness {k : ℕ} (hk : 3 ≤ k) {sizes : List ℕ}
    (hlen : sizes.length = k - 1)
    (hsizes : ∀ (j : ℕ) (hj : j < sizes.length), 2 ≤ sizes[j] ∧ sizes[j] ≤ j + 2) :
    IsMinimalAscentSeq (decPattern k)
      (ascentBlockPrefix sizes 0 ++ (decPattern k).map (· + sizes.sum)) := by
  let M := sizes.sum
  let pref := ascentBlockPrefix sizes 0
  let tail := (decPattern k).map (· + M)
  let W := pref ++ tail
  have hs_all : ∀ s ∈ sizes, 2 ≤ s ∧ s ≤ k := fun s hs ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have := hsizes j hj; omega
  have hs2 : ∀ s ∈ sizes, 2 ≤ s := fun s hs ↦ (hs_all s hs).1
  have hsizes_ne : sizes ≠ [] := by intro h; subst h; simp at hlen; omega
  have hpref_asc : IsAscentSeq pref :=
    isAscentSeq_append_ascentBlockPrefix isAscentSeq_nil (Or.inl ⟨rfl, rfl, rfl⟩)
      (fun t ht ↦ by simpa using hsizes t ht)
  have hpref_ascCount : ascCount pref = M + k - 2 := by
    have h := ascCount_ascentBlockPrefix (a := 0) hsizes_ne hs2
    change ascCount pref = M + sizes.length - 1 at h; omega
  have hW_asc : IsAscentSeq W := by
    intro i hi
    by_cases hip : i < pref.length
    · rw [List.getElem_append_left hip, List.take_append_of_le_length (Nat.le_of_lt hip)]
      exact hpref_asc i hip
    · have hi_ge : pref.length ≤ i := Nat.not_lt.mp hip
      have hpref_pos : 0 < pref.length := by
        rw [show pref.length = 2 * M from length_ascentBlockPrefix sizes 0]
        have h0 := hsizes 0 (by omega)
        have hle_sum : sizes[0]'(by omega) ≤ M := List.le_sum_of_mem (List.getElem_mem _)
        omega
      have hi_pos : i ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_pos), List.getElem_append_right hi_ge]
      have hmono := ascCount_take_mono (σ := W) hi_ge
      rw [List.take_append_of_le_length le_rfl, List.take_length] at hmono
      have hi_tail : i - pref.length < tail.length := by
        simp only [W, List.length_append] at hi; omega
      have hval_le : tail[i - pref.length]'hi_tail ≤ M + k - 1 := by
        simp only [tail, List.getElem_map]; rw [getElem_decPattern]; omega
      omega
  have hW_cp : IsCayleyPerm W := by
    rw [isCayleyPerm_def]
    intro x hx v hv
    have hx_lt : x < M + k := by
      rcases List.mem_append.mp hx with h1 | h2
      · have := (mem_ascentBlockPrefix_iff hs2).mp h1; omega
      · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [getElem_decPattern hj]; omega
    by_cases hvM : v < M
    · exact List.mem_append_left _ ((mem_ascentBlockPrefix_iff hs2).mpr ⟨Nat.zero_le _, by omega⟩)
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨v - M, ?_, by omega⟩)
      rw [List.mem_iff_getElem]
      refine ⟨k - 1 - (v - M), by rw [length_decPattern]; omega, ?_⟩
      rw [getElem_decPattern]; omega
  have hpat_W : ContainsPattern (decPattern k) W := by
    let r : Fin (decPattern k).length ↪o Fin W.length :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨pref.length + i.1, by
          simp only [W, tail, List.length_append, List.length_map]
          exact Nat.add_lt_add_left i.2 _⟩)
        (fun a b hab ↦ Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega))
    have hidx : ∀ x : Fin (decPattern k).length, (r x).1 = pref.length + x.1 := fun _ ↦ rfl
    have hget_r : ∀ x : Fin (decPattern k).length,
        W[(r x).1] = (decPattern k)[x.1] + M := fun x ↦ by
      rw [List.getElem_append_right (by rw [hidx]; exact Nat.le_add_right _ _)]
      simp only [hidx, Nat.add_sub_cancel_left, tail, List.getElem_map]
    refine (containsPattern_def _ _).mpr ⟨r, (isPatternOccurrence_def _ _ r).mpr fun a b ↦ ?_⟩
    rw [hget_r a, hget_r b]; omega
  rw [isMinimalAscentSeq_iff_minimal_length hW_asc hW_cp]
  refine ⟨hpat_W, ?_⟩
  rintro ⟨τ, hτ_asc, hτ_lt, hρτ, hτW⟩
  let τ' := red τ
  have hτ'_asc : IsAscentSeq τ' := isAscentSeq_red hτ_asc
  have hτ'_cp : IsCayleyPerm τ' := isCayleyPerm_red τ
  have hτ'_lt : τ'.length < W.length := by simpa [τ', length_red] using hτ_lt
  have hρτ' : ContainsPattern (decPattern k) τ' := (containsPattern_red_iff _ _).mpr hρτ
  have hτ'W : ContainsPattern τ' W := containsPattern_trans (containsPattern_red_self' τ) hτW
  obtain ⟨g, hg_red⟩ := (containsPattern_iff_exists_subseq_red hτ'_cp).mp hτ'W
  let sub := List.ofFn fun i : Fin τ'.length ↦ W[(g i).1]
  change τ' = red sub at hg_red
  have hsub_pat : ContainsPattern (decPattern k) sub := by
    rw [← containsPattern_red_iff, ← hg_red]; exact hρτ'
  rcases (containsPattern_def _ _).mp hsub_pat with ⟨r₀, hr₀⟩
  have hsub_len : sub.length = τ'.length := by simp [sub]
  let rW : Fin (decPattern k).length ↪o Fin W.length :=
    OrderEmbedding.ofStrictMono (fun i ↦ g ⟨(r₀ i).1, by rw [← hsub_len]; exact (r₀ i).2⟩)
      (fun _ _ hab ↦ g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (r₀.lt_iff_lt.mpr hab)))
  have hrW_occ : IsPatternOccurrence (decPattern k) W rW :=
    (isPatternOccurrence_def _ _ rW).mpr fun a b ↦ by
      have h := (isPatternOccurrence_def _ _ r₀).mp hr₀ a b
      simp only [sub, List.getElem_ofFn] at h; exact h
  have h0_lt : 0 < (decPattern k).length := by rw [length_decPattern]; omega
  have hrW0_ge : pref.length ≤ (rW ⟨0, h0_lt⟩).1 := by
    by_contra hlt
    have hlt' : (rW ⟨0, h0_lt⟩).1 < pref.length := Nat.not_lt.mp (by omega)
    have hall_pref : ∀ i : Fin (decPattern k).length, (rW i).1 < pref.length := fun i ↦ by
      by_contra hge; have hge' : pref.length ≤ (rW i).1 := Nat.not_lt.mp hge
      have hi_pos : 0 < i.1 := by
        by_contra h0; have : i = ⟨0, h0_lt⟩ := Fin.ext (by dsimp; omega); subst this; omega
      have hdec : W[(rW i).1] < W[(rW ⟨0, h0_lt⟩).1] :=
        ((isPatternOccurrence_def _ _ rW).mp hrW_occ i ⟨0, h0_lt⟩).mp (by
          rw [getElem_decPattern i.2, getElem_decPattern h0_lt]
          have hi : i.1 < k := Nat.lt_of_lt_of_eq i.2 (length_decPattern k); omega)
      rw [List.getElem_append_left hlt', List.getElem_append_right hge'] at hdec
      have hb0 := (mem_ascentBlockPrefix_iff hs2).mp (List.getElem_mem hlt')
      have htail_ge : M ≤ tail[(rW i).1 - pref.length]'(by
          have := (rW i).2; simp only [W, List.length_append] at this; omega) := by
        simp only [tail, List.getElem_map]; omega
      omega
    let rP : Fin (decPattern k).length ↪o Fin pref.length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(rW i).1, hall_pref i⟩)
        (fun _ _ hab ↦ rW.lt_iff_lt.mpr hab)
    refine not_containsPattern_decPattern_ascentBlockPrefix hk hs_all
      ((containsPattern_def _ _).mpr ⟨rP, (isPatternOccurrence_def _ _ rP).mpr fun a b ↦ ?_⟩)
    have h := (isPatternOccurrence_def _ _ rW).mp hrW_occ a b
    rwa [List.getElem_append_left (hall_pref a), List.getElem_append_left (hall_pref b)] at h
  have hW_len : W.length = pref.length + k := by simp [W, tail]
  have hk_le_τ' : k ≤ τ'.length := by
    have := length_le_of_containsPattern hρτ'; rwa [length_decPattern] at this
  let m := τ'.length - k
  have hm_lt_pref : m < pref.length := by omega
  have hg_tail : ∀ t : Fin k, (g ⟨m + t.1, by omega⟩).1 = pref.length + t.1 := fun t ↦ by
    have ht' : t.1 < (decPattern k).length := by rw [length_decPattern]; exact t.2
    have hle1 := orderEmbedding_add_le rW (a := 0) (d := t.1) (by rw [Nat.zero_add]; exact ht')
    have hle2 := orderEmbedding_add_le rW (a := t.1) (d := k - 1 - t.1)
      (by rw [length_decPattern]; omega)
    have hbdW := (rW ⟨t.1 + (k - 1 - t.1), by rw [length_decPattern]; omega⟩).2
    have hrW_t : (rW ⟨t.1, ht'⟩).1 = pref.length + t.1 := by simp only [Nat.zero_add] at hle1; omega
    let i : Fin τ'.length := ⟨(r₀ ⟨t.1, ht'⟩).1, by rw [← hsub_len]; exact (r₀ ⟨t.1, ht'⟩).2⟩
    have hi_le : i.1 ≤ m + t.1 := by
      have hler := orderEmbedding_add_le r₀ (a := t.1) (d := k - 1 - t.1)
        (by rw [length_decPattern]; omega)
      have hbdr := (r₀ ⟨t.1 + (k - 1 - t.1), by rw [length_decPattern]; omega⟩).2
      dsimp only [i]; omega
    have hmono : (g i).1 ≤ (g ⟨m + t.1, by omega⟩).1 := g.monotone (Fin.mk_le_mk.mpr hi_le)
    have hge_m : (g ⟨m + t.1, by omega⟩).1 ≤ pref.length + t.1 := by
      have hle := orderEmbedding_add_le g (a := m + t.1) (d := k - 1 - t.1) (by omega)
      have hbd := (g ⟨m + t.1 + (k - 1 - t.1), by omega⟩).2; omega
    have hgi : (g i).1 = pref.length + t.1 := hrW_t
    omega
  have hg_pref : ∀ i : Fin m, (g ⟨i.1, by omega⟩).1 < pref.length := fun i ↦ by
    have h0 := hg_tail ⟨0, by omega⟩
    have hlt : (g ⟨i.1, by omega⟩).1 < (g ⟨m + (⟨0, by omega⟩ : Fin k).1, by omega⟩).1 :=
      g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega))
    dsimp at h0 hlt; omega
  let gP : Fin m ↪o Fin pref.length :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨(g ⟨i.1, by omega⟩).1, hg_pref i⟩)
      (fun _ _ hab ↦ g.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hab))
  let S := List.ofFn fun i : Fin m ↦ pref[(gP i).1]
  have hS_len : S.length = m := by simp [S]
  have hsub_eq : sub = S ++ tail := by
    apply List.ext_getElem (by simp [sub, S, tail]; omega)
    intro i hi1 hi2; have hiτ : i < τ'.length := by simpa [sub] using hi1
    simp only [sub, List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (hg_pref ⟨i, him⟩),
        List.getElem_append_left (by rw [hS_len]; exact him)]
      have hgP_eq : (gP ⟨i, him⟩).1 = (g ⟨i, hiτ⟩).1 := rfl
      simp only [S, List.getElem_ofFn, hgP_eq]
    · have ht_eq := hg_tail ⟨i - m, by omega⟩
      have hidx_eq : (⟨m + (⟨i - m, by omega⟩ : Fin k).1, by omega⟩ : Fin τ'.length) = ⟨i, hiτ⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx_eq] at ht_eq; dsimp at ht_eq
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by rw [hS_len]; omega)]
      congr 1; omega
  have hred_m : τ'[m]'(by omega) = distCount S + (k - 1) := by
    have hm_sub : m < sub.length := by rw [hsub_len]; omega
    have hval_m : sub[m]'hm_sub = M + k - 1 := by
      have hm_st : m < (S ++ tail).length := by rw [← hsub_eq]; exact hm_sub
      have heq_s : sub[m]'hm_sub = (S ++ tail)[m]'hm_st := Option.some.inj (by
        rw [← List.getElem?_eq_getElem hm_sub, ← List.getElem?_eq_getElem hm_st, hsub_eq])
      rw [heq_s, List.getElem_append_right (by omega)]
      simp only [hS_len, Nat.sub_self, tail, List.getElem_map, decPattern, List.getElem_ofFn]; omega
    have heq_m : τ'[m]'(by omega) = (red sub)[m]'(by rw [length_red]; exact hm_sub) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hg_red])
    rw [heq_m, getElem_red sub hm_sub, hval_m]
    have hcnt : sub.dedup.countP (fun y ↦ decide (y < M + k - 1)) =
        (sub.toFinset.filter (· < M + k - 1)).card := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)]
      congr 1; ext y; simp [decide_eq_true_eq]
    rw [hcnt]
    have hfilt : sub.toFinset.filter (· < M + k - 1) = S.toFinset ∪ Finset.Ico M (M + k - 1) := by
      ext y; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union, Finset.mem_Ico]
      rw [hsub_eq, List.mem_append]
      refine ⟨fun ⟨hy, hlt⟩ ↦ hy.elim Or.inl fun hyT ↦ by
          rcases List.mem_map.mp hyT with ⟨z, _, rfl⟩; exact Or.inr ⟨by omega, hlt⟩,
        fun h ↦ h.elim (fun hyS ↦ ⟨Or.inl hyS, by
          rcases List.mem_ofFn.mp hyS with ⟨i, rfl⟩
          have hb := (mem_ascentBlockPrefix_iff hs2).mp (List.getElem_mem (l := pref) (gP i).2)
          omega⟩)
        fun ⟨hgeM, hlt⟩ ↦ ⟨Or.inr (List.mem_map.mpr ⟨y - M, List.mem_iff_getElem.mpr
          ⟨k - 1 - (y - M), by rw [length_decPattern]; omega, by rw [getElem_decPattern]; omega⟩,
          by omega⟩), hlt⟩⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    · rw [Nat.card_Ico, distCount_def]; omega
    · refine Finset.disjoint_left.mpr fun y hyS hyI ↦ ?_
      rcases List.mem_ofFn.mp (List.mem_toFinset.mp hyS) with ⟨i, rfl⟩
      have hb := (mem_ascentBlockPrefix_iff hs2).mp (List.getElem_mem (l := pref) (gP i).2)
      rw [Finset.mem_Ico] at hyI; omega
  by_cases hm0 : m = 0
  · have h0 := hτ'_asc 0 (by omega); rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0
    have hm0' : τ'[0]'(by omega) = distCount S + (k - 1) := by simpa [hm0] using hred_m
    omega
  · have hbound : ascCount S + 2 ≤ distCount S + sizes.length :=
      (ascentBlockPrefix_subseq_ascCount_bound hs2 gP (Nat.pos_of_ne_zero hm0)).2 hm_lt_pref
    have hτ'm := hτ'_asc m (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), hred_m] at hτ'm
    have htake_asc : ascCount (τ'.take m) = ascCount S := by
      rw [hg_red, ascCount_take_red, hsub_eq, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    rw [htake_asc] at hτ'm; omega

private lemma blockStart_succ (j : ℕ) : blockStart (j + 1) = blockStart j + (j + 2) := by
  unfold blockStart
  have heq : (j + 1) * (j + 1 + 3) = j * (j + 3) + 2 * (j + 2) := by ring
  rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma ascentBlockPrefix_append (l₁ l₂ : List ℕ) (a : ℕ) :
    ascentBlockPrefix (l₁ ++ l₂) a =
      ascentBlockPrefix l₁ a ++ ascentBlockPrefix l₂ (a + l₁.sum) := by
  induction l₁ generalizing a with
  | nil => simp [ascentBlockPrefix]
  | cons s rest ih =>
    simp only [List.cons_append, ascentBlockPrefix, List.append_assoc, List.sum_cons, ih,
      Nat.add_assoc]

private lemma sum_range_add_two (n : ℕ) : ((List.range n).map (· + 2)).sum = blockStart n := by
  induction n with
  | zero => simp [blockStart]
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, blockStart_succ]; simp

private lemma decAscentWitness_eq_blockWitness (k : ℕ) :
    decAscentWitness k =
      ascentBlockPrefix ((List.range (k - 1)).map (· + 2)) 0 ++
        (decPattern k).map (· + ((List.range (k - 1)).map (· + 2)).sum) := by
  have hflat : ∀ n : ℕ, ((List.range n).flatMap fun j ↦ ascentFactor (blockStart j) (j + 2)) =
      ascentBlockPrefix ((List.range n).map (· + 2)) 0 := by
    intro n; induction n with
    | zero => simp [ascentBlockPrefix]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, ascentBlockPrefix_append,
        ih, sum_range_add_two]; simp [ascentBlockPrefix]
  rw [decAscentWitness, hflat (k - 1), sum_range_add_two]

/-- For every `k ≥ 3`, `decAscentWitness k` is a `decPattern k`-minimal ascent sequence of length
`k^2 + 2 * k - 2`. -/
theorem isMinimalAscentSeq_decAscentWitness (k : ℕ) (hk : 3 ≤ k) :
    IsMinimalAscentSeq (decPattern k) (decAscentWitness k) ∧
      (decAscentWitness k).length = k ^ 2 + 2 * k - 2 := by
  refine ⟨by
    rw [decAscentWitness_eq_blockWitness k]
    refine isMinimalAscentSeq_blockWitness hk (by simp) fun j hj ↦ ?_
    simp only [List.getElem_map, List.getElem_range]; omega, ?_⟩
  rw [decAscentWitness_eq_blockWitness k, List.length_append, length_ascentBlockPrefix,
    List.length_map, length_decPattern, sum_range_add_two]; unfold blockStart
  have heven : 2 ∣ (k - 1) * (k - 1 + 3) := by
    rcases Nat.even_or_odd (k - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (k - 1 + 3), by rw [hm]; ring⟩
    · exact ⟨(k - 1) * (m + 2), by rw [hm]; ring⟩
  rw [Nat.mul_div_cancel' heven]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 3 + d - 1 = d + 2 := by omega
  rw [h1]
  have h3 : (3 + d) ^ 2 + 2 * (3 + d) = ((d + 2) * (d + 2 + 3) + (3 + d)) + 2 := by ring
  omega

/-- Explicit evaluation of `decAscentWitness 4` matching the length-22 witness for
`[3, 2, 1, 0]`. -/
theorem decAscentWitness_four_eq :
    decAscentWitness 4 =
      [0, 1, 0, 1, 3, 4, 2, 4, 2, 3, 7, 8, 6, 8, 5, 7, 5, 6, 12, 11, 10, 9] := by decide

/-- The length-22 sequence `[0, 1, 0, 1, 3, 4, 2, 4, 2, 3, 7, 8, 6, 8, 5, 7, 5, 6, 12, 11, 10, 9]`
is a `[3, 2, 1, 0]`-minimal ascent sequence. -/
theorem minimalAscentSeq_3210_witness :
    IsMinimalAscentSeq [3, 2, 1, 0]
      [0, 1, 0, 1, 3, 4, 2, 4, 2, 3, 7, 8, 6, 8, 5, 7, 5, 6, 12, 11, 10, 9] := by
  have h := (isMinimalAscentSeq_decAscentWitness 4 (by decide)).1
  have hpat : decPattern 4 = [3, 2, 1, 0] := by decide
  rwa [hpat, decAscentWitness_four_eq] at h

/-- Explicit evaluation of `decAscentWitness 3` matching the length-13 witness for `[2, 1, 0]`. -/
theorem decAscentWitness_three_eq :
    decAscentWitness 3 = [0, 1, 0, 1, 3, 4, 2, 4, 2, 3, 7, 6, 5] := by decide

/-- `[0, 1, 0, 1, 3, 4, 2, 4, 2, 3, 7, 6, 5]` is a `[2, 1, 0]`-minimal ascent sequence of
length `13`. -/
theorem minimalAscentSeq_210_len13 :
    IsMinimalAscentSeq [2, 1, 0] [0, 1, 0, 1, 3, 4, 2, 4, 2, 3, 7, 6, 5] := by
  have h := (isMinimalAscentSeq_decAscentWitness 3 le_rfl).1
  have hpat : decPattern 3 = [2, 1, 0] := by decide
  rwa [hpat, decAscentWitness_three_eq] at h

/-- `[0, 1, 0, 1, 2, 3, 2, 3, 6, 5, 4]` is a `[2, 1, 0]`-minimal ascent sequence of
length `11`. -/
theorem minimalAscentSeq_210_len11 :
    IsMinimalAscentSeq [2, 1, 0] [0, 1, 0, 1, 2, 3, 2, 3, 6, 5, 4] := by
  have h := isMinimalAscentSeq_blockWitness (k := 3) le_rfl (sizes := [2, 2]) rfl
    (fun j hj ↦ by match j with | 0 => simp | 1 => simp | n + 2 => simp at hj)
  have hpat : decPattern 3 = [2, 1, 0] := by decide
  have hseq : ascentBlockPrefix [2, 2] 0 ++ (decPattern 3).map (· + [2, 2].sum) =
      [0, 1, 0, 1, 2, 3, 2, 3, 6, 5, 4] := by decide
  rwa [hseq, hpat] at h

end Papers.arxiv_2602_12130
