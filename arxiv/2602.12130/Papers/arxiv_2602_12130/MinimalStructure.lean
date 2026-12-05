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
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Minimal Pattern-Containing Inversion Sequences and Their Structure

This module formalizes the end of Section 2 and all of Section 3 of
Benjamin Testart, *On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`),
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IPSet`, `IsMinimalInvSeq`, `isMinimalInvSeq_iff_minimal_length`,
  `containsPattern_iff_exists_minimal`, `avoidsPattern_iff_avoidsSet_minimal`,
  `minimalInvSeq_subset_of_avoidsSet_eq`: minimal inversion sequences for a pattern and the
  smallest-basis characterization (Section 2).
- `prop_minimal_characterization`: characterization of `ρ`-minimal inversion sequences via
  filler entries and saturated positions.
- `example_1306524_minimal`: `[0, 1, 2, 1, 4, 0, 2, 7, 6, 3, 5]` is `[1, 3, 0, 6, 5, 2, 4]`-minimal
  with three occurrences.
- `prop_sat_pattern`: correspondence between saturated entries of `ρ` and those of `ρ`-minimal
  inversion sequences.
- `lem_len_dist_mdd`, `corol_length`: exact relation between length, `distCount`, and `mdd`, and
  length bounds `|ρ| + mdd(ρ) ≤ |σ| ≤ |ρ| + 2 * mdd(ρ)` and
  `|σ| ≤ 3 * |ρ| - 2`.
- `minimalInvSeq_10_iff`, `minimalInvSeq_0201_iff`: explicit minimal inversion sequences for
  `[1, 0]` and `[0, 2, 0, 1]`.
- `isMinimalInvSeq_append_of_invSeq_mdd`, `card_minimalInvSeq_ge_factorial`: `α ++ ρ` is
  `ρ`-minimal for all `α : InvSeq (mdd ρ)`, giving at least `mdd(ρ)!` minimal sequences.
- `exists_finite_invSeq_basis`: every finite set of patterns has a finite basis of inversion
  sequences (Theorem 7).
-/

public section

namespace Papers.arxiv_2602_12130

/-! ### Minimal Inversion Sequences (End of Section 2) -/

/-- The poset `IP[ρ]` of inversion sequences that are also Cayley permutations and contain `ρ`. -/
def IPSet (ρ : List ℕ) : Set (List ℕ) :=
  {σ | IsInvSeq σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ}

theorem ipSet_def (ρ : List ℕ) :
    IPSet ρ = {σ | IsInvSeq σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ} := by
  rfl

@[simp] theorem mem_ipSet_iff {ρ σ : List ℕ} :
    σ ∈ IPSet ρ ↔ IsInvSeq σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ :=
  Iff.rfl

instance instDecidableMemIPSet (ρ σ : List ℕ) : Decidable (σ ∈ IPSet ρ) :=
  decidable_of_iff (IsInvSeq σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ) mem_ipSet_iff.symm

/-- `σ` is a `ρ`-minimal inversion sequence if `σ` is a minimal element of `(IP[ρ], ⪯)`. -/
def IsMinimalInvSeq (ρ σ : List ℕ) : Prop :=
  σ ∈ IPSet ρ ∧ ∀ τ ∈ IPSet ρ, ContainsPattern τ σ → τ = σ

theorem isMinimalInvSeq_def (ρ σ : List ℕ) :
    IsMinimalInvSeq ρ σ ↔ σ ∈ IPSet ρ ∧ ∀ τ ∈ IPSet ρ, ContainsPattern τ σ → τ = σ :=
  Iff.rfl

/-- If `ρ ≠ []` and `ContainsPattern ρ σ`, then `σ ≠ []`. -/
theorem ne_nil_of_containsPattern {ρ σ : List ℕ} (hρ : ρ ≠ [])
    (h : ContainsPattern ρ σ) : σ ≠ [] :=
  List.ne_nil_of_length_pos (lt_of_lt_of_le (List.length_pos_of_ne_nil hρ)
    (length_le_of_containsPattern h))

private lemma containsPattern_red_self (σ : List ℕ) : ContainsPattern (red σ) σ :=
  (containsPattern_red_iff (red σ) σ).mp (containsPattern_refl (red σ))

/-- Characterization of `ρ`-minimality by absence of shorter inversion sequences between `ρ` and
`σ`. -/
theorem isMinimalInvSeq_iff_minimal_length {ρ σ : List ℕ} (hσ : IsInvSeq σ) :
    IsMinimalInvSeq ρ σ ↔ ContainsPattern ρ σ ∧ IsCayleyPerm σ ∧ ¬ ∃ τ : List ℕ,
      IsInvSeq τ ∧ τ.length < σ.length ∧ ContainsPattern ρ τ ∧ ContainsPattern τ σ := by
  constructor
  · rintro ⟨⟨_, hσ_cp, hρσ⟩, hmin⟩; refine ⟨hρσ, hσ_cp, ?_⟩
    rintro ⟨τ, hτ_inv, hlen, hρτ, hτσ⟩
    have heq := hmin (red τ)
      ⟨isInvSeq_red hτ_inv, isCayleyPerm_red τ, (containsPattern_red_iff ρ τ).mpr hρτ⟩
      (containsPattern_trans (containsPattern_red_self τ) hτσ)
    have hlen' : (red τ).length = σ.length := congrArg List.length heq
    rw [length_red] at hlen'; omega
  · rintro ⟨hρσ, hσ_cp, hno⟩
    refine ⟨⟨hσ, hσ_cp, hρσ⟩, fun τ ⟨hτ_inv, hτ_cp, hρτ⟩ hτσ ↦ ?_⟩
    rcases eq_or_lt_of_le (length_le_of_containsPattern hτσ) with hlen | hlt
    · exact eq_of_containsPattern_of_length_eq hτ_cp hσ_cp hτσ hlen
    · exact absurd ⟨τ, hτ_inv, hlt, hρτ, hτσ⟩ hno

private lemma exists_minimal_of_containsPattern {ρ σ : List ℕ} (hσ : IsInvSeq σ)
    (hρσ : ContainsPattern ρ σ) :
    ∃ τ : List ℕ, IsMinimalInvSeq ρ τ ∧ ContainsPattern τ σ := by
  classical
  have hex : ∃ n : ℕ, ∃ τ ∈ IPSet ρ, ContainsPattern τ σ ∧ τ.length = n := ⟨(red σ).length, red σ,
    ⟨isInvSeq_red hσ, isCayleyPerm_red σ, (containsPattern_red_iff ρ σ).mpr hρσ⟩,
    containsPattern_red_self σ, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨τ, hτ_mem, hτσ, hlen⟩ := Nat.find_spec hex
  refine ⟨τ, ⟨hτ_mem, fun τ' hτ'_mem hτ'τ ↦ ?_⟩, hτσ⟩
  have := length_le_of_containsPattern hτ'τ
  have : n₀ ≤ τ'.length := Nat.find_min' hex ⟨τ', hτ'_mem, containsPattern_trans hτ'τ hτσ, rfl⟩
  exact eq_of_containsPattern_of_length_eq hτ'_mem.2.1 hτ_mem.2.1 hτ'τ (by omega)

/-- An inversion sequence contains a pattern `ρ` if and only if it contains some `ρ`-minimal
inversion sequence. -/
theorem containsPattern_iff_exists_minimal {ρ σ : List ℕ} (hσ : IsInvSeq σ) :
    ContainsPattern ρ σ ↔ ∃ τ : List ℕ, IsMinimalInvSeq ρ τ ∧ ContainsPattern τ σ :=
  ⟨exists_minimal_of_containsPattern hσ,
    fun ⟨_, ⟨⟨_, _, hρτ⟩, _⟩, hτσ⟩ ↦ containsPattern_trans hρτ hτσ⟩

/-- An inversion sequence avoids `ρ` if and only if it avoids every `ρ`-minimal inversion
sequence. -/
theorem avoidsPattern_iff_avoidsSet_minimal {ρ σ : List ℕ} (hσ : IsInvSeq σ) :
    AvoidsPattern ρ σ ↔ AvoidsSet {τ | IsMinimalInvSeq ρ τ} σ := by
  rw [avoidsPattern_def, avoidsSet_def, containsPattern_iff_exists_minimal (ρ := ρ) hσ]
  simp only [avoidsPattern_def, Set.mem_ofPred_eq, not_exists, not_and]

/-- Smallest basis property: any set `S ⊆ I ∩ P \ {[]}` satisfying `I(S) = I(ρ)` contains every
`ρ`-minimal inversion sequence. -/
theorem minimalInvSeq_subset_of_avoidsSet_eq {ρ : List ℕ} {S : Set (List ℕ)}
    (hS : ∀ τ ∈ S, IsInvSeq τ ∧ IsCayleyPerm τ ∧ τ ≠ [])
    (hEq : ∀ σ : List ℕ, IsInvSeq σ → (AvoidsSet S σ ↔ AvoidsPattern ρ σ)) :
    {τ | IsMinimalInvSeq ρ τ} ⊆ S := by
  intro τ hτ; rw [Set.mem_ofPred_eq] at hτ
  rcases hτ with ⟨⟨hτ_inv, _, hρτ⟩, hmin⟩
  have hnot_S : ¬ AvoidsSet S τ := by rw [hEq τ hτ_inv, avoidsPattern_def, not_not]; exact hρτ
  rw [avoidsSet_def] at hnot_S; push Not at hnot_S
  obtain ⟨τ', hτ'_mem, hnot_τ'⟩ := hnot_S
  rw [avoidsPattern_def, not_not] at hnot_τ'
  have hτ'_p := hS τ' hτ'_mem
  have hnot_S' : ¬ AvoidsSet S τ' := fun h ↦
    (avoidsPattern_def τ' τ').mp ((avoidsSet_def _ _).mp h τ' hτ'_mem) (containsPattern_refl τ')
  have hρτ' : ContainsPattern ρ τ' := by
    have := (hEq τ' hτ'_p.1).not.mp hnot_S'; rwa [avoidsPattern_def, not_not] at this
  exact (hmin τ' ⟨hτ'_p.1, hτ'_p.2.1, hρτ'⟩ hnot_τ') ▸ hτ'_mem

/-! ### General Helpers for Section 3 -/

private lemma card_le_card_of_forall_exists {α β : Type*}
    (s : Finset α) (t : Finset β) (R : α → β → Prop)
    (hmap : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ∀ b, R a₁ b → R a₂ b → a₁ = a₂) : s.card ≤ t.card := by
  classical
  let f : s → β := fun a ↦ (hmap a.1 a.2).choose
  have hsub : s.attach.image f ⊆ t := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩; exact (hmap a.1 a.2).choose_spec.1
  have hinj_f : Set.InjOn f ↑s.attach := fun a₁ _ a₂ _ heq ↦ Subtype.ext
    (hinj a₁.1 a₁.2 a₂.1 a₂.2 (f a₂) (heq ▸ (hmap a₁.1 a₁.2).choose_spec.2)
      (hmap a₂.1 a₂.2).choose_spec.2)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj_f, Finset.card_attach] at hc

private lemma two_mul_card_le_of_fiber_ge_two {α β : Type*} [DecidableEq β]
    (Jc : Finset α) (V : Finset β) (f : α → β)
    (h : ∀ v ∈ V, 2 ≤ (Jc.filter fun i ↦ f i = v).card) : 2 * V.card ≤ Jc.card := by
  classical
  have hdisj : (↑V : Set β).PairwiseDisjoint fun v ↦ Jc.filter fun i ↦ f i = v :=
    fun _ _ _ _ huv ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub : V.biUnion (fun v ↦ Jc.filter fun i ↦ f i = v) ⊆ Jc := fun _ hi ↦ by
    rcases Finset.mem_biUnion.mp hi with ⟨_, _, hi'⟩; exact (Finset.mem_filter.mp hi').1
  calc 2 * V.card = ∑ _v ∈ V, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ V, (Jc.filter fun i ↦ f i = v).card := Finset.sum_le_sum h
    _ = (V.biUnion fun v ↦ Jc.filter fun i ↦ f i = v).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Jc.card := Finset.card_le_card hsub

private lemma sub_le_orderEmb_sub {m n : ℕ} (r : Fin m ↪o Fin n) {a b : Fin m} :
    b.1 - a.1 ≤ (r b).1 - (r a).1 := by
  have hsub : ((Finset.Ico a.1 b.1).attach.image fun t ↦
      (r ⟨t.1, lt_trans (Finset.mem_Ico.mp t.2).2 b.2⟩).1) ⊆ Finset.Ico (r a).1 (r b).1 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨t, ht⟩, _, rfl⟩
    rw [Finset.mem_Ico] at ht ⊢
    exact ⟨r.le_iff_le.mpr (Fin.le_def.mpr ht.1), r.lt_iff_lt.mpr (Fin.lt_def.mpr ht.2)⟩
  have hinj : Set.InjOn (fun t : Finset.Ico a.1 b.1 ↦
      (r ⟨t.1, lt_trans (Finset.mem_Ico.mp t.2).2 b.2⟩).1) ↑(Finset.Ico a.1 b.1).attach :=
    fun _ _ _ _ hxy ↦ Subtype.ext (congrArg Fin.val (r.injective (Fin.ext hxy)))
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_attach, Nat.card_Ico, Nat.card_Ico] at hc

private lemma getElem_red_eq_card_filter (σ : List ℕ) {i : ℕ} (hi : i < σ.length) :
    (red σ)[i]'(by simpa using hi) = (σ.toFinset.filter (· < σ[i])).card := by
  rw [getElem_red σ hi, List.countP_eq_length_filter]
  have hnd : (σ.dedup.filter (fun y ↦ decide (y < σ[i]))).Nodup := (List.nodup_dedup σ).filter _
  rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext y; simp [decide_eq_true_eq]

private lemma count_eq_card_filter_fin (l : List ℕ) (v : ℕ) :
    l.count v = (Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = v).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hsum : (∑ i : Fin (a :: t).length, if (a :: t)[i.1] = v then 1 else 0) =
        (if a = v then 1 else 0) + ∑ i : Fin t.length, if t[i.1] = v then 1 else 0 :=
      Fin.sum_univ_succ (fun i : Fin (t.length + 1) ↦ if (a :: t)[i.1] = v then 1 else 0)
    rw [Finset.card_filter, hsum, ← Finset.card_filter, ← ih]
    by_cases hav : a = v
    · subst hav; simp [List.count_cons_self, add_comm]
    · simp [hav]

private lemma two_le_card_sdiff_filter_of_count {σ : List ℕ} {J : Finset (Fin σ.length)}
    {v : ℕ} (hcnt : 2 ≤ σ.count v) (hne : ∀ i ∈ J, σ[i.1] ≠ v) :
    2 ≤ ((Finset.univ \ J).filter fun i : Fin σ.length ↦ σ[i.1] = v).card := by
  rw [count_eq_card_filter_fin] at hcnt
  refine le_trans hcnt (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiJ ↦ hne i hiJ hi.2⟩, hi.2⟩

private lemma not_mem_eraseIdx_of_count_eq_one {l : List ℕ} {u : Fin l.length}
    (hcnt : l.count l[u.1] = 1) : l[u.1] ∉ l.eraseIdx u.1 := by
  intro hmem; obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
  have hlen : (l.eraseIdx u.1).length = l.length - 1 := List.length_eraseIdx_of_lt u.2
  have hex : ∃ k : Fin l.length, k ≠ u ∧ l[k.1] = l[u.1] := by
    by_cases hju : j < u.1
    · exact ⟨⟨j, lt_trans hju u.2⟩, fun h ↦ by rw [Fin.ext_iff] at h; dsimp at h; omega,
        by simpa [List.getElem_eraseIdx, hju] using hj_eq⟩
    · exact ⟨⟨j + 1, by rw [hlen] at hj; omega⟩,
        fun h ↦ by rw [Fin.ext_iff] at h; dsimp at h; omega,
        by simpa [List.getElem_eraseIdx, hju] using hj_eq⟩
  obtain ⟨k, hne, hk_eq⟩ := hex
  have hsub : ({k, u} : Finset (Fin l.length)) ⊆
      Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = l[u.1] := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_eq⟩
    · rw [Finset.mem_singleton.mp hi']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne, ← count_eq_card_filter_fin] at hc
  omega

private lemma mem_toFinset_filter_le_of_isCayleyPerm {σ : List ℕ} (hσ : IsCayleyPerm σ)
    {x : ℕ} (hx : x ∈ σ) : σ.toFinset.filter (· ≤ x) = Finset.range (x + 1) := by
  ext y; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.2, fun hy ↦ ⟨(lt_or_eq_of_le hy).elim
    ((isCayleyPerm_def σ).mp hσ x hx y) (fun h ↦ h ▸ hx), hy⟩⟩

private lemma distCount_le_of_containsPattern {ρ σ : List ℕ} (h : ContainsPattern ρ σ) :
    distCount ρ ≤ distCount σ := by
  obtain ⟨r, hr⟩ := (containsPattern_def ρ σ).mp h; rw [distCount_def, distCount_def]
  refine card_le_card_of_forall_exists ρ.toFinset σ.toFinset
    (fun v w ↦ ∃ j : Fin ρ.length, ρ[j.1] = v ∧ σ[(r j).1] = w) (fun v hv ↦ ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    exact ⟨σ[(r ⟨j, hj⟩).1], List.mem_toFinset.mpr (List.getElem_mem _), ⟨j, hj⟩, rfl, rfl⟩
  · rintro _ _ _ _ b ⟨j₁, rfl, hb₁⟩ ⟨j₂, rfl, hb₂⟩
    exact (isPatternOccurrence_eq_iff hr j₁ j₂).mpr (hb₁.trans hb₂.symm)

private lemma eraseIdx_containsPattern_of_not_mem_range {ρ σ : List ℕ}
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r)
    {u : Fin σ.length} (hu : u ∉ Set.range r) : ContainsPattern ρ (σ.eraseIdx u.1) := by
  have hlen : (σ.eraseIdx u.1).length = σ.length - 1 := List.length_eraseIdx_of_lt u.2
  have hne : ∀ j : Fin ρ.length, (r j).1 ≠ u.1 := fun j h ↦ hu ⟨j, Fin.ext h⟩
  let toErase : Fin ρ.length → Fin (σ.eraseIdx u.1).length := fun j ↦
    if hlt : (r j).1 < u.1 then ⟨(r j).1, by rw [hlen]; have := u.2; omega⟩
    else ⟨(r j).1 - 1, by rw [hlen]; have := (r j).2; have := hne j; omega⟩
  have hget : ∀ j : Fin ρ.length, (σ.eraseIdx u.1)[(toErase j).1] = σ[(r j).1] := fun j ↦ by
    dsimp only [toErase]; split_ifs with hlt
    · simp [List.getElem_eraseIdx, hlt]
    · have := hne j
      simp [List.getElem_eraseIdx, show ¬ (r j).1 - 1 < u.1 by omega,
        show (r j).1 - 1 + 1 = (r j).1 by omega]
  have hmono : StrictMono toErase := fun a b hab ↦ by
    have hrab := r.lt_iff_lt.mpr hab; have hna := hne a; have hnb := hne b
    rw [Fin.lt_def]; dsimp only [toErase]; split_ifs <;> simp <;> omega
  refine (containsPattern_def ρ (σ.eraseIdx u.1)).mpr
    ⟨OrderEmbedding.ofStrictMono toErase hmono, (isPatternOccurrence_def _ _ _).mpr fun i j ↦ ?_⟩
  change ρ[i.1] < ρ[j.1] ↔ (σ.eraseIdx u.1)[(toErase i).1] < (σ.eraseIdx u.1)[(toErase j).1]
  rw [hget i, hget j]; exact (isPatternOccurrence_def ρ σ r).mp hr i j

private lemma eraseIdx_containedIn {σ : List ℕ} (u : Fin σ.length) :
    ContainsPattern (σ.eraseIdx u.1) σ := by
  have hlen : (σ.eraseIdx u.1).length = σ.length - 1 := List.length_eraseIdx_of_lt u.2
  let f : Fin (σ.eraseIdx u.1).length → Fin σ.length := fun j ↦
    if hlt : j.1 < u.1 then ⟨j.1, lt_trans hlt u.2⟩
    else ⟨j.1 + 1, by have hj := Nat.lt_of_lt_of_eq j.2 hlen; omega⟩
  have hmono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]; rw [Fin.lt_def] at hab ⊢; split_ifs <;> simp <;> omega
  refine (containsPattern_def (σ.eraseIdx u.1) σ).mpr
    ⟨OrderEmbedding.ofStrictMono f hmono, (isPatternOccurrence_def _ _ _).mpr fun i j ↦ ?_⟩
  have hget : ∀ k : Fin (σ.eraseIdx u.1).length, σ[(f k).1] = (σ.eraseIdx u.1)[k.1] := fun k ↦ by
    dsimp only [f]; split_ifs with hlt <;> simp [List.getElem_eraseIdx, hlt]
  change (σ.eraseIdx u.1)[i.1] < (σ.eraseIdx u.1)[j.1] ↔ σ[(f i).1] < σ[(f j).1]
  rw [hget i, hget j]

/-! ### Sorted Finset Subsequence Helpers -/

private lemma sorted_list_getElem_lt_iff {n : ℕ} (J : Finset (Fin n))
    {a b : ℕ} (ha : a < (J.sort (· ≤ ·)).length) (hb : b < (J.sort (· ≤ ·)).length) :
    (J.sort (· ≤ ·))[a] < (J.sort (· ≤ ·))[b] ↔ a < b := by
  have hnd := Finset.sort_nodup J (· ≤ ·); have hpw := Finset.pairwise_sort J (· ≤ ·)
  constructor
  · intro hlt; by_contra hge; rw [Nat.not_lt] at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact absurd hlt (not_lt_of_ge (List.pairwise_iff_getElem.mp hpw b a hb ha hgt))
  · intro hab
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpw a b ha hb hab) fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega

private lemma sorted_list_pos_eq_card_filter {n : ℕ} (J : Finset (Fin n))
    {p : ℕ} (hp : p < (J.sort (· ≤ ·)).length) :
    p = (J.filter (· < (J.sort (· ≤ ·))[p])).card := by
  let L := J.sort (· ≤ ·); have hnd := Finset.sort_nodup J (· ≤ ·)
  have himg : J.filter (· < L[p]) =
      Finset.image (fun k : Fin p ↦ L[k.1]'(lt_trans k.2 hp)) Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hxJ, hxp⟩
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxJ)
      exact ⟨⟨k, by rw [← sorted_list_getElem_lt_iff J hk hp, hkx]; exact hxp⟩, hkx⟩
    · rintro ⟨k, rfl⟩; have hk := lt_trans k.2 hp
      exact ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk),
        (sorted_list_getElem_lt_iff J hk hp).mpr k.2⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ hab ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab), Finset.card_fin]

private lemma card_filter_lt_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (· < j)).card = j.1 := by
  have himg : Finset.univ.filter (· < j) = (Finset.range j.1).attach.image fun k ↦
      ⟨k.1, lt_trans (Finset.mem_range.mp k.2) j.2⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Fin.ext_iff, Fin.lt_def]
    exact ⟨fun hx ↦ ⟨⟨x.1, Finset.mem_range.mpr hx⟩, rfl⟩,
      fun ⟨⟨k, hk⟩, hkx⟩ ↦ hkx ▸ Finset.mem_range.mp hk⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h),
    Finset.card_attach, Finset.card_range]

private lemma card_filter_lt_split {n : ℕ} (U : Finset (Fin n)) (j : Fin n) :
    ((Finset.univ \ U).filter (· < j)).card + (U.filter (· < j)).card = j.1 := by
  have hdisj : Disjoint ((Finset.univ \ U).filter (· < j)) (U.filter (· < j)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
  have hun : (Finset.univ \ U).filter (· < j) ∪ U.filter (· < j) =
      Finset.univ.filter (· < j) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]; tauto
  have hc := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hdisj, card_filter_lt_fin] at hc; exact hc

/-! ### Proposition `prop_minimal_characterization` -/

/-- Characterization of minimal inversion sequences: for nonempty `ρ` and `σ ∈ I_n ∩ P_n`
containing `ρ`, `σ` is `ρ`-minimal if and only if for every occurrence `r` of `ρ` in `σ`:
1. `[max(Sat(σ)), n - 1] ⊆ range(r)`, and
2. every value in `σ` outside the occurrence `r` appears at least twice in `σ`. -/
theorem prop_minimal_characterization {ρ σ : List ℕ} (hρ_ne : ρ ≠ [])
    (hσ_inv : IsInvSeq σ) (hσ_cp : IsCayleyPerm σ) (hρσ : ContainsPattern ρ σ) :
    IsMinimalInvSeq ρ σ ↔
      ∀ r : Fin ρ.length ↪o Fin σ.length, IsPatternOccurrence ρ σ r →
        (∀ i : Fin σ.length,
          ((satPositions σ).max'
            (satPositions_nonempty (ne_nil_of_containsPattern hρ_ne hρσ))).1 ≤ i.1 →
            i ∈ Set.range r) ∧
        (∀ v : ℕ, v ∈ σ → (∀ j : Fin ρ.length, σ[(r j).1] ≠ v) → 2 ≤ σ.count v) := by
  have hσ_ne : σ ≠ [] := ne_nil_of_containsPattern hρ_ne hρσ
  let s : Fin σ.length := (satPositions σ).max' (satPositions_nonempty hσ_ne)
  have hmdd_σ : mdd σ = 0 := (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv
  have hs_val : σ[s.1] = s.1 := by
    have hmem := mem_satPositions_iff.mp (Finset.max'_mem (satPositions σ)
      (satPositions_nonempty hσ_ne))
    change σ[s.1] = s.1 + mdd σ at hmem; omega
  constructor
  · intro hmin r hr
    have hmin_len := (isMinimalInvSeq_iff_minimal_length hσ_inv).mp hmin
    refine ⟨fun i hi ↦ ?_, fun v hv hnotv ↦ ?_⟩
    · by_contra hnot
      have hsat_le : ∀ t ∈ satPositions σ, t.1 ≤ i.1 := fun t ht ↦
        le_trans (Fin.le_def.mp (Finset.le_max' (satPositions σ) t ht)) hi
      have hlen_e : (σ.eraseIdx i.1).length < σ.length := by
        rw [List.length_eraseIdx_of_lt i.2]; have := i.2; omega
      exact hmin_len.2.2 ⟨σ.eraseIdx i.1,
        (isInvSeq_eraseIdx_iff_satPositions_le hσ_inv i.2).mpr hsat_le, hlen_e,
        eraseIdx_containsPattern_of_not_mem_range hr hnot, eraseIdx_containedIn i⟩
    · by_contra hcnt; rw [Nat.not_le] at hcnt
      obtain ⟨u_idx, hu_lt, hu_eq⟩ := List.mem_iff_getElem.mp hv
      let u : Fin σ.length := ⟨u_idx, hu_lt⟩
      have hu_not : u ∉ Set.range r := fun ⟨j, hj⟩ ↦
        hnotv j ((congrArg (fun x : Fin σ.length ↦ σ[x.1]) hj).trans hu_eq)
      have hv_cnt : σ.count v = 1 := by have := List.count_pos_iff.mpr hv; omega
      let σ₀ := σ.eraseIdx u.1; let σ' := red σ₀
      have hσ₀_len : σ₀.length = σ.length - 1 := List.length_eraseIdx_of_lt u.2
      have hσ'_len : σ'.length < σ.length := by rw [length_red, hσ₀_len]; have := u.2; omega
      have hv_not_σ₀ : v ∉ σ₀ := by
        simpa [u, hu_eq] using not_mem_eraseIdx_of_count_eq_one (u := u) (by simpa [u, hu_eq])
      have hinv' : IsInvSeq σ' := by
        rw [isInvSeq_def]; intro j hj
        have hj₀ : j < σ₀.length := by simpa [σ', length_red] using hj
        have hred_le : σ'[j]'hj ≤ σ₀[j]'hj₀ := red_getElem_le σ₀ hj₀
        by_cases hju : j < u.1
        · have hget₀ : σ₀[j] = σ[j] := by simp [σ₀, List.getElem_eraseIdx, hju]
          have hσ_le : σ[j] ≤ j := (isInvSeq_def σ).mp hσ_inv j (lt_trans hju u.2); omega
        · have hj1 : j + 1 < σ.length := by rw [hσ₀_len] at hj₀; omega
          have hget₀ : σ₀[j] = σ[j + 1] := by simp [σ₀, List.getElem_eraseIdx, hju]
          have hne_v : σ[j + 1] ≠ v := fun heq ↦ hv_not_σ₀ (heq ▸ hget₀ ▸ List.getElem_mem hj₀)
          rcases lt_or_gt_of_ne hne_v with hlt | hgt
          · have hσ_le : v ≤ u.1 := hu_eq ▸ (isInvSeq_def σ).mp hσ_inv u.1 u.2; omega
          · rw [show σ'[j]'hj = (σ₀.toFinset.filter (· < σ₀[j])).card from
              getElem_red_eq_card_filter σ₀ hj₀, hget₀]
            have hsub : σ₀.toFinset.filter (· < σ[j + 1]) ⊆ (Finset.range σ[j + 1]).erase v := by
              intro w hw; rw [Finset.mem_filter, List.mem_toFinset] at hw
              exact Finset.mem_erase.mpr ⟨fun hwv ↦ hv_not_σ₀ (hwv ▸ hw.1),
                Finset.mem_range.mpr hw.2⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hgt), Finset.card_range] at hcard
            have hσ_le : σ[j + 1] ≤ j + 1 := (isInvSeq_def σ).mp hσ_inv (j + 1) hj1; omega
      exact hmin_len.2.2 ⟨σ', hinv', hσ'_len,
        (containsPattern_red_iff ρ σ₀).mpr (eraseIdx_containsPattern_of_not_mem_range hr hu_not),
        containsPattern_trans (containsPattern_red_self σ₀) (eraseIdx_containedIn u)⟩
  · intro hcond; refine ⟨⟨hσ_inv, hσ_cp, hρσ⟩, fun τ ⟨hτ_inv, hτ_cp, hρτ⟩ hτσ ↦ ?_⟩
    rcases eq_or_lt_of_le (length_le_of_containsPattern hτσ) with hlen | hlt
    · exact eq_of_containsPattern_of_length_eq hτ_cp hσ_cp hτσ hlen
    · exfalso; obtain ⟨e, hτ_eq⟩ := (containsPattern_iff_exists_subseq_red hτ_cp).mp hτσ
      let L : List ℕ := List.ofFn fun i : Fin τ.length ↦ σ[(e i).1]
      have hL_len : L.length = τ.length := by simp [L]
      have hρL : ContainsPattern ρ L := by rw [← containsPattern_red_iff ρ L, ← hτ_eq]; exact hρτ
      obtain ⟨r₀, hr₀⟩ := (containsPattern_def ρ L).mp hρL
      let f_r : Fin ρ.length → Fin σ.length := fun i ↦ e ⟨(r₀ i).1, hL_len ▸ (r₀ i).2⟩
      let r : Fin ρ.length ↪o Fin σ.length := OrderEmbedding.ofStrictMono f_r fun a b hab ↦
        e.lt_iff_lt.mpr (Fin.lt_def.mpr (Fin.lt_def.mp (r₀.lt_iff_lt.mpr hab)))
      have hr : IsPatternOccurrence ρ σ r := (isPatternOccurrence_def _ _ _).mpr fun i j ↦ by
        have hij := (isPatternOccurrence_def ρ L r₀).mp hr₀ i j
        have he : ∀ t : Fin ρ.length, L[(r₀ t).1] = σ[(r t).1] := fun t ↦ by
          simp only [L, List.getElem_ofFn]; rfl
        rwa [he i, he j] at hij
      obtain ⟨hcond1, hcond2⟩ := hcond r hr
      let J : Finset (Fin σ.length) := Finset.univ.image e
      let Jc : Finset (Fin σ.length) := Finset.univ \ J
      have hJc_card : Jc.card + τ.length = σ.length := by
        have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin σ.length)) J
        rwa [Finset.univ_inter, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ e.injective, Finset.card_fin] at hc
      have hr_sub_J : ∀ j : Fin ρ.length, r j ∈ J := fun j ↦
        Finset.mem_image.mpr ⟨⟨(r₀ j).1, hL_len ▸ (r₀ j).2⟩, Finset.mem_univ _, rfl⟩
      have hs_in_J : s ∈ J := by obtain ⟨j, hj⟩ := hcond1 s le_rfl; exact hj ▸ hr_sub_J j
      have hJc_lt_s : ∀ i ∈ Jc, i.1 < s.1 := fun i hi ↦ by
        by_contra hge; rw [Nat.not_lt] at hge
        obtain ⟨j, hj⟩ := hcond1 i hge; exact (Finset.mem_sdiff.mp hi).2 (hj ▸ hr_sub_J j)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hs_in_J
      have hs_split :
          Finset.univ.filter (· < s) = ((Finset.univ.filter (· < k)).image e) ∪ Jc := by
        ext i; simp only [Jc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_sdiff, Fin.lt_def]
        refine ⟨fun his ↦ ?_, ?_⟩
        · by_cases hiJ : i ∈ J
          · left; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hiJ
            exact ⟨j, e.lt_iff_lt.mp (Fin.lt_def.mpr (hk ▸ his)), rfl⟩
          · exact Or.inr hiJ
        · rintro (⟨j, hjk, rfl⟩ | hiJ)
          · exact hk ▸ e.lt_iff_lt.mpr hjk
          · exact hJc_lt_s i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩)
      have hs_disj : Disjoint ((Finset.univ.filter (· < k)).image e) Jc := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rcases Finset.mem_image.mp hi1 with ⟨j, _, rfl⟩
        exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have hs_card : s.1 = k.1 + Jc.card := by
        have hc := congrArg Finset.card hs_split
        rwa [card_filter_lt_fin, Finset.card_union_of_disjoint hs_disj,
          Finset.card_image_of_injective _ e.injective, card_filter_lt_fin] at hc
      let Jvals : Finset ℕ := J.image fun i : Fin σ.length ↦ σ[i.1]
      let V : Finset ℕ := (Finset.range s.1) \ Jvals
      have hV_not_R : ∀ v ∈ V, v ∈ σ ∧ ∀ j : Fin ρ.length, σ[(r j).1] ≠ v := fun v hv ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range] at hv
        exact ⟨(isCayleyPerm_def σ).mp hσ_cp σ[s.1] (List.getElem_mem s.2) v (hs_val ▸ hv.1),
          fun j hj ↦ hv.2 (Finset.mem_image.mpr ⟨r j, hr_sub_J j, hj⟩)⟩
      have hV_sum_le : 2 * V.card ≤ Jc.card :=
        two_mul_card_le_of_fiber_ge_two Jc V (fun i ↦ σ[i.1]) fun v hv ↦
          two_le_card_sdiff_filter_of_count (hcond2 v (hV_not_R v hv).1 (hV_not_R v hv).2)
            fun i hiJ heq ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i, hiJ, heq⟩)
      have hL_toFinset : L.toFinset = Jvals := by
        ext v; simp only [List.mem_toFinset, L, List.mem_ofFn, Jvals, Finset.mem_image]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩,
          fun ⟨_, hi, h⟩ ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨j, h⟩⟩
      have hk_L : k.1 < L.length := hL_len.symm ▸ k.2
      have hL_k : L[k.1]'hk_L = s.1 :=
        (by simp only [L, List.getElem_ofFn] : L[k.1]'hk_L = σ[(e k).1]).trans
          ((congrArg (fun x : Fin σ.length ↦ σ[x.1]) hk).trans hs_val)
      have hτ_k : τ[k.1] = (Jvals.filter (· < s.1)).card := by
        have heq := getElem_red_eq_card_filter L hk_L; rw [hL_toFinset, hL_k] at heq
        have hget : τ[k.1] = (red L)[k.1]'(by rw [length_red]; exact hk_L) := Option.some.inj (by
          have hc := congrArg (fun l : List ℕ ↦ l[k.1]?) hτ_eq
          rwa [List.getElem?_eq_getElem k.2,
            List.getElem?_eq_getElem (by rw [length_red]; exact hk_L)] at hc)
        exact hget.trans heq
      have hs_le : s.1 ≤ τ[k.1] + V.card := by
        have hsub : Finset.range s.1 ⊆ (Jvals.filter (· < s.1)) ∪ V := fun v hv ↦ by
          by_cases hvJ : v ∈ Jvals
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvJ, Finset.mem_range.mp hv⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvJ⟩)
        have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rwa [Finset.card_range, ← hτ_k] at hc
      have hτ_le := (isInvSeq_def τ).mp hτ_inv k.1 k.2; omega

/-! ### Example `01214027635` (Section 3, line 209) -/

/-- The inversion sequence `[0, 1, 2, 1, 4, 0, 2, 7, 6, 3, 5]` is `[1, 3, 0, 6, 5, 2, 4]`-minimal
and contains at least three distinct occurrences of `[1, 3, 0, 6, 5, 2, 4]` (at 0-indexed positions
`(1,4,5,7,8,9,10)`, `(2,4,5,7,8,9,10)`, and `(3,4,5,7,8,9,10)`). -/
theorem example_1306524_minimal :
    IsMinimalInvSeq [1, 3, 0, 6, 5, 2, 4] [0, 1, 2, 1, 4, 0, 2, 7, 6, 3, 5] ∧
      ∃ r₁ r₂ r₃ : Fin 7 ↪o Fin 11,
        r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
        IsPatternOccurrence [1, 3, 0, 6, 5, 2, 4] [0, 1, 2, 1, 4, 0, 2, 7, 6, 3, 5] r₁ ∧
        IsPatternOccurrence [1, 3, 0, 6, 5, 2, 4] [0, 1, 2, 1, 4, 0, 2, 7, 6, 3, 5] r₂ ∧
        IsPatternOccurrence [1, 3, 0, 6, 5, 2, 4] [0, 1, 2, 1, 4, 0, 2, 7, 6, 3, 5] r₃ := by
  let ρ : List ℕ := [1, 3, 0, 6, 5, 2, 4]; let σ : List ℕ := [0, 1, 2, 1, 4, 0, 2, 7, 6, 3, 5]
  let mkEmb : Fin 4 → Fin 7 ↪o Fin 11 := fun a ↦ OrderEmbedding.ofStrictMono
    (fun i : Fin 7 ↦ match i.1 with
      | 0 => ⟨a.1, by omega⟩ | 1 => (4 : Fin 11) | 2 => (5 : Fin 11) | 3 => (7 : Fin 11)
      | 4 => (8 : Fin 11) | 5 => (9 : Fin 11) | _ => (10 : Fin 11))
    (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> revert hxy a <;> decide)
  have h1 : IsPatternOccurrence ρ σ (mkEmb 1) := by rw [isPatternOccurrence_def]; decide
  have h2 : IsPatternOccurrence ρ σ (mkEmb 2) := by rw [isPatternOccurrence_def]; decide
  have h3 : IsPatternOccurrence ρ σ (mkEmb 3) := by rw [isPatternOccurrence_def]; decide
  have hmin : IsMinimalInvSeq ρ σ := by
    have hρσ : ContainsPattern ρ σ := (containsPattern_def ρ σ).mpr ⟨mkEmb 1, h1⟩
    rw [prop_minimal_characterization (by decide) (by decide) (by decide) hρσ]
    intro r hr; have hr' := (isPatternOccurrence_def ρ σ r).mp hr
    have hmono : ∀ a b : Fin 7, a < b → (r a).1 < (r b).1 := fun _ _ hab ↦ r.lt_iff_lt.mpr hab
    have hr3_ge7 : 7 ≤ (r 3).1 := by
      by_contra hlt; rw [Nat.not_le] at hlt
      have hmax : σ[(r 3).1] ≤ 4 := by
        rcases (by omega : (r 3).1 = 0 ∨ (r 3).1 = 1 ∨ (r 3).1 = 2 ∨ (r 3).1 = 3 ∨
          (r 3).1 = 4 ∨ (r 3).1 = 5 ∨ (r 3).1 = 6) with h | h | h | h | h | h | h <;> simp [σ, h]
      have := (hr' 2 0).mp (by decide); have := (hr' 0 5).mp (by decide)
      have := (hr' 5 1).mp (by decide); have := (hr' 1 6).mp (by decide)
      have := (hr' 6 4).mp (by decide); have := (hr' 4 3).mp (by decide); omega
    have ⟨hr3, hr4, hr5, hr6⟩ : (r 3).1 = 7 ∧ (r 4).1 = 8 ∧ (r 5).1 = 9 ∧ (r 6).1 = 10 := by
      have := hmono 3 4 (by decide); have := hmono 4 5 (by decide)
      have := hmono 5 6 (by decide); have : (r 6).1 < 11 := (r 6).2; omega
    have hσ1 : σ[(r 1).1] = 4 := by
      have := (hr' 5 1).mp (by decide); have := (hr' 1 6).mp (by decide)
      have h5v : σ[(r 5).1] = 3 := by simp [σ, hr5]
      have h6v : σ[(r 6).1] = 5 := by simp [σ, hr6]
      omega
    have hr1 : (r 1).1 = 4 := by
      have hlt : (r 1).1 < 7 := lt_of_lt_of_eq (hmono 1 3 (by decide)) hr3
      rcases (by omega : (r 1).1 = 0 ∨ (r 1).1 = 1 ∨ (r 1).1 = 2 ∨ (r 1).1 = 3 ∨
        (r 1).1 = 4 ∨ (r 1).1 = 5 ∨ (r 1).1 = 6) with h | h | h | h | h | h | h <;>
        simp [σ, h] at hσ1
      exact h
    have hr2 : (r 2).1 = 5 := by
      have := hmono 1 2 (by decide); have := hmono 2 3 (by decide)
      rcases (by omega : (r 2).1 = 5 ∨ (r 2).1 = 6) with h | h
      · exact h
      · exfalso; have h20 := (hr' 2 0).mp (by decide); have := hmono 0 1 (by decide)
        have hσ2 : σ[(r 2).1] = 2 := by simp [σ, h]
        rcases (by omega : (r 0).1 = 0 ∨ (r 0).1 = 1 ∨ (r 0).1 = 2 ∨ (r 0).1 = 3)
          with h0 | h0 | h0 | h0 <;> simp [σ, h0, hσ2] at h20
    have hsat : ((satPositions σ).max' (satPositions_nonempty (by decide))).1 = 7 := by decide
    refine ⟨fun i hi ↦ ?_, fun v hv hnotv ↦ ?_⟩
    · rw [hsat] at hi; have hi_lt : i.1 < 11 := i.2
      rcases (by omega : i.1 = 7 ∨ i.1 = 8 ∨ i.1 = 9 ∨ i.1 = 10) with h | h | h | h <;>
        first | exact ⟨3, Fin.ext (by omega)⟩ | exact ⟨4, Fin.ext (by omega)⟩ |
          exact ⟨5, Fin.ext (by omega)⟩ | exact ⟨6, Fin.ext (by omega)⟩
    · have hv_le : v ≤ 7 := by have : seqMax σ = 7 := rfl; exact this ▸ le_seqMax_of_mem hv
      have : v ≠ 0 := fun h ↦ hnotv 2 (by simp [σ, hr2, h])
      have : v ≠ 3 := fun h ↦ hnotv 5 (by simp [σ, hr5, h])
      have : v ≠ 4 := fun h ↦ hnotv 1 (by simp [σ, hr1, h])
      have : v ≠ 5 := fun h ↦ hnotv 6 (by simp [σ, hr6, h])
      have : v ≠ 6 := fun h ↦ hnotv 4 (by simp [σ, hr4, h])
      have : v ≠ 7 := fun h ↦ hnotv 3 (by simp [σ, hr3, h])
      rcases (by omega : v = 1 ∨ v = 2) with rfl | rfl <;> decide
  refine ⟨hmin, mkEmb 1, mkEmb 2, mkEmb 3, ?_, ?_, ?_, h1, h2, h3⟩
  all_goals intro h; exact absurd (congrArg (fun r : Fin 7 ↪o Fin 11 ↦ (r 0).1) h) (by decide)

/-! ### Proposition `prop_sat_pattern` -/

private lemma card_finset_Ioc_le_of_isCayleyPerm {ρ σ : List ℕ}
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r)
    (hρ : IsCayleyPerm ρ) {q p₀ : Fin ρ.length} :
    ρ[p₀.1] - ρ[q.1] ≤ σ[(r p₀).1] - σ[(r q).1] := by
  have hmem_p : ρ[p₀.1] ∈ ρ := List.getElem_mem p₀.2
  simpa [Nat.card_Ioc] using card_le_card_of_forall_exists (Finset.Ioc ρ[q.1] ρ[p₀.1])
    (Finset.Ioc σ[(r q).1] σ[(r p₀).1])
    (fun w y ↦ ∃ t : Fin ρ.length, ρ[t.1] = w ∧ σ[(r t).1] = y)
    (fun w hw ↦ by
      rw [Finset.mem_Ioc] at hw
      obtain ⟨t, ht, htw⟩ := List.mem_iff_getElem.mp ((lt_or_eq_of_le hw.2).elim
        ((isCayleyPerm_def ρ).mp hρ ρ[p₀.1] hmem_p w) (fun h ↦ h ▸ hmem_p))
      exact ⟨σ[(r ⟨t, ht⟩).1], Finset.mem_Ioc.mpr ⟨((isPatternOccurrence_def ρ σ r).mp hr q
        ⟨t, ht⟩).mp (htw ▸ hw.1), (isPatternOccurrence_le_iff hr ⟨t, ht⟩ p₀).mp (htw ▸ hw.2)⟩,
        ⟨t, ht⟩, htw, rfl⟩)
    (by rintro _ _ _ _ _ ⟨t₁, rfl, hy₁⟩ ⟨t₂, rfl, hy₂⟩
        exact (isPatternOccurrence_eq_iff hr t₁ t₂).mpr (hy₁.trans hy₂.symm))

private lemma sub_le_sub_of_upper_in_range {ρ σ : List ℕ}
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r)
    (hσ : IsCayleyPerm σ) {p q : Fin ρ.length}
    (hup : ∀ m : Fin σ.length, σ[(r p).1] < σ[m.1] → m ∈ Set.range r) :
    σ[(r q).1] - σ[(r p).1] ≤ ρ[q.1] - ρ[p.1] := by
  have hmem_top : σ[(r q).1] ∈ σ := List.getElem_mem (r q).2
  simpa [Nat.card_Ioc] using card_le_card_of_forall_exists
    (Finset.Ioc σ[(r p).1] σ[(r q).1]) (Finset.Ioc ρ[p.1] ρ[q.1])
    (fun v w ↦ ∃ t : Fin ρ.length, σ[(r t).1] = v ∧ ρ[t.1] = w)
    (fun v hv ↦ by
      rw [Finset.mem_Ioc] at hv
      obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp ((lt_or_eq_of_le hv.2).elim
        ((isCayleyPerm_def σ).mp hσ _ hmem_top v) (fun h ↦ h ▸ hmem_top))
      obtain ⟨t, ht⟩ := hup ⟨m, hm⟩ (hm_eq ▸ hv.1)
      have hσt : σ[(r t).1] = v := (congrArg (fun x : Fin σ.length ↦ σ[x.1]) ht).trans hm_eq
      exact ⟨ρ[t.1], Finset.mem_Ioc.mpr ⟨((isPatternOccurrence_def ρ σ r).mp hr p t).mpr
        (hσt ▸ hv.1), (isPatternOccurrence_le_iff hr t q).mpr (hσt ▸ hv.2)⟩, t, hσt, rfl⟩)
    (by rintro _ _ _ _ _ ⟨t₁, rfl, hw₁⟩ ⟨t₂, rfl, hw₂⟩
        exact (isPatternOccurrence_eq_iff hr t₁ t₂).mp (hw₁.trans hw₂.symm))

private lemma isInvSeq_red_sdiff {ρ σ : List ℕ} (hσ_inv : IsInvSeq σ)
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r)
    {p₀ : Fin ρ.length} (hsat : p₀ ∈ satPositions ρ)
    (U J : Finset (Fin σ.length)) (hJ : J = Finset.univ \ U)
    (hU_mem : ∀ j : Fin σ.length, j ∈ U ↔
      j ∉ Set.range r ∧ (σ[(r p₀).1] ≤ σ[j.1] ∨ (r p₀).1 ≤ j.1))
    (J_list : List (Fin σ.length)) (hJ_list : J_list = J.sort (· ≤ ·))
    (L : List ℕ) (hL : L = J_list.map fun j ↦ σ[j.1])
    (rL : Fin ρ.length ↪o Fin L.length) (hrL : IsPatternOccurrence ρ L rL)
    (hrL_get : ∀ q : Fin ρ.length,
      J_list[(rL q).1]'(Nat.lt_of_lt_of_eq (rL q).2 (by rw [hL, List.length_map])) = r q) :
    IsInvSeq (red L) := by
  have hp₀_val : ρ[p₀.1] = p₀.1 + mdd ρ := mem_satPositions_iff.mp hsat
  have hJL : J_list.length = L.length := by rw [hL, List.length_map]
  have hJ_nd : J_list.Nodup := hJ_list ▸ Finset.sort_nodup J (· ≤ ·)
  have hU_bound : ∀ u ∈ U, σ[(r p₀).1] ≤ u.1 := fun u hu ↦ by
    rcases ((hU_mem u).mp hu).2 with hge | hge
    · exact le_trans hge ((isInvSeq_def σ).mp hσ_inv u.1 u.2)
    · exact le_trans ((isInvSeq_def σ).mp hσ_inv (r p₀).1 (r p₀).2) hge
  have hJ_pos : ∀ {k : ℕ} (hk : k < J_list.length), k = (J.filter (· < J_list[k]'hk)).card :=
    fun hk ↦ by subst hJ_list; exact sorted_list_pos_eq_card_filter J hk
  have hmem_J : ∀ {k : ℕ} (hk : k < J_list.length), J_list[k]'hk ∈ J := fun hk ↦ by
    subst hJ_list; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  have hr_mem_J : ∀ q : Fin ρ.length, r q ∈ J := fun q ↦ by rw [← hrL_get q]; exact hmem_J _
  have hL_get : ∀ {k : ℕ} (hk : k < L.length),
      L[k]'hk = σ[(J_list[k]'(Nat.lt_of_lt_of_eq hk hJL.symm)).1] := fun {k} hk ↦
    Option.some.inj (by
      have hc := congrArg (fun l : List ℕ ↦ l[k]?) hL
      rwa [List.getElem?_eq_getElem hk, List.getElem?_map,
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hk hJL.symm)] at hc)
  have hred_le_idx : ∀ (k : ℕ) (hk : k < L.length),
      σ[(J_list[k]'(Nat.lt_of_lt_of_eq hk hJL.symm)).1] ≤ σ[(r p₀).1] →
      (red L)[k]'(by simpa using hk) ≤ k := by
    intro k hk hle; set j : Fin σ.length := J_list[k]'(Nat.lt_of_lt_of_eq hk hJL.symm)
    change σ[j.1] ≤ σ[(r p₀).1] at hle
    have hj_split : k + (U.filter (· < j)).card = j.1 := by
      rw [hJ_pos (Nat.lt_of_lt_of_eq hk hJL.symm)]
      have hc := card_filter_lt_split U j; rwa [← hJ] at hc
    have hσ_j := (isInvSeq_def σ).mp hσ_inv j.1 j.2
    have hle_j : σ[j.1] ≤ k := by
      by_cases hj_bound : j.1 ≤ σ[(r p₀).1]
      · have hU_empty : U.filter (· < j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro u hu hlt
          have := hU_bound u hu; rw [Fin.lt_def] at hlt; omega
        rw [hU_empty, Finset.card_empty, add_zero] at hj_split; omega
      · have hsub : U.filter (· < j) ⊆ (Finset.Ico σ[(r p₀).1] j.1).attach.image fun u ↦
            ⟨u.1, lt_trans (Finset.mem_Ico.mp u.2).2 j.2⟩ := fun u hu ↦ by
          rw [Finset.mem_filter] at hu
          exact Finset.mem_image.mpr ⟨⟨u.1, Finset.mem_Ico.mpr
            ⟨hU_bound u hu.1, Fin.lt_def.mp hu.2⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hc := le_trans (Finset.card_le_card hsub) Finset.card_image_le
        rw [Finset.card_attach, Nat.card_Ico] at hc; omega
    have hred_le : (red L)[k]'(by simpa using hk) ≤ σ[j.1] :=
      (red_getElem_le L hk).trans (hL_get hk).le
    omega
  rw [isInvSeq_def]; intro idx hidx
  have hidx_L : idx < L.length := by simpa [length_red] using hidx
  have hidx_J := Nat.lt_of_lt_of_eq hidx_L hJL.symm
  set j : Fin σ.length := J_list[idx]'hidx_J; have hj_mem := hmem_J hidx_J
  by_cases hle : σ[j.1] ≤ σ[(r p₀).1]
  · exact hred_le_idx idx hidx_L hle
  · rw [Nat.not_le] at hle
    have hj_range : j ∈ Set.range r := by
      by_contra hnot; rw [hJ] at hj_mem
      exact (Finset.mem_sdiff.mp hj_mem).2 ((hU_mem j).mpr ⟨hnot, Or.inl (le_of_lt hle)⟩)
    obtain ⟨q, hq⟩ := hj_range
    have hσ_eq : σ[(r q).1] = σ[j.1] := congrArg (fun x : Fin σ.length ↦ σ[x.1]) hq
    have hρ_lt := ((isPatternOccurrence_def ρ σ r).mp hr p₀ q).mpr (hσ_eq ▸ hle)
    have hp₀_lt_q : p₀.1 < q.1 := by
      by_contra hge; rw [Nat.not_lt] at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have := congrArg (fun x : Fin ρ.length ↦ ρ[x.1]) (Fin.ext heq.symm); omega
      · exact absurd hρ_lt (not_lt_of_gt (lt_of_mem_satPositions hsat hlt))
    have hrLq_eq : (rL q).1 = idx := (List.Nodup.getElem_inj_iff hJ_nd).mp ((hrL_get q).trans hq)
    let idx₀ : ℕ := (rL p₀).1; have hidx₀_L : idx₀ < L.length := (rL p₀).2
    have hidx₀_J := Nat.lt_of_lt_of_eq hidx₀_L hJL.symm; have hidx₀_get := hrL_get p₀
    have hσ'_idx₀ : (red L)[idx₀]'(by rw [length_red]; exact hidx₀_L) ≤ idx₀ :=
      hred_le_idx idx₀ hidx₀_L (congrArg (fun x : Fin σ.length ↦ σ[x.1]) hidx₀_get).le
    have hidx₀_lt_idx : idx₀ < idx := by
      have h := rL.lt_iff_lt.mpr (Fin.lt_def.mpr hp₀_lt_q); rwa [Fin.lt_def, hrLq_eq] at h
    have hdiff_idx : idx - idx₀ = q.1 - p₀.1 := by
      have himg_J : (J.filter fun m ↦ r p₀ ≤ m ∧ m < j) = ((Finset.Ico p₀.1 q.1).attach.image
          fun t ↦ r ⟨t.1, lt_trans (Finset.mem_Ico.mp t.2).2 q.2⟩) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
        refine ⟨fun ⟨hmJ, hge_m, hlt_m⟩ ↦ ?_, fun ⟨⟨t, ht⟩, h⟩ ↦ ?_⟩
        · have hm_range : m ∈ Set.range r := by
            by_contra hnot; rw [hJ] at hmJ
            exact (Finset.mem_sdiff.mp hmJ).2 ((hU_mem m).mpr ⟨hnot, Or.inr hge_m⟩)
          obtain ⟨t, rfl⟩ := hm_range
          exact ⟨⟨t.1, Finset.mem_Ico.mpr ⟨r.le_iff_le.mp hge_m, r.lt_iff_lt.mp (hq ▸ hlt_m)⟩⟩,
            rfl⟩
        · rw [Finset.mem_Ico] at ht
          exact h ▸ ⟨hr_mem_J _, r.le_iff_le.mpr ht.1, hq ▸ r.lt_iff_lt.mpr ht.2⟩
      have hcard_J : (J.filter fun m ↦ r p₀ ≤ m ∧ m < j).card = q.1 - p₀.1 := by
        rw [himg_J, Finset.card_image_of_injOn (fun _ _ _ _ hab ↦
          Subtype.ext (congrArg Fin.val (r.injective hab))), Finset.card_attach, Nat.card_Ico]
      have hsplit := Finset.card_filter_add_card_filter_not (· < r p₀) (s := J.filter (· < j))
      simp only [Finset.filter_filter] at hsplit
      have h1 : (J.filter fun m ↦ m < j ∧ m < r p₀) = J.filter (· < r p₀) := by
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, _, h⟩ ↦ ⟨hm, h⟩,
          fun ⟨hm, h⟩ ↦ ⟨hm, lt_trans h (hq ▸ r.lt_iff_lt.mpr hp₀_lt_q), h⟩⟩
      have h2 : (J.filter fun m ↦ m < j ∧ ¬ m < r p₀) = J.filter fun m ↦ r p₀ ≤ m ∧ m < j := by
        ext m; simp only [Finset.mem_filter, not_lt]; tauto
      rw [h1, h2, hcard_J] at hsplit
      have h3 := hJ_pos hidx_J; have h0 := hJ_pos hidx₀_J
      rw [hidx₀_get] at h0; change idx = (J.filter (· < j)).card at h3; omega
    let r_red : Fin ρ.length ↪o Fin (red L).length := rL.trans
      (OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_eq i.2 (length_red L).symm⟩)
        (fun _ _ h ↦ h))
    have hr_red : IsPatternOccurrence ρ (red L) r_red := (isPatternOccurrence_def _ _ _).mpr
      fun a b ↦ by
        change ρ[a.1] < ρ[b.1] ↔ (red L)[(rL a).1]'(by rw [length_red]; exact (rL a).2) <
          (red L)[(rL b).1]'(by rw [length_red]; exact (rL b).2)
        rw [red_lt_red_iff L (rL a).2 (rL b).2]; exact (isPatternOccurrence_def ρ L rL).mp hrL a b
    have hdiff_val : (red L)[idx]'hidx -
        (red L)[idx₀]'(by rw [length_red]; exact hidx₀_L) ≤ ρ[q.1] - ρ[p₀.1] := by
      have hup : ∀ m : Fin (red L).length,
          (red L)[(r_red p₀).1] < (red L)[m.1] → m ∈ Set.range r_red := by
        intro m hm; have hm_L := Nat.lt_of_lt_of_eq m.2 (length_red L)
        have hlt_L := (red_lt_red_iff L (rL p₀).2 hm_L).mp hm
        rw [hL_get (rL p₀).2, hL_get hm_L] at hlt_L
        have hlt_σ : σ[(r p₀).1] < σ[(J_list[m.1]'(Nat.lt_of_lt_of_eq hm_L hJL.symm)).1] := by
          simpa [hrL_get p₀] using hlt_L
        have hmJ := hmem_J (Nat.lt_of_lt_of_eq hm_L hJL.symm)
        have hm_range : J_list[m.1]'(Nat.lt_of_lt_of_eq hm_L hJL.symm) ∈ Set.range r := by
          by_contra hnot; rw [hJ] at hmJ
          exact (Finset.mem_sdiff.mp hmJ).2 ((hU_mem _).mpr ⟨hnot, Or.inl (le_of_lt hlt_σ)⟩)
        obtain ⟨t, ht⟩ := hm_range
        have hmt : m.1 = (rL t).1 :=
          (List.Nodup.getElem_inj_iff hJ_nd).mp (ht.symm.trans (hrL_get t).symm)
        exact ⟨t, Fin.ext (by change (rL t).1 = m.1; exact hmt.symm)⟩
      have hsub := sub_le_sub_of_upper_in_range hr_red (isCayleyPerm_red L) (p := p₀) (q := q) hup
      have hgetq : (red L)[(r_red q).1] = (red L)[idx]'hidx :=
        congrArg (fun x : Fin (red L).length ↦ (red L)[x.1])
          (Fin.ext hrLq_eq : r_red q = ⟨idx, hidx⟩)
      have hgetp :
          (red L)[(r_red p₀).1] = (red L)[idx₀]'(by rw [length_red]; exact hidx₀_L) := rfl
      rwa [hgetq, hgetp] at hsub
    have := getElem_le_add_mdd ρ q.2; omega

private lemma prop_sat_pattern_one_two {ρ σ : List ℕ}
    (hσ_inv : IsInvSeq σ) (hmin : IsMinimalInvSeq ρ σ) {l : ℕ} (hl : l < ρ.length)
    (hsat : (⟨ρ.length - 1 - l, by omega⟩ : Fin ρ.length) ∈ satPositions ρ)
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r) :
    (∀ i : Fin σ.length, σ[(r ⟨ρ.length - 1 - l, by omega⟩).1] ≤ σ[i.1] → i ∈ Set.range r) ∧
      (∀ i : Fin σ.length, (r ⟨ρ.length - 1 - l, by omega⟩).1 ≤ i.1 → i ∈ Set.range r) := by
  let p₀ : Fin ρ.length := ⟨ρ.length - 1 - l, by omega⟩; by_contra hneg
  let U : Finset (Fin σ.length) :=
    Finset.univ.filter fun j ↦ j ∉ Set.range r ∧ (σ[(r p₀).1] ≤ σ[j.1] ∨ (r p₀).1 ≤ j.1)
  have hU_mem : ∀ j : Fin σ.length, j ∈ U ↔
      j ∉ Set.range r ∧ (σ[(r p₀).1] ≤ σ[j.1] ∨ (r p₀).1 ≤ j.1) := fun j ↦ by simp [U]
  have hU_ne : U.Nonempty := by
    rw [not_and_or] at hneg; rcases hneg with h1 | h2 <;> [push Not at h1; push Not at h2]
    · rcases h1 with ⟨i, hi1, hi2⟩; exact ⟨i, (hU_mem i).mpr ⟨hi2, Or.inl hi1⟩⟩
    · rcases h2 with ⟨i, hi1, hi2⟩; exact ⟨i, (hU_mem i).mpr ⟨hi2, Or.inr hi1⟩⟩
  let J : Finset (Fin σ.length) := Finset.univ \ U
  let J_list := J.sort (· ≤ ·); let L : List ℕ := J_list.map fun j ↦ σ[j.1]; let σ' := red L
  have hJ_len : J_list.length = J.card := Finset.length_sort _
  have hL_len : L.length = J.card := by simp [L, hJ_len]
  have hJL : J_list.length = L.length := by rw [hJ_len, hL_len]
  have hJ_lt : J.card < σ.length := by
    have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin σ.length)) U
    have hc2 : J.card + U.card = σ.length := by
      simpa [J, Finset.univ_inter, Finset.card_fin] using hc
    have := Finset.card_pos.mpr hU_ne; omega
  have hσ'_len : σ'.length < σ.length := by simpa [σ', length_red, hL_len] using hJ_lt
  have hr_mem_J : ∀ q : Fin ρ.length, r q ∈ J := fun q ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hru ↦ ((hU_mem (r q)).mp hru).1 ⟨q, rfl⟩⟩
  have hJ_emb_mono :
      StrictMono (fun idx : Fin L.length ↦ J_list[idx.1]'(Nat.lt_of_lt_of_eq idx.2 hJL.symm)) :=
    fun a b hab ↦ (sorted_list_getElem_lt_iff J
      (Nat.lt_of_lt_of_eq a.2 hJL.symm) (Nat.lt_of_lt_of_eq b.2 hJL.symm)).mpr hab
  have hLσ : ContainsPattern L σ := (containsPattern_def L σ).mpr ⟨OrderEmbedding.ofStrictMono
      (fun idx : Fin L.length ↦ J_list[idx.1]'(Nat.lt_of_lt_of_eq idx.2 hJL.symm)) hJ_emb_mono,
    (isPatternOccurrence_def _ _ _).mpr fun i j ↦ by simp [L]⟩
  have hσ'σ : ContainsPattern σ' σ := containsPattern_trans (containsPattern_red_self L) hLσ
  let r' : Fin ρ.length → Fin L.length := fun q ↦ ⟨(J.filter (· < r q)).card, by
    rw [hL_len]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ lt_irrefl _ (Finset.mem_filter.mp
        (by rw [heq]; exact hr_mem_J q : r q ∈ J.filter (· < r q))).2⟩)⟩
  have hr'_get : ∀ q : Fin ρ.length,
      J_list[(r' q).1]'(Nat.lt_of_lt_of_eq (r' q).2 hJL.symm) = r q := fun q ↦ by
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr (hr_mem_J q))
    have hidx_eq : idx = (r' q).1 := by
      change idx = (J.filter (· < r q)).card; rw [← hget]
      exact sorted_list_pos_eq_card_filter J hidx
    subst hidx_eq; exact hget
  have hr'_mono : StrictMono r' := fun a b hab ↦ by
    rw [Fin.lt_def, ← sorted_list_getElem_lt_iff J
      (Nat.lt_of_lt_of_eq (r' a).2 hJL.symm) (Nat.lt_of_lt_of_eq (r' b).2 hJL.symm),
      hr'_get a, hr'_get b]
    exact r.lt_iff_lt.mpr hab
  let rL : Fin ρ.length ↪o Fin L.length := OrderEmbedding.ofStrictMono r' hr'_mono
  have hrL : IsPatternOccurrence ρ L rL := (isPatternOccurrence_def _ _ _).mpr fun a b ↦ by
    simp only [rL, OrderEmbedding.coe_ofStrictMono, L, List.getElem_map, hr'_get]
    exact (isPatternOccurrence_def ρ σ r).mp hr a b
  exact ((isMinimalInvSeq_iff_minimal_length hσ_inv).mp hmin).2.2
    ⟨σ', isInvSeq_red_sdiff hσ_inv hr hsat U J rfl hU_mem J_list rfl L rfl rL hrL hr'_get,
      hσ'_len, (containsPattern_red_iff ρ L).mpr ((containsPattern_def ρ L).mpr ⟨rL, hrL⟩), hσ'σ⟩

/-- Saturated-entry correspondence: for `ρ ∈ P \ {[]}`, a `ρ`-minimal inversion sequence `σ ∈ I_n`,
an index `k - 1 - l ∈ Sat(ρ)`, and an occurrence `r` of `ρ` in `σ`:
1. every entry `σ[i]` with `σ[r (k - 1 - l)] ≤ σ[i]` belongs to `range(r)`,
2. for every `i ≤ l`, `r (k - 1 - i) = n - 1 - i`,
3. `n - 1 - l ∈ Sat(σ)`. -/
theorem prop_sat_pattern {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hσ_inv : IsInvSeq σ) (hmin : IsMinimalInvSeq ρ σ) {l : ℕ} (hl : l < ρ.length)
    (hsat : (⟨ρ.length - 1 - l, by omega⟩ : Fin ρ.length) ∈ satPositions ρ)
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r) :
    (∀ i : Fin σ.length, σ[(r ⟨ρ.length - 1 - l, by omega⟩).1] ≤ σ[i.1] → i ∈ Set.range r) ∧
      (∀ i ≤ l, (r ⟨ρ.length - 1 - i, by omega⟩).1 = σ.length - 1 - i) ∧
      (⟨σ.length - 1 - l, by
        have := length_le_of_containsPattern ((containsPattern_def ρ σ).mpr ⟨r, hr⟩)
        omega⟩ : Fin σ.length) ∈ satPositions σ := by
  have hlen_le := length_le_of_containsPattern ((containsPattern_def ρ σ).mpr ⟨r, hr⟩)
  let p₀ : Fin ρ.length := ⟨ρ.length - 1 - l, by omega⟩
  have hp₀_val : ρ[p₀.1] = p₀.1 + mdd ρ := mem_satPositions_iff.mp hsat
  have h12 := prop_sat_pattern_one_two hσ_inv hmin hl hsat hr
  have h2 : ∀ i ≤ l, (r ⟨ρ.length - 1 - i, by omega⟩).1 = σ.length - 1 - i := by
    have himg : Finset.univ.filter (fun j : Fin σ.length ↦ (r p₀).1 ≤ j.1) =
        (Finset.Icc p₀.1 (ρ.length - 1)).attach.image fun q ↦
          r ⟨q.1, by have := Finset.mem_Icc.mp q.2; omega⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      refine ⟨fun hj ↦ ?_, fun ⟨⟨q, hq⟩, h⟩ ↦ h ▸ r.le_iff_le.mpr
        (Fin.le_def.mpr (Finset.mem_Icc.mp hq).1)⟩
      obtain ⟨q, rfl⟩ := h12.2 j hj
      exact ⟨⟨q.1, Finset.mem_Icc.mpr ⟨r.le_iff_le.mp (Fin.le_def.mpr hj),
        Nat.le_pred_of_lt q.2⟩⟩, rfl⟩
    have hc1 : (Finset.univ.filter (fun j : Fin σ.length ↦ (r p₀).1 ≤ j.1)).card =
        σ.length - (r p₀).1 := by
      have hc := Finset.card_filter_add_card_filter_not (· < r p₀) (s := Finset.univ)
      rw [card_filter_lt_fin, Finset.card_univ, Fintype.card_fin, show
        Finset.univ.filter (fun j : Fin σ.length ↦ ¬ j < r p₀) =
          Finset.univ.filter (fun j : Fin σ.length ↦ (r p₀).1 ≤ j.1) from by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Iff.trans Fin.not_lt Fin.le_def] at hc; omega
    have hc2 : ((Finset.Icc p₀.1 (ρ.length - 1)).attach.image fun q ↦
        r ⟨q.1, by have := Finset.mem_Icc.mp q.2; omega⟩).card = l + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        Subtype.ext (congrArg Fin.val (r.injective h))), Finset.card_attach, Nat.card_Icc]
      dsimp [p₀]; omega
    have hc_eq : σ.length - (r p₀).1 = l + 1 := by rw [← hc1, himg, hc2]
    have hrp₀_lt := (r p₀).2; have hrp₀_eq : (r p₀).1 = σ.length - 1 - l := by omega
    intro i hi; let bᵢ : Fin ρ.length := ⟨ρ.length - 1 - i, by omega⟩
    have hgap1 : bᵢ.1 - p₀.1 ≤ (r bᵢ).1 - (r p₀).1 := sub_le_orderEmb_sub r
    have h1 : l - i ≤ (r bᵢ).1 - (r p₀).1 := by
      rwa [show bᵢ.1 - p₀.1 = l - i by dsimp [p₀, bᵢ]; omega] at hgap1
    have hgap2 : (ρ.length - 1) - bᵢ.1 ≤ (r ⟨ρ.length - 1, by omega⟩).1 - (r bᵢ).1 :=
      sub_le_orderEmb_sub r (a := bᵢ) (b := ⟨ρ.length - 1, by omega⟩)
    have h2' : i ≤ (r ⟨ρ.length - 1, by omega⟩).1 - (r bᵢ).1 := by
      rwa [show (ρ.length - 1) - bᵢ.1 = i by dsimp [bᵢ]; omega] at hgap2
    have hlast := (r ⟨ρ.length - 1, by omega⟩).2
    have hrm1 : (r p₀).1 ≤ (r bᵢ).1 := r.le_iff_le.mpr (Fin.le_def.mpr (by dsimp [p₀, bᵢ]; omega))
    have hrm2 : (r bᵢ).1 ≤ (r ⟨ρ.length - 1, by omega⟩).1 :=
      r.le_iff_le.mpr (Fin.le_def.mpr (by dsimp [bᵢ]; omega))
    change (r bᵢ).1 = σ.length - 1 - i; omega
  refine ⟨h12.1, h2, ?_⟩
  have hσ_cp := hmin.1.2.1
  have hσ_ne := ne_nil_of_containsPattern hρ_ne ((containsPattern_def ρ σ).mpr ⟨r, hr⟩)
  have hmdd_σ := (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv
  let n₀ : Fin σ.length := ⟨σ.length - 1 - l, by omega⟩
  rw [mem_satPositions_iff, hmdd_σ, add_zero]; by_contra hne
  have hlt_n₀ := lt_of_le_of_ne ((isInvSeq_def σ).mp hσ_inv n₀.1 n₀.2) hne
  have hrp₀ : (r p₀).1 = n₀.1 := h2 l le_rfl
  let s : Fin σ.length := (satPositions σ).max' (satPositions_nonempty hσ_ne)
  have hs_val : σ[s.1] = s.1 := by
    have hs_eq : σ[s.1] = s.1 + mdd σ := mem_satPositions_iff.mp
      (Finset.max'_mem (satPositions σ) (satPositions_nonempty hσ_ne))
    omega
  have hchar := (prop_minimal_characterization hρ_ne hσ_inv hσ_cp
    ((containsPattern_def ρ σ).mpr ⟨r, hr⟩)).mp hmin r hr
  obtain ⟨q, hq⟩ := hchar.1 s le_rfl
  rcases lt_trichotomy q.1 p₀.1 with hqp | hqp | hpq
  · have hρ_lt := lt_of_mem_satPositions hsat hqp
    have hIoc := card_finset_Ioc_le_of_isCayleyPerm hr hρ (q := q) (p₀ := p₀)
    have hρ_diff : p₀.1 - q.1 ≤ ρ[p₀.1] - ρ[q.1] := by have := getElem_le_add_mdd ρ q.2; omega
    have hσp : σ[(r p₀).1] = σ[n₀.1] :=
      congrArg (fun x : Fin σ.length ↦ σ[x.1]) (Fin.ext hrp₀ : r p₀ = n₀)
    have hσq : σ[(r q).1] = σ[s.1] := congrArg (fun x : Fin σ.length ↦ σ[x.1]) hq
    have hqr : (r q).1 = s.1 := congrArg Fin.val hq
    have hr_gap : p₀.1 - q.1 < (r p₀).1 - (r q).1 := by omega
    have hmiss : ∃ j : Fin σ.length, s.1 < j.1 ∧ j.1 < (r p₀).1 ∧ j ∉ Set.range r := by
      by_contra hnone; push Not at hnone
      have himg : Finset.Ioo s.1 (r p₀).1 ⊆ ((Finset.Ioo q.1 p₀.1).attach.image fun t ↦
          (r ⟨t.1, lt_trans (Finset.mem_Ioo.mp t.2).2 p₀.2⟩).1) := fun m hm ↦ by
        rw [Finset.mem_Ioo] at hm
        obtain ⟨t, ht⟩ := hnone ⟨m, lt_trans hm.2 (r p₀).2⟩ hm.1 hm.2
        have hqt : q.1 < t.1 := Fin.lt_def.mp ((r.lt_iff_lt (a := q) (b := t)).mp
          (by rw [Fin.lt_def, congrArg Fin.val hq, congrArg Fin.val ht]; exact hm.1))
        have htp : t.1 < p₀.1 := Fin.lt_def.mp ((r.lt_iff_lt (a := t) (b := p₀)).mp
          (by rw [Fin.lt_def, congrArg Fin.val ht]; exact hm.2))
        exact Finset.mem_image.mpr ⟨⟨t.1, Finset.mem_Ioo.mpr ⟨hqt, htp⟩⟩,
          Finset.mem_attach _ _, congrArg Fin.val ht⟩
      have hc := le_trans (Finset.card_le_card himg) Finset.card_image_le
      rw [Finset.card_attach, Nat.card_Ioo, Nat.card_Ioo] at hc
      have := hq ▸ r.lt_iff_lt.mpr (Fin.lt_def.mpr hqp); omega
    obtain ⟨j, hsj, _, hj_not⟩ := hmiss; exact hj_not (hchar.1 j (le_of_lt hsj))
  · have hn_eq : n₀.1 = s.1 := by rw [← hrp₀, ← Fin.ext hqp]; exact congrArg Fin.val hq
    have hσ_eq : σ[n₀.1] = σ[s.1] := congrArg (fun x : Fin σ.length ↦ σ[x.1]) (Fin.ext hn_eq)
    omega
  · have hi_le : ρ.length - 1 - q.1 ≤ l := by dsimp [p₀] at hpq; omega
    have hq_eq : (r q).1 = σ.length - 1 - (ρ.length - 1 - q.1) := by
      simpa [show ρ.length - 1 - (ρ.length - 1 - q.1) = q.1 by omega] using
        h2 (ρ.length - 1 - q.1) hi_le
    have hs_diff : s.1 - n₀.1 = q.1 - p₀.1 := by
      have h1 : s.1 = (r q).1 := (congrArg Fin.val hq).symm; rw [h1, hq_eq]; dsimp [p₀, n₀]; omega
    have hdiff_val := sub_le_sub_of_upper_in_range hr hσ_cp (p := p₀) (q := q) fun m hm ↦
      h12.1 m (le_of_lt hm)
    have hρ_diff : ρ[q.1] - ρ[p₀.1] ≤ q.1 - p₀.1 := by have := getElem_le_add_mdd ρ q.2; omega
    have hσq : σ[(r q).1] = s.1 := (congrArg (fun x : Fin σ.length ↦ σ[x.1]) hq).trans hs_val
    have hσp : σ[(r p₀).1] = σ[n₀.1] :=
      congrArg (fun x : Fin σ.length ↦ σ[x.1]) (Fin.ext hrp₀ : r p₀ = n₀)
    have hsp : n₀.1 < s.1 := by
      have := r.lt_iff_lt.mpr (Fin.lt_def.mpr hpq); have := congrArg Fin.val hq; omega
    rw [hσq, hσp] at hdiff_val; omega

/-! ### Lemma `lem_len_dist_mdd` and Corollary `corol_length` -/

/-- Additive length-distinct-mdd relation: for a pattern `ρ` and a `ρ`-minimal inversion sequence
`σ`, `|σ| + dist(ρ) = |ρ| + dist(σ) + mdd(ρ)`. -/
theorem lem_len_dist_mdd_add {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hmin : IsMinimalInvSeq ρ σ) :
    σ.length + distCount ρ = ρ.length + distCount σ + mdd ρ := by
  rcases hmin.1 with ⟨hσ_inv, hσ_cp, hρσ⟩
  obtain ⟨r, hr⟩ := (containsPattern_def ρ σ).mp hρσ
  obtain ⟨p₀, hp₀⟩ := satPositions_nonempty hρ_ne
  let l : ℕ := ρ.length - 1 - p₀.1; have hl : l < ρ.length := by have := p₀.2; omega
  have hp₀_eq : (⟨ρ.length - 1 - l, by omega⟩ : Fin ρ.length) = p₀ := by ext; dsimp [l]; omega
  have hsat : (⟨ρ.length - 1 - l, by omega⟩ : Fin ρ.length) ∈ satPositions ρ := by convert hp₀
  have hprop := prop_sat_pattern hρ_ne hρ hσ_inv hmin hl hsat hr
  have hrp₀ : (r p₀).1 = σ.length - 1 - l := by simpa [hp₀_eq] using hprop.2.1 l le_rfl
  have hmdd_σ : mdd σ = 0 := (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv
  have hlen_le := length_le_of_containsPattern hρσ
  have hσ_val : σ[(r p₀).1] = σ.length - 1 - l := by
    have hm := mem_satPositions_iff.mp hprop.2.2; rw [hmdd_σ, add_zero] at hm
    exact (congrArg (fun x : Fin σ.length ↦ σ[x.1])
      (Fin.ext hrp₀ : r p₀ = ⟨σ.length - 1 - l, by omega⟩)).trans hm
  have hρ_val : ρ[p₀.1] = (ρ.length - 1 - l) + mdd ρ := by
    have := mem_satPositions_iff.mp hp₀; omega
  have hσ_split : distCount σ = (σ.toFinset.filter (· ≤ σ[(r p₀).1])).card +
      (σ.toFinset.filter (σ[(r p₀).1] < ·)).card := by
    rw [distCount_def]
    simpa [not_le] using (Finset.card_filter_add_card_filter_not (· ≤ σ[(r p₀).1])).symm
  have hρ_split : distCount ρ = (ρ.toFinset.filter (· ≤ ρ[p₀.1])).card +
      (ρ.toFinset.filter (ρ[p₀.1] < ·)).card := by
    rw [distCount_def]
    simpa [not_le] using (Finset.card_filter_add_card_filter_not (· ≤ ρ[p₀.1])).symm
  have hσ_le_card : (σ.toFinset.filter (· ≤ σ[(r p₀).1])).card = σ[(r p₀).1] + 1 := by
    rw [mem_toFinset_filter_le_of_isCayleyPerm hσ_cp (List.getElem_mem (r p₀).2), Finset.card_range]
  have hρ_le_card : (ρ.toFinset.filter (· ≤ ρ[p₀.1])).card = ρ[p₀.1] + 1 := by
    rw [mem_toFinset_filter_le_of_isCayleyPerm hρ (List.getElem_mem p₀.2), Finset.card_range]
  have hgt_le : (ρ.toFinset.filter (ρ[p₀.1] < ·)).card ≤
      (σ.toFinset.filter (σ[(r p₀).1] < ·)).card := by
    refine card_le_card_of_forall_exists _ _
      (fun u v ↦ ∃ q : Fin ρ.length, ρ[q.1] = u ∧ σ[(r q).1] = v) (fun u hu ↦ ?_) ?_
    · rw [Finset.mem_filter, List.mem_toFinset] at hu
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hu.1
      exact ⟨σ[(r ⟨q, hq⟩).1], Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
        ((isPatternOccurrence_def ρ σ r).mp hr p₀ ⟨q, hq⟩).mp hu.2⟩, ⟨q, hq⟩, rfl, rfl⟩
    · rintro _ _ _ _ v ⟨q₁, rfl, hv₁⟩ ⟨q₂, rfl, hv₂⟩
      exact (isPatternOccurrence_eq_iff hr q₁ q₂).mpr (hv₁.trans hv₂.symm)
  have hgt_ge : (σ.toFinset.filter (σ[(r p₀).1] < ·)).card ≤
      (ρ.toFinset.filter (ρ[p₀.1] < ·)).card := by
    refine card_le_card_of_forall_exists _ _
      (fun v u ↦ ∃ q : Fin ρ.length, σ[(r q).1] = v ∧ ρ[q.1] = u) (fun v hv ↦ ?_) ?_
    · rw [Finset.mem_filter, List.mem_toFinset] at hv
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv.1
      have hσp : σ[(r ⟨ρ.length - 1 - l, by omega⟩).1] = σ[(r p₀).1] :=
        congrArg (fun x ↦ σ[(r x).1]) hp₀_eq
      obtain ⟨q, hq⟩ := hprop.1 ⟨i, hi⟩ (hσp ▸ le_of_lt (hiv ▸ hv.2))
      have hσ_eq : σ[(r q).1] = v := (congrArg (fun x : Fin σ.length ↦ σ[x.1]) hq).trans hiv
      exact ⟨ρ[q.1], Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
        ((isPatternOccurrence_def ρ σ r).mp hr p₀ q).mpr (hσ_eq ▸ hv.2)⟩, q, hσ_eq, rfl⟩
    · rintro _ _ _ _ u ⟨q₁, rfl, hu₁⟩ ⟨q₂, rfl, hu₂⟩
      exact (isPatternOccurrence_eq_iff hr q₁ q₂).mp (hu₁.trans hu₂.symm)
  omega

/-- Length-distinct-mdd relation: for a pattern `ρ` and a `ρ`-minimal inversion sequence `σ`,
`|σ| - dist(σ) = |ρ| - dist(ρ) + mdd(ρ)`. -/
theorem lem_len_dist_mdd {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hmin : IsMinimalInvSeq ρ σ) :
    σ.length - distCount σ = ρ.length - distCount ρ + mdd ρ := by
  have hadd := lem_len_dist_mdd_add hρ_ne hρ hmin
  have hρ_le : distCount ρ ≤ ρ.length := by rw [distCount_def]; exact List.toFinset_card_le ρ
  have hσ_le : distCount σ ≤ σ.length := by rw [distCount_def]; exact List.toFinset_card_le σ
  omega

/-- Length bounds for minimal inversion sequences: for a pattern `ρ` and a `ρ`-minimal inversion
sequence `σ`, `|ρ| + mdd(ρ) ≤ |σ| ≤ |ρ| + 2 * mdd(ρ)` and in particular `|σ| ≤ 3 * |ρ| - 2`. -/
theorem corol_length {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hmin : IsMinimalInvSeq ρ σ) :
    ρ.length + mdd ρ ≤ σ.length ∧
      σ.length ≤ ρ.length + 2 * mdd ρ ∧
      σ.length ≤ 3 * ρ.length - 2 := by
  rcases hmin.1 with ⟨hσ_inv, hσ_cp, hρσ⟩
  have hadd := lem_len_dist_mdd_add hρ_ne hρ hmin
  have hdist_le : distCount ρ ≤ distCount σ := distCount_le_of_containsPattern hρσ
  have hlb : ρ.length + mdd ρ ≤ σ.length := by omega
  obtain ⟨r, hr⟩ := (containsPattern_def ρ σ).mp hρσ
  have hchar := (prop_minimal_characterization hρ_ne hσ_inv hσ_cp hρσ).mp hmin r hr
  let Rvals : Finset ℕ := Finset.univ.image fun j : Fin ρ.length ↦ σ[(r j).1]
  let V : Finset ℕ := σ.toFinset \ Rvals
  let J : Finset (Fin σ.length) := Finset.univ.image r
  let Jc : Finset (Fin σ.length) := Finset.univ \ J
  have hR_sub : Rvals ⊆ σ.toFinset := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hR_card : Rvals.card = distCount ρ := by
    rw [distCount_def]; refine le_antisymm ?_ ?_
    · refine card_le_card_of_forall_exists Rvals ρ.toFinset
        (fun v u ↦ ∃ j : Fin ρ.length, σ[(r j).1] = v ∧ ρ[j.1] = u) (fun v hv ↦ ?_) ?_
      · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        exact ⟨ρ[j.1], List.mem_toFinset.mpr (List.getElem_mem _), j, rfl, rfl⟩
      · rintro _ _ _ _ _ ⟨j₁, rfl, h₁⟩ ⟨j₂, rfl, h₂⟩
        exact (isPatternOccurrence_eq_iff hr j₁ j₂).mp (h₁.trans h₂.symm)
    · refine card_le_card_of_forall_exists ρ.toFinset Rvals
        (fun u v ↦ ∃ j : Fin ρ.length, ρ[j.1] = u ∧ σ[(r j).1] = v) (fun u hu ↦ ?_) ?_
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
        exact ⟨σ[(r ⟨j, hj⟩).1], Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩,
          ⟨j, hj⟩, rfl, rfl⟩
      · rintro _ _ _ _ _ ⟨j₁, rfl, h₁⟩ ⟨j₂, rfl, h₂⟩
        exact (isPatternOccurrence_eq_iff hr j₁ j₂).mpr (h₁.trans h₂.symm)
  have hV_card : V.card + distCount ρ = distCount σ := by
    have hc := Finset.card_sdiff_add_card_inter σ.toFinset Rvals
    rwa [Finset.inter_eq_right.mpr hR_sub, hR_card, ← distCount_def] at hc
  have hJc_card : Jc.card + ρ.length = σ.length := by
    have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin σ.length)) J
    rwa [Finset.univ_inter, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ r.injective, Finset.card_fin] at hc
  have h2V_le : 2 * V.card ≤ Jc.card :=
    two_mul_card_le_of_fiber_ge_two Jc V (fun i ↦ σ[i.1]) fun v hv ↦ by
      rw [Finset.mem_sdiff, List.mem_toFinset] at hv
      have hnotv : ∀ j : Fin ρ.length, σ[(r j).1] ≠ v := fun j hj ↦
        hv.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      exact two_le_card_sdiff_filter_of_count (hchar.2 v hv.1 hnotv) fun i hiJ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hiJ; exact hnotv j
  have hub1 : σ.length ≤ ρ.length + 2 * mdd ρ := by omega
  have hmdd_le : mdd ρ ≤ ρ.length - 1 := by
    rw [mdd_def, Finset.sup_le_iff]; intro i _
    have hlt := lt_length_of_isCayleyPerm hρ (List.getElem_mem i.2); omega
  have hρ_pos : 1 ≤ ρ.length := List.length_pos_of_ne_nil hρ_ne
  exact ⟨hlb, hub1, by omega⟩

/-! ### Explicit Minimal Inversion Sequences for `[1, 0]` and `[0, 2, 0, 1]` (Section 2) -/

private lemma hasPat_of_fn {ρ σ : List ℕ} (f : Fin ρ.length → Fin σ.length) (hf : StrictMono f)
    (h : ∀ i j : Fin ρ.length, ρ[i.1] < ρ[j.1] ↔ σ[(f i).1] < σ[(f j).1]) :
    ContainsPattern ρ σ :=
  (containsPattern_def ρ σ).mpr ⟨OrderEmbedding.ofStrictMono f hf,
    (isPatternOccurrence_def ρ σ (OrderEmbedding.ofStrictMono f hf)).mpr h⟩

private lemma not_pat5_of_six {p τ : List ℕ} (hp : p.length = 5) (hτ : τ.length = 6)
    (hτ3 : τ[3]'(by omega) = 3) (hτ_le : ∀ i : Fin 6, τ[i.1]'(by omega) ≤ 3)
    (hp34 : p[3]'(by omega) < p[4]'(by omega)) (hp42 : p[4]'(by omega) < p[2]'(by omega))
    (hp03 : p[0]'(by omega) = p[3]'(by omega))
    (hp14 : p[0]'(by omega) = p[1]'(by omega) ∨ p[1]'(by omega) = p[4]'(by omega))
    (hbad : ∀ i₀ i₁ : Fin 3, i₀ < i₁ →
      ¬ (τ[i₀.1]'(by omega) = τ[4]'(by omega) ∧
        (p[0]'(by omega) = p[1]'(by omega) ∧ τ[i₁.1]'(by omega) = τ[4]'(by omega) ∨
         p[1]'(by omega) = p[4]'(by omega) ∧ τ[i₁.1]'(by omega) = τ[5]'(by omega)))) :
    ¬ ContainsPattern p τ := by
  intro hp_ex; obtain ⟨r, hr⟩ := (containsPattern_def p τ).mp hp_ex
  have hle : ∀ i : Fin 5,
      i.1 ≤ (r ⟨i.1, by omega⟩).1 ∧ (r ⟨i.1, by omega⟩).1 ≤ i.1 + 1 := fun i ↦ by
    have g1 : i.1 - 0 ≤ (r ⟨i.1, by omega⟩).1 - (r ⟨0, by omega⟩).1 :=
      sub_le_orderEmb_sub r (a := ⟨0, by omega⟩) (b := ⟨i.1, by omega⟩)
    have g2 : 4 - i.1 ≤ (r ⟨4, by omega⟩).1 - (r ⟨i.1, by omega⟩).1 :=
      sub_le_orderEmb_sub r (a := ⟨i.1, by omega⟩) (b := ⟨4, by omega⟩)
    have h0i : (r ⟨0, by omega⟩).1 ≤ (r ⟨i.1, by omega⟩).1 :=
      r.le_iff_le.mpr (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hi4 : (r ⟨i.1, by omega⟩).1 ≤ (r ⟨4, by omega⟩).1 :=
      r.le_iff_le.mpr (Fin.mk_le_mk.mpr (by omega))
    have h4 : (r ⟨4, by omega⟩).1 < 6 := hτ ▸ (r ⟨4, by omega⟩).2
    omega
  have r3_eq : (r ⟨3, by omega⟩).1 = 4 := by
    have h3 : 3 ≤ (r ⟨3, by omega⟩).1 ∧ (r ⟨3, by omega⟩).1 ≤ 4 := hle ⟨3, by decide⟩
    have hlt32 : τ[(r ⟨3, by omega⟩).1] < τ[(r ⟨2, by omega⟩).1] :=
      ((isPatternOccurrence_def p τ r).mp hr ⟨3, by omega⟩ ⟨2, by omega⟩).mp
        (lt_trans hp34 hp42)
    have hle2 : τ[(r ⟨2, by omega⟩).1] ≤ 3 :=
      hτ_le ⟨(r ⟨2, by omega⟩).1, by have := (r ⟨2, by omega⟩).2; omega⟩
    rcases (by omega : (r ⟨3, by omega⟩).1 = 3 ∨ (r ⟨3, by omega⟩).1 = 4) with h3eq | h3eq
    · simp only [h3eq, hτ3] at hlt32; omega
    · exact h3eq
  have r4_eq : (r ⟨4, by omega⟩).1 = 5 := by
    have h4 : 4 ≤ (r ⟨4, by omega⟩).1 ∧ (r ⟨4, by omega⟩).1 ≤ 5 := hle ⟨4, by decide⟩
    have h34 : (r ⟨3, by omega⟩).1 < (r ⟨4, by omega⟩).1 :=
      Fin.lt_def.mp (r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega : 3 < 4)))
    omega
  have heq03 := (isPatternOccurrence_eq_iff hr ⟨0, by omega⟩ ⟨3, by omega⟩).mp hp03
  have h01' : (r ⟨0, by omega⟩).1 < (r ⟨1, by omega⟩).1 :=
    Fin.lt_def.mp (r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega : 0 < 1)))
  have h0_le : (r ⟨0, by omega⟩).1 ≤ 1 := (hle ⟨0, by decide⟩).2
  have h1_le : (r ⟨1, by omega⟩).1 ≤ 2 := (hle ⟨1, by decide⟩).2
  simp only [r3_eq] at heq03
  refine hbad ⟨(r ⟨0, by omega⟩).1, by omega⟩ ⟨(r ⟨1, by omega⟩).1, by omega⟩ h01' ⟨heq03, ?_⟩
  rcases hp14 with h01p | h14p
  · left; exact ⟨h01p,
      ((isPatternOccurrence_eq_iff hr ⟨0, by omega⟩ ⟨1, by omega⟩).mp h01p).symm.trans heq03⟩
  · right; refine ⟨h14p, ?_⟩
    have := (isPatternOccurrence_eq_iff hr ⟨1, by omega⟩ ⟨4, by omega⟩).mp h14p
    simpa [r4_eq] using this

/-- The `[1, 0]`-minimal inversion sequences are exactly `[0, 1, 0]` and `[0, 0, 2, 1]`. -/
theorem minimalInvSeq_10_iff {σ : List ℕ} :
    IsMinimalInvSeq [1, 0] σ ↔ σ = [0, 1, 0] ∨ σ = [0, 0, 2, 1] := by
  have hρ_ne : [1, 0] ≠ [] := by decide
  have hρ_cp : IsCayleyPerm [1, 0] := by decide
  have hmdd : mdd [1, 0] = 1 := by decide
  have hlen010 : ∀ τ ∈ IPSet [1, 0], 3 ≤ τ.length := fun τ hτ ↦ by
    obtain ⟨τ₀, hmin₀, hτ₀τ⟩ := exists_minimal_of_containsPattern hτ.1 hτ.2.2
    have hbd := (corol_length hρ_ne hρ_cp hmin₀).1
    have hle := length_le_of_containsPattern hτ₀τ
    simp only [hmdd, List.length_cons, List.length_nil] at hbd; omega
  have hlen3_eq : ∀ {τ : List ℕ}, τ ∈ IPSet [1, 0] → τ.length = 3 → τ = [0, 1, 0] := by
    intro τ hτ hlen; rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
    have ha : a = 0 := Nat.le_zero.mp ((isInvSeq_def _).mp hτ.1 0 (by simp))
    have hb : b ≤ 1 := (isInvSeq_def _).mp hτ.1 1 (by simp)
    obtain ⟨r, hr⟩ := (containsPattern_def [1, 0] [a, b, c]).mp hτ.2.2
    have hlt := ((isPatternOccurrence_def _ _ r).mp hr 1 0).mp (by decide)
    have hr01 : (r 0).1 < (r 1).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide))
    have hr1 : (r 1).1 < 3 := (r 1).2
    rcases (by omega : (r 0).1 = 0 ∧ (r 1).1 = 1 ∨ (r 0).1 = 0 ∧ (r 1).1 = 2 ∨
      (r 0).1 = 1 ∧ (r 1).1 = 2) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1, ha] at hlt
    rcases (by omega : b = 1 ∧ c = 0) with ⟨rfl, rfl⟩; subst ha; rfl
  have h010_mem : [0, 1, 0] ∈ IPSet [1, 0] := ⟨by decide, by decide, hasPat_of_fn ![1, 2]
    (fun x y h ↦ by fin_cases x <;> fin_cases y <;> revert h <;> decide)
    (fun x y ↦ by fin_cases x <;> fin_cases y <;> decide)⟩
  have h010 : IsMinimalInvSeq [1, 0] [0, 1, 0] := ⟨h010_mem, fun τ hτ hτσ ↦
    eq_of_containsPattern_of_length_eq hτ.2.1 h010_mem.2.1 hτσ (by
      have := hlen010 τ hτ; have := length_le_of_containsPattern hτσ
      have : [0, 1, 0].length = 3 := rfl; omega)⟩
  have h0021_mem : [0, 0, 2, 1] ∈ IPSet [1, 0] := ⟨by decide, by decide, hasPat_of_fn ![2, 3]
    (fun x y h ↦ by fin_cases x <;> fin_cases y <;> revert h <;> decide)
    (fun x y ↦ by fin_cases x <;> fin_cases y <;> decide)⟩
  have h0021 : IsMinimalInvSeq [1, 0] [0, 0, 2, 1] := ⟨h0021_mem, fun τ hτ hτσ ↦ by
    have hge := hlen010 τ hτ; have hle := length_le_of_containsPattern hτσ
    simp only [List.length_cons, List.length_nil] at hle
    rcases (by omega : τ.length = 3 ∨ τ.length = 4) with h3 | h4
    · rcases hlen3_eq hτ h3 with rfl; exfalso
      obtain ⟨r, hr⟩ := (containsPattern_def [0, 1, 0] [0, 0, 2, 1]).mp hτσ
      have h02 := (isPatternOccurrence_eq_iff hr 0 2).mp rfl
      have hr01 : (r 0).1 < (r 1).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide : (0 : Fin 3) < 1))
      have hr12 : (r 1).1 < (r 2).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide : (1 : Fin 3) < 2))
      have hr2 : (r 2).1 < 4 := (r 2).2
      rcases (by omega : (r 0).1 = 0 ∧ (r 2).1 = 2 ∨ (r 0).1 = 0 ∧ (r 2).1 = 3 ∨
        (r 0).1 = 1 ∧ (r 2).1 = 2 ∨ (r 0).1 = 1 ∧ (r 2).1 = 3) with
        ⟨h0, h2'⟩ | ⟨h0, h2'⟩ | ⟨h0, h2'⟩ | ⟨h0, h2'⟩ <;> simp [h0, h2'] at h02
    · exact eq_of_containsPattern_of_length_eq hτ.2.1 h0021_mem.2.1 hτσ h4⟩
  constructor
  · intro hmin
    have hbd := corol_length hρ_ne hρ_cp hmin
    simp only [hmdd, List.length_cons, List.length_nil] at hbd
    rcases (by omega : σ.length = 3 ∨ σ.length = 4) with h3 | h4
    · exact Or.inl (hlen3_eq hmin.1 h3)
    · right; rcases List.length_eq_four.mp h4 with ⟨a, b, c, d, rfl⟩
      have ha : a = 0 := Nat.le_zero.mp ((isInvSeq_def _).mp hmin.1.1 0 (by simp))
      have hb : b ≤ 1 := (isInvSeq_def _).mp hmin.1.1 1 (by simp)
      have hc : c ≤ 2 := (isInvSeq_def _).mp hmin.1.1 2 (by simp)
      have hnav : ¬ ContainsPattern [0, 1, 0] [a, b, c, d] := fun hp ↦ by
        have heq := hmin.2 [0, 1, 0] h010.1 hp; simp at heq
      have hnot010 : ∀ i j k : Fin 4, i < j → j < k →
          [a, b, c, d][i.1] = [a, b, c, d][k.1] → [a, b, c, d][i.1] < [a, b, c, d][j.1] →
          False := fun i j k hij hjk heq hlt' ↦ hnav (hasPat_of_fn ![i, j, k]
        (fun x y hxy ↦ by
          fin_cases x <;> fin_cases y <;>
            first | exact absurd hxy (by decide) | exact hij | exact hjk | exact lt_trans hij hjk)
        (fun x y ↦ by fin_cases x <;> fin_cases y <;> simp <;> omega))
      obtain ⟨r, hr⟩ := (containsPattern_def [1, 0] [a, b, c, d]).mp hmin.1.2.2
      have hlt := ((isPatternOccurrence_def _ _ r).mp hr 1 0).mp (by decide)
      have hr01 : (r 0).1 < (r 1).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide))
      have hr1 : (r 1).1 < 4 := (r 1).2; subst ha
      have hne0 : (r 0).1 ≠ 0 := fun h0 ↦ by simp [h0] at hlt
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · have hdc : d < c := by
          rcases (by omega : (r 0).1 = 1 ∧ (r 1).1 = 2 ∨ (r 0).1 = 1 ∧ (r 1).1 = 3 ∨
            (r 0).1 = 2 ∧ (r 1).1 = 3) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            simp [h0, h1] at hlt; omega
        rcases (by omega : c = 1 ∧ d = 0 ∨ c = 2 ∧ d = 0 ∨ c = 2 ∧ d = 1) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (hnot010 0 2 3 (by decide) (by decide) rfl (by simp)) id
        · have h1 := (isCayleyPerm_def _).mp hmin.1.2.1 2 (by simp) 1 (by decide); simp at h1
        · rfl
      · by_cases hc0 : c = 0
        · subst hc0; exact absurd (hnot010 0 1 2 (by decide) (by decide) rfl (by simp)) id
        · by_cases hd0 : d = 0
          · subst hd0; exact absurd (hnot010 0 1 3 (by decide) (by decide) rfl (by simp)) id
          · exfalso
            rcases (by omega : (r 0).1 = 1 ∧ (r 1).1 = 2 ∨ (r 0).1 = 1 ∧ (r 1).1 = 3 ∨
              (r 0).1 = 2 ∧ (r 1).1 = 3) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
              simp [h0, h1] at hlt <;> try omega
            rcases (by omega : c = 2 ∧ d = 1) with ⟨rfl, rfl⟩
            exact hnot010 1 2 3 (by decide) (by decide) rfl (by simp)
  · rintro (rfl | rfl) <;> [exact h010; exact h0021]

private def triVal (a b : ℕ) (i : Fin 3) : ℕ := match i.1 with | 0 => 0 | 1 => a | _ => b

private lemma minimalInvSeq_0201_has_pat (u₁ : ℕ) {a b c d : ℕ} {i₀ i₁ : Fin 3}
    (hij : i₀ < i₁) (hcd : c < d) (hd : d < 3) (hi₀ : triVal a b i₀ = c)
    (hi₁ : triVal a b i₁ = if u₁ = 0 then c else d) (hu : u₁ = 0 ∨ u₁ = 1) :
    ContainsPattern [0, u₁, 2, 0, 1] [0, a, b, 3, c, d] := by
  have hij' : i₀.1 < i₁.1 := hij
  let L : List ℕ := [0, a, b, 3, c, d]
  have hL3 : ∀ i : Fin 3, L[i.1]'(by simp [L]; omega) = triVal a b i := fun i ↦ by
    fin_cases i <;> rfl
  let f : Fin 5 → Fin L.length := fun t ↦
    ⟨![i₀.1, i₁.1, 3, 4, 5] t, by fin_cases t <;> simp [L] <;> omega⟩
  refine hasPat_of_fn f (fun x y h ↦ by
      rw [Fin.lt_def] at h ⊢; fin_cases x <;> fin_cases y <;> simp [f] at h ⊢ <;> omega)
    (fun x y ↦ by
      rcases hu with rfl | rfl <;>
        (fin_cases x <;> fin_cases y <;> simp [f, L, hL3, hi₀, hi₁] <;> omega))

private lemma minimalInvSeq_0201_six_ok
    (hmin6 : ∀ σ' : List ℕ, σ' ∈ IPSet [0, 2, 0, 1] → σ'.length = 6 →
      ¬ ContainsPattern [0, 0, 2, 0, 1] σ' → ¬ ContainsPattern [0, 1, 2, 0, 1] σ' →
      IsMinimalInvSeq [0, 2, 0, 1] σ')
    (a b c d : ℕ) (hbd : a ≤ 1 ∧ b ≤ 2 ∧ c < d ∧ d ≤ 2 ∧
      1 ∈ ([0, a, b, 3, c, d] : List ℕ) ∧ 2 ∈ ([0, a, b, 3, c, d] : List ℕ))
    (k : Fin 3) (hk : triVal a b k = c)
    (hbad : ∀ i₀ i₁ : Fin 3, i₀ < i₁ →
      ¬ (triVal a b i₀ = c ∧ (triVal a b i₁ = c ∨ triVal a b i₁ = d))) :
    IsMinimalInvSeq [0, 2, 0, 1] [0, a, b, 3, c, d] := by
  rcases hbd with ⟨ha, hb, hcd, hd, h1mem, h2mem⟩
  let ρ : List ℕ := [0, 2, 0, 1]; let L : List ℕ := [0, a, b, 3, c, d]
  have hL3 : ∀ i : Fin 3, L[i.1]'(by simp [L]; omega) = triVal a b i := fun i ↦ by
    fin_cases i <;> rfl
  let idx4 : Fin 4 → ℕ := fun i ↦ if i.1 = 0 then k.1 else i.1 + 2
  let f : Fin 4 → Fin L.length := fun i ↦
    ⟨idx4 i, by have := k.2; have := i.2; dsimp [idx4]; simp [L]; split_ifs <;> omega⟩
  have hf : StrictMono f := fun x y hxy ↦ by
    rw [Fin.lt_def] at hxy ⊢; have := k.2; dsimp [f, idx4]; split_ifs <;> omega
  have hLi : ∀ i : Fin 4, (ρ[i.1] = 0 ∧ L[(f i).1] = c) ∨
      (ρ[i.1] = 2 ∧ L[(f i).1] = 3) ∨ (ρ[i.1] = 1 ∧ L[(f i).1] = d) := fun i ↦ by
    fin_cases i <;> [exact Or.inl ⟨rfl, (hL3 k).trans hk⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩);
      exact Or.inl ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl⟩)]
  have hocc : ∀ i j : Fin 4, ρ[i.1] < ρ[j.1] ↔ L[(f i).1] < L[(f j).1] := fun i j ↦ by
    rcases hLi i with ⟨r1, l1⟩ | ⟨r1, l1⟩ | ⟨r1, l1⟩ <;>
      rcases hLi j with ⟨r2, l2⟩ | ⟨r2, l2⟩ | ⟨r2, l2⟩ <;>
      rw [r1, r2, l1, l2] <;> constructor <;> intro <;> omega
  have hinv : IsInvSeq L := (isInvSeq_def L).mpr fun i hi ↦ by
    simp only [L, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L] <;> omega
  have hcp : IsCayleyPerm L := (isCayleyPerm_def L).mpr fun x hx v hv ↦ by
    have hx3 : x ≤ 3 := by simp [L] at hx; omega
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> simp [L, h1mem, h2mem]
  have hLle : ∀ i : Fin 6, L[i.1]'(by simp [L]) ≤ 3 := fun i ↦ by
    fin_cases i <;> simp [L] <;> omega
  refine hmin6 L ⟨hinv, hcp, hasPat_of_fn f hf hocc⟩ rfl ?_ ?_
  · exact not_pat5_of_six rfl rfl rfl hLle (by simp) (by simp) rfl (Or.inl rfl)
      fun i₀ i₁ hij ⟨h1, h2⟩ ↦ hbad i₀ i₁ hij ⟨(hL3 i₀).symm.trans h1, by
        rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact Or.inl ((hL3 i₁).symm.trans h); simp at h]⟩
  · exact not_pat5_of_six rfl rfl rfl hLle (by simp) (by simp) rfl (Or.inr rfl)
      fun i₀ i₁ hij ⟨h1, h2⟩ ↦ hbad i₀ i₁ hij ⟨(hL3 i₀).symm.trans h1, by
        rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> [simp at h; exact Or.inr ((hL3 i₁).symm.trans h)]⟩

/-- The `[0, 2, 0, 1]`-minimal inversion sequences are `[0, 0, 2, 0, 1]`, `[0, 1, 2, 0, 1]`,
`[0, 0, 1, 3, 1, 2]`, `[0, 1, 0, 3, 1, 2]`, and `[0, 1, 1, 3, 0, 2]`. -/
theorem minimalInvSeq_0201_iff {σ : List ℕ} :
    IsMinimalInvSeq [0, 2, 0, 1] σ ↔
      σ ∈ ({[0, 0, 2, 0, 1], [0, 1, 2, 0, 1], [0, 0, 1, 3, 1, 2],
        [0, 1, 0, 3, 1, 2], [0, 1, 1, 3, 0, 2]} : Finset (List ℕ)) := by
  let ρ : List ℕ := [0, 2, 0, 1]
  have hρ_ne : ρ ≠ [] := by decide
  have hρ_cp : IsCayleyPerm ρ := by decide
  have hmdd : mdd ρ = 1 := by decide
  have hsat1 : (⟨ρ.length - 1 - 2, by decide⟩ : Fin ρ.length) ∈ satPositions ρ := by
    rw [mem_satPositions_iff, hmdd]; simp [ρ]
  have hge5 : ∀ s ∈ IPSet ρ, 5 ≤ s.length := fun s hs ↦ by
    obtain ⟨s₀, hs₀, hs₀s⟩ := exists_minimal_of_containsPattern hs.1 hs.2.2
    have hbd := (corol_length hρ_ne hρ_cp hs₀).1; have := length_le_of_containsPattern hs₀s
    simp only [ρ, hmdd, List.length_cons, List.length_nil] at hbd; omega
  have hsuff : ∀ {τ : List ℕ} (hτ : IsMinimalInvSeq ρ τ) (hlen : 5 ≤ τ.length),
      τ[τ.length - 3] = τ.length - 3 ∧ τ[τ.length - 2] < τ[τ.length - 1] ∧
        τ[τ.length - 1] < τ.length - 3 ∧
        ∃ i : Fin τ.length, i.1 < τ.length - 3 ∧ τ[i.1] = τ[τ.length - 2] := by
    intro τ hτ hlen; obtain ⟨r, hr⟩ := (containsPattern_def ρ τ).mp hτ.1.2.2
    have hsat := prop_sat_pattern hρ_ne hρ_cp hτ.1.1 hτ (l := 2) (by decide) hsat1 hr
    have hr1 : (r 1).1 = τ.length - 3 := by simpa [ρ, Nat.sub_sub] using hsat.2.1 2 (by omega)
    have hr2 : (r 2).1 = τ.length - 2 := by simpa [ρ, Nat.sub_sub] using hsat.2.1 1 (by omega)
    have hr3 : (r 3).1 = τ.length - 1 := by simpa [ρ] using hsat.2.1 0 (by omega)
    have htop : τ[τ.length - 3] = τ.length - 3 := by
      have hm := mem_satPositions_iff.mp hsat.2.2
      simpa [(mdd_eq_zero_iff_isInvSeq τ).mpr hτ.1.1, Nat.sub_sub] using hm
    have hr' := (isPatternOccurrence_def ρ τ r).mp hr
    have hlt23 := (hr' 2 3).mp (by decide); have hlt31 := (hr' 3 1).mp (by decide)
    have hr01 : (r 0).1 < (r 1).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide))
    have heq02 := (isPatternOccurrence_eq_iff hr 0 2).mp rfl
    exact ⟨htop, by simpa [hr2, hr3] using hlt23, by simpa [hr3, hr1, htop] using hlt31,
      r 0, by omega, by simpa [hr2] using heq02⟩
  have hmin5 : ∀ τ ∈ IPSet ρ, τ.length = 5 → IsMinimalInvSeq ρ τ := fun τ hτ hlen ↦
    ⟨hτ, fun s hs hsτ ↦ eq_of_containsPattern_of_length_eq hs.2.1 hτ.2.1 hsτ
      (by have := hge5 s hs; have := length_le_of_containsPattern hsτ; omega)⟩
  have hlen5_only : ∀ τ ∈ IPSet ρ, τ.length = 5 →
      τ = [0, 0, 2, 0, 1] ∨ τ = [0, 1, 2, 0, 1] := fun τ hτ hlen ↦ by
    have hs := hsuff (hmin5 τ hτ hlen) (by omega); simp only [hlen, Nat.reduceSub] at hs
    have h0 : τ[0] = 0 := by have := (isInvSeq_def τ).mp hτ.1 0 (by omega); omega
    have h1 : τ[1] ≤ 1 := (isInvSeq_def τ).mp hτ.1 1 (by omega)
    have hlist : τ = [0, τ[1], 2, 0, 1] := List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp [h0, hs.1] <;> omega
    rcases (by omega : τ[1] = 0 ∨ τ[1] = 1) with h | h <;> rw [hlist, h] <;> simp
  have h5_mem : ∀ a ≤ 1, [0, a, 2, 0, 1] ∈ IPSet ρ := fun a ha ↦ by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      exact ⟨by decide, by decide, hasPat_of_fn ![0, 2, 3, 4]
        (fun x y h ↦ by fin_cases x <;> fin_cases y <;> revert h <;> decide)
        (fun x y ↦ by fin_cases x <;> fin_cases y <;> decide)⟩
  have hm1 : IsMinimalInvSeq ρ [0, 0, 2, 0, 1] := hmin5 _ (h5_mem 0 (by omega)) rfl
  have hm2 : IsMinimalInvSeq ρ [0, 1, 2, 0, 1] := hmin5 _ (h5_mem 1 (by omega)) rfl
  have hmin6 : ∀ σ' : List ℕ, σ' ∈ IPSet ρ → σ'.length = 6 →
      ¬ ContainsPattern [0, 0, 2, 0, 1] σ' → ¬ ContainsPattern [0, 1, 2, 0, 1] σ' →
      IsMinimalInvSeq ρ σ' := fun σ' hσ' hlen hnav1 hnav2 ↦ ⟨hσ', fun τ hτ hτσ' ↦ by
    have h1 := hge5 τ hτ; have h2 := length_le_of_containsPattern hτσ'; rw [hlen] at h2
    rcases (by omega : τ.length = 5 ∨ τ.length = 6) with h5 | h6
    · rcases hlen5_only τ hτ h5 with rfl | rfl
      · exact absurd hτσ' hnav1
      · exact absurd hτσ' hnav2
    · exact eq_of_containsPattern_of_length_eq hτ.2.1 hσ'.2.1 hτσ' (by omega)⟩
  constructor
  · intro hmin
    have hbd := corol_length hρ_ne hρ_cp hmin
    simp only [ρ, hmdd, List.length_cons, List.length_nil] at hbd
    rcases (by omega : σ.length = 5 ∨ σ.length = 6) with hlen5 | hlen6
    · rcases hlen5_only σ hmin.1 hlen5 with rfl | rfl <;> simp
    · have hs := hsuff hmin (by omega); simp only [hlen6, Nat.reduceSub] at hs
      have h0 : σ[0] = 0 := by have := (isInvSeq_def σ).mp hmin.1.1 0 (by omega); omega
      have h1 : σ[1] ≤ 1 := by have := (isInvSeq_def σ).mp hmin.1.1 1 (by omega); omega
      have h2 : σ[2] ≤ 2 := by have := (isInvSeq_def σ).mp hmin.1.1 2 (by omega); omega
      have h45 : σ[4] < σ[5] := hs.2.1; have h5 : σ[5] < 3 := hs.2.2.1
      have hlist : σ = [0, σ[1], σ[2], 3, σ[4], σ[5]] :=
        List.ext_getElem (by simp [hlen6]) fun i hi _ ↦ by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact hs.1 | rfl
      have hnav1 : ¬ ContainsPattern [0, 0, 2, 0, 1] [0, σ[1], σ[2], 3, σ[4], σ[5]] := fun hp ↦ by
        have heq := congrArg List.length (hmin.2 [0, 0, 2, 0, 1] hm1.1 (hlist ▸ hp))
        simp [hlen6] at heq
      have hnav2 : ¬ ContainsPattern [0, 1, 2, 0, 1] [0, σ[1], σ[2], 3, σ[4], σ[5]] := fun hp ↦ by
        have heq := congrArg List.length (hmin.2 [0, 1, 2, 0, 1] hm2.1 (hlist ▸ hp))
        simp [hlen6] at heq
      have hc_mem : σ[4] = 0 ∨ σ[4] = σ[1] ∨ σ[4] = σ[2] := by
        obtain ⟨i, hi3, hi_eq⟩ := hs.2.2.2; have : i.1 < 3 := hi3
        rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h <;>
          simp [h, h0] at hi_eq <;> omega
      have hbad : ∀ i₀ i₁ : Fin 3, i₀ < i₁ →
          ¬ (triVal σ[1] σ[2] i₀ = σ[4] ∧
            (triVal σ[1] σ[2] i₁ = σ[4] ∨ triVal σ[1] σ[2] i₁ = σ[5])) := by
        rintro i₀ i₁ hij ⟨h0', h1' | h1'⟩
        · exact hnav1 (minimalInvSeq_0201_has_pat 0 hij h45 h5 h0' h1' (Or.inl rfl))
        · exact hnav2 (minimalInvSeq_0201_has_pat 1 hij h45 h5 h0' h1' (Or.inr rfl))
      have h01 : ¬ (0 = σ[4] ∧ (σ[1] = σ[4] ∨ σ[1] = σ[5])) := hbad 0 1 (by decide)
      have h02 : ¬ (0 = σ[4] ∧ (σ[2] = σ[4] ∨ σ[2] = σ[5])) := hbad 0 2 (by decide)
      have h12 : ¬ (σ[1] = σ[4] ∧ (σ[2] = σ[4] ∨ σ[2] = σ[5])) := hbad 1 2 (by decide)
      rw [hlist]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : σ[4] = 0 ∨ σ[4] = 1) with hc0 | hc1
      · have hvals : σ[1] = 1 ∧ σ[2] = 1 ∧ σ[4] = 0 ∧ σ[5] = 2 := by omega
        simp [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
      · have hd2 : σ[5] = 2 := by omega
        rcases (by omega : σ[1] = 0 ∧ σ[2] = 1 ∨ σ[1] = 1 ∧ σ[2] = 0) with
          ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, hc1, hd2]
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact minimalInvSeq_0201_six_ok hmin6 0 1 1 2 (by decide) 2 rfl (by dsimp [triVal]; decide)
    · exact minimalInvSeq_0201_six_ok hmin6 1 0 1 2 (by decide) 1 rfl (by dsimp [triVal]; decide)
    · exact minimalInvSeq_0201_six_ok hmin6 1 1 0 2 (by decide) 0 rfl (by dsimp [triVal]; decide)

/-! ### Factorial Lower Bound and Finite Basis Theorem (Section 3, lines 294–303) -/

/-- For any pattern `ρ` and any `α : InvSeq (mdd ρ)`, the concatenation `α ++ ρ` is a
`ρ`-minimal inversion sequence. -/
theorem isMinimalInvSeq_append_of_invSeq_mdd {ρ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) (α : InvSeq (mdd ρ)) :
    IsMinimalInvSeq ρ (α.1 ++ ρ) := by
  have hinv : IsInvSeq (α.1 ++ ρ) := by
    rw [← mdd_eq_zero_iff_isInvSeq, mdd_append, (mdd_eq_zero_iff_isInvSeq α.1).mpr α.2.2,
      α.2.1, Nat.sub_self, max_self]
  have hmdd_le : mdd ρ ≤ seqMax ρ := by
    obtain ⟨p, hp⟩ := satPositions_nonempty hρ_ne
    have := mem_satPositions_iff.mp hp; have := le_seqMax_of_mem (List.getElem_mem p.2); omega
  have hcp : IsCayleyPerm (α.1 ++ ρ) := by
    rw [isCayleyPerm_def]; intro x hx v hv; rw [List.mem_append] at hx ⊢
    rcases hx with hxα | hxρ
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxα
      have hi_lt : α.1[i] < mdd ρ := by have := (isInvSeq_def α.1).mp α.2.2 i hi; omega
      exact Or.inr ((isCayleyPerm_def ρ).mp hρ (seqMax ρ) (seqMax_mem_of_ne_nil hρ_ne) v
        (lt_of_lt_of_le hv (le_trans (le_of_lt hi_lt) hmdd_le)))
    · exact Or.inr ((isCayleyPerm_def ρ).mp hρ x hxρ v hv)
  have hρ_app : ContainsPattern ρ (α.1 ++ ρ) :=
    hasPat_of_fn (fun i : Fin ρ.length ↦ ⟨α.1.length + i.1, by simp⟩)
      (fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) _))
      (fun i j ↦ by simp [List.getElem_append_right])
  refine ⟨⟨hinv, hcp, hρ_app⟩, fun τ hτ hτα ↦ ?_⟩
  obtain ⟨τ₀, hτ₀_min, hτ₀τ⟩ := exists_minimal_of_containsPattern hτ.1 hτ.2.2
  have hlb := (corol_length hρ_ne hρ hτ₀_min).1
  have := length_le_of_containsPattern hτ₀τ; have := length_le_of_containsPattern hτα
  have : (α.1 ++ ρ).length = mdd ρ + ρ.length := by simp [α.2.1]
  exact eq_of_containsPattern_of_length_eq hτ.2.1 hcp hτα (by omega)

/-- Every `α : InvSeq (mdd ρ)` yields a `ρ`-minimal inversion sequence `α ++ ρ`, so the number
of `ρ`-minimal `α ++ ρ` is at least `mdd(ρ)!`. -/
theorem card_minimalInvSeq_append_ge_factorial {ρ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) [DecidablePred fun α : InvSeq (mdd ρ) ↦ IsMinimalInvSeq ρ (α.1 ++ ρ)] :
    Nat.factorial (mdd ρ) ≤
      (Finset.univ.filter fun α : InvSeq (mdd ρ) ↦ IsMinimalInvSeq ρ (α.1 ++ ρ)).card := by
  have hfilt : (Finset.univ.filter fun α : InvSeq (mdd ρ) ↦ IsMinimalInvSeq ρ (α.1 ++ ρ)) =
      Finset.univ := by ext α; simp [isMinimalInvSeq_append_of_invSeq_mdd hρ_ne hρ α]
  rw [hfilt, Finset.card_univ, card_invSeq]

/-- There are at least `mdd(ρ)!` `ρ`-minimal inversion sequences of length `|ρ| + mdd(ρ)`. -/
theorem card_minimalInvSeq_fixedLength_ge_factorial {ρ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) [Fintype {σ : InvSeq (ρ.length + mdd ρ) // IsMinimalInvSeq ρ σ.1}] :
    Nat.factorial (mdd ρ) ≤
      Fintype.card {σ : InvSeq (ρ.length + mdd ρ) // IsMinimalInvSeq ρ σ.1} := by
  let f : InvSeq (mdd ρ) → {σ : InvSeq (ρ.length + mdd ρ) // IsMinimalInvSeq ρ σ.1} := fun α ↦
    have hmin := isMinimalInvSeq_append_of_invSeq_mdd hρ_ne hρ α
    ⟨⟨α.1 ++ ρ, by simp [α.2.1, Nat.add_comm], hmin.1.1⟩, hmin⟩
  simpa [card_invSeq] using Fintype.card_le_of_injective f fun α β hab ↦
    Subtype.ext (List.append_cancel_right (congrArg (fun x ↦ x.1.1) hab))

/-- The set of all `ρ`-minimal inversion sequences is finite. -/
theorem finite_isMinimalInvSeq {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) :
    {σ : List ℕ | IsMinimalInvSeq ρ σ}.Finite := by
  have hsub : {σ : List ℕ | IsMinimalInvSeq ρ σ} ⊆
      ⋃ n ∈ Finset.Icc (ρ.length + mdd ρ) (3 * ρ.length - 2),
        (fun τ : InvSeq n ↦ τ.1) '' Set.univ := fun σ hσ ↦ by
    have hbd := corol_length hρ_ne hρ hσ
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_image, Set.mem_univ, true_and, exists_prop]
    exact ⟨σ.length, ⟨hbd.1, hbd.2.2⟩, ⟨σ, rfl, hσ.1.1⟩, rfl⟩
  exact Set.Finite.subset (Finset.finite_toSet _ |>.biUnion fun _ _ ↦ Set.finite_univ.image _) hsub

/-- The total number of `ρ`-minimal inversion sequences is at least `mdd(ρ)!`. -/
theorem card_minimalInvSeq_ge_factorial {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) :
    Nat.factorial (mdd ρ) ≤ {σ : List ℕ | IsMinimalInvSeq ρ σ}.ncard := by
  let f : InvSeq (mdd ρ) → List ℕ := fun α ↦ α.1 ++ ρ
  have hncard := Set.ncard_le_ncard (show (f '' Set.univ) ⊆ {σ : List ℕ | IsMinimalInvSeq ρ σ}
    from by rintro _ ⟨α, _, rfl⟩; exact isMinimalInvSeq_append_of_invSeq_mdd hρ_ne hρ α)
    (finite_isMinimalInvSeq hρ_ne hρ)
  rw [Set.ncard_image_of_injective _ (fun α β h ↦ Subtype.ext (List.append_cancel_right h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, card_invSeq] at hncard
  exact hncard

/-- Finite inversion-sequence basis theorem: for every finite set of patterns `P ⊆ P \ {[]}`,
there exists a finite set `Q ⊆ I ∩ P` such that `I(P) = I(Q)`. -/
theorem exists_finite_invSeq_basis (P : Finset (List ℕ))
    (hP : ∀ ρ ∈ P, IsCayleyPerm ρ ∧ ρ ≠ []) :
    ∃ Q : Finset (List ℕ), (∀ τ ∈ Q, IsInvSeq τ ∧ IsCayleyPerm τ) ∧
      (∀ σ : List ℕ, IsInvSeq σ → (AvoidsSet ↑P σ ↔ AvoidsSet ↑Q σ)) := by
  classical
  let Q : Finset (List ℕ) := P.attach.biUnion fun ρ ↦
    (finite_isMinimalInvSeq (hP ρ.1 ρ.2).2 (hP ρ.1 ρ.2).1).toFinset
  refine ⟨Q, fun τ hτ ↦ ?_, fun σ hσ ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp hτ with ⟨⟨ρ, hρP⟩, _, hτ_mem⟩
    rw [Set.Finite.mem_toFinset] at hτ_mem; exact ⟨hτ_mem.1.1, hτ_mem.1.2.1⟩
  · simp only [avoidsSet_def, Finset.mem_coe, Q, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun hav τ ⟨ρ, hρP, hτ_in⟩ ↦ ?_, fun hav ρ hρP ↦ ?_⟩
    · exact (avoidsSet_def _ _).mp ((avoidsPattern_iff_avoidsSet_minimal hσ).mp
        (hav ρ hρP)) τ hτ_in
    · rw [avoidsPattern_iff_avoidsSet_minimal hσ, avoidsSet_def]
      exact fun τ hτ_min ↦ hav τ ⟨ρ, hρP, hτ_min⟩

end Papers.arxiv_2602_12130
