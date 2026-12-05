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

import Mathlib.Tactic.FinCases

/-!
# Wilf-Equivalence and Minimal Restricted Growth Functions

This module formalizes the Wilf-equivalence definition and the restricted growth function (RGF)
part of Section 7 (, lines 834–850) of Benjamin Testart,
*On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`), using standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsWilfEquiv`, `isWilfEquiv_def`, `isWilfEquiv_refl`, `isWilfEquiv_symm`,
  `isWilfEquiv_trans`: Wilf-equivalence of patterns for inversion sequences.
- `recValues`, `IsRGF`, `IsRGF.isInvSeq`, `IsRGF.isCayleyPerm`, `isRGF_red`, `IsMinimalRGF`,
  `missingRecCount`, `isMinimalRGF_length_ge`, `isMinimalRGF_unique_occurrence`,
  `isMinimalRGF_of_length_eq`, `isMinimalRGF_iff_record_insertion_of_length_eq`,
  `isMinimalRGF_nonocc_record_of_length_eq`: restricted growth functions (`REC(σ)` and RGFs) and
  minimal RGFs.
- `minimalRGF_00132_len7`, `minimalRGF_length_errata`: counterexample showing that the length
  `|ρ| + m` and record-insertion characterization claimed in Section 7 fail at length 5
  (`ρ = [0, 0, 1, 3, 2]` has minimal RGF `[0, 1, 0, 2, 1, 3, 2]` of length `7 > 6`).

## Source correspondence

- `main.tex` (Section 7, , lines 834–850):
  - Line 834: `IsWilfEquiv`, `isWilfEquiv_def`, `isWilfEquiv_refl`, `isWilfEquiv_symm`,
    `isWilfEquiv_trans`.
  - Lines 841–850: `recValues`, `IsRGF`, `IsMinimalRGF`, `missingRecCount`,
    `isMinimalRGF_length_ge`, `isMinimalRGF_unique_occurrence`, `isMinimalRGF_of_length_eq`,
    `isMinimalRGF_iff_record_insertion_of_length_eq`, `isMinimalRGF_nonocc_record_of_length_eq`,
    `minimalRGF_00132_len7`, `minimalRGF_length_errata`.

## Formalization Notes

- **Lines 845–850 (length and record-insertion claim for minimal RGFs)**: The compiled text
  claims that for every pattern `ρ`, all `ρ`-minimal RGFs have length `|ρ| + m` where
  `m = |[0, max ρ] \ REC(ρ)|`, obtained by inserting one occurrence of each missing record value.
  The length lower bound `|ρ| + m ≤ |σ|` and unique-occurrence property hold, but the length
  equality fails for `ρ = [0, 0, 1, 3, 2]` (`m = 1`, `|ρ| + m = 6`), which admits the
  `ρ`-minimal RGF `[0, 1, 0, 2, 1, 3, 2]` of length `7` (`minimalRGF_length_errata`).
-/

public section

namespace Papers.arxiv_2602_12130

/-! ### Wilf-Equivalence for Inversion Sequences -/

/-- Two patterns `ρ` and `ρ'` are *Wilf-equivalent* for inversion sequences if for every `n`,
the number of `ρ`-avoiding inversion sequences of length `n` equals the number of `ρ'`-avoiding
inversion sequences of length `n`. -/
def IsWilfEquiv (ρ ρ' : List ℕ) : Prop :=
  ∀ n : ℕ,
    Fintype.card {σ : InvSeq n // AvoidsPattern ρ σ.1} =
      Fintype.card {σ : InvSeq n // AvoidsPattern ρ' σ.1}

/-- Definitional unfolding of `IsWilfEquiv`. -/
theorem isWilfEquiv_def (ρ ρ' : List ℕ) :
    IsWilfEquiv ρ ρ' ↔
      ∀ n : ℕ,
        Fintype.card {σ : InvSeq n // AvoidsPattern ρ σ.1} =
          Fintype.card {σ : InvSeq n // AvoidsPattern ρ' σ.1} :=
  Iff.rfl

/-- Wilf-equivalence is reflexive. -/
theorem isWilfEquiv_refl (ρ : List ℕ) : IsWilfEquiv ρ ρ :=
  fun _ ↦ rfl

/-- Wilf-equivalence is symmetric. -/
theorem isWilfEquiv_symm {ρ ρ' : List ℕ} (h : IsWilfEquiv ρ ρ') : IsWilfEquiv ρ' ρ :=
  fun n ↦ (h n).symm

/-- Wilf-equivalence is transitive. -/
theorem isWilfEquiv_trans {ρ₁ ρ₂ ρ₃ : List ℕ} (h₁ : IsWilfEquiv ρ₁ ρ₂)
    (h₂ : IsWilfEquiv ρ₂ ρ₃) : IsWilfEquiv ρ₁ ρ₃ :=
  fun n ↦ (h₁ n).trans (h₂ n)

/-! ### Restricted Growth Functions (Section 7, lines 841–850) -/

/-- The set `REC(σ)` of record values (strict left-to-right maxima) of `σ`. -/
@[expose] def recValues (σ : List ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin σ.length ↦
    ∀ j : Fin i.1, σ[j.1]'(lt_trans j.2 i.2) < σ[i.1]).image
    fun i ↦ σ[i.1]

/-- Definitional unfolding of `recValues`. -/
theorem recValues_def (σ : List ℕ) :
    recValues σ =
      (Finset.univ.filter fun i : Fin σ.length ↦
        ∀ j : Fin i.1, σ[j.1]'(lt_trans j.2 i.2) < σ[i.1]).image
        fun i ↦ σ[i.1] :=
  rfl

@[simp] theorem recValues_nil : recValues [] = ∅ := by
  simp [recValues]

@[simp] theorem mem_recValues_iff {σ : List ℕ} {v : ℕ} :
    v ∈ recValues σ ↔
      ∃ (i : ℕ) (hi : i < σ.length),
        σ[i] = v ∧ ∀ (j : ℕ) (hj : j < i), σ[j]'(lt_trans hj hi) < σ[i] := by
  simp only [recValues, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨i.1, i.2, heq, fun j hj ↦ hi ⟨j, hj⟩⟩,
    fun ⟨i, hi, heq, hr⟩ ↦ ⟨⟨i, hi⟩, fun j ↦ hr j.1 j.2, heq⟩⟩

theorem le_seqMax_of_mem_recValues {σ : List ℕ} {v : ℕ} (hv : v ∈ recValues σ) :
    v ≤ seqMax σ := by
  rcases mem_recValues_iff.mp hv with ⟨i, hi, rfl, _⟩
  exact le_seqMax_of_mem (List.getElem_mem hi)

private lemma recPos_unique {σ : List ℕ} {i₁ i₂ : ℕ} (h₁ : i₁ < σ.length) (h₂ : i₂ < σ.length)
    (heq : σ[i₁] = σ[i₂])
    (hr₁ : ∀ (j : ℕ) (hj : j < i₁), σ[j]'(lt_trans hj h₁) < σ[i₁])
    (hr₂ : ∀ (j : ℕ) (hj : j < i₂), σ[j]'(lt_trans hj h₂) < σ[i₂]) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := hr₂ i₁ hlt; omega
  · rfl
  · have := hr₁ i₂ hgt; omega

private lemma recPos_lt_of_lt {σ : List ℕ} {i₁ i₂ : ℕ} (h₁ : i₁ < σ.length) (h₂ : i₂ < σ.length)
    (hlt : σ[i₁] < σ[i₂])
    (hr₁ : ∀ (j : ℕ) (hj : j < i₁), σ[j]'(lt_trans hj h₁) < σ[i₁]) : i₁ < i₂ := by
  by_contra hge
  rw [Nat.not_lt] at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact lt_irrefl _ hlt
  · have := hr₁ i₂ hgt; omega

/-- A sequence `σ` is a *restricted growth function* (RGF) if it is an inversion sequence whose
record values cover `{0, ..., seqMax σ}` (or `σ = []`). -/
def IsRGF (σ : List ℕ) : Prop :=
  IsInvSeq σ ∧ (σ = [] ∨ Finset.range (seqMax σ + 1) = recValues σ)

/-- Definitional unfolding of `IsRGF`. -/
theorem isRGF_def (σ : List ℕ) :
    IsRGF σ ↔ IsInvSeq σ ∧ (σ = [] ∨ Finset.range (seqMax σ + 1) = recValues σ) :=
  Iff.rfl

@[simp] theorem isRGF_nil : IsRGF [] :=
  ⟨isInvSeq_nil, Or.inl rfl⟩

/-- Every restricted growth function is an inversion sequence. -/
theorem IsRGF.isInvSeq {σ : List ℕ} (h : IsRGF σ) : IsInvSeq σ :=
  h.1

/-- Every restricted growth function is a Cayley permutation. -/
theorem IsRGF.isCayleyPerm {σ : List ℕ} (h : IsRGF σ) : IsCayleyPerm σ := by
  rcases h.2 with rfl | hrec
  · exact isCayleyPerm_nil
  · rw [isCayleyPerm_def]
    intro x hx v hv
    have hv_mem : v ∈ Finset.range (seqMax σ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hv) (le_seqMax_of_mem hx)))
    rw [hrec, mem_recValues_iff] at hv_mem
    rcases hv_mem with ⟨i, hi, rfl, _⟩
    exact List.getElem_mem hi

/-- A sequence is an RGF if and only if it is empty or every value in `[0, seqMax σ]` occurs as
a record value. -/
theorem isRGF_iff_range_subset_recValues {σ : List ℕ} :
    IsRGF σ ↔ σ = [] ∨ Finset.range (seqMax σ + 1) ⊆ recValues σ := by
  constructor
  · rintro ⟨_, rfl | hrec⟩
    · exact Or.inl rfl
    · exact Or.inr (by rw [hrec])
  · rintro (rfl | hsub)
    · exact isRGF_nil
    · have hrec_eq : Finset.range (seqMax σ + 1) = recValues σ :=
        Finset.Subset.antisymm hsub fun v hv ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (le_seqMax_of_mem_recValues hv))
      refine ⟨(isInvSeq_def σ).mpr fun i hi ↦ ?_, Or.inr hrec_eq⟩
      classical
      have hpos : ∀ u : ℕ, u ≤ σ[i] →
          ∃ (p : ℕ) (hp : p < σ.length),
            σ[p] = u ∧ ∀ (j : ℕ) (hj : j < p), σ[j]'(lt_trans hj hp) < σ[p] := fun u hu ↦
        mem_recValues_iff.mp (hsub (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_trans hu (le_seqMax_of_mem (List.getElem_mem hi))))))
      have hle_pos : ∀ u : ℕ, (hu : u ≤ σ[i]) → u ≤ (hpos u hu).choose := fun u hu ↦ by
        induction u with
        | zero => exact Nat.zero_le _
        | succ u ih =>
          have hu' : u ≤ σ[i] := Nat.le_of_succ_le hu
          let p1 := (hpos u hu').choose
          have hp1 : p1 < σ.length := (hpos u hu').choose_spec.choose
          have hval1 : σ[p1] = u := (hpos u hu').choose_spec.choose_spec.1
          have hrec1 := (hpos u hu').choose_spec.choose_spec.2
          let p2 := (hpos (u + 1) hu).choose
          have hp2 : p2 < σ.length := (hpos (u + 1) hu).choose_spec.choose
          have hval2 : σ[p2] = u + 1 := (hpos (u + 1) hu).choose_spec.choose_spec.1
          have hlt := recPos_lt_of_lt hp1 hp2 (by omega) hrec1
          have ih' := ih hu'
          change u ≤ p1 at ih'
          change u + 1 ≤ p2
          omega
      let pv := (hpos σ[i] le_rfl).choose
      have hpv : pv < σ.length := (hpos σ[i] le_rfl).choose_spec.choose
      have hvalv : σ[pv] = σ[i] := (hpos σ[i] le_rfl).choose_spec.choose_spec.1
      have hrecv := (hpos σ[i] le_rfl).choose_spec.choose_spec.2
      have hpv_le : pv ≤ i := by
        by_contra hgt
        rw [Nat.not_le] at hgt
        have hbad : σ[i] < σ[pv] := hrecv i hgt
        rw [hvalv] at hbad
        exact lt_irrefl _ hbad
      exact le_trans (hle_pos σ[i] le_rfl) hpv_le

/-- Computable Boolean decision procedure for `IsRGF`. -/
@[expose] def isRGFBool (σ : List ℕ) : Bool :=
  σ.isEmpty ||
    (List.range (seqMax σ + 1)).all fun v ↦
      (List.range σ.length).any fun i ↦
        decide ((σ[i]?).getD 0 = v) && (List.range i).all fun j ↦
          decide ((σ[j]?).getD 0 < (σ[i]?).getD 0)

theorem isRGFBool_eq_true_iff (σ : List ℕ) : isRGFBool σ = true ↔ IsRGF σ := by
  rw [isRGF_iff_range_subset_recValues, isRGFBool, Bool.or_eq_true, List.isEmpty_iff]
  refine or_congr Iff.rfl ?_
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [Finset.subset_iff]
  constructor
  · intro h v hv
    rw [Finset.mem_range] at hv
    obtain ⟨i, hi, hiv, hrec⟩ := h v hv
    refine mem_recValues_iff.mpr ⟨i, hi, ?_, fun j hj ↦ ?_⟩
    · simpa [hi] using hiv
    · have hjσ : j < σ.length := lt_trans hj hi
      simpa [hi, hjσ] using hrec j hj
  · intro h v hv
    obtain ⟨i, hi, hiv, hrec⟩ := mem_recValues_iff.mp (h (Finset.mem_range.mpr hv))
    refine ⟨i, hi, ?_, fun j hj ↦ ?_⟩
    · simpa [hi] using hiv
    · have hjσ : j < σ.length := lt_trans hj hi
      simpa [hi, hjσ] using hrec j hj

instance instDecidableIsRGF (σ : List ℕ) : Decidable (IsRGF σ) :=
  decidable_of_iff (isRGFBool σ = true) (isRGFBool_eq_true_iff σ)

/-- The reduction `red(σ)` of a restricted growth function `σ` is a restricted growth
function. -/
theorem isRGF_red {σ : List ℕ} (hσ : IsRGF σ) : IsRGF (red σ) := by
  by_cases hnil : σ = []
  · subst hnil; simp [red_def]
  rw [isRGF_iff_range_subset_recValues]
  right
  intro v hv
  rw [Finset.mem_range, Nat.lt_succ_iff] at hv
  have hne_red : red σ ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [length_red, List.length_nil, List.length_eq_zero_iff] at hlen
    exact hnil hlen
  have hv_mem : v ∈ red σ :=
    (isCayleyPerm_iff_mem_iff_le_seqMax hne_red).mp (isCayleyPerm_red σ) v |>.mpr hv
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv_mem
  have hkσ : k < σ.length := by simpa using hk
  have hσk_mem : σ[k] ∈ recValues σ := by
    have hmem : σ[k] ∈ Finset.range (seqMax σ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_seqMax_of_mem (List.getElem_mem hkσ)))
    rcases hσ.2 with h0 | hrec
    · exact absurd h0 hnil
    · rwa [← hrec]
  rcases mem_recValues_iff.mp hσk_mem with ⟨i, hi, hik, hrec⟩
  have hi_red : i < (red σ).length := by simpa using hi
  have hred_eq : (red σ)[i]'hi_red = (red σ)[k]'hk := by
    have h1 := red_lt_red_iff σ hi hkσ
    have h2 := red_lt_red_iff σ hkσ hi
    omega
  refine mem_recValues_iff.mpr ⟨i, hi_red, hred_eq.trans hkv, fun j hj ↦ ?_⟩
  exact (red_lt_red_iff σ (lt_trans hj hi) hi).mpr (hrec j hj)

/-- `σ` is a `ρ`-minimal RGF if `σ` is a minimal element of the RGFs containing `ρ` under pattern
containment. -/
def IsMinimalRGF (ρ σ : List ℕ) : Prop :=
  IsRGF σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ ∧
    ∀ τ, IsRGF τ → ContainsPattern ρ τ → ContainsPattern τ σ → τ = σ

/-- Definitional unfolding of `IsMinimalRGF`. -/
theorem isMinimalRGF_def (ρ σ : List ℕ) :
    IsMinimalRGF ρ σ ↔
      IsRGF σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ ∧
        ∀ τ, IsRGF τ → ContainsPattern ρ τ → ContainsPattern τ σ → τ = σ :=
  Iff.rfl

private lemma containsPattern_red_self' (σ : List ℕ) : ContainsPattern (red σ) σ :=
  (containsPattern_red_iff (red σ) σ).mp (containsPattern_refl (red σ))

/-- A restricted growth function `σ` containing `ρ` is `ρ`-minimal if and only if no strictly
shorter RGF `τ` satisfies `ρ ⪯ τ ⪯ σ`. -/
theorem isMinimalRGF_iff_minimal_length {ρ σ : List ℕ} (hσ : IsRGF σ) :
    IsMinimalRGF ρ σ ↔
      ContainsPattern ρ σ ∧
        ¬ ∃ τ : List ℕ,
          IsRGF τ ∧ τ.length < σ.length ∧ ContainsPattern ρ τ ∧ ContainsPattern τ σ := by
  constructor
  · rintro ⟨_, _, hρσ, hmin⟩
    refine ⟨hρσ, ?_⟩
    rintro ⟨τ, hτ, hlen, hρτ, hτσ⟩
    have hlen' : τ.length = σ.length := congrArg List.length (hmin τ hτ hρτ hτσ)
    omega
  · rintro ⟨hρσ, hno⟩
    refine ⟨hσ, hσ.isCayleyPerm, hρσ, fun τ hτ hρτ hτσ ↦ ?_⟩
    have hle := length_le_of_containsPattern hτσ
    rcases eq_or_lt_of_le hle with hlen | hlt
    · exact eq_of_containsPattern_of_length_eq hτ.isCayleyPerm hσ.isCayleyPerm hτσ hlen
    · exact absurd ⟨τ, hτ, hlt, hρτ, hτσ⟩ hno

/-- The number `m = |[0, max(ρ)] \ REC(ρ)|` of values of `ρ` that do not appear as a record. -/
@[expose] def missingRecCount (ρ : List ℕ) : ℕ :=
  (Finset.range (seqMax ρ + 1) \ recValues ρ).card

/-- Definitional unfolding of `missingRecCount`. -/
theorem missingRecCount_def (ρ : List ℕ) :
    missingRecCount ρ = (Finset.range (seqMax ρ + 1) \ recValues ρ).card :=
  rfl

private lemma pick_index_for_val {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (v : ℕ) (hv : v ≤ seqMax ρ) :
    ∃ i : Fin ρ.length, ρ[i.1] = v := by
  have hv_mem : v ∈ ρ := (isCayleyPerm_iff_mem_iff_le_seqMax hρ_ne).mp hρ v |>.mpr hv
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv_mem
  exact ⟨⟨i, hi⟩, hiv⟩

private lemma missingRec_emb_data {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hσ : IsRGF σ) {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r) :
    ∃ emb : ↑(Finset.range (seqMax ρ + 1) \ recValues ρ) → Fin σ.length,
      Function.Injective emb ∧
      (∀ v, emb v ∉ Finset.univ.image r) ∧
      (∀ v, (∀ (j : ℕ) (hj : j < (emb v).1), σ[j]'(lt_trans hj (emb v).2) < σ[(emb v).1]) ∧
        ∃ i : Fin ρ.length, ρ[i.1] = v.1 ∧ σ[(emb v).1] = σ[(r i).1]) := by
  classical
  have hσ_ne : σ ≠ [] :=
    List.ne_nil_of_length_pos (lt_of_lt_of_le (List.length_pos_of_ne_nil hρ_ne)
      (length_le_of_containsPattern ((containsPattern_def ρ σ).mpr ⟨r, hr⟩)))
  have hrec_eq : Finset.range (seqMax σ + 1) = recValues σ := by
    rcases hσ.2 with hnil | heq
    · exact absurd hnil hσ_ne
    · exact heq
  let miss := Finset.range (seqMax ρ + 1) \ recValues ρ
  have hpick : ∀ v ∈ miss, ∃ i : Fin ρ.length, ρ[i.1] = v := fun v hv ↦
    pick_index_for_val hρ_ne hρ v
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1))
  have hrec_pos : ∀ v : miss, ∃ p : Fin σ.length,
      p ∉ Finset.univ.image r ∧
      (∀ (j : ℕ) (hj : j < p.1), σ[j]'(lt_trans hj p.2) < σ[p.1]) ∧
      σ[p.1] = σ[(r (hpick v.1 v.2).choose).1] := fun v ↦ by
    let idx := (hpick v.1 v.2).choose
    have hidx : ρ[idx.1] = v.1 := (hpick v.1 v.2).choose_spec
    have hv_nrec : v.1 ∉ recValues ρ := (Finset.mem_sdiff.mp v.2).2
    have hmem_rec : σ[(r idx).1] ∈ recValues σ := by
      rw [← hrec_eq, Finset.mem_range, Nat.lt_succ_iff]
      exact le_seqMax_of_mem (List.getElem_mem _)
    obtain ⟨p, hp, hval, hrec⟩ := mem_recValues_iff.mp hmem_rec
    refine ⟨⟨p, hp⟩, fun himg ↦ ?_, hrec, hval⟩
    rcases Finset.mem_image.mp himg with ⟨i, _, hi_eq⟩
    have hp_eq : p = (r i).1 := congrArg Fin.val hi_eq.symm
    have hval_i : σ[(r i).1] = σ[(r idx).1] := by
      have : σ[p] = σ[(r i).1] := by congr 1
      omega
    have heq_ρ : ρ[i.1] = v.1 := ((isPatternOccurrence_eq_iff hr i idx).mpr hval_i).trans hidx
    have hi_nrec : ¬ ∀ (j : ℕ) (hj : j < i.1), ρ[j]'(lt_trans hj i.2) < ρ[i.1] := fun hok ↦
      hv_nrec (mem_recValues_iff.mpr ⟨i.1, i.2, heq_ρ, hok⟩)
    push Not at hi_nrec
    obtain ⟨j, hj, hle⟩ := hi_nrec
    have hj_lt : (r ⟨j, lt_trans hj i.2⟩).1 < p := by
      rw [hp_eq]; exact r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hj)
    have hσ_le := (isPatternOccurrence_le_iff hr i ⟨j, lt_trans hj i.2⟩).mp hle
    have hσ_lt := hrec (r ⟨j, lt_trans hj i.2⟩).1 hj_lt
    have hσ_eq_p : σ[(r i).1] = σ[p] := by congr 1; exact hp_eq.symm
    omega
  refine ⟨fun v ↦ (hrec_pos v).choose, fun v₁ v₂ heq ↦ ?_,
    fun v ↦ (hrec_pos v).choose_spec.1, fun v ↦ ⟨(hrec_pos v).choose_spec.2.1,
      (hpick v.1 v.2).choose, (hpick v.1 v.2).choose_spec, (hrec_pos v).choose_spec.2.2⟩⟩
  have h1 := (hrec_pos v₁).choose_spec.2.2
  have h2 := (hrec_pos v₂).choose_spec.2.2
  have hval_p : σ[(hrec_pos v₁).choose.1] = σ[(hrec_pos v₂).choose.1] :=
    congrArg (fun p : Fin σ.length ↦ σ[p.1]) heq
  have heq_val : σ[(r (hpick v₁.1 v₁.2).choose).1] = σ[(r (hpick v₂.1 v₂.2).choose).1] := by
    omega
  have heq_ρ := (isPatternOccurrence_eq_iff hr _ _).mpr heq_val
  rw [(hpick v₁.1 v₁.2).choose_spec, (hpick v₂.1 v₂.2).choose_spec] at heq_ρ
  exact Subtype.ext heq_ρ

/-- Any RGF `σ` containing a nonempty pattern `ρ` has length at least
`ρ.length + missingRecCount ρ`. -/
theorem isMinimalRGF_length_ge {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hσ : IsRGF σ) (hpat : ContainsPattern ρ σ) :
    ρ.length + missingRecCount ρ ≤ σ.length := by
  classical
  obtain ⟨r, hr⟩ := (containsPattern_def ρ σ).mp hpat
  obtain ⟨emb, hemb_inj, hnotin, _⟩ := missingRec_emb_data hρ_ne hρ hσ hr
  let extra : Finset (Fin σ.length) := Finset.univ.image emb
  have hdisj : Disjoint (Finset.univ.image r) extra := by
    rw [Finset.disjoint_right]
    intro p hp himg
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact hnotin v himg
  have hcard_union : (Finset.univ.image r ∪ extra).card ≤ σ.length := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.image r ∪ extra)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ r.injective,
    Finset.card_univ, Fintype.card_fin] at hcard_union
  have hextra_card : extra.card = missingRecCount ρ := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]
    rfl
  omega

private lemma getElem_fin_congr {l : List ℕ} {i j : Fin l.length} (h : i = j) :
    l[i.1] = l[j.1] := by
  subst h
  rfl

private lemma eraseIdx_subseq_data (l : List ℕ) {u : ℕ} (hu : u < l.length) :
    ∃ (f : Fin (l.eraseIdx u).length ↪o Fin l.length),
      (∀ k, (l.eraseIdx u)[k.1] = l[(f k).1]) ∧
      (∀ k, (f k).1 ≠ u) ∧
      (∀ i : Fin l.length, i.1 ≠ u → ∃ k, f k = i) := by
  have hlen : (l.eraseIdx u).length = l.length - 1 := List.length_eraseIdx_of_lt hu
  let fn : Fin (l.eraseIdx u).length → Fin l.length := fun k ↦
    ⟨if k.1 < u then k.1 else k.1 + 1, by
      have hk : k.1 < l.length - 1 := hlen ▸ k.2
      split_ifs <;> omega⟩
  have hmono : StrictMono fn := fun a b hab ↦ by
    simp only [fn, Fin.lt_def] at hab ⊢
    split_ifs <;> omega
  refine ⟨OrderEmbedding.ofStrictMono fn hmono, fun k ↦ ?_, fun k ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [OrderEmbedding.coe_ofStrictMono, fn]
    rw [List.getElem_eraseIdx]
    split_ifs <;> rfl
  · simp only [OrderEmbedding.coe_ofStrictMono, fn]
    split_ifs <;> omega
  · by_cases hiu : i.1 < u
    · refine ⟨⟨i.1, by rw [hlen]; omega⟩, Fin.ext ?_⟩
      simp [fn, hiu]
    · refine ⟨⟨i.1 - 1, by rw [hlen]; omega⟩, Fin.ext ?_⟩
      simp only [OrderEmbedding.coe_ofStrictMono, fn]
      split_ifs <;> omega

private lemma isRGF_eraseIdx_of_not_rec {σ : List ℕ} (hσ : IsRGF σ) {u : ℕ} (hu : u < σ.length)
    (hnot : ¬ ∀ (j : ℕ) (hj : j < u), σ[j]'(lt_trans hj hu) < σ[u]) :
    IsRGF (σ.eraseIdx u) := by
  rw [isRGF_iff_range_subset_recValues]
  by_cases hnil : σ.eraseIdx u = []
  · exact Or.inl hnil
  right
  intro v hv
  rw [Finset.mem_range, Nat.lt_succ_iff] at hv
  obtain ⟨f, hf_get, _, hf_surj⟩ := eraseIdx_subseq_data σ hu
  have hle_max : seqMax (σ.eraseIdx u) ≤ seqMax σ := by
    have hmem := seqMax_mem_of_ne_nil hnil
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    rw [← hkeq, hf_get ⟨k, hk⟩]
    exact le_seqMax_of_mem (List.getElem_mem _)
  have hv_mem_σ : v ∈ recValues σ := by
    rcases hσ.2 with h0 | heq
    · subst h0; simp at hu
    · rw [← heq, Finset.mem_range, Nat.lt_succ_iff]
      exact le_trans hv hle_max
  obtain ⟨p, hp, rfl, hprec⟩ := mem_recValues_iff.mp hv_mem_σ
  have hpu : p ≠ u := fun hpu ↦ by subst hpu; exact hnot hprec
  obtain ⟨p', hp'⟩ := hf_surj ⟨p, hp⟩ hpu
  have hget_p' : (σ.eraseIdx u)[p'.1] = σ[p] := by
    rw [hf_get p']; congr 1; exact congrArg Fin.val hp'
  refine mem_recValues_iff.mpr ⟨p'.1, p'.2, hget_p', fun j hj ↦ ?_⟩
  rw [hf_get ⟨j, lt_trans hj p'.2⟩, hget_p']
  have hlt_f : (f ⟨j, lt_trans hj p'.2⟩).1 < (f p').1 :=
    Fin.lt_def.mp (f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hj))
  have hfp' : (f p').1 = p := congrArg Fin.val hp'
  rw [hfp'] at hlt_f
  exact hprec _ hlt_f

private lemma isRGF_red_eraseIdx_of_unique {σ : List ℕ} (hσ : IsRGF σ) {u : Fin σ.length}
    (huniq : ∀ i : Fin σ.length, σ[i.1] = σ[u.1] → i = u) :
    IsRGF (red (σ.eraseIdx u.1)) := by
  let σ' := σ.eraseIdx u.1
  rw [isRGF_iff_range_subset_recValues]
  by_cases hσ'_nil : σ' = []
  · exact Or.inl (by change red σ' = []; rw [hσ'_nil]; simp [red_def])
  right
  intro v hv
  rw [Finset.mem_range, Nat.lt_succ_iff] at hv
  obtain ⟨f, hf_get, hf_ne, hf_surj⟩ := eraseIdx_subseq_data σ u.2
  have hτ_ne : red σ' ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [length_red, List.length_nil, List.length_eq_zero_iff] at hlen
    exact hσ'_nil hlen
  have hv_mem : v ∈ red σ' :=
    (isCayleyPerm_iff_mem_iff_le_seqMax hτ_ne).mp (isCayleyPerm_red σ') v |>.mpr hv
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv_mem
  have hkσ' : k < σ'.length := by simpa using hk
  have hz_mem_σ : σ'[k] ∈ σ := by rw [hf_get ⟨k, hkσ'⟩]; exact List.getElem_mem _
  have hσ_ne : σ ≠ [] := List.ne_nil_of_mem hz_mem_σ
  have hz_rec : σ'[k] ∈ recValues σ := by
    rcases hσ.2 with h0 | heq
    · exact absurd h0 hσ_ne
    · rw [← heq, Finset.mem_range, Nat.lt_succ_iff]; exact le_seqMax_of_mem hz_mem_σ
  obtain ⟨p, hp, hp_val, hprec⟩ := mem_recValues_iff.mp hz_rec
  have hpu : p ≠ u.1 := fun hpu ↦ by
    have hpu_eq : σ[p] = σ[u.1] := by congr 1
    have hfk_eq : σ[(f ⟨k, hkσ'⟩).1] = σ[u.1] := by
      rw [← hf_get ⟨k, hkσ'⟩, ← hp_val, hpu_eq]
    exact hf_ne ⟨k, hkσ'⟩ (congrArg Fin.val (huniq (f ⟨k, hkσ'⟩) hfk_eq))
  obtain ⟨p', hp'⟩ := hf_surj ⟨p, hp⟩ hpu
  have hp'_τ : p'.1 < (red σ').length := by rw [length_red]; exact p'.2
  have hred_eq : (red σ')[p'.1]'hp'_τ = (red σ')[k]'hk := by
    have hp'_val : σ'[p'.1] = σ'[k] := by
      rw [hf_get p', getElem_fin_congr hp']; exact hp_val
    have h1 := red_lt_red_iff σ' p'.2 hkσ'
    have h2 := red_lt_red_iff σ' hkσ' p'.2
    rw [hp'_val] at h1 h2
    exact Nat.le_antisymm (Nat.not_lt.mp fun h ↦ lt_irrefl _ (h2.mp h))
      (Nat.not_lt.mp fun h ↦ lt_irrefl _ (h1.mp h))
  refine mem_recValues_iff.mpr ⟨p'.1, hp'_τ, hred_eq.trans hkv, fun j hj ↦ ?_⟩
  have hjσ' : j < σ'.length := lt_trans hj p'.2
  have hlt_f : (f ⟨j, hjσ'⟩).1 < p := by
    have hlt := Fin.lt_def.mp
      (f.lt_iff_lt.mpr (Fin.lt_def.mpr hj : (⟨j, hjσ'⟩ : Fin σ'.length) < p'))
    rwa [hp'] at hlt
  have hlt_σ' : σ'[j]'hjσ' < σ'[p'.1]'p'.2 := by
    rw [hf_get ⟨j, hjσ'⟩, hf_get p', getElem_fin_congr hp']
    exact hprec _ hlt_f
  exact (red_lt_red_iff σ' hjσ' p'.2).mpr hlt_σ'

private lemma orderEmbedding_eq_of_range_eq {m n : ℕ} {r₁ r₂ : Fin m ↪o Fin n}
    (h : Finset.univ.image r₁ = Finset.univ.image r₂) : r₁ = r₂ := by
  ext i
  have hcard : ∀ (r : Fin m ↪o Fin n) (i : Fin m),
      ((Finset.univ.image r).filter (· < r i)).card = i.1 := fun r i ↦ by
    have hset : (Finset.univ.image r).filter (· < r i) =
        (Finset.univ.filter (· < i)).image r := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨k, hkx⟩, hk⟩ ↦ ⟨k, by rw [← hkx] at hk; exact r.lt_iff_lt.mp hk, hkx⟩,
        fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hkx⟩, by rw [← hkx]; exact r.lt_iff_lt.mpr hk⟩⟩
    rw [hset, Finset.card_image_of_injective _ r.injective]
    have hfilt : (Finset.univ.filter (· < i) : Finset (Fin m)) = Finset.Iio i := by
      ext k; simp
    rw [hfilt, Fin.card_Iio]
  have h1 : r₁ i ∈ Finset.univ.image r₂ := by
    rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
  have hc1 := hcard r₁ i
  have hc2 := hcard r₂ j
  rw [h, ← hj] at hc1
  have hij : i = j := Fin.ext (by omega)
  subst hij
  exact congrArg Fin.val hj.symm

private lemma pattern_getElem_eq_of_hits_all {ρ σ : List ℕ} (hρ : IsCayleyPerm ρ)
    (hσ_cp : IsCayleyPerm σ) {r : Fin ρ.length ↪o Fin σ.length}
    (hr : IsPatternOccurrence ρ σ r)
    (hhits : ∀ w ∈ σ, ∃ i : Fin ρ.length, σ[(r i).1] = w) (i : Fin ρ.length) :
    σ[(r i).1] = ρ[i.1] := by
  let L := List.ofFn fun j : Fin ρ.length ↦ σ[(r j).1]
  have hL_cp : IsCayleyPerm L := (isCayleyPerm_def L).mpr fun x hx v hv ↦ by
    have hxσ : x ∈ σ := by rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; exact List.getElem_mem _
    obtain ⟨j, hj⟩ := hhits v ((isCayleyPerm_def σ).mp hσ_cp x hxσ v hv)
    exact List.mem_ofFn.mpr ⟨j, hj⟩
  let embL : Fin ρ.length ↪o Fin L.length := (Fin.castOrderIso (by simp [L])).toOrderEmbedding
  have hpat : ContainsPattern ρ L :=
    (containsPattern_def ρ L).mpr ⟨embL, (isPatternOccurrence_def ρ L embL).mpr fun a b ↦ by
      have ha : (embL a).1 = a.1 := rfl
      have hb : (embL b).1 = b.1 := rfl
      have hLa : L[(embL a).1] = σ[(r a).1] := by simp [L, ha]
      have hLb : L[(embL b).1] = σ[(r b).1] := by simp [L, hb]
      rw [hLa, hLb]
      exact (isPatternOccurrence_def ρ σ r).mp hr a b⟩
  have heq := eq_of_containsPattern_of_length_eq hρ hL_cp hpat (by simp [L])
  simpa [L] using (congrArg (fun l : List ℕ ↦ l[i.1]?) heq).symm

/-- Every `ρ`-minimal RGF contains a unique occurrence of `ρ`. -/
theorem isMinimalRGF_unique_occurrence {ρ σ : List ℕ} (hρ : IsCayleyPerm ρ)
    (hmin : IsMinimalRGF ρ σ) :
    ∃! r : Fin ρ.length ↪o Fin σ.length, IsPatternOccurrence ρ σ r := by
  classical
  obtain ⟨hσ, hσ_cp, hρσ, hmin_prop⟩ := hmin
  obtain ⟨r₀, hr₀⟩ := (containsPattern_def ρ σ).mp hρσ
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  have hdel_absurd : ∀ (u' : Fin σ.length) (rKeep : Fin ρ.length ↪o Fin σ.length),
      IsPatternOccurrence ρ σ rKeep → u' ∉ Finset.univ.image rKeep →
      IsRGF (red (σ.eraseIdx u'.1)) → False := fun u' rKeep hrKeep hnotin hrgf_del ↦ by
    obtain ⟨f, hf_get, _, hf_surj⟩ := eraseIdx_subseq_data σ u'.2
    have hne_u' : ∀ i : Fin ρ.length, (rKeep i).1 ≠ u'.1 := fun i heq ↦
      hnotin (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Fin.ext heq⟩)
    let r' : Fin ρ.length → Fin (σ.eraseIdx u'.1).length := fun i ↦
      (hf_surj (rKeep i) (hne_u' i)).choose
    have hr'_eq : ∀ i, f (r' i) = rKeep i := fun i ↦ (hf_surj (rKeep i) (hne_u' i)).choose_spec
    have hr'_mono : StrictMono r' := fun a b hab ↦
      f.lt_iff_lt.mp (by rw [hr'_eq a, hr'_eq b]; exact rKeep.lt_iff_lt.mpr hab)
    have hocc_del : ContainsPattern ρ (σ.eraseIdx u'.1) :=
      (containsPattern_def ρ _).mpr ⟨OrderEmbedding.ofStrictMono r' hr'_mono,
        (isPatternOccurrence_def ρ _ _).mpr fun i j ↦ by
          change ρ[i.1] < ρ[j.1] ↔ (σ.eraseIdx u'.1)[(r' i).1] < (σ.eraseIdx u'.1)[(r' j).1]
          rw [hf_get (r' i), hf_get (r' j),
            getElem_fin_congr (hr'_eq i), getElem_fin_congr (hr'_eq j)]
          exact (isPatternOccurrence_def ρ σ rKeep).mp hrKeep i j⟩
    have hdel_σ : ContainsPattern (σ.eraseIdx u'.1) σ :=
      (containsPattern_def _ σ).mpr ⟨f, (isPatternOccurrence_def _ σ f).mpr fun i j ↦ by
        rw [hf_get i, hf_get j]⟩
    have heq := hmin_prop (red (σ.eraseIdx u'.1)) hrgf_del
      ((containsPattern_red_iff ρ _).mpr hocc_del)
      (containsPattern_trans (containsPattern_red_self' _) hdel_σ)
    have hlen := congrArg List.length heq
    rw [length_red, List.length_eraseIdx_of_lt u'.2] at hlen
    have := u'.2
    omega
  have h_hits_all : ∀ {r' : Fin ρ.length ↪o Fin σ.length}, IsPatternOccurrence ρ σ r' →
      ∀ w ∈ σ, ∃ i : Fin ρ.length, σ[(r' i).1] = w := fun {r'} hr' w hw ↦ by
    by_contra hmiss
    push Not at hmiss
    obtain ⟨p, hp, hpw⟩ := List.mem_iff_getElem.mp hw
    let u : Fin σ.length := ⟨p, hp⟩
    have hu_notin : u ∉ Finset.univ.image r' := fun himg ↦ by
      rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
      exact hmiss i (by rw [← hpw]; exact getElem_fin_congr hi)
    by_cases hu_rec : ∀ (j : ℕ) (hj : j < u.1), σ[j]'(lt_trans hj u.2) < σ[u.1]
    · by_cases hex_other : ∃ u' : Fin σ.length, u' ≠ u ∧ σ[u'.1] = σ[u.1]
      · obtain ⟨u', hu'_ne, hu'_eq⟩ := hex_other
        have hu'_notin : u' ∉ Finset.univ.image r' := fun himg ↦ by
          rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
          exact hmiss i (by rw [← hpw, ← hu'_eq]; exact getElem_fin_congr hi)
        have hu'_nrec : ¬ ∀ (j : ℕ) (hj : j < u'.1), σ[j]'(lt_trans hj u'.2) < σ[u'.1] :=
          fun hrec' ↦ hu'_ne (Fin.ext (recPos_unique u'.2 u.2 hu'_eq hrec' hu_rec))
        exact hdel_absurd u' r' hr' hu'_notin
          (isRGF_red (isRGF_eraseIdx_of_not_rec hσ u'.2 hu'_nrec))
      · push Not at hex_other
        exact hdel_absurd u r' hr' hu_notin
          (isRGF_red_eraseIdx_of_unique hσ fun i hi ↦ by
            by_contra hne; exact hex_other i hne hi)
    · exact hdel_absurd u r' hr' hu_notin (isRGF_red (isRGF_eraseIdx_of_not_rec hσ u.2 hu_rec))
  have hget_eq : ∀ {r' : Fin ρ.length ↪o Fin σ.length}, IsPatternOccurrence ρ σ r' →
      ∀ i : Fin ρ.length, σ[(r' i).1] = ρ[i.1] := fun {r'} hr' ↦
    pattern_getElem_eq_of_hits_all hρ hσ_cp hr' (h_hits_all hr')
  by_contra hne
  have hne_img : Finset.univ.image r ≠ Finset.univ.image r₀ := fun heq ↦
    hne (orderEmbedding_eq_of_range_eq heq)
  have hcard_eq : (Finset.univ.image r).card = (Finset.univ.image r₀).card := by
    rw [Finset.card_image_of_injective _ r.injective,
      Finset.card_image_of_injective _ r₀.injective]
  have hex_diff : ∃ u ∈ Finset.univ.image r, u ∉ Finset.univ.image r₀ := by
    by_contra hsub; push Not at hsub
    exact hne_img (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
  obtain ⟨u, hu_r, hu_nr0⟩ := hex_diff
  let v := σ[u.1]
  by_cases hu_rec : ∀ (j : ℕ) (hj : j < u.1), σ[j]'(lt_trans hj u.2) < σ[u.1]
  · have hcard_filter : ∀ (r' : Fin ρ.length ↪o Fin σ.length),
        IsPatternOccurrence ρ σ r' →
        ((Finset.univ.image r').filter fun p : Fin σ.length ↦ σ[p.1] = v).card =
          (Finset.univ.filter fun j : Fin ρ.length ↦ ρ[j.1] = v).card := fun r' hr' ↦ by
      have hset : (Finset.univ.image r').filter (fun p : Fin σ.length ↦ σ[p.1] = v) =
          (Finset.univ.filter fun j : Fin ρ.length ↦ ρ[j.1] = v).image r' := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨j, hjp⟩, hp⟩ ↦ ⟨j, by rwa [← hget_eq hr' j, getElem_fin_congr hjp], hjp⟩,
          fun ⟨j, hj, hjp⟩ ↦ ⟨⟨j, hjp⟩, by rw [← getElem_fin_congr hjp, hget_eq hr' j]; exact hj⟩⟩
      rw [hset, Finset.card_image_of_injective _ r'.injective]
    have hcard1 := hcard_filter r hr
    have hcard0 := hcard_filter r₀ hr₀
    have hex_u' : ∃ u' ∈ (Finset.univ.image r₀).filter (fun p : Fin σ.length ↦ σ[p.1] = v),
        u' ∉ (Finset.univ.image r).filter (fun p : Fin σ.length ↦ σ[p.1] = v) := by
      by_contra hsub; push Not at hsub
      have hmem_u : u ∈ (Finset.univ.image r).filter (fun p : Fin σ.length ↦ σ[p.1] = v) :=
        Finset.mem_filter.mpr ⟨hu_r, rfl⟩
      have hssub : (Finset.univ.image r₀).filter (fun p : Fin σ.length ↦ σ[p.1] = v) ⊂
          (Finset.univ.image r).filter (fun p : Fin σ.length ↦ σ[p.1] = v) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
          rw [← heq, Finset.mem_filter] at hmem_u; exact hu_nr0 hmem_u.1⟩
      have hlt := Finset.card_lt_card hssub
      omega
    obtain ⟨u', hu'0, hu'nr⟩ := hex_u'
    rw [Finset.mem_filter] at hu'0 hu'nr
    have hu'_notin : u' ∉ Finset.univ.image r := fun hmem ↦ hu'nr ⟨hmem, hu'0.2⟩
    have hu'_ne : u' ≠ u := fun heq ↦ by subst heq; exact hu_nr0 hu'0.1
    have hu'_nrec : ¬ ∀ (j : ℕ) (hj : j < u'.1), σ[j]'(lt_trans hj u'.2) < σ[u'.1] :=
      fun hrec' ↦ hu'_ne (Fin.ext (recPos_unique u'.2 u.2 hu'0.2 hrec' hu_rec))
    exact hdel_absurd u' r hr hu'_notin (isRGF_red (isRGF_eraseIdx_of_not_rec hσ u'.2 hu'_nrec))
  · exact hdel_absurd u r₀ hr₀ hu_nr0 (isRGF_red (isRGF_eraseIdx_of_not_rec hσ u.2 hu_rec))

/-- Any RGF `σ` containing a nonempty pattern `ρ` of minimum possible length
`ρ.length + missingRecCount ρ` is `ρ`-minimal. -/
theorem isMinimalRGF_of_length_eq {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hσ : IsRGF σ) (hpat : ContainsPattern ρ σ)
    (hlen : σ.length = ρ.length + missingRecCount ρ) :
    IsMinimalRGF ρ σ := by
  rw [isMinimalRGF_iff_minimal_length hσ]
  refine ⟨hpat, ?_⟩
  rintro ⟨τ, hτ, hτ_lt, hρτ, _⟩
  have hge := isMinimalRGF_length_ge hρ_ne hρ hτ hρτ
  omega

/-- Conditional characterization of `ρ`-minimal RGFs of length `ρ.length + missingRecCount ρ`. -/
theorem isMinimalRGF_iff_record_insertion_of_length_eq {ρ σ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) :
    (IsMinimalRGF ρ σ ∧ σ.length = ρ.length + missingRecCount ρ) ↔
      IsRGF σ ∧ ContainsPattern ρ σ ∧ σ.length = ρ.length + missingRecCount ρ :=
  ⟨fun ⟨hmin, hlen⟩ ↦ ⟨hmin.1, hmin.2.2.1, hlen⟩,
   fun ⟨hσ, hpat, hlen⟩ ↦ ⟨isMinimalRGF_of_length_eq hρ_ne hρ hσ hpat hlen, hlen⟩⟩

/-- When a `ρ`-minimal RGF `σ` has length `ρ.length + missingRecCount ρ`, every non-occurrence
index is a record position of `σ` whose value maps bijectively onto
`Finset.range (seqMax ρ + 1) \ recValues ρ`, and the occurrence indices reproduce `ρ` verbatim. -/
theorem isMinimalRGF_nonocc_record_of_length_eq {ρ σ : List ℕ} (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) (hσ : IsRGF σ)
    (hlen : σ.length = ρ.length + missingRecCount ρ)
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r) :
    (∀ i : Fin ρ.length, σ[(r i).1] = ρ[i.1]) ∧
      (∀ u : Fin σ.length, u ∉ Finset.univ.image r →
        (∀ (j : ℕ) (hj : j < u.1), σ[j]'(lt_trans hj u.2) < σ[u.1]) ∧
          σ[u.1] ∈ Finset.range (seqMax ρ + 1) \ recValues ρ) := by
  classical
  obtain ⟨emb, hemb_inj, hnotin, hspec⟩ := missingRec_emb_data hρ_ne hρ hσ hr
  let extra : Finset (Fin σ.length) := Finset.univ.image emb
  have hextra_sub : extra ⊆ Finset.univ \ Finset.univ.image r := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotin v⟩
  have hcomp_card : (Finset.univ \ Finset.univ.image r).card = missingRecCount ρ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin, hlen]
    omega
  have hextra_card : extra.card = missingRecCount ρ := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]; rfl
  have hextra_eq : extra = Finset.univ \ Finset.univ.image r :=
    Finset.eq_of_subset_of_card_le hextra_sub (by rw [hcomp_card, hextra_card])
  have h_hits_all : ∀ w ∈ σ, ∃ i : Fin ρ.length, σ[(r i).1] = w := fun w hw ↦ by
    obtain ⟨p, hp, hpw⟩ := List.mem_iff_getElem.mp hw
    by_cases himg : (⟨p, hp⟩ : Fin σ.length) ∈ Finset.univ.image r
    · rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
      exact ⟨i, by rw [← hpw]; exact getElem_fin_congr hi⟩
    · have hp_mem : (⟨p, hp⟩ : Fin σ.length) ∈ extra := by
        rw [hextra_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, himg⟩
      rcases Finset.mem_image.mp hp_mem with ⟨v, _, hv_eq⟩
      obtain ⟨_, i, _, heqi⟩ := hspec v
      exact ⟨i, by rw [← hpw, getElem_fin_congr hv_eq.symm, heqi]⟩
  have hget_eq : ∀ i : Fin ρ.length, σ[(r i).1] = ρ[i.1] :=
    pattern_getElem_eq_of_hits_all hρ hσ.isCayleyPerm hr h_hits_all
  refine ⟨hget_eq, fun u hu ↦ ?_⟩
  have hu_extra : u ∈ extra := by
    rw [hextra_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
  rcases Finset.mem_image.mp hu_extra with ⟨v, _, rfl⟩
  obtain ⟨hrec, i, hiv, heqi⟩ := hspec v
  refine ⟨hrec, ?_⟩
  change σ[(emb v).1] ∈ Finset.range (seqMax ρ + 1) \ recValues ρ
  rw [heqi, hget_eq i, hiv]
  exact v.2

private lemma exists_eraseIdx_of_subseq_length_add_one {σ τ : List ℕ}
    (hτ_cp : IsCayleyPerm τ) (hτσ : ContainsPattern τ σ) (hlen : τ.length + 1 = σ.length) :
    ∃ u : Fin σ.length, τ = red (σ.eraseIdx u.1) := by
  obtain ⟨r, hr_red⟩ := (containsPattern_iff_exists_subseq_red hτ_cp).mp hτσ
  have hne : (Finset.univ \ Finset.univ.image r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ r.injective,
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_sdiff] at hu
  have himg : Finset.univ.image r = Finset.univ.erase u := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
      ?_
    · rintro rfl; exact hu.2 hx
    · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
      omega
  obtain ⟨f, hf_get, hf_ne, _⟩ := eraseIdx_subseq_data σ u.2
  have hlen_del : (σ.eraseIdx u.1).length = τ.length := by
    rw [List.length_eraseIdx_of_lt u.2]; omega
  let f' : Fin τ.length ↪o Fin σ.length :=
    OrderEmbedding.ofStrictMono (fun i ↦ f ⟨i.1, by omega⟩) fun a b hab ↦
      f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
  have himg_f : Finset.univ.image f' = Finset.univ.erase u := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hf_ne _ (congrArg Fin.val heq), Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ f'.injective, Finset.card_univ, Fintype.card_fin]
      omega
  have hr_eq : r = f' := orderEmbedding_eq_of_range_eq (himg.trans himg_f.symm)
  refine ⟨u, hr_red.trans (congrArg red ?_)⟩
  refine List.ext_getElem (by simp [hlen_del]) fun k hk1 hk2 ↦ ?_
  simp only [List.getElem_ofFn]
  have hk_τ : k < τ.length := by simpa using hk1
  have hrf : (r ⟨k, hk_τ⟩).1 = (f ⟨k, hk2⟩).1 := by
    have := congrArg (fun g : Fin τ.length ↪o Fin σ.length ↦ (g ⟨k, hk_τ⟩).1) hr_eq
    exact this
  rw [hf_get ⟨k, hk2⟩]
  exact congrArg (fun n ↦ σ.getD n 0) hrf |>.symm |> fun _ ↦ by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (r ⟨k, hk_τ⟩).2, ← List.getElem?_eq_getElem (f ⟨k, hk2⟩).2]
    exact congrArg (fun n ↦ σ[n]?) hrf

/-- Counterexample to the universal minimal-RGF length and record-insertion claims:
`ρ = [0, 0, 1, 3, 2]` has `missingRecCount ρ = 1`, yet `σ = [0, 1, 0, 2, 1, 3, 2]` is a
`ρ`-minimal RGF of length `7 > 6 = |ρ| + 1`. -/
theorem minimalRGF_00132_len7 :
    IsCayleyPerm [0, 0, 1, 3, 2] ∧
      IsMinimalRGF [0, 0, 1, 3, 2] [0, 1, 0, 2, 1, 3, 2] ∧
      missingRecCount [0, 0, 1, 3, 2] = 1 := by
  let ρ : List ℕ := [0, 0, 1, 3, 2]
  let σ : List ℕ := [0, 1, 0, 2, 1, 3, 2]
  have hρ_cp : IsCayleyPerm ρ := by decide
  have hσ_rgf : IsRGF σ := by decide
  have hρσ : ContainsPattern ρ σ := by decide
  have hm : missingRecCount ρ = 1 := by decide
  refine ⟨hρ_cp, (isMinimalRGF_iff_minimal_length hσ_rgf).mpr ⟨hρσ, ?_⟩, hm⟩
  rintro ⟨τ, hτ_rgf, hτ_lt, hρτ, hτσ⟩
  have hge := isMinimalRGF_length_ge (by decide : ρ ≠ []) hρ_cp hτ_rgf hρτ
  have hlenτ : τ.length + 1 = σ.length := by
    change 5 + missingRecCount ρ ≤ τ.length at hge
    change τ.length < 7 at hτ_lt
    have hσlen : σ.length = 7 := rfl
    omega
  obtain ⟨u, hu⟩ := exists_eraseIdx_of_subseq_length_add_one hτ_rgf.isCayleyPerm hτσ hlenτ
  rw [hu] at hτ_rgf hρτ
  fin_cases u <;> dsimp only at hτ_rgf hρτ
  · have hred : red (σ.eraseIdx 0) = [1, 0, 2, 1, 3, 2] := by decide
    rw [hred] at hτ_rgf
    exact (by decide : ¬ IsRGF [1, 0, 2, 1, 3, 2]) hτ_rgf
  · have hred : red (σ.eraseIdx 1) = [0, 0, 2, 1, 3, 2] := by decide
    rw [hred] at hτ_rgf
    exact (by decide : ¬ IsRGF [0, 0, 2, 1, 3, 2]) hτ_rgf
  · have hred : red (σ.eraseIdx 2) = [0, 1, 2, 1, 3, 2] := by decide
    rw [hred] at hρτ
    exact (by decide : ¬ ContainsPattern ρ [0, 1, 2, 1, 3, 2]) hρτ
  · have hred : red (σ.eraseIdx 3) = [0, 1, 0, 1, 3, 2] := by decide
    rw [hred] at hτ_rgf
    exact (by decide : ¬ IsRGF [0, 1, 0, 1, 3, 2]) hτ_rgf
  · have hred : red (σ.eraseIdx 4) = [0, 1, 0, 2, 3, 2] := by decide
    rw [hred] at hρτ
    exact (by decide : ¬ ContainsPattern ρ [0, 1, 0, 2, 3, 2]) hρτ
  · have hred : red (σ.eraseIdx 5) = [0, 1, 0, 2, 1, 2] := by decide
    rw [hred] at hρτ
    exact (by decide : ¬ ContainsPattern ρ [0, 1, 0, 2, 1, 2]) hρτ
  · have hred : red (σ.eraseIdx 6) = [0, 1, 0, 2, 1, 3] := by decide
    rw [hred] at hρτ
    exact (by decide : ¬ ContainsPattern ρ [0, 1, 0, 2, 1, 3]) hρτ

/-- Explicit refutation of the universal minimal-RGF length claim: for `ρ = [0, 0, 1, 3, 2]`,
`σ = [0, 1, 0, 2, 1, 3, 2]` is `ρ`-minimal yet has length `7`, strictly exceeding
`ρ.length + missingRecCount ρ = 6`. -/
theorem minimalRGF_length_errata :
    ∃ ρ σ : List ℕ,
      ρ ≠ [] ∧ IsCayleyPerm ρ ∧ IsMinimalRGF ρ σ ∧
        ρ.length + missingRecCount ρ < σ.length ∧
        ¬ (∀ τ : List ℕ, IsMinimalRGF ρ τ → τ.length = ρ.length + missingRecCount ρ) := by
  refine ⟨[0, 0, 1, 3, 2], [0, 1, 0, 2, 1, 3, 2], by decide, minimalRGF_00132_len7.1,
    minimalRGF_00132_len7.2.1, ?_, fun h ↦ ?_⟩
  · rw [minimalRGF_00132_len7.2.2]; decide
  · have heq := h [0, 1, 0, 2, 1, 3, 2] minimalRGF_00132_len7.2.1
    rw [minimalRGF_00132_len7.2.2] at heq
    simp at heq

end Papers.arxiv_2602_12130
