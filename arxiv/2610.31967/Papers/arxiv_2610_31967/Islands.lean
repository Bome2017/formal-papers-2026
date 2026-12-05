module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.CappedBridged
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find

/-!
# Word Domain, Islands, and the Word Flip Operator `Φ`

This module formalizes the definitions and structural island properties from Section 7.1
(*Islands*, lines 6193–6344) of Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`):

- The word domain `InWordDomain p q Ω` (`W(p, q)`, lines 6195–6200): all finite words when `{p, q}`
  has no dual tripartition, and all finite words allowing coflips otherwise.
- Islands (`IsIsland`, `flipIsland`, `revIsland`, lines 6225–6255), covering of every tight
  `{p, q}`-affix sequence by an island (`exists_island_covering`), and span uniqueness of
  intersecting islands (`IsIsland.eq_span_of_intersect`).
- The Word Flip operator `wordFlip p q Ω` (`Φ(Ω)`, lines 1335–1345 and 6207–6209), together with
  its length preservation, reversal equivariance (`wordFlip_reverse`), and exact action on tight
  `{p, q}`-affix sequences, capped-bridged gaps, and outside positions.

## Main declarations

- `Papers.arxiv_2610_31967.InWordDomain`: domain `W(p, q)` (`L6195–6200`).
- `Papers.arxiv_2610_31967.IslandElem`, `Papers.arxiv_2610_31967.IsIsland`,
  `Papers.arxiv_2610_31967.flipIsland`: islands inside `Ω` and their elementwise flips
  (`L6225–6283`).
- `Papers.arxiv_2610_31967.exists_island_covering`: every tight `{p, q}`-affix sequence is
  contained in some island (`L6243–6255`).
- `Papers.arxiv_2610_31967.IsIsland.eq_span_of_intersect`: two islands intersect iff they share
  the same span `[bI, eI)`.
- `Papers.arxiv_2610_31967.wordFlip`: the Word Flip map `Φ` (`L6207–6209`).

## Source correspondence

- Section 7 preamble (`L6195–6209`) -> `Papers.arxiv_2610_31967.InWordDomain`,
  `Papers.arxiv_2610_31967.wordFlip`
- Section 7.1 (`L6225–6344`) -> `Papers.arxiv_2610_31967.IsIsland`,
  `Papers.arxiv_2610_31967.flipIsland`, `Papers.arxiv_2610_31967.exists_island_covering`

## Formalization Notes

None in this module (well-definedness of `wordFlip` on `W(p, q)` uses
`IsBridge.bridgeFlipGap_eq_of_beta_eq` from `OverlappingBridges.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section WordDomain

variable {A : Type*}

/-- Membership in the Word Flip domain `W(p, q)` (`L6195–6200`): vacuous when `{p, q}` has no dual
tripartition, and `AllowsCoflips p q Ω` when `{p, q}` has a dual tripartition. -/
def InWordDomain (p q Ω : List A) : Prop :=
  HasDualTripartition p q → AllowsCoflips p q Ω

lemma inWordDomain_def (p q Ω : List A) :
    InWordDomain p q Ω = (HasDualTripartition p q → AllowsCoflips p q Ω) := rfl

lemma inWordDomain_of_not_hasDualTripartition {p q Ω : List A}
    (hno : ¬ HasDualTripartition p q) : InWordDomain p q Ω :=
  fun hd ↦ (hno hd).elim

lemma inWordDomain_of_allowsCoflips {p q Ω : List A} (h : AllowsCoflips p q Ω) :
    InWordDomain p q Ω :=
  fun _ ↦ h

lemma InWordDomain.allowsCoflips {p q Ω : List A} (hc : IsCompatible p q)
    (h : InWordDomain p q Ω) : AllowsCoflips p q Ω := by
  by_cases hd : HasDualTripartition p q
  · exact h hd
  · exact allowsCoflips_of_not_hasDualTripartition hc hd Ω

lemma InWordDomain.allowsTightCoflips {p q Ω : List A} (hc : IsCompatible p q)
    (h : InWordDomain p q Ω) : AllowsTightCoflips p q Ω :=
  (h.allowsCoflips hc).allowsTightCoflips

lemma InWordDomain.symm {p q Ω : List A} (h : InWordDomain p q Ω) : InWordDomain q p Ω :=
  fun hd ↦ fun isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ h₁ h₂ ↦ by
    have hco := h hd.symm isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂
      ⟨h₁.1.symm, h₁.2⟩ ⟨h₂.1.symm, h₂.2⟩
    have hsym : ∀ ip S, flipAffixSeq q p ip S = flipAffixSeq p q ip S := by
      intro ip S; cases ip <;> simp [flipPreSeq_symm, flipSufSeq_symm]
    simpa [affixSeqsCoflip_def, hsym] using hco

lemma inWordDomain_reverse_iff {p q Ω : List A} (hpq : p.length = q.length) :
    InWordDomain p.reverse q.reverse Ω.reverse ↔ InWordDomain p q Ω := by
  rw [inWordDomain_def, inWordDomain_def, hasDualTripartition_reverse_iff hpq,
    allowsCoflips_reverse_iff]

end WordDomain

section Islands

variable {A : Type*}

/-- A positioned `{p, q}`-affix sequence entry `(isPre, S, b, e)` in an island. -/
abbrev IslandElem (A : Type*) := Bool × List (List A) × ℕ × ℕ

/-- Flips each affix sequence in an island while keeping its ambient coordinates `(b, e)`
(`Φ(I)`, `L6281–6283`). -/
noncomputable def flipIsland (p q : List A) (I : List (IslandElem A)) : List (IslandElem A) :=
  I.map fun item ↦ (item.1, flipAffixSeq p q item.1 item.2.1, item.2.2.1, item.2.2.2)

lemma flipIsland_def (p q : List A) (I : List (IslandElem A)) :
    flipIsland p q I =
      I.map fun item ↦ (item.1, flipAffixSeq p q item.1 item.2.1, item.2.2.1, item.2.2.2) := rfl

/-- Reverses the order and entries of an island with respect to an ambient length `L`. -/
def revIsland (L : ℕ) (I : List (IslandElem A)) : List (IslandElem A) :=
  I.reverse.map fun item ↦ (!item.1, revWordSeq item.2.1, L - item.2.2.2, L - item.2.2.1)

lemma revIsland_def (L : ℕ) (I : List (IslandElem A)) :
    revIsland L I =
      I.reverse.map fun item ↦ (!item.1, revWordSeq item.2.1, L - item.2.2.2, L - item.2.2.1) :=
  rfl

@[simp] lemma length_flipIsland (p q : List A) (I : List (IslandElem A)) :
    (flipIsland p q I).length = I.length := List.length_map _

@[simp] lemma length_revIsland (L : ℕ) (I : List (IslandElem A)) :
    (revIsland L I).length = I.length := by simp [revIsland]

/-- `I = [Y_1, ..., Y_m]` (`m ≥ 2`) is an island inside `Ω` spanning `[bI, eI)` (`L6225–6232`):
every entry is a tight `{p, q}`-affix sequence inside `Ω`, `Y_1` is a capped `{p, q}`-prefix
sequence starting at `bI`, `Y_m` is a capped `{p, q}`-suffix sequence ending at `eI`, and each
`Y_i` overlaps `Y_{i+1}`. -/
def IsIsland (p q Ω : List A) (I : List (IslandElem A)) (bI eI : ℕ) : Prop :=
  2 ≤ I.length ∧
  (∀ item ∈ I, IsTightAffixSeqAt p q Ω item.1 item.2.1 item.2.2.1 item.2.2.2) ∧
  (∃ Z e₁, I[0]? = some (true, Z, bI, e₁) ∧ IsCappedPreSeq p q Ω Z bI e₁) ∧
  (∃ Y bₘ, I[I.length - 1]? = some (false, Y, bₘ, eI) ∧ IsCappedSufSeq p q Ω Y bₘ eI) ∧
  ∀ (i : ℕ) (hi : i + 1 < I.length),
    SliceOverlap (I[i].2.2.1) (I[i].2.2.2) (I[i + 1].2.2.1) (I[i + 1].2.2.2)

lemma isIsland_def (p q Ω : List A) (I : List (IslandElem A)) (bI eI : ℕ) :
    IsIsland p q Ω I bI eI =
      (2 ≤ I.length ∧
        (∀ item ∈ I, IsTightAffixSeqAt p q Ω item.1 item.2.1 item.2.2.1 item.2.2.2) ∧
        (∃ Z e₁, I[0]? = some (true, Z, bI, e₁) ∧ IsCappedPreSeq p q Ω Z bI e₁) ∧
        (∃ Y bₘ, I[I.length - 1]? = some (false, Y, bₘ, eI) ∧ IsCappedSufSeq p q Ω Y bₘ eI) ∧
        ∀ (i : ℕ) (hi : i + 1 < I.length),
          SliceOverlap (I[i].2.2.1) (I[i].2.2.2) (I[i + 1].2.2.1) (I[i + 1].2.2.2)) := rfl

private lemma overlap_chain_mono {C : List (IslandElem A)}
    (hov : ∀ (i : ℕ) (hi : i + 1 < C.length),
      SliceOverlap (C[i].2.2.1) (C[i].2.2.2) (C[i + 1].2.2.1) (C[i + 1].2.2.2))
    {i j : ℕ} (hij : i ≤ j) (hj : j < C.length) :
    C[i].2.2.1 ≤ C[j].2.2.1 ∧ C[i].2.2.2 ≤ C[j].2.2.2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    obtain ⟨hb, he⟩ := ih (Nat.le_add_right i d) (by omega)
    have hstep := hov (i + d) hj
    rw [sliceOverlap_iff] at hstep
    exact ⟨hb.trans hstep.1, he.trans hstep.2.2⟩

private lemma affixSeqAt_len_ge_p {p q Ω : List A} {isPre : Bool} {S : List (List A)} {b e : ℕ}
    (h : IsAffixSeqAt p q Ω isPre S b e) : p.length ≤ e - b ∧ b < e := by
  have hpq := h.1.length_eq
  cases isPre
  · have hS := (isAffixSeq_false _ _ _).mp h.1
    have h0 := hS.pos_length
    have hy0_len := (hS.head_inPair h0).length_eq hpq
    have hp_pos := List.length_pos_of_ne_nil hS.p_ne_nil
    have hfl : p.length ≤ S.flatten.length := by
      rcases S with _ | ⟨y0, ys⟩
      · simp at h0
      · simp at hy0_len ⊢; omega
    have hlen := h.2.length_eq
    exact ⟨by omega, by omega⟩
  · have hS := (isAffixSeq_true _ _ _).mp h.1
    have hlast : S.length - 1 < S.length := Nat.sub_lt hS.pos_length Nat.zero_lt_one
    have hzl_len := (hS.last_inPair hS.pos_length).length_eq hpq
    have hp_pos := List.length_pos_of_ne_nil hS.p_ne_nil
    have hsl_l := isSliceAt_affixElem h.2 hlast
    have hlen_l := hsl_l.length_eq
    have he_le := affixElemEnd_le h.2 (S.length - 1)
    have hb_le := le_affixElemStart b S (S.length - 1)
    exact ⟨by omega, by omega⟩

lemma IsIsland.first_start {p q Ω : List A} {I : List (IslandElem A)} {bI eI : ℕ}
    (h : IsIsland p q Ω I bI eI) :
    (I[0]'(by have := h.1; omega)).2.2.1 = bI := by
  rcases h.2.2.1 with ⟨Z, e₁, h0, _⟩
  rw [List.getElem?_eq_getElem (by have := h.1; omega), Option.some.injEq] at h0
  rw [h0]

lemma IsIsland.last_end {p q Ω : List A} {I : List (IslandElem A)} {bI eI : ℕ}
    (h : IsIsland p q Ω I bI eI) :
    (I[I.length - 1]'(by have := h.1; omega)).2.2.2 = eI := by
  rcases h.2.2.2.1 with ⟨Y, bₘ, hl, _⟩
  rw [List.getElem?_eq_getElem (by have := h.1; omega), Option.some.injEq] at hl
  rw [hl]

lemma IsIsland.mem_subinterval {p q Ω : List A} {I : List (IslandElem A)} {bI eI : ℕ}
    (h : IsIsland p q Ω I bI eI) {item : IslandElem A} (hmem : item ∈ I) :
    bI ≤ item.2.2.1 ∧ item.2.2.2 ≤ eI := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
  have h1 := (overlap_chain_mono h.2.2.2.2 (Nat.zero_le k) hk).1
  have h2 := (overlap_chain_mono h.2.2.2.2 (by omega : k ≤ I.length - 1)
    (by have := h.1; omega)).2
  rw [h.first_start] at h1
  rw [h.last_end] at h2
  exact ⟨h1, h2⟩

lemma IsIsland.bounds {p q Ω : List A} {I : List (IslandElem A)} {bI eI : ℕ}
    (h : IsIsland p q Ω I bI eI) :
    bI < eI ∧ eI ≤ Ω.length ∧ p.length ≤ eI - bI := by
  have h0_lt : 0 < I.length := by have := h.1; omega
  have h0_at := (h.2.1 I[0] (List.getElem_mem h0_lt)).isAffixSeqAt
  obtain ⟨hp_le, hlt0⟩ := affixSeqAt_len_ge_p h0_at
  have hsub := h.mem_subinterval (List.getElem_mem h0_lt)
  have hl_lt : I.length - 1 < I.length := by have := h.1; omega
  have hl_at := (h.2.1 I[I.length - 1] (List.getElem_mem hl_lt)).2.2.1
  rw [h.first_start] at hlt0 hp_le hsub
  rw [h.last_end] at hl_at
  exact ⟨by omega, hl_at, by omega⟩

private lemma exists_min_idx_gt {n : ℕ} (f : (i : ℕ) → i < n → ℕ) {k : ℕ}
    (hex : ∃ i : ℕ, ∃ hi : i < n, k < f i hi) :
    ∃ i : ℕ, ∃ hi : i < n,
      k < f i hi ∧ ∀ (j : ℕ) (hj : j < i), f j (hj.trans hi) ≤ k := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj ↦ ?_⟩
  by_contra hnot
  exact Nat.find_min hex hj ⟨hj.trans (Nat.find_spec hex).1, Nat.lt_of_not_ge hnot⟩

private lemma chain_exists_mem_containing {C : List (IslandElem A)}
    (hne : C ≠ [])
    (hov : ∀ (i : ℕ) (hi : i + 1 < C.length),
      SliceOverlap (C[i].2.2.1) (C[i].2.2.2) (C[i + 1].2.2.1) (C[i + 1].2.2.2))
    {k : ℕ} (hk1 : (C[0]'(List.length_pos_of_ne_nil hne)).2.2.1 ≤ k)
    (hk2 : k < (C[C.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.zero_lt_one)).2.2.2) :
    ∃ item ∈ C, item.2.2.1 ≤ k ∧ k < item.2.2.2 := by
  have hex : ∃ i : ℕ, ∃ hi : i < C.length, k < (C[i]'hi).2.2.2 :=
    ⟨C.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one, hk2⟩
  obtain ⟨i, hi_lt, hi_gt, hi_min⟩ := exists_min_idx_gt (fun i hi ↦ (C[i]'hi).2.2.2) hex
  refine ⟨C[i], List.getElem_mem hi_lt, ?_, hi_gt⟩
  rcases i with _ | j
  · exact hk1
  · have hprev_le : C[j].2.2.2 ≤ k := hi_min j (Nat.lt_succ_self j)
    have hov_prev := hov j hi_lt
    rw [sliceOverlap_iff] at hov_prev
    exact hov_prev.2.1.le.trans hprev_le

lemma IsIsland.exists_mem_containing {p q Ω : List A} {I : List (IslandElem A)} {bI eI k : ℕ}
    (h : IsIsland p q Ω I bI eI) (hbk : bI ≤ k) (hke : k < eI) :
    ∃ item ∈ I, item.2.2.1 ≤ k ∧ k < item.2.2.2 :=
  chain_exists_mem_containing (List.ne_nil_of_length_pos (by have := h.1; omega))
    h.2.2.2.2 (by rwa [h.first_start]) (by rwa [h.last_end])

lemma IsIsland.reverse {p q Ω : List A} {I : List (IslandElem A)} {bI eI : ℕ}
    (hJ : IsIsland p q Ω I bI eI) :
    IsIsland p.reverse q.reverse Ω.reverse (revIsland Ω.length I)
      (Ω.length - eI) (Ω.length - bI) := by
  have hlen2 : 2 ≤ (revIsland Ω.length I).length := by simp [hJ.1]
  refine ⟨hlen2, ?_, ?_, ?_, ?_⟩
  · intro item hmem
    simp only [revIsland, List.mem_map, List.mem_reverse] at hmem
    rcases hmem with ⟨orig, horig, rfl⟩
    have ht := hJ.2.1 orig horig
    exact (isTightAffixSeqAt_reverse_iff ht.2.1 ht.2.2.1).mpr ht
  · rcases hJ.2.2.2.1 with ⟨Y, bₘ, hl, hYcap⟩
    have hl_lt : I.length - 1 < I.length := by have := hJ.1; omega
    rw [List.getElem?_eq_getElem hl_lt, Option.some.injEq] at hl
    refine ⟨revWordSeq Y, Ω.length - bₘ, ?_,
      (isCappedSufSeq_reverse_iff hYcap.1.2.1 hYcap.1.2.2.1).mpr hYcap⟩
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp [revIsland, hl]
  · rcases hJ.2.2.1 with ⟨Z, e₁, h0, hZcap⟩
    have h0_lt : 0 < I.length := by have := hJ.1; omega
    rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at h0
    refine ⟨revWordSeq Z, Ω.length - e₁, ?_,
      (isCappedPreSeq_reverse_iff hZcap.1.2.1 hZcap.1.2.2.1).mpr hZcap⟩
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp [revIsland, h0]
  · intro i hi
    rw [length_revIsland] at hi
    let j := I.length - 2 - i
    have hj1 : j + 1 < I.length := by omega
    have hov := hJ.2.2.2.2 j hj1
    have ht_j := hJ.2.1 I[j] (List.getElem_mem (by omega))
    have ht_j1 := hJ.2.1 I[j + 1] (List.getElem_mem hj1)
    have hg1 : (revIsland Ω.length I)[i]'(by simp; omega) =
        (!I[j + 1].1, revWordSeq I[j + 1].2.1,
          Ω.length - I[j + 1].2.2.2, Ω.length - I[j + 1].2.2.1) := by
      simp [revIsland, show I.length - 1 - i = j + 1 by omega]
    have hg2 : (revIsland Ω.length I)[i + 1]'(by simp; omega) =
        (!I[j].1, revWordSeq I[j].2.1,
          Ω.length - I[j].2.2.2, Ω.length - I[j].2.2.1) := by
      simp [revIsland, show I.length - 1 - (i + 1) = j by omega]
    rw [hg1, hg2, sliceOverlap_iff]
    rw [sliceOverlap_iff] at hov
    have := ht_j.2.1; have := ht_j.2.2.1; have := ht_j1.2.1; have := ht_j1.2.2.1
    dsimp only
    omega

private structure ValidOverlapChain (p q Ω : List A) (C : List (IslandElem A))
    (b₀ e₀ : ℕ) : Prop where
  ne_nil : C ≠ []
  all_tight : ∀ item ∈ C, IsTightAffixSeqAt p q Ω item.1 item.2.1 item.2.2.1 item.2.2.2
  start_le : (C[0]'(List.length_pos_of_ne_nil ne_nil)).2.2.1 ≤ b₀
  le_end :
    e₀ ≤ (C[C.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) Nat.zero_lt_one)).2.2.2
  overlap : ∀ (i : ℕ) (hi : i + 1 < C.length),
    SliceOverlap (C[i].2.2.1) (C[i].2.2.2) (C[i + 1].2.2.1) (C[i + 1].2.2.2)

private lemma normalize_chain_ends {p q Ω : List A} {C : List (IslandElem A)} {b₀ e₀ : ℕ}
    (hC : ValidOverlapChain p q Ω C b₀ e₀) :
    ∃ (D : List (IslandElem A)) (_ : 2 ≤ D.length),
      ValidOverlapChain p q Ω D b₀ e₀ ∧
      (D[0]'(by omega)).1 = true ∧
      (D[D.length - 1]'(by omega)).1 = false ∧
      (D[0]'(by omega)).2.2.1 = (C[0]'(List.length_pos_of_ne_nil hC.ne_nil)).2.2.1 ∧
      (D[D.length - 1]'(by omega)).2.2.2 =
        (C[C.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hC.ne_nil)
          Nat.zero_lt_one)).2.2.2 := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hC.ne_nil
  have hl_lt : C.length - 1 < C.length := Nat.sub_lt hpos Nat.zero_lt_one
  have h0_t := hC.all_tight C[0] (List.getElem_mem hpos)
  have hl_t := hC.all_tight C[C.length - 1] (List.getElem_mem hl_lt)
  obtain ⟨C₁, hC₁_ne, hC₁_all, hC₁_ov, hC₁_first_pre, hC₁_b, hC₁_last⟩ :
      ∃ C₁ : List (IslandElem A),
        ∃ hne₁ : C₁ ≠ [],
        (∀ item ∈ C₁, IsTightAffixSeqAt p q Ω item.1 item.2.1 item.2.2.1 item.2.2.2) ∧
        (∀ (i : ℕ) (hi : i + 1 < C₁.length),
          SliceOverlap (C₁[i].2.2.1) (C₁[i].2.2.2) (C₁[i + 1].2.2.1) (C₁[i + 1].2.2.2)) ∧
        (C₁[0]'(List.length_pos_of_ne_nil hne₁)).1 = true ∧
        (C₁[0]'(List.length_pos_of_ne_nil hne₁)).2.2.1 = C[0].2.2.1 ∧
        C₁[C₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne₁) Nat.zero_lt_one) =
          C[C.length - 1] := by
    by_cases hpre0 : C[0].1 = true
    · exact ⟨C, hC.ne_nil, hC.all_tight, hC.overlap, hpre0, rfl, rfl⟩
    · have hf0 : C[0].1 = false := Bool.eq_false_iff.mpr hpre0
      have hS0 : IsTightSufSeq p q C[0].2.1 :=
        (isTightAffixSeq_false _ _ _).mp (hf0 ▸ h0_t.1)
      let y0 := C[0].2.1[0]'(hS0.1.pos_length)
      let headItem : IslandElem A := (true, [y0], C[0].2.2.1, C[0].2.2.1 + p.length)
      have hy0_in := hS0.1.head_inPair hS0.1.pos_length
      have hy0_len := hy0_in.length_eq hS0.1.1
      have hy0_sl : IsSliceAt Ω [y0].flatten C[0].2.2.1 (C[0].2.2.1 + p.length) := by
        rw [List.flatten_singleton, ← hy0_len]
        simpa [y0, affixElemStart_zero, affixElemEnd_eq_add hS0.1.pos_length] using
          isSliceAt_affixElem h0_t.2 hS0.1.pos_length
      have hhead_t : IsTightAffixSeqAt p q Ω headItem.1 headItem.2.1
          headItem.2.2.1 headItem.2.2.2 :=
        ⟨(isTightAffixSeq_true _ _ _).mpr
          (isTightPreSeq_singleton hS0.1.1 hy0_in (hS0.1.get_ne_nil hS0.1.pos_length)), hy0_sl⟩
      obtain ⟨hp_le0, _⟩ := affixSeqAt_len_ge_p h0_t.isAffixSeqAt
      have hp_pos := List.length_pos_of_ne_nil hS0.1.p_ne_nil
      refine ⟨headItem :: C, List.cons_ne_nil _ _, ?_, ?_, rfl, rfl, ?_⟩
      · intro it hit
        rcases List.mem_cons.mp hit with rfl | hmem
        · exact hhead_t
        · exact hC.all_tight it hmem
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, headItem, sliceOverlap_iff]
          exact ⟨le_rfl, by omega, by omega⟩
        | succ m =>
          simp only [List.getElem_cons_succ]
          exact hC.overlap m (by simp at hi; omega)
      · rcases C with _ | ⟨x, xs⟩
        · exact (hC.ne_nil rfl).elim
        · simp
  have hpos₁ : 0 < C₁.length := List.length_pos_of_ne_nil hC₁_ne
  have hl₁_lt : C₁.length - 1 < C₁.length := Nat.sub_lt hpos₁ Nat.zero_lt_one
  by_cases hsuf_l : (C₁[C₁.length - 1]'hl₁_lt).1 = false
  · have hlen2 : 2 ≤ C₁.length := by
      by_contra hlt2
      have h1 : C₁.length = 1 := by omega
      have h0eq : C₁.length - 1 = 0 := by omega
      simp [h0eq, hC₁_first_pre] at hsuf_l
    refine ⟨C₁, hlen2, ⟨hC₁_ne, hC₁_all, by rw [hC₁_b]; exact hC.start_le,
      by rw [hC₁_last]; exact hC.le_end, hC₁_ov⟩,
      hC₁_first_pre, hsuf_l, hC₁_b, by rw [hC₁_last]⟩
  · have ht_l1 : (C₁[C₁.length - 1]'hl₁_lt).1 = true := by
      cases h : (C₁[C₁.length - 1]'hl₁_lt).1
      · exact (hsuf_l h).elim
      · rfl
    have hl₁_t := hC₁_all C₁[C₁.length - 1] (List.getElem_mem hl₁_lt)
    have hZ_l : IsTightPreSeq p q C₁[C₁.length - 1].2.1 :=
      (isTightAffixSeq_true _ _ _).mp (ht_l1 ▸ hl₁_t.1)
    let S_l := C₁[C₁.length - 1].2.1
    let e_l := C₁[C₁.length - 1].2.2.2
    have hn_lt : S_l.length - 1 < S_l.length := Nat.sub_lt hZ_l.1.pos_length Nat.zero_lt_one
    let zn := S_l[S_l.length - 1]'hn_lt
    let tailItem : IslandElem A := (false, [zn], e_l - p.length, e_l)
    have hzn_in := hZ_l.1.last_inPair hZ_l.1.pos_length
    have hzn_len := hzn_in.length_eq hZ_l.1.1
    obtain ⟨hp_lel, _⟩ := affixSeqAt_len_ge_p hl₁_t.isAffixSeqAt
    have hp_pos := List.length_pos_of_ne_nil hZ_l.1.p_ne_nil
    have hzn_sl : IsSliceAt Ω [zn].flatten (e_l - p.length) e_l := by
      rw [List.flatten_singleton]
      have hsl := isSliceAt_affixElem hl₁_t.2 hn_lt
      have hend : affixElemEnd C₁[C₁.length - 1].2.2.1 S_l (S_l.length - 1) = e_l := by
        rw [affixElemEnd_def, sufSeqElemEnd_def,
          show S_l.length - 1 + 1 = S_l.length by omega, List.take_length]
        exact hl₁_t.2.end_eq.symm
      have hst : affixElemStart C₁[C₁.length - 1].2.2.1 S_l (S_l.length - 1) = e_l - p.length := by
        have hadd := affixElemEnd_eq_add (b := C₁[C₁.length - 1].2.2.1) hn_lt
        rw [hend, show S_l[S_l.length - 1].length = p.length from hzn_len] at hadd
        dsimp only [e_l] at *
        omega
      rwa [hst, hend] at hsl
    have htail_t : IsTightAffixSeqAt p q Ω tailItem.1 tailItem.2.1
        tailItem.2.2.1 tailItem.2.2.2 :=
      ⟨(isTightAffixSeq_false _ _ _).mpr
        (isTightSufSeq_singleton hZ_l.1.1 hzn_in (hZ_l.1.get_ne_nil hn_lt)), hzn_sl⟩
    let D := C₁ ++ [tailItem]
    have hD_len : 2 ≤ D.length := by simp [D]; omega
    have hD_first : D[0]'(by omega) = C₁[0] := List.getElem_append_left hpos₁
    have hD_last : D[D.length - 1]'(by omega) = tailItem := by simp [D]
    refine ⟨D, hD_len, ⟨List.ne_nil_of_length_pos (by omega), ?_, ?_, ?_, ?_⟩,
      by rw [hD_first]; exact hC₁_first_pre, by rw [hD_last],
      by rw [hD_first]; exact hC₁_b, by rw [hD_last]; dsimp only [tailItem, e_l]; rw [hC₁_last]⟩
    · intro it hit
      rcases List.mem_append.mp hit with hm | hm
      · exact hC₁_all it hm
      · rcases List.mem_singleton.mp hm with rfl; exact htail_t
    · rw [hD_first, hC₁_b]; exact hC.start_le
    · rw [hD_last]; dsimp only [tailItem, e_l]; rw [hC₁_last]; exact hC.le_end
    · intro i hi
      simp only [D, List.length_append, List.length_singleton] at hi
      by_cases hi_lt1 : i + 1 < C₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi_lt1]
        exact hC₁_ov i hi_lt1
      · have hi_eq : i = C₁.length - 1 := by omega
        subst hi_eq
        rw [List.getElem_append_left hl₁_lt,
          List.getElem_append_right (by omega : C₁.length ≤ C₁.length - 1 + 1)]
        simp only [show C₁.length - 1 + 1 - C₁.length = 0 by omega, List.getElem_cons_zero,
          tailItem, sliceOverlap_iff]
        exact ⟨by omega, by omega, le_rfl⟩

private lemma step_chain_right {p q Ω : List A} {D : List (IslandElem A)} {b₀ e₀ : ℕ}
    (hD_len : 2 ≤ D.length) (hD : ValidOverlapChain p q Ω D b₀ e₀)
    (hlast_false : (D[D.length - 1]'(by omega)).1 = false)
    (hnot_cap : ¬ IsCappedSufSeq p q Ω (D[D.length - 1]'(by omega)).2.1
      (D[D.length - 1]'(by omega)).2.2.1 (D[D.length - 1]'(by omega)).2.2.2) :
    ∃ C' : List (IslandElem A),
      ∃ hC' : ValidOverlapChain p q Ω C' b₀ e₀,
      (D[D.length - 1]'(by omega)).2.2.2 - (D[0]'(by omega)).2.2.1 <
        (C'[C'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hC'.ne_nil)
          Nat.zero_lt_one)).2.2.2 -
          (C'[0]'(List.length_pos_of_ne_nil hC'.ne_nil)).2.2.1 := by
  have hl_lt : D.length - 1 < D.length := by omega
  have h0_lt : 0 < D.length := by omega
  let last := D[D.length - 1]'hl_lt
  have hlast_t := hD.all_tight last (List.getElem_mem hl_lt)
  have hY_s : IsSufSeqAt p q Ω last.2.1 last.2.2.1 last.2.2.2 :=
    ⟨((isTightAffixSeq_false _ _ _).mp (hlast_false ▸ hlast_t.1)).1, hlast_t.2⟩
  have hex : ∃ isPre R bR eR, IsTightAffixSeqAt p q Ω isPre R bR eR ∧
      SliceIntersect last.2.2.1 last.2.2.2 bR eR ∧ last.2.2.2 < eR := by
    by_contra hno
    apply hnot_cap
    refine ⟨hY_s, fun isPre R bR eR hR hinter ↦ ?_⟩
    by_contra hgt; exact hno ⟨isPre, R, bR, eR, hR, hinter, Nat.lt_of_not_ge hgt⟩
  rcases hex with ⟨isPre, R, bR, eR, hR, hinter, heR_gt⟩
  rw [sliceIntersect_iff] at hinter
  have hbR_lt_el : bR < last.2.2.2 := by omega
  have hb0_le_el : D[0].2.2.1 ≤ last.2.2.2 :=
    (overlap_chain_mono hD.overlap (Nat.zero_le _) hl_lt).1.trans hlast_t.2.1
  by_cases hbR_le0 : bR ≤ D[0].2.2.1
  · let C' : List (IslandElem A) := [(isPre, R, bR, eR)]
    have hC' : ValidOverlapChain p q Ω C' b₀ e₀ :=
      ⟨List.cons_ne_nil _ _,
        fun it hit ↦ by rcases List.mem_singleton.mp hit with rfl; exact hR,
        hbR_le0.trans hD.start_le,
        hD.le_end.trans heR_gt.le,
        fun i hi ↦ by simp [C'] at hi⟩
    exact ⟨C', hC', by simp [C', last] at heR_gt hbR_le0 hb0_le_el ⊢; omega⟩
  · classical
    have hex_i : (∃ i : ℕ, ∃ hi : i < D.length, bR < (D[i]'hi).2.2.1) ∨
        (D[D.length - 1]'hl_lt).2.2.1 ≤ bR := by
      by_cases hlast_le : (D[D.length - 1]'hl_lt).2.2.1 ≤ bR
      · exact Or.inr hlast_le
      · exact Or.inl ⟨D.length - 1, hl_lt, Nat.lt_of_not_ge hlast_le⟩
    rcases hex_i with hex_gt | hlast_le
    · obtain ⟨m, hm_lt, hm_gt, hm_min⟩ := exists_min_idx_gt (fun i hi ↦ (D[i]'hi).2.2.1) hex_gt
      rcases m with _ | j
      · exact (hbR_le0 hm_gt.le).elim
      · have hj_lt : j < D.length := Nat.lt_of_succ_lt hm_lt
        have hj_le : D[j].2.2.1 ≤ bR := hm_min j (Nat.lt_succ_self j)
        have hov_jm := hD.overlap j hm_lt
        rw [sliceOverlap_iff] at hov_jm
        have hej_le_el : D[j].2.2.2 ≤ last.2.2.2 :=
          (overlap_chain_mono hD.overlap (by omega : j ≤ D.length - 1) hl_lt).2
        have hov_jR : SliceOverlap D[j].2.2.1 D[j].2.2.2 bR eR :=
          ⟨hj_le, hm_gt.trans hov_jm.2.1, hej_le_el.trans heR_gt.le⟩
        let C' := D.take (j + 1) ++ [(isPre, R, bR, eR)]
        have htk_len : (D.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
        have hC'_pos : 0 < C'.length := by simp [C']
        have hC'_0 : C'[0]'hC'_pos = D[0] := by
          rw [List.getElem_append_left (by rw [htk_len]; omega), List.getElem_take]
        have hC'_last : C'[C'.length - 1]'(by omega) = (isPre, R, bR, eR) := by simp [C']
        have hC' : ValidOverlapChain p q Ω C' b₀ e₀ := by
          refine ⟨List.ne_nil_of_length_pos hC'_pos, ?_, by rw [hC'_0]; exact hD.start_le,
            by rw [hC'_last]; exact hD.le_end.trans heR_gt.le, ?_⟩
          · intro it hit
            rcases List.mem_append.mp hit with hm1 | hm2
            · exact hD.all_tight it (List.mem_of_mem_take hm1)
            · rcases List.mem_singleton.mp hm2 with rfl; exact hR
          · intro i hi
            simp only [C', List.length_append, htk_len, List.length_singleton] at hi
            by_cases hi1 : i + 1 < j + 1
            · rw [List.getElem_append_left (by rw [htk_len]; omega),
                List.getElem_append_left (by rw [htk_len]; exact hi1),
                List.getElem_take, List.getElem_take]
              exact hD.overlap i (by omega)
            · have hieq : i = j := by omega
              subst hieq
              rw [List.getElem_append_left (by rw [htk_len]; omega),
                List.getElem_append_right (by rw [htk_len]), List.getElem_take]
              simpa [htk_len] using hov_jR
        refine ⟨C', hC', ?_⟩
        rw [hC'_0, hC'_last]; dsimp only [last] at heR_gt hb0_le_el ⊢; omega
    · have hov_lR : SliceOverlap last.2.2.1 last.2.2.2 bR eR :=
        ⟨hlast_le, hbR_lt_el, heR_gt.le⟩
      let C' := D ++ [(isPre, R, bR, eR)]
      have hC'_pos : 0 < C'.length := by simp [C']
      have hC'_0 : C'[0]'hC'_pos = D[0] := List.getElem_append_left h0_lt
      have hC'_last : C'[C'.length - 1]'(by omega) = (isPre, R, bR, eR) := by simp [C']
      have hC' : ValidOverlapChain p q Ω C' b₀ e₀ := by
        refine ⟨List.ne_nil_of_length_pos hC'_pos, ?_, by rw [hC'_0]; exact hD.start_le,
          by rw [hC'_last]; exact hD.le_end.trans heR_gt.le, ?_⟩
        · intro it hit
          rcases List.mem_append.mp hit with hm1 | hm2
          · exact hD.all_tight it hm1
          · rcases List.mem_singleton.mp hm2 with rfl; exact hR
        · intro i hi
          simp only [C', List.length_append, List.length_singleton] at hi
          by_cases hi1 : i + 1 < D.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
            exact hD.overlap i hi1
          · have hieq : i = D.length - 1 := by omega
            subst hieq
            rw [List.getElem_append_left hl_lt,
              List.getElem_append_right (by omega : D.length ≤ D.length - 1 + 1)]
            simpa [show D.length - 1 + 1 - D.length = 0 by omega] using hov_lR
      refine ⟨C', hC', ?_⟩
      rw [hC'_0, hC'_last]; dsimp only [last] at heR_gt hb0_le_el ⊢; omega

private lemma validOverlapChain_reverse {p q Ω : List A} {C : List (IslandElem A)} {b₀ e₀ : ℕ}
    (hbe : b₀ ≤ e₀) (he : e₀ ≤ Ω.length) (hC : ValidOverlapChain p q Ω C b₀ e₀) :
    ValidOverlapChain p.reverse q.reverse Ω.reverse (revIsland Ω.length C)
      (Ω.length - e₀) (Ω.length - b₀) := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hC.ne_nil
  have hl_lt : C.length - 1 < C.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hr_ne : revIsland Ω.length C ≠ [] := by simp [revIsland, hC.ne_nil]
  have hr_0 : (revIsland Ω.length C)[0]'(List.length_pos_of_ne_nil hr_ne) =
      (!C[C.length - 1].1, revWordSeq C[C.length - 1].2.1,
        Ω.length - C[C.length - 1].2.2.2, Ω.length - C[C.length - 1].2.2.1) := by
    simp [revIsland]
  have hr_l : (revIsland Ω.length C)[(revIsland Ω.length C).length - 1]'(by simp; omega) =
      (!C[0].1, revWordSeq C[0].2.1, Ω.length - C[0].2.2.2, Ω.length - C[0].2.2.1) := by
    simp [revIsland]
  have hl_le_Ω : C[C.length - 1].2.2.2 ≤ Ω.length :=
    (hC.all_tight C[C.length - 1] (List.getElem_mem hl_lt)).2.2.1
  refine ⟨hr_ne, ?_, ?_, ?_, ?_⟩
  · intro it hit
    simp only [revIsland, List.mem_map, List.mem_reverse] at hit
    rcases hit with ⟨orig, horig, rfl⟩
    have ht := hC.all_tight orig horig
    exact (isTightAffixSeqAt_reverse_iff ht.2.1 ht.2.2.1).mpr ht
  · rw [hr_0]; have := hC.le_end; dsimp only; omega
  · rw [hr_l]; have := hC.start_le; dsimp only; omega
  · intro i hi
    rw [length_revIsland] at hi
    let j := C.length - 2 - i
    have hj1 : j + 1 < C.length := by omega
    have hov := hC.overlap j hj1
    have ht_j := hC.all_tight C[j] (List.getElem_mem (by omega))
    have ht_j1 := hC.all_tight C[j + 1] (List.getElem_mem hj1)
    have hg1 : (revIsland Ω.length C)[i]'(by simp; omega) =
        (!C[j + 1].1, revWordSeq C[j + 1].2.1,
          Ω.length - C[j + 1].2.2.2, Ω.length - C[j + 1].2.2.1) := by
      simp [revIsland, show C.length - 1 - i = j + 1 by omega]
    have hg2 : (revIsland Ω.length C)[i + 1]'(by simp; omega) =
        (!C[j].1, revWordSeq C[j].2.1,
          Ω.length - C[j].2.2.2, Ω.length - C[j].2.2.1) := by
      simp [revIsland, show C.length - 1 - (i + 1) = j by omega]
    rw [hg1, hg2, sliceOverlap_iff]
    rw [sliceOverlap_iff] at hov
    have := ht_j.2.1; have := ht_j.2.2.1; have := ht_j1.2.1; have := ht_j1.2.2.1
    dsimp only
    omega

/-- Every tight `{p, q}`-affix sequence inside `Ω` is covered by an island (`L6243–6255`). -/
theorem exists_island_covering {p q Ω : List A} {isPre : Bool} {S : List (List A)} {b e : ℕ}
    (hS : IsTightAffixSeqAt p q Ω isPre S b e) :
    ∃ I bI eI, IsIsland p q Ω I bI eI ∧ bI ≤ b ∧ e ≤ eI := by
  have hmain : ∀ M : ℕ, ∀ C : List (IslandElem A),
      ∀ hC : ValidOverlapChain p q Ω C b e,
      Ω.length - ((C[C.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hC.ne_nil)
        Nat.zero_lt_one)).2.2.2 - (C[0]'(List.length_pos_of_ne_nil hC.ne_nil)).2.2.1) = M →
      ∃ I bI eI, IsIsland p q Ω I bI eI ∧ bI ≤ b ∧ e ≤ eI := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro C hC hM
      obtain ⟨D, hD_len, hD, hD_pre, hD_suf, hD_b, hD_e⟩ := normalize_chain_ends hC
      let d0 := D[0]'(by omega)
      let dl := D[D.length - 1]'(by omega)
      have hd0_t := hD.all_tight d0 (List.getElem_mem (by omega))
      have hdl_t := hD.all_tight dl (List.getElem_mem (by omega))
      have hdl_le_Ω : dl.2.2.2 ≤ Ω.length := hdl_t.2.2.1
      by_cases hcap_r : IsCappedSufSeq p q Ω dl.2.1 dl.2.2.1 dl.2.2.2
      · by_cases hcap_l : IsCappedPreSeq p q Ω d0.2.1 d0.2.2.1 d0.2.2.2
        · refine ⟨D, d0.2.2.1, dl.2.2.2, ⟨hD_len, hD.all_tight, ?_, ?_, hD.overlap⟩,
            hD.start_le, hD.le_end⟩
          · refine ⟨d0.2.1, d0.2.2.2, ?_, hcap_l⟩
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
            dsimp only [d0]
            rcases h0_eq : D[0]'(by omega) with ⟨ip, s0, b0', e0'⟩
            have hip : ip = true := by rw [← hD_pre, h0_eq]
            subst hip; rfl
          · refine ⟨dl.2.1, dl.2.2.1, ?_, hcap_r⟩
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
            dsimp only [dl]
            rcases hl_eq : D[D.length - 1]'(by omega) with ⟨ip, sl, bl', el'⟩
            have hip : ip = false := by rw [← hD_suf, hl_eq]
            subst hip; rfl
        · have hbe : b ≤ e := hS.2.1
          have he_Ω : e ≤ Ω.length := hS.2.2.1
          have hDr := validOverlapChain_reverse hbe he_Ω hD
          have hDr_len : 2 ≤ (revIsland Ω.length D).length := by simp [hD_len]
          have hDr_last : (revIsland Ω.length D)[(revIsland Ω.length D).length - 1]'(by omega) =
              (!d0.1, revWordSeq d0.2.1, Ω.length - d0.2.2.2, Ω.length - d0.2.2.1) := by
            simp [revIsland, d0]
          have hDr_first : (revIsland Ω.length D)[0]'(by omega) =
              (!dl.1, revWordSeq dl.2.1, Ω.length - dl.2.2.2, Ω.length - dl.2.2.1) := by
            simp [revIsland, dl]
          have hDr_suf : ((revIsland Ω.length D)[(revIsland Ω.length D).length - 1]'(by
              omega)).1 = false := by
            rw [hDr_last]; simp [d0, hD_pre]
          have hnot_cap_r : ¬ IsCappedSufSeq p.reverse q.reverse Ω.reverse
              ((revIsland Ω.length D)[(revIsland Ω.length D).length - 1]'(by omega)).2.1
              ((revIsland Ω.length D)[(revIsland Ω.length D).length - 1]'(by omega)).2.2.1
              ((revIsland Ω.length D)[(revIsland Ω.length D).length - 1]'(by omega)).2.2.2 := by
            rw [hDr_last]
            exact fun hc_r ↦ hcap_l ((isCappedPreSeq_reverse_iff hd0_t.2.1 hd0_t.2.2.1).mp hc_r)
          obtain ⟨Cr', hCr', hgt_r⟩ := step_chain_right hDr_len hDr hDr_suf hnot_cap_r
          rw [hDr_first, hDr_last] at hgt_r
          let C' := revIsland Ω.length Cr'
          have hC'_raw := validOverlapChain_reverse (by omega) (by simp) hCr'
          simp only [List.reverse_reverse, List.length_reverse,
            show Ω.length - (Ω.length - b) = b by omega,
            show Ω.length - (Ω.length - e) = e by omega] at hC'_raw
          have hpos_cr : 0 < Cr'.length := List.length_pos_of_ne_nil hCr'.ne_nil
          have hl_cr : Cr'.length - 1 < Cr'.length := Nat.sub_lt hpos_cr Nat.zero_lt_one
          have hcr_l_le : Cr'[Cr'.length - 1].2.2.2 ≤ Ω.length := by
            simpa using (hCr'.all_tight Cr'[Cr'.length - 1] (List.getElem_mem hl_cr)).2.2.1
          have hcr_0_le : Cr'[0].2.2.1 ≤ Cr'[Cr'.length - 1].2.2.2 :=
            (overlap_chain_mono hCr'.overlap (Nat.zero_le _) hl_cr).1.trans
              (hCr'.all_tight Cr'[Cr'.length - 1] (List.getElem_mem hl_cr)).2.1
          have hC'_0 : (C'[0]'(List.length_pos_of_ne_nil hC'_raw.ne_nil)).2.2.1 =
              Ω.length - Cr'[Cr'.length - 1].2.2.2 := by
            simp [C', revIsland]
          have hC'_l : (C'[C'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hC'_raw.ne_nil)
              Nat.zero_lt_one)).2.2.2 = Ω.length - Cr'[0].2.2.1 := by
            simp [C', revIsland]
          have hC'_l_le : Ω.length - Cr'[0].2.2.1 ≤ Ω.length := Nat.sub_le _ _
          have hd0_le_dl : d0.2.2.1 ≤ dl.2.2.2 :=
            (overlap_chain_mono hD.overlap (Nat.zero_le _) (by omega)).1.trans hdl_t.2.1
          exact ih _ (by rw [← hM, ← hD_b, ← hD_e, hC'_0, hC'_l]; dsimp only [d0, dl] at *; omega)
            C' hC'_raw rfl
      · obtain ⟨C', hC', hgt⟩ := step_chain_right hD_len hD hD_suf hcap_r
        have hC'_l_le : (C'[C'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hC'.ne_nil)
            Nat.zero_lt_one)).2.2.2 ≤ Ω.length :=
          (hC'.all_tight _ (List.getElem_mem _)).2.2.1
        exact ih _ (by rw [← hM, ← hD_b, ← hD_e]; omega) C' hC' rfl
  let C₀ : List (IslandElem A) := [(isPre, S, b, e)]
  have hC₀ : ValidOverlapChain p q Ω C₀ b e :=
    ⟨List.cons_ne_nil _ _,
      fun it hit ↦ by rcases List.mem_singleton.mp hit with rfl; exact hS,
      le_rfl, le_rfl, fun i hi ↦ by simp [C₀] at hi⟩
  exact hmain _ C₀ hC₀ rfl

/-- If `Z` is a tight capped `{p, q}`-prefix sequence at `[b, e)` inside an island `[bI, eI)`, then
`bI = b`. -/
lemma IsIsland.start_eq_of_cappedPreSeq {p q Ω : List A} {I : List (IslandElem A)}
    {Z : List (List A)} {bI eI b e : ℕ}
    (hI : IsIsland p q Ω I bI eI) (hZ : IsCappedPreSeq p q Ω Z b e)
    (hb : bI ≤ b) (he : e ≤ eI) : bI = b := by
  by_contra hne
  have hlt : bI < b := Nat.lt_of_le_of_ne hb hne
  have hb_lt_e : b < e := (affixSeqAt_len_ge_p ⟨(isAffixSeq_true _ _ _).mpr hZ.1.1, hZ.1.2⟩).2
  have hex : ∃ i : ℕ, ∃ hi : i < I.length, b < (I[i]'hi).2.2.2 :=
    ⟨I.length - 1, by have := hI.1; omega, by rw [hI.last_end]; omega⟩
  obtain ⟨i, hi_lt, hi_gt, hi_min⟩ := exists_min_idx_gt (fun i hi ↦ (I[i]'hi).2.2.2) hex
  have hi_t := hI.2.1 I[i] (List.getElem_mem hi_lt)
  have hbi_lt_b : I[i].2.2.1 < b := by
    rcases i with _ | j
    · rwa [hI.first_start]
    · have hprev_le : I[j].2.2.2 ≤ b := hi_min j (Nat.lt_succ_self j)
      have hov := hI.2.2.2.2 j hi_lt
      rw [sliceOverlap_iff] at hov
      exact hov.2.1.trans_le hprev_le
  have hle := hZ.2 I[i].1 I[i].2.1 I[i].2.2.1 I[i].2.2.2 hi_t
    (by rw [sliceIntersect_iff]; omega)
  omega

/-- Dual: if `Y` is a tight capped `{p, q}`-suffix sequence at `[b, e)` inside an island
`[bI, eI)`, then `eI = e`. -/
lemma IsIsland.end_eq_of_cappedSufSeq {p q Ω : List A} {I : List (IslandElem A)}
    {Y : List (List A)} {bI eI b e : ℕ}
    (hI : IsIsland p q Ω I bI eI) (hY : IsCappedSufSeq p q Ω Y b e)
    (hb : bI ≤ b) (he : e ≤ eI) : eI = e := by
  have heI_Ω : eI ≤ Ω.length := hI.bounds.2.1
  have hIr := hI.reverse
  have hYr := (isCappedSufSeq_reverse_iff hY.1.2.1 (he.trans heI_Ω)).mpr hY
  have heq := hIr.start_eq_of_cappedPreSeq hYr (by omega) (by omega)
  omega

/-- Two islands inside `Ω` intersect if and only if they have the exact same span `[bI, eI)`. -/
theorem IsIsland.eq_span_of_intersect {p q Ω : List A} {I J : List (IslandElem A)}
    {bI eI bJ eJ : ℕ} (hI : IsIsland p q Ω I bI eI) (hJ : IsIsland p q Ω J bJ eJ)
    (hinter : SliceIntersect bI eI bJ eJ) : bI = bJ ∧ eI = eJ := by
  rw [sliceIntersect_iff] at hinter
  have hb_le : ∀ {p' q' Ω' : List A} {I₁ I₂ b₁ e₁ b₂ e₂},
      IsIsland p' q' Ω' I₁ b₁ e₁ → IsIsland p' q' Ω' I₂ b₂ e₂ →
      max b₁ b₂ < min e₁ e₂ → b₂ ≤ b₁ := by
    intro p' q' Ω' I₁ I₂ b₁ e₁ b₂ e₂ h₁ h₂ hint
    by_contra hlt
    have hb1_lt_b2 : b₁ < b₂ := Nat.lt_of_not_ge hlt
    rcases h₂.2.2.1 with ⟨Z₂, f₂, h0₂, hZ₂cap⟩
    rw [List.getElem?_eq_getElem (by have := h₂.1; omega), Option.some.injEq] at h0₂
    have hf₂_gt : b₂ < f₂ :=
      (affixSeqAt_len_ge_p ⟨(isAffixSeq_true _ _ _).mpr hZ₂cap.1.1, hZ₂cap.1.2⟩).2
    have hex : ∃ i : ℕ, ∃ hi : i < I₁.length, b₂ < (I₁[i]'hi).2.2.2 :=
      ⟨I₁.length - 1, by have := h₁.1; omega, by rw [h₁.last_end]; omega⟩
    obtain ⟨i, hi_lt, hi_gt, hi_min⟩ := exists_min_idx_gt (fun i hi ↦ (I₁[i]'hi).2.2.2) hex
    have hi_t := h₁.2.1 I₁[i] (List.getElem_mem hi_lt)
    have hbi_lt : I₁[i].2.2.1 < b₂ := by
      rcases i with _ | j
      · rwa [h₁.first_start]
      · have hprev_le : I₁[j].2.2.2 ≤ b₂ := hi_min j (Nat.lt_succ_self j)
        have hov := h₁.2.2.2.2 j hi_lt
        rw [sliceOverlap_iff] at hov
        exact hov.2.1.trans_le hprev_le
    have hle := hZ₂cap.2 I₁[i].1 I₁[i].2.1 I₁[i].2.2.1 I₁[i].2.2.2 hi_t
      (by rw [sliceIntersect_iff]; omega)
    omega
  have hb_eq : bI = bJ := le_antisymm (hb_le hJ hI (by omega)) (hb_le hI hJ hinter)
  have hIr := hI.reverse
  have hJr := hJ.reverse
  have hinter_r : max (Ω.length - eI) (Ω.length - eJ) <
      min (Ω.length - bI) (Ω.length - bJ) := by
    have := hI.bounds.2.1; have := hJ.bounds.2.1; omega
  have he_eq : Ω.length - eI = Ω.length - eJ :=
    le_antisymm (hb_le hJr hIr (by omega)) (hb_le hIr hJr hinter_r)
  have := hI.bounds.2.1; have := hJ.bounds.2.1
  exact ⟨hb_eq, by omega⟩

end Islands

section WordFlipDef

variable {A : Type*}

/-- Index `k` lies inside some tight `{p, q}`-affix sequence in `Ω`. -/
def IsTightAtIndex (p q Ω : List A) (k : ℕ) : Prop :=
  ∃ isPre S b e, IsTightAffixSeqAt p q Ω isPre S b e ∧ b ≤ k ∧ k < e

/-- Index `k` lies inside the middle gap `[e₁, b₂)` of some tight capped-bridged pair `(Y, Z)` in
`Ω`. -/
def IsBridgeGapAtIndex (p q Ω : List A) (k : ℕ) : Prop :=
  ∃ Y Z b₁ e₁ b₂ e₂ α β γ,
    IsTightSufSeq p q Y ∧ IsTightPreSeq p q Z ∧
    IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ ∧ e₁ ≤ k ∧ k < b₂

/-- Pointwise letter selection defining `wordFlip p q Ω` at index `i`. -/
noncomputable def wordFlipAt (p q Ω : List A) (i : Fin Ω.length) : A := by
  classical
  exact
    let k := i.1
    if h1 : IsTightAtIndex p q Ω k then
      let isPre := h1.choose
      let S := h1.choose_spec.choose
      let b := h1.choose_spec.choose_spec.choose
      let e := h1.choose_spec.choose_spec.choose_spec.choose
      have hspec : IsTightAffixSeqAt p q Ω isPre S b e ∧ b ≤ k ∧ k < e :=
        h1.choose_spec.choose_spec.choose_spec.choose_spec
      have hlen : k - b < (flipAffixSeq p q isPre S).flatten.length := by
        rw [length_flatten_flipAffixSeq hspec.1.1.isAffixSeq.length_eq, hspec.1.2.length_eq]
        exact Nat.sub_lt_sub_right hspec.2.1 hspec.2.2
      (flipAffixSeq p q isPre S).flatten[k - b]'hlen
    else if h2 : IsBridgeGapAtIndex p q Ω k then
      let Y := h2.choose
      let Z := h2.choose_spec.choose
      let b₁ := h2.choose_spec.choose_spec.choose
      let e₁ := h2.choose_spec.choose_spec.choose_spec.choose
      let h2_4 := h2.choose_spec.choose_spec.choose_spec.choose_spec
      let b₂ := h2_4.choose
      let e₂ := h2_4.choose_spec.choose
      let α := h2_4.choose_spec.choose_spec.choose
      let β := h2_4.choose_spec.choose_spec.choose_spec.choose
      let γ := h2_4.choose_spec.choose_spec.choose_spec.choose_spec.choose
      have hspec : IsTightSufSeq p q Y ∧ IsTightPreSeq p q Z ∧
          IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ ∧ e₁ ≤ k ∧ k < b₂ :=
        h2_4.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      have hlen : k - e₁ < (bridgeFlipGap p q Y Z α β γ).length := by
        rw [length_bridgeFlipGap hspec.1.1.1, hspec.2.2.1.2.2.2.1.length_eq]
        exact Nat.sub_lt_sub_right hspec.2.2.2.1 hspec.2.2.2.2
      (bridgeFlipGap p q Y Z α β γ)[k - e₁]'hlen
    else
      Ω[k]'i.2

/-- The Word Flip operator `Φ(Ω)` (`L1335–1345`, `L6207–6209`): flips all tight `{p, q}`-affix
sequences inside `Ω` and bridge-flips capped-bridged pairs, leaving all remaining letters fixed. -/
noncomputable def wordFlip (p q Ω : List A) : List A :=
  List.ofFn (wordFlipAt p q Ω)

@[simp] theorem length_wordFlip (p q Ω : List A) :
    (wordFlip p q Ω).length = Ω.length := by
  simp [wordFlip]

lemma getElem_wordFlip (p q Ω : List A) {k : ℕ} (hk : k < Ω.length) :
    (wordFlip p q Ω)[k]'(by rw [length_wordFlip]; exact hk) = wordFlipAt p q Ω ⟨k, hk⟩ := by
  simp [wordFlip]

lemma wordFlip_getElem_of_outside {p q Ω : List A} {k : ℕ} (hk : k < Ω.length)
    (h1 : ¬ IsTightAtIndex p q Ω k) (h2 : ¬ IsBridgeGapAtIndex p q Ω k) :
    (wordFlip p q Ω)[k]'(by rw [length_wordFlip]; exact hk) = Ω[k] := by
  rw [getElem_wordFlip p q Ω hk]
  simp [wordFlipAt, h1, h2]

private lemma slicesCoflip_getElem_eq {F₁ F₂ : List A} {b₁ e₁ b₂ e₂ k : ℕ}
    (hco : SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂)
    (hF₁ : F₁.length = e₁ - b₁) (hF₂ : F₂.length = e₂ - b₂)
    (hk₁ : b₁ ≤ k ∧ k < e₁) (hk₂ : b₂ ≤ k ∧ k < e₂) :
    F₁[k - b₁]'(by omega) = F₂[k - b₂]'(by omega) := by
  have hsub := hco.eq_on_subinterval (b := k) (e := k + 1)
    ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega⟩
  have hget := congrArg (fun L ↦ L[0]?) hsub
  have hg : ∀ (F : List A) (b e : ℕ) (hlen : F.length = e - b) (hbk : b ≤ k) (hke : k < e),
      (wordSlice F (k - b) (k + 1 - b))[0]? = some (F[k - b]'(by omega)) := by
    intro F b e hlen hbk hke
    rw [List.getElem?_eq_getElem (by rw [length_wordSlice_of_le F (by omega)]; omega)]
    simp [wordSlice_def]
  rw [hg F₁ b₁ e₁ hF₁ hk₁.1 hk₁.2, hg F₂ b₂ e₂ hF₂ hk₂.1 hk₂.2, Option.some.injEq] at hget
  exact hget

lemma wordFlip_getElem_of_tightAffixSeqAt {p q Ω : List A} {isPre : Bool} {S : List (List A)}
    {b e k : ℕ} (hco : AllowsTightCoflips p q Ω) (hS : IsTightAffixSeqAt p q Ω isPre S b e)
    (hbk : b ≤ k) (hke : k < e) :
    (wordFlip p q Ω)[k]'(by rw [length_wordFlip]; exact hke.trans_le hS.2.2.1) =
      (flipAffixSeq p q isPre S).flatten[k - b]'(by
        rw [length_flatten_flipAffixSeq hS.1.isAffixSeq.length_eq, hS.2.length_eq]; omega) := by
  have hk_Ω : k < Ω.length := hke.trans_le hS.2.2.1
  rw [getElem_wordFlip p q Ω hk_Ω]
  have h1 : IsTightAtIndex p q Ω k := ⟨isPre, S, b, e, hS, hbk, hke⟩
  dsimp only [wordFlipAt]
  rw [dite_eq_left h1]
  let isPre₀ := h1.choose
  let S₀ := h1.choose_spec.choose
  let b₀ := h1.choose_spec.choose_spec.choose
  let e₀ := h1.choose_spec.choose_spec.choose_spec.choose
  have hspec : IsTightAffixSeqAt p q Ω isPre₀ S₀ b₀ e₀ ∧ b₀ ≤ k ∧ k < e₀ :=
    h1.choose_spec.choose_spec.choose_spec.choose_spec
  have hcf := hco isPre₀ S₀ b₀ e₀ isPre S b e hspec.1 hS
  exact slicesCoflip_getElem_eq hcf
    (by rw [length_flatten_flipAffixSeq hspec.1.1.isAffixSeq.length_eq, hspec.1.2.length_eq])
    (by rw [length_flatten_flipAffixSeq hS.1.isAffixSeq.length_eq, hS.2.length_eq])
    ⟨hspec.2.1, hspec.2.2⟩ ⟨hbk, hke⟩

/-- Inside any tight `{p, q}`-affix sequence `S` at `[b, e)` in `Ω`, `wordFlip p q Ω` has slice
`(flipAffixSeq p q isPre S).flatten` (`L6277–6279`). -/
theorem wordFlip_slice_of_tightAffixSeqAt {p q Ω : List A} {isPre : Bool} {S : List (List A)}
    {b e : ℕ} (hco : AllowsTightCoflips p q Ω) (hS : IsTightAffixSeqAt p q Ω isPre S b e) :
    IsSliceAt (wordFlip p q Ω) (flipAffixSeq p q isPre S).flatten b e := by
  refine ⟨hS.2.1, by rw [length_wordFlip]; exact hS.2.2.1, ?_⟩
  have hwl : (wordSlice (wordFlip p q Ω) b e).length = e - b :=
    length_wordSlice_of_le _ (by rw [length_wordFlip]; exact hS.2.2.1)
  have hfl : (flipAffixSeq p q isPre S).flatten.length = e - b := by
    rw [length_flatten_flipAffixSeq hS.1.isAffixSeq.length_eq, hS.2.length_eq]
  refine List.ext_getElem (hwl.trans hfl.symm) fun d hd₁ hd₂ ↦ ?_
  rw [hwl] at hd₁
  have hg : (wordSlice (wordFlip p q Ω) b e)[d]'(by rw [hwl]; exact hd₁) =
      (wordFlip p q Ω)[b + d]'(by rw [length_wordFlip]; have := hS.2.2.1; omega) := by
    simp [wordSlice_def]
  rw [hg, wordFlip_getElem_of_tightAffixSeqAt hco hS (Nat.le_add_right b d) (by omega)]
  simp

/-- No index inside the gap `[e₁, b₂)` of a capped-bridged pair `(Y, Z)` in `Ω` lies inside any
tight `{p, q}`-affix sequence in `Ω`. -/
lemma not_isTightAtIndex_of_cappedBridged {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A} {k : ℕ}
    (hcb : IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ)
    (hek : e₁ ≤ k) (hkb : k < b₂) : ¬ IsTightAtIndex p q Ω k := by
  rintro ⟨isPre, R, bR, eR, hR, hbR_k, hk_eR⟩
  have hpq : p.length = q.length := hcb.2.2.2.2.1.1
  obtain ⟨_, hb₁_lt_e₁⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_false _ _ _).mpr hcb.1.1.1, hcb.1.1.2⟩
  obtain ⟨_, hb₂_lt_e₂⟩ :=
    affixSeqAt_len_ge_p ⟨(isAffixSeq_true _ _ _).mpr hcb.2.1.1.1, hcb.2.1.1.2⟩
  obtain ⟨hR_ge_p, _⟩ := affixSeqAt_len_ge_p hR.isAffixSeqAt
  have he₁_le_bR : e₁ ≤ bR := by
    by_contra hlt
    have hle := hcb.1.2 isPre R bR eR hR (by rw [sliceIntersect_iff]; omega)
    omega
  have heR_le_b₂ : eR ≤ b₂ := by
    by_contra hgt
    have hle := hcb.2.1.2 isPre R bR eR hR (by rw [sliceIntersect_iff]; omega)
    omega
  have htri := hcb.2.2.2.2.2.2.1
  have hβ_lt_p : β.length < p.length := by
    have hlen := htri.1.length_eq hpq
    have ha := List.length_pos_of_ne_nil htri.alpha_ne_nil
    have hg := List.length_pos_of_ne_nil htri.gamma_ne_nil
    simp only [List.length_append] at hlen; omega
  have hβ_len := hcb.2.2.2.1.length_eq
  omega

private lemma bridge_transfer_same_boundary {p q Ω : List A} {Y₁ Z₁ Y₂ Z₂ : List (List A)}
    {b₁ e₁ b₂ e₂ b₁' e₂' : ℕ} {α β γ : List A}
    (hc : IsCompatible p q)
    (hY₁ : IsSufSeqAt p q Ω Y₁ b₁ e₁) (hZ₁ : IsPreSeqAt p q Ω Z₁ b₂ e₂)
    (hY₂ : IsSufSeqAt p q Ω Y₂ b₁' e₁) (hZ₂ : IsPreSeqAt p q Ω Z₂ b₂ e₂')
    (hbr : IsBridge p q Y₁ Z₁ α β γ) :
    IsBridge p q Y₂ Z₂ α β γ := by
  have hpq : p.length = q.length := hc.length_eq
  obtain ⟨hY₁_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_false _ _ _).mpr hY₁.1, hY₁.2⟩
  obtain ⟨hY₂_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_false _ _ _).mpr hY₂.1, hY₂.2⟩
  obtain ⟨hZ₁_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_true _ _ _).mpr hZ₁.1, hZ₁.2⟩
  obtain ⟨hZ₂_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_true _ _ _).mpr hZ₂.1, hZ₂.2⟩
  have htri := hbr.2.2.1
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have ha_le_p : (flp p q α).length ≤ p.length := by rw [length_flp hpq]; omega
  have hg_le_p : (flp p q γ).length ≤ p.length := by rw [length_flp hpq]; omega
  have hfa_suf₂ : flp p q α <:+ Y₂.flatten := by
    rcases hbr.2.2.2.1 with ⟨l1, hl1⟩
    have hl1_len : l1.length = e₁ - b₁ - (flp p q α).length := by
      have := congrArg List.length hl1; rw [List.length_append, hY₁.2.length_eq] at this; omega
    have hw1 := wordSlice_wordSlice (w := Ω) (a := b₁) (b := e₁)
      (i := e₁ - b₁ - (flp p q α).length) (j := e₁ - b₁) (by omega)
    rw [hY₁.2.2.2, ← hY₁.2.length_eq, wordSlice_length_right, hY₁.2.length_eq, ← hl1,
      List.drop_left' hl1_len] at hw1
    have hw2 := wordSlice_wordSlice (w := Ω) (a := b₁') (b := e₁)
      (i := e₁ - b₁' - (flp p q α).length) (j := e₁ - b₁') (by omega)
    rw [hY₂.2.2.2, ← hY₂.2.length_eq, wordSlice_length_right, hY₂.2.length_eq] at hw2
    have heq_idx : b₁ + (e₁ - b₁ - (flp p q α).length) =
        b₁' + (e₁ - b₁' - (flp p q α).length) := by omega
    have hdrop : Y₂.flatten.drop (e₁ - b₁' - (flp p q α).length) = flp p q α := by
      rw [hw2, show b₁' + (e₁ - b₁') = b₁ + (e₁ - b₁) by omega, ← heq_idx, ← hw1]
    rw [← hdrop]; exact List.drop_suffix _ _
  have hfg_pre₂ : flp p q γ <+: Z₂.flatten := by
    have hp1 := List.prefix_iff_eq_take.mp hbr.2.2.2.2
    have hw1 := wordSlice_wordSlice (w := Ω) (a := b₂) (b := e₂)
      (i := 0) (j := (flp p q γ).length) (by omega)
    rw [hZ₁.2.2.2, wordSlice_zero_left, ← hp1, Nat.add_zero] at hw1
    have hw2 := wordSlice_wordSlice (w := Ω) (a := b₂) (b := e₂')
      (i := 0) (j := (flp p q γ).length) (by omega)
    rw [hZ₂.2.2.2, wordSlice_zero_left, Nat.add_zero] at hw2
    rw [hw1, ← hw2]; exact List.take_prefix _ _
  exact ⟨hY₂.1, hZ₂.1, htri, hfa_suf₂, hfg_pre₂⟩

private lemma dualBridgeWith_transfer_same_boundary {p q Ω : List A}
    {Y₁ Z₁ Y₂ Z₂ : List (List A)} {b₁ e₁ b₂ e₂ b₁' e₂' : ℕ}
    {α β γ γ₀ β₀ α₀ : List A} (hc : IsCompatible p q)
    (hY₁ : IsSufSeqAt p q Ω Y₁ b₁ e₁) (hZ₁ : IsPreSeqAt p q Ω Z₁ b₂ e₂)
    (hY₂ : IsSufSeqAt p q Ω Y₂ b₁' e₁) (hZ₂ : IsPreSeqAt p q Ω Z₂ b₂ e₂')
    (hdb : IsDualBridgeWith p q Y₁ Z₁ α β γ γ₀ β₀ α₀) :
    IsDualBridgeWith p q Y₂ Z₂ α β γ γ₀ β₀ α₀ := by
  have hpq : p.length = q.length := hc.length_eq
  have hbr₂ := bridge_transfer_same_boundary hc hY₁ hZ₁ hY₂ hZ₂ hdb.1
  have hc_dual := hdb.2.1.counterpart hc
  have hg₀_suf₁ : γ₀ <:+ Y₁.flatten := by
    have h1 := (hY₁.1.flp_suffix_iff hc (hc_dual.1.2.1.flp_isTwoWayBorder hpq)).mp
      hdb.2.2.2.2.2.1
    rwa [hc_dual.1.2.1.flp_flp hpq] at h1
  have ha₀_pre₁ : α₀ <+: Z₁.flatten := by
    have h1 := (hZ₁.1.flp_prefix_iff hc (hc_dual.1.2.2.1.flp_isTwoWayBorder hpq)).mp
      hdb.2.2.2.2.2.2
    rwa [hc_dual.1.2.2.1.flp_flp hpq] at h1
  have hbr_c₁ : IsBridge p q Y₁ Z₁ (flp p q γ₀) (mflp p q γ₀ β₀ α₀) (flp p q α₀) := by
    have hf := hdb.2.2.flip hc
    rwa [hY₁.1.flipSufSeq_flipSufSeq, hZ₁.1.flipPreSeq_flipPreSeq] at hf
  have hbr_c₂ := bridge_transfer_same_boundary hc hY₁ hZ₁ hY₂ hZ₂ hbr_c₁
  have hbr_c₂' := hbr_c₂.flip hc
  rw [hc_dual.1.2.1.flp_flp hpq, hc_dual.1.mflp_flip hpq, hc_dual.1.2.2.1.flp_flp hpq] at hbr_c₂'
  exact ⟨hbr₂, hdb.2.1, hbr_c₂'⟩

private lemma bridgeFlipGap_eq_same_boundary {p q Ω : List A}
    {Y₁ Z₁ Y₂ Z₂ : List (List A)} {b₁ e₁ b₂ e₂ b₁' e₂' : ℕ}
    {α₁ α₂ β γ₁ γ₂ : List A} (hc : IsCompatible p q) (hbn : β ≠ [])
    (hY₁ : IsSufSeqAt p q Ω Y₁ b₁ e₁) (hZ₁ : IsPreSeqAt p q Ω Z₁ b₂ e₂)
    (hY₂ : IsSufSeqAt p q Ω Y₂ b₁' e₁) (hZ₂ : IsPreSeqAt p q Ω Z₂ b₂ e₂')
    (hbr₁ : IsBridge p q Y₁ Z₁ α₁ β γ₁) (hbr₂ : IsBridge p q Y₂ Z₂ α₂ β γ₂) :
    bridgeFlipGap p q Y₁ Z₁ α₁ β γ₁ = bridgeFlipGap p q Y₂ Z₂ α₂ β γ₂ := by
  have hbr₂_on_1 := bridge_transfer_same_boundary hc hY₂ hZ₂ hY₁ hZ₁ hbr₂
  have heq1 := hbr₁.bridgeFlipGap_eq_of_beta_eq hc hbn hbr₂_on_1
  rw [heq1]
  by_cases hd₁ : IsDualBridge p q Y₁ Z₁ α₂ β γ₂
  · rcases hd₁ with ⟨γ₀, β₀, α₀, hdb₁⟩
    have hdb₂ := dualBridgeWith_transfer_same_boundary hc hY₁ hZ₁ hY₂ hZ₂ hdb₁
    rw [hdb₁.bridgeFlipGap_eq hc hbn, hdb₂.bridgeFlipGap_eq hc hbn]
  · have hd₂ : ¬ IsDualBridge p q Y₂ Z₂ α₂ β γ₂ := by
      rintro ⟨γ₀, β₀, α₀, hdb₂⟩
      exact hd₁ ⟨γ₀, β₀, α₀, dualBridgeWith_transfer_same_boundary hc hY₂ hZ₂ hY₁ hZ₁ hdb₂⟩
    rw [bridgeFlipGap_of_not_dual hd₁, bridgeFlipGap_of_not_dual hd₂]

private lemma cappedBridged_same_gap_of_inter {p q Ω : List A}
    {Y₁ Z₁ Y₂ Z₂ : List (List A)} {b₁ e₁ b₂ e₂ b₁' e₁' b₂' e₂' : ℕ}
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : List A} {k : ℕ}
    (hYt₁ : IsTightSufSeq p q Y₁) (hZt₁ : IsTightPreSeq p q Z₁)
    (hYt₂ : IsTightSufSeq p q Y₂) (hZt₂ : IsTightPreSeq p q Z₂)
    (hcb₁ : IsCappedBridgedWith p q Ω Y₁ Z₁ b₁ e₁ b₂ e₂ α₁ β₁ γ₁)
    (hcb₂ : IsCappedBridgedWith p q Ω Y₂ Z₂ b₁' e₁' b₂' e₂' α₂ β₂ γ₂)
    (hek₁ : e₁ ≤ k) (hkb₁ : k < b₂) (hek₂ : e₁' ≤ k) (hkb₂ : k < b₂') :
    e₁ = e₁' ∧ b₂ = b₂' ∧ β₁ = β₂ := by
  have hpq : p.length = q.length := hYt₁.1.1
  obtain ⟨hY₁_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_false _ _ _).mpr hYt₁.1, hcb₁.1.1.2⟩
  obtain ⟨hZ₁_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_true _ _ _).mpr hZt₁.1, hcb₁.2.1.1.2⟩
  obtain ⟨hY₂_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_false _ _ _).mpr hYt₂.1, hcb₂.1.1.2⟩
  obtain ⟨hZ₂_ge, _⟩ := affixSeqAt_len_ge_p ⟨(isAffixSeq_true _ _ _).mpr hZt₂.1, hcb₂.2.1.1.2⟩
  have hβ₁_lt : b₂ - e₁ < p.length := by
    have htri := hcb₁.2.2.2.2.2.2.1
    have hlen := htri.1.length_eq hpq
    have ha := List.length_pos_of_ne_nil htri.alpha_ne_nil
    have hg := List.length_pos_of_ne_nil htri.gamma_ne_nil
    have hb := hcb₁.2.2.2.1.length_eq
    simp only [List.length_append] at hlen; omega
  have hβ₂_lt : b₂' - e₁' < p.length := by
    have htri := hcb₂.2.2.2.2.2.2.1
    have hlen := htri.1.length_eq hpq
    have ha := List.length_pos_of_ne_nil htri.alpha_ne_nil
    have hg := List.length_pos_of_ne_nil htri.gamma_ne_nil
    have hb := hcb₂.2.2.2.1.length_eq
    simp only [List.length_append] at hlen; omega
  have he₁_eq : e₁ = e₁' := by
    rcases lt_trichotomy e₁ e₁' with hlt | rfl | hgt
    · exfalso
      have hle := hcb₁.1.2 false Y₂ b₁' e₁'
        ⟨(isTightAffixSeq_false _ _ _).mpr hYt₂, hcb₂.1.1.2⟩
        (by rw [sliceIntersect_iff]; omega)
      omega
    · rfl
    · exfalso
      have hle := hcb₂.1.2 false Y₁ b₁ e₁
        ⟨(isTightAffixSeq_false _ _ _).mpr hYt₁, hcb₁.1.1.2⟩
        (by rw [sliceIntersect_iff]; omega)
      omega
  have hb₂_eq : b₂ = b₂' := by
    rcases lt_trichotomy b₂ b₂' with hlt | rfl | hgt
    · exfalso
      have hle := hcb₂.2.1.2 true Z₁ b₂ e₂
        ⟨(isTightAffixSeq_true _ _ _).mpr hZt₁, hcb₁.2.1.1.2⟩
        (by rw [sliceIntersect_iff]; omega)
      omega
    · rfl
    · exfalso
      have hle := hcb₁.2.1.2 true Z₂ b₂' e₂'
        ⟨(isTightAffixSeq_true _ _ _).mpr hZt₂, hcb₂.2.1.1.2⟩
        (by rw [sliceIntersect_iff]; omega)
      omega
  subst he₁_eq hb₂_eq
  exact ⟨rfl, rfl, hcb₁.2.2.2.1.2.2.symm.trans hcb₂.2.2.2.1.2.2⟩

lemma wordFlip_getElem_of_cappedBridged {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A} {k : ℕ}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ)
    (hek : e₁ ≤ k) (hkb : k < b₂) :
    (wordFlip p q Ω)[k]'(by
      rw [length_wordFlip]; exact hkb.trans_le (hcb.2.1.1.2.1.trans hcb.2.1.1.2.2.1)) =
      (bridgeFlipGap p q Y Z α β γ)[k - e₁]'(by
        rw [length_bridgeFlipGap hc.length_eq, hcb.2.2.2.1.length_eq]; omega) := by
  have hk_Ω : k < Ω.length := hkb.trans_le (hcb.2.1.1.2.1.trans hcb.2.1.1.2.2.1)
  rw [getElem_wordFlip p q Ω hk_Ω]
  have hnot1 : ¬ IsTightAtIndex p q Ω k := not_isTightAtIndex_of_cappedBridged hcb hek hkb
  have h2 : IsBridgeGapAtIndex p q Ω k := ⟨Y, Z, b₁, e₁, b₂, e₂, α, β, γ, hYt, hZt, hcb, hek, hkb⟩
  dsimp only [wordFlipAt]
  rw [dite_eq_right hnot1, dite_eq_left h2]
  let Y₀ := h2.choose
  let Z₀ := h2.choose_spec.choose
  let b₁₀ := h2.choose_spec.choose_spec.choose
  let e₁₀ := h2.choose_spec.choose_spec.choose_spec.choose
  let h2_4 := h2.choose_spec.choose_spec.choose_spec.choose_spec
  let b₂₀ := h2_4.choose
  let e₂₀ := h2_4.choose_spec.choose
  let α₀ := h2_4.choose_spec.choose_spec.choose
  let β₀ := h2_4.choose_spec.choose_spec.choose_spec.choose
  let γ₀ := h2_4.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec : IsTightSufSeq p q Y₀ ∧ IsTightPreSeq p q Z₀ ∧
      IsCappedBridgedWith p q Ω Y₀ Z₀ b₁₀ e₁₀ b₂₀ e₂₀ α₀ β₀ γ₀ ∧ e₁₀ ≤ k ∧ k < b₂₀ :=
    h2_4.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨he₁_eq, hb₂_eq, hβ_eq⟩ := cappedBridged_same_gap_of_inter
    hspec.1 hspec.2.1 hYt hZt hspec.2.2.1 hcb hspec.2.2.2.1 hspec.2.2.2.2 hek hkb
  have hbn : β ≠ [] := hcb.beta_ne_nil
  have hbg_eq := bridgeFlipGap_eq_same_boundary hc hbn
    (he₁_eq ▸ hspec.2.2.1.1.1) (hb₂_eq ▸ hspec.2.2.1.2.1.1) hcb.1.1 hcb.2.1.1
    (hβ_eq ▸ hspec.2.2.1.2.2.2.2) hcb.2.2.2.2
  have hget_eq : ∀ {L₁ L₂ : List A} {i₁ i₂ : ℕ} (hL : L₁ = L₂) (hi : i₁ = i₂)
      (h₁ : i₁ < L₁.length) (h₂ : i₂ < L₂.length), L₁[i₁]'h₁ = L₂[i₂]'h₂ := by
    intro _ _ _ _ hL hi _ _; subst hL hi; rfl
  exact hget_eq
    (show bridgeFlipGap p q Y₀ Z₀ α₀ β₀ γ₀ = bridgeFlipGap p q Y Z α β γ by
      rw [hβ_eq]; exact hbg_eq)
    (show k - e₁₀ = k - e₁ by rw [he₁_eq]) _ _

/-- On the gap `[e₁, b₂)` of any tight capped-bridged pair `(Y, Z)` in `Ω`, `wordFlip p q Ω` has
slice `bridgeFlipGap p q Y Z α β γ`. -/
theorem wordFlip_slice_of_cappedBridged {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A}
    (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ) :
    IsSliceAt (wordFlip p q Ω) (bridgeFlipGap p q Y Z α β γ) e₁ b₂ := by
  have hb₂_Ω : b₂ ≤ Ω.length := hcb.2.1.1.2.1.trans hcb.2.1.1.2.2.1
  refine ⟨hcb.2.2.1, by rw [length_wordFlip]; exact hb₂_Ω, ?_⟩
  have hwl : (wordSlice (wordFlip p q Ω) e₁ b₂).length = b₂ - e₁ :=
    length_wordSlice_of_le _ (by rw [length_wordFlip]; exact hb₂_Ω)
  have hbl : (bridgeFlipGap p q Y Z α β γ).length = b₂ - e₁ := by
    rw [length_bridgeFlipGap hc.length_eq, hcb.2.2.2.1.length_eq]
  refine List.ext_getElem (hwl.trans hbl.symm) fun d hd₁ hd₂ ↦ ?_
  rw [hwl] at hd₁
  have hg : (wordSlice (wordFlip p q Ω) e₁ b₂)[d]'(by rw [hwl]; exact hd₁) =
      (wordFlip p q Ω)[e₁ + d]'(by rw [length_wordFlip]; omega) := by
    simp [wordSlice_def]
  rw [hg, wordFlip_getElem_of_cappedBridged hc hYt hZt hcb (Nat.le_add_right e₁ d) (by omega)]
  simp

lemma bridgeFlipGap_reverse {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α β γ : List A} (hbn : β ≠ []) (hbr : IsBridge p q Y Z α β γ) :
    (bridgeFlipGap p q Y Z α β γ).reverse =
      bridgeFlipGap p.reverse q.reverse (revWordSeq Z) (revWordSeq Y)
        γ.reverse β.reverse α.reverse := by
  have hpq : p.length = q.length := hc.length_eq
  by_cases hd : IsDualBridge p q Y Z α β γ
  · rcases hd with ⟨γ₀, β₀, α₀, hdb⟩
    rw [hdb.bridgeFlipGap_eq hc hbn,
      hdb.reverse.bridgeFlipGap_eq hc.reverse (by simp [hbn])]
  · have hdr : ¬ IsDualBridge p.reverse q.reverse (revWordSeq Z) (revWordSeq Y)
        γ.reverse β.reverse α.reverse :=
      fun h ↦ hd (isDualBridge_reverse_iff.mp h)
    rw [bridgeFlipGap_of_not_dual hd, bridgeFlipGap_of_not_dual hdr,
      ← mflp_reverse hpq hbr.2.2.1.1]

/-- Exact reversal equivariance of `wordFlip`: `(Φ_{p, q}(Ω))^R = Φ_{p^R, q^R}(Ω^R)`. -/
theorem wordFlip_reverse {p q Ω : List A} (hc : IsCompatible p q)
    (hco : AllowsTightCoflips p q Ω) :
    (wordFlip p q Ω).reverse = wordFlip p.reverse q.reverse Ω.reverse := by
  have hco_r : AllowsTightCoflips p.reverse q.reverse Ω.reverse := hco.reverse
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_reverse, length_wordFlip] at hk₁ hk₂
  rw [List.getElem_reverse (by rw [List.length_reverse, length_wordFlip]; exact hk₁)]
  let k' := Ω.length - 1 - k
  have hk' : k' < Ω.length := by omega
  have hget_k' : (wordFlip p q Ω)[(wordFlip p q Ω).length - 1 - k]'(by
      rw [length_wordFlip]; omega) =
      (wordFlip p q Ω)[k']'(by rw [length_wordFlip]; exact hk') := by
    congr 1; rw [length_wordFlip]
  rw [hget_k']
  by_cases h1 : IsTightAtIndex p q Ω k'
  · rcases h1 with ⟨isPre, S, b, e, hS, hbk', hk'e⟩
    rw [wordFlip_getElem_of_tightAffixSeqAt hco hS hbk' hk'e]
    have hSr := (isTightAffixSeqAt_reverse_iff hS.2.1 hS.2.2.1).mpr hS
    have hbk_r : Ω.length - e ≤ k := by omega
    have hke_r : k < Ω.length - b := by omega
    rw [wordFlip_getElem_of_tightAffixSeqAt hco_r hSr hbk_r hke_r]
    have hrev_f : (flipAffixSeq p.reverse q.reverse (!isPre) (revWordSeq S)).flatten =
        (flipAffixSeq p q isPre S).flatten.reverse := by
      rw [← flipAffixSeq_reverse, flatten_revWordSeq]
    have hlen_f : (flipAffixSeq p q isPre S).flatten.length = e - b := by
      rw [length_flatten_flipAffixSeq hc.length_eq, hS.2.length_eq]
    have he_Ω : e ≤ Ω.length := hS.2.2.1
    simp only [hrev_f, List.getElem_reverse]
    congr 1; dsimp only [k'] at *; omega
  · by_cases h2 : IsBridgeGapAtIndex p q Ω k'
    · rcases h2 with ⟨Y, Z, b₁, e₁, b₂, e₂, α, β, γ, hYt, hZt, hcb, he₁k', hk'b₂⟩
      rw [wordFlip_getElem_of_cappedBridged hc hYt hZt hcb he₁k' hk'b₂]
      have hcb_r := hcb.reverse
      have hYt_r := isTightPreSeq_iff_isTightSufSeq_reverse.mp hZt
      have hZt_r : IsTightPreSeq p.reverse q.reverse (revWordSeq Y) :=
        isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYt)
      have he₂_Ω : e₂ ≤ Ω.length := hcb.2.1.1.2.2.1
      have hb₂_e₂ : b₂ ≤ e₂ := hcb.2.1.1.2.1
      have hek_r : Ω.length - b₂ ≤ k := by omega
      have hkb_r : k < Ω.length - e₁ := by omega
      rw [wordFlip_getElem_of_cappedBridged hc.reverse hYt_r hZt_r hcb_r hek_r hkb_r]
      have hbl : (bridgeFlipGap p q Y Z α β γ).length = b₂ - e₁ := by
        rw [length_bridgeFlipGap hc.length_eq, hcb.2.2.2.1.length_eq]
      simp only [← bridgeFlipGap_reverse hc hcb.beta_ne_nil hcb.2.2.2.2, List.getElem_reverse]
      congr 1; dsimp only [k'] at *; omega
    · rw [wordFlip_getElem_of_outside hk' h1 h2]
      have hnot1_r : ¬ IsTightAtIndex p.reverse q.reverse Ω.reverse k := by
        rintro ⟨ip, Sr, br, er, hSr, hbr_k, hk_er⟩
        have hSr' := (isTightAffixSeqAt_reverse_iff (p := p.reverse) (q := q.reverse)
          (Ω := Ω.reverse) hSr.2.1 hSr.2.2.1).mpr hSr
        simp only [List.reverse_reverse, List.length_reverse] at hSr'
        have her_Ω : er ≤ Ω.length := by simpa using hSr.2.2.1
        exact h1 ⟨!ip, revWordSeq Sr, Ω.length - er, Ω.length - br, hSr', by omega, by omega⟩
      have hnot2_r : ¬ IsBridgeGapAtIndex p.reverse q.reverse Ω.reverse k := by
        rintro ⟨Yr, Zr, b₁r, e₁r, b₂r, e₂r, ar, br, gr, hYrt, hZrt, hcbr, hek_r, hkb_r⟩
        have hcbr' := hcbr.reverse
        simp only [List.reverse_reverse, List.length_reverse] at hcbr'
        have he₂r_Ω : e₂r ≤ Ω.length := by simpa using hcbr.2.1.1.2.2.1
        have hb₂r_e₂r : b₂r ≤ e₂r := hcbr.2.1.1.2.1
        exact h2 ⟨revWordSeq Zr, revWordSeq Yr, Ω.length - e₂r, Ω.length - b₂r,
          Ω.length - e₁r, Ω.length - b₁r, gr.reverse, br.reverse, ar.reverse,
          by simpa using isTightPreSeq_iff_isTightSufSeq_reverse.mp hZrt,
          isTightPreSeq_iff_isTightSufSeq_reverse.mpr (by simpa using hYrt),
          hcbr', by omega, by omega⟩
      rw [wordFlip_getElem_of_outside (by rw [List.length_reverse]; exact hk₁) hnot1_r hnot2_r,
        List.getElem_reverse (by rw [List.length_reverse]; exact hk₁)]

end WordFlipDef

end Papers.arxiv_2610_31967
