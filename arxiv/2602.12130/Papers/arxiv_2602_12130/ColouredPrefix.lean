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
public import Papers.arxiv_2602_12130.ColouredTree
public import Papers.arxiv_2602_12130.TreeGeneratingFunction

import Mathlib.Tactic.FinCases

/-!
# Coloured Prefix Bijection (Proposition 10) and Inversion Sequence Basis Types

This module formalizes Proposition 10, Figure 2, the EGF and total-count corollaries for
patterns satisfying
`ρ[0] = mdd(ρ) = m`, and Section 5.2 (: inversion sequence basis types
`ISBT`, infinite-family rows of Table 2, explicit examples, and the `0312` length-range erratum)
from Benjamin Testart, *On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`).
All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `minimalInvSeqEquivColouredInvSeq`: explicit bijection between `ρ`-minimal inversion sequences
  of length `n + |ρ|` and `ColouredInvSeq n m` when `ρ[0] = mdd(ρ) = m`.
- `prop_coloured_prefix`, `card_minimalInvSeq_eq_card_colouredTree`,
  `card_minimalInvSeq_eq_coeff_egf`, `card_minimalInvSeq_total_eq_sum`: cardinality, tree, EGF,
  and OEIS A393524 sum corollaries.
- `fig_coloured_prefix_witness`: verification of Figure 2.
- `isbt`, `isbt_eq_singleton_one_iff`, `isbt_of_head_eq_mdd`, `isbt_head_eq_mdd_zero` through
  `isbt_head_eq_mdd_four`, `isbt_10`, `isbt_0201`, `isbt_0312`, `isbt_0312_length_range_errata`:
  inversion sequence basis types, Table 2 infinite families, explicit computations, and the
  refutation of the literal `[4, 6]` length range stated for `0312` on line 648.

## Source correspondence

- `main.tex`:
  - Lines 392–429: `minimalInvSeqEquivColouredInvSeq`,
    `prop_coloured_prefix`.
  - Lines 430–490: `fig_coloured_prefix_witness`.
  - Line 594: `card_minimalInvSeq_eq_card_colouredTree`, `card_minimalInvSeq_eq_coeff_egf`,
    `card_minimalInvSeq_total_eq_sum`.
  - Lines 648–759: `isbt`,
    `isbt_eq_singleton_one_iff`, `isbt_of_head_eq_mdd`, `isbt_head_eq_mdd_zero`..`_four`,
    `isbt_10`, `isbt_0201`, `isbt_0312`, `isbt_0312_length_range_errata`.

## Formalization Notes

- On `main.tex` line 648 (`arXiv:2602.12130`), for `ρ = 0312` (`|ρ| = 4`, `mdd(ρ) = 2`), the
  prose states that the length of every `0312`-minimal inversion sequence is between `4` and `6`
  (6 of length 4, 5 of length 5, none of length 6). By Corollary  the actual
  length range is `[|ρ| + mdd(ρ), |ρ| + 2 * mdd(ρ)] = [6, 8]`, with `6` of length 6, `5` of
  length 7, `0` of length 8, and `0` of lengths 4 and 5 (`isbt_0312_length_range_errata`).
-/

public section

namespace Papers.arxiv_2602_12130

/-- Classical decidability of `IsMinimalInvSeq ρ σ`, equipping fixed-length subtypes of minimal
inversion sequences with canonical `Fintype` instances. -/
noncomputable instance instDecidableIsMinimalInvSeq (ρ σ : List ℕ) :
    Decidable (IsMinimalInvSeq ρ σ) :=
  Classical.propDecidable _

/-! ### Helper Lemmas for Proposition 10 -/

private lemma card_blue_add_card_red_fin {n : ℕ} (c : Fin n → SeqColour) :
    (Finset.univ.filter fun v ↦ c v = .blue).card +
      (Finset.univ.filter fun v ↦ c v = .red).card = n := by
  simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
  simp [show ∀ v : Fin n, (if c v = .blue then 1 else 0) + (if c v = .red then 1 else 0) = 1
    from fun v ↦ by cases c v <;> decide]

private lemma count_eq_card_filter_fin_prefix (l : List ℕ) (v : ℕ) :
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

private lemma count_eq_card_filter_fin {l : List ℕ} {n : ℕ} (hl : l.length = n) (v : ℕ) :
    l.count v = (Finset.univ.filter fun i : Fin n ↦ l[i.1]'(hl ▸ i.2) = v).card := by
  subst hl; exact count_eq_card_filter_fin_prefix l v

private lemma card_filter_fin_Ico {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b).card = b - a := by
  have h := Finset.card_bij (s := Finset.univ.filter fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b)
    (t := Finset.Ico a b) (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
  rwa [Nat.card_Ico] at h

private lemma distCount_of_isCayleyPerm {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) :
    distCount ρ = seqMax ρ + 1 := by
  rw [distCount_def]
  have hset : ρ.toFinset = Finset.range (seqMax ρ + 1) := by
    ext v; rw [List.mem_toFinset, Finset.mem_range, Nat.lt_succ_iff]
    exact (isCayleyPerm_iff_mem_iff_le_seqMax hρ_ne).mp hρ v
  rw [hset, Finset.card_range]

private lemma isMinimalInvSeq_ipSet {ρ σ : List ℕ} (hmin : IsMinimalInvSeq ρ σ) :
    IsInvSeq σ ∧ IsCayleyPerm σ ∧ ContainsPattern ρ σ :=
  mem_ipSet_iff.mp ((isMinimalInvSeq_def ρ σ).mp hmin).1

private lemma sub_le_orderEmb_sub_aux {m n : ℕ} (r : Fin m ↪o Fin n) {a b : Fin m} :
    b.1 - a.1 ≤ (r b).1 - (r a).1 := by
  have hsub : ((Finset.Ico a.1 b.1).attach.image fun t ↦
      (r ⟨t.1, lt_trans (Finset.mem_Ico.mp t.2).2 b.2⟩).1) ⊆ Finset.Ico (r a).1 (r b).1 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨t, ht⟩, _, rfl⟩
    rw [Finset.mem_Ico] at ht ⊢
    exact ⟨r.le_iff_le.mpr (Fin.le_def.mpr ht.1), r.lt_iff_lt.mpr (Fin.lt_def.mpr ht.2)⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ (fun _ _ h ↦
    Subtype.ext (Fin.mk.inj (r.injective (Fin.ext h)))),
    Finset.card_attach, Nat.card_Ico, Nat.card_Ico] at hc

private lemma head_sat_unique_occ {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) {m n : ℕ}
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m)
    (hlen : σ.length = n + ρ.length) (hmin : IsMinimalInvSeq ρ σ)
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r) :
    (∀ j : Fin ρ.length, (r j).1 = n + j.1) ∧
      (∀ i : Fin σ.length, n ≤ σ[i.1] → n ≤ i.1) ∧
      σ[n]'(by have := List.length_pos_of_ne_nil hρ_ne; omega) = n := by
  have hσ_inv : IsInvSeq σ := (isMinimalInvSeq_ipSet hmin).1
  have hρ_pos : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
  let l : ℕ := ρ.length - 1
  have hsat0 : (⟨ρ.length - 1 - l, by omega⟩ : Fin ρ.length) ∈ satPositions ρ := by
    rw [mem_satPositions_iff]; simp [l, hmdd, hhead]
  have hprop := prop_sat_pattern hρ_ne hρ hσ_inv hmin (by dsimp [l]; omega) hsat0 hr
  have hr_eq : ∀ j : Fin ρ.length, (r j).1 = n + j.1 := fun j ↦ by
    have h2 := hprop.2.1 (ρ.length - 1 - j.1) (by dsimp [l]; omega)
    have hidx : ρ.length - 1 - (ρ.length - 1 - j.1) = j.1 := by have := j.2; omega
    have hsub : σ.length - 1 - (ρ.length - 1 - j.1) = n + j.1 := by have := j.2; omega
    simpa [hidx, hsub] using h2
  have hσn : σ[n]'(by omega) = n := by
    have hsatn := mem_satPositions_iff.mp hprop.2.2
    have hmdd_σ : mdd σ = 0 := (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv
    simpa [show σ.length - 1 - l = n by dsimp [l]; omega, hmdd_σ] using hsatn
  have hge : ∀ i : Fin σ.length, n ≤ σ[i.1] → n ≤ i.1 := fun i hi ↦ by
    have hr0 : (r ⟨ρ.length - 1 - l, by omega⟩).1 = n := by
      simpa [show ρ.length - 1 - l = 0 by dsimp [l]; omega] using hr_eq ⟨0, hρ_pos⟩
    have hval0 : σ[(r ⟨ρ.length - 1 - l, by omega⟩).1] = n := by simpa [hr0] using hσn
    obtain ⟨j, hj⟩ := hprop.1 i (by rw [hval0]; exact hi)
    have : i.1 = (r j).1 := (congrArg Fin.val hj).symm
    rw [this, hr_eq j]; omega
  exact ⟨hr_eq, hge, hσn⟩

private lemma eq_of_card_filter_lt_eq {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (heq : (S.filter (· < a)).card = (S.filter (· < b)).card) : a = b := by
  have hlt : ∀ {x y : ℕ}, x ∈ S → x < y → (S.filter (· < x)).card < (S.filter (· < y)).card :=
    fun {x y} hx hxy ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          lt_trans (Finset.mem_filter.mp hz).2 hxy⟩,
        fun h ↦ by
          have : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
          rw [← h, Finset.mem_filter] at this; exact lt_irrefl _ this.2⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (hlt ha h) (by omega)
  · exact absurd (hlt hb h) (by omega)

private lemma eq_of_orderIso_and_toFinset_eq {ρ l₁ l₂ : List ℕ}
    (h1 : l₁.length = ρ.length) (h2 : l₂.length = ρ.length)
    (ho1 : ∀ i j : Fin ρ.length,
      ρ[i.1] < ρ[j.1] ↔ l₁[i.1]'(by omega) < l₁[j.1]'(by omega))
    (ho2 : ∀ i j : Fin ρ.length,
      ρ[i.1] < ρ[j.1] ↔ l₂[i.1]'(by omega) < l₂[j.1]'(by omega))
    (hset : l₁.toFinset = l₂.toFinset) : l₁ = l₂ := by
  classical
  have hrank : ∀ (l : List ℕ) (hl : l.length = ρ.length)
      (_ : ∀ i j : Fin ρ.length, ρ[i.1] < ρ[j.1] ↔ l[i.1]'(by omega) < l[j.1]'(by omega))
      (i : Fin ρ.length),
      (l.toFinset.filter (· < l[i.1]'(by omega))).card =
        (ρ.toFinset.filter (· < ρ[i.1])).card := fun l hl ho i ↦ by
    refine Finset.card_bij (fun y hy ↦
        let ex := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
        ρ[ex.choose]'(by have := ex.choose_spec.choose; omega)) (fun y hy ↦ ?_)
      (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun v hv ↦ ?_)
    · let ex := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
      have hj : ex.choose < ρ.length := by have := ex.choose_spec.choose; omega
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hj),
        (ho ⟨ex.choose, hj⟩ i).mpr (by simpa [ex.choose_spec.choose_spec] using
          (Finset.mem_filter.mp hy).2)⟩
    · let e₁ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hy₁).1)
      let e₂ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hy₂).1)
      have h1' := ho ⟨e₁.choose, by have := e₁.choose_spec.choose; omega⟩
        ⟨e₂.choose, by have := e₂.choose_spec.choose; omega⟩
      have h2' := ho ⟨e₂.choose, by have := e₂.choose_spec.choose; omega⟩
        ⟨e₁.choose, by have := e₁.choose_spec.choose; omega⟩
      dsimp only at heq h1' h2'
      rw [e₁.choose_spec.choose_spec, e₂.choose_spec.choose_spec] at h1' h2'; omega
    · obtain ⟨j, hj, rfl⟩ :=
        List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)
      have hmem : l[j]'(by omega) ∈ l.toFinset.filter (· < l[i.1]'(by omega)) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
          (ho ⟨j, hj⟩ i).mp (Finset.mem_filter.mp hv).2⟩
      refine ⟨l[j]'(by omega), hmem, ?_⟩
      let ex := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
      have h1' := ho ⟨ex.choose, by have := ex.choose_spec.choose; omega⟩ ⟨j, hj⟩
      have h2' := ho ⟨j, hj⟩ ⟨ex.choose, by have := ex.choose_spec.choose; omega⟩
      dsimp only at h1' h2' ⊢; rw [ex.choose_spec.choose_spec] at h1' h2'; omega
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi1 hi2
  refine eq_of_card_filter_lt_eq (hset ▸ List.mem_toFinset.mpr (List.getElem_mem hi1))
    (List.mem_toFinset.mpr (List.getElem_mem hi2)) ?_
  have hc1 := hrank l₁ h1 ho1 ⟨i, by omega⟩; rw [hset] at hc1
  exact hc1.trans (hrank l₂ h2 ho2 ⟨i, by omega⟩).symm

/-! ### Forward Map of Proposition 10 (`minimalToColoured`) -/

private lemma minimalToColoured_red_card {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    {m : ℕ} (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ)
    (σ : {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1}) :
    (Finset.univ.filter fun v : Fin n ↦
      (if v.1 ∈ σ.1.1.drop n then SeqColour.blue else .red) = .red).card = n - m := by
  classical
  let s := σ.1.1
  have hs_len : s.length = n + ρ.length := σ.1.2.1
  have hρ_pos : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
  have hs_ip := isMinimalInvSeq_ipSet σ.2
  obtain ⟨r, hr⟩ := (containsPattern_def ρ s).mp hs_ip.2.2
  obtain ⟨hr_eq, hge_n, hsn⟩ := head_sat_unique_occ hρ_ne hρ hhead hmdd hs_len σ.2 hr
  let suf : List ℕ := s.drop n
  let R : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    (if v.1 ∈ suf then SeqColour.blue else .red) = .red
  have hR_iff : ∀ v : Fin n, v ∈ R ↔ v.1 ∉ suf := fun v ↦ by simp [R]
  have hsuf_eq : suf = List.ofFn fun j : Fin ρ.length ↦ s[(r j).1] :=
    List.ext_getElem (by simp [suf, hs_len]) fun j _ hj2 ↦ by
      simp only [suf, List.getElem_drop, List.getElem_ofFn,
        hr_eq ⟨j, by simpa using hj2⟩]
  have hsuf_dist : suf.toFinset.card = distCount ρ := by
    rw [distCount_def, hsuf_eq, show (List.ofFn fun j : Fin ρ.length ↦ s[(r j).1]).toFinset =
        Finset.univ.image fun j : Fin ρ.length ↦ s[(r j).1] by ext v; simp [List.mem_ofFn]]
    have hbij : ∀ v : ℕ, v ∈ Finset.univ.image (fun j : Fin ρ.length ↦ s[(r j).1]) ↔
        ∃ j : Fin ρ.length, s[(r j).1] = v := by simp
    refine Finset.card_bij (fun v hv ↦ ρ[((hbij v).mp hv).choose.1])
      (fun _ _ ↦ List.mem_toFinset.mpr (List.getElem_mem _))
      (fun v₁ hv₁ v₂ hv₂ heq ↦ ((hbij v₁).mp hv₁).choose_spec.symm.trans
        (((isPatternOccurrence_eq_iff hr _ _).mp heq).trans ((hbij v₂).mp hv₂).choose_spec))
      fun u hu ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
    refine ⟨s[(r ⟨j, hj⟩).1], Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩,
      (isPatternOccurrence_eq_iff hr _ ⟨j, hj⟩).mpr
        (((hbij _).mp (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)).choose_spec)⟩
  have hdisj : Disjoint suf.toFinset (R.image Fin.val) := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
    exact (hR_iff v).mp hv (List.mem_toFinset.mp h1)
  have hunion : s.toFinset = suf.toFinset ∪ R.image Fin.val := by
    ext x; simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_image]
    refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxs : x ∈ suf
      · exact Or.inl hxs
      · right; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hilt : s[i] < n := by
          by_contra hge
          have hi_ge := hge_n ⟨i, hi⟩ (Nat.not_lt.mp hge)
          exact hxs (List.mem_iff_getElem.mpr ⟨i - n, by simp [suf, hs_len]; omega,
            by simp [suf, Nat.add_sub_cancel' hi_ge]⟩)
        exact ⟨⟨s[i], hilt⟩, (hR_iff ⟨s[i], hilt⟩).mpr hxs, rfl⟩
    · rcases h with hxs | ⟨v, _, rfl⟩
      · exact List.mem_of_mem_drop hxs
      · exact (isCayleyPerm_def s).mp hs_ip.2.1 (s[n]'(by omega)) (List.getElem_mem _) v.1
          (by rw [hsn]; exact v.2)
  have hcard_s : distCount s = distCount ρ + R.card := by
    rw [distCount_def, hunion, Finset.card_union_of_disjoint hdisj, hsuf_dist,
      Finset.card_image_of_injective _ Fin.val_injective]
  have hlem := lem_len_dist_mdd_add hρ_ne hρ σ.2
  rw [show distCount σ.1.1 = distCount s from rfl, hs_len, hmdd] at hlem
  change R.card = n - m; omega

private def minimalToColoured {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    {m : ℕ} (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ)
    (σ : {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1}) : ColouredInvSeq n m where
  seq := ⟨σ.1.1.take n, by simp [σ.1.2.1], (isInvSeq_def _).mpr fun i hi ↦ by
    have hi_n : i < n := by simp only [List.length_take, σ.1.2.1] at hi; omega
    simpa [List.getElem_take] using (isInvSeq_def σ.1.1).mp σ.1.2.2 i (by have := σ.1.2.1; omega)⟩
  colour v := if v.1 ∈ σ.1.1.drop n then .blue else .red
  blue_card := by
    have hred := minimalToColoured_red_card hρ_ne hρ hhead hmdd n σ
    have hsum := card_blue_add_card_red_fin (fun v : Fin n ↦
      if v.1 ∈ σ.1.1.drop n then SeqColour.blue else .red)
    have hbd := (corol_length hρ_ne hρ σ.2).1
    rw [σ.1.2.1, hmdd] at hbd; omega
  red_card := minimalToColoured_red_card hρ_ne hρ hhead hmdd n σ
  red_mult v hv := by
    let s := σ.1.1
    have hs_len : s.length = n + ρ.length := σ.1.2.1
    have hρ_pos : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
    have hn_lt : n < s.length := by omega
    have hs_ip := isMinimalInvSeq_ipSet σ.2
    obtain ⟨r, hr⟩ := (containsPattern_def ρ s).mp hs_ip.2.2
    obtain ⟨hr_eq, _, hsn⟩ := head_sat_unique_occ hρ_ne hρ hhead hmdd hs_len σ.2 hr
    have hv_not_suf : v.1 ∉ s.drop n := fun hmem ↦ by
      change (if v.1 ∈ s.drop n then SeqColour.blue else .red) = .red at hv
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hv; cases hv
    have hv_mem_s : v.1 ∈ s :=
      (isCayleyPerm_def s).mp hs_ip.2.1 (s[n]'hn_lt) (List.getElem_mem hn_lt) v.1
        (by rw [hsn]; exact v.2)
    have hv_not_r : ∀ j : Fin ρ.length, s[(r j).1] ≠ v.1 := fun j hj ↦ hv_not_suf (hj ▸
      List.mem_iff_getElem.mpr ⟨j.1, by simp [hs_len, j.2], by simp [List.getElem_drop, hr_eq j]⟩)
    have hchar := (prop_minimal_characterization hρ_ne σ.1.2.2 hs_ip.2.1 hs_ip.2.2).mp σ.2 r hr
    have hcnt : 2 ≤ s.count v.1 := hchar.2 v.1 hv_mem_s hv_not_r
    have hcnt_pre : 2 ≤ (s.take n).count v.1 := by
      have hsplit : s = s.take n ++ s.drop n := (List.take_append_drop n s).symm
      rw [hsplit, List.count_append, List.count_eq_zero.mpr hv_not_suf, add_zero] at hcnt
      exact hcnt
    rwa [count_eq_card_filter_fin (by simp [hs_len] : (s.take n).length = n)] at hcnt_pre

/-! ### Inverse Map of Proposition 10 (`colouredToMinimal`) -/

private def redValSet {n m : ℕ} (α : ColouredInvSeq n m) : Finset ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ α.colour v = .red).image Fin.val

private lemma card_redValSet {n m : ℕ} (α : ColouredInvSeq n m) :
    (redValSet α).card = n - m := by
  rw [redValSet, Finset.card_image_of_injective _ Fin.val_injective, α.red_card]

private lemma mem_redValSet_iff {n m : ℕ} (α : ColouredInvSeq n m) (x : ℕ) :
    x ∈ redValSet α ↔ ∃ hx : x < n, α.colour ⟨x, hx⟩ = .red := by
  simp only [redValSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨h ▸ v.2, by rwa [show (⟨x, h ▸ v.2⟩ : Fin n) = v from Fin.ext h.symm]⟩,
    fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩

private def blueTargetSet {n m : ℕ} (α : ColouredInvSeq n m) (M : ℕ) : Finset ℕ :=
  Finset.range (M + 1 + (n - m)) \ redValSet α

private lemma card_blueTargetSet {n m : ℕ} (α : ColouredInvSeq n m) {M : ℕ} (hM : m ≤ M) :
    (blueTargetSet α M).card = M + 1 := by
  have hm_le_n : m ≤ n := α.le_length
  have hsub : redValSet α ⊆ Finset.range (M + 1 + (n - m)) := fun x hx ↦ by
    obtain ⟨hx_lt, _⟩ := (mem_redValSet_iff α x).mp hx
    exact Finset.mem_range.mpr (by omega)
  rw [blueTargetSet, Finset.card_sdiff_of_subset hsub, Finset.card_range, card_redValSet]; omega

private def shiftVal {n m : ℕ} (α : ColouredInvSeq n m) {M : ℕ} (hM : m ≤ M) (x : ℕ) : ℕ :=
  if hx : x ≤ M then
    ((blueTargetSet α M).orderIsoOfFin (card_blueTargetSet α hM) ⟨x, Nat.lt_succ_of_le hx⟩).1
  else x + (n - m)

private lemma shiftVal_of_le {n m : ℕ} (α : ColouredInvSeq n m) {M : ℕ} (hM : m ≤ M)
    {x : ℕ} (hx : x ≤ M) :
    shiftVal α hM x = ((blueTargetSet α M).orderIsoOfFin
      (card_blueTargetSet α hM) ⟨x, Nat.lt_succ_of_le hx⟩).1 := by
  simp only [shiftVal, hx, ↓reduceDIte]

private lemma shiftVal_mem {n m : ℕ} (α : ColouredInvSeq n m) {M : ℕ} (hM : m ≤ M)
    {x : ℕ} (hx : x ≤ M) : shiftVal α hM x ∈ blueTargetSet α M := by
  rw [shiftVal_of_le α hM hx]
  exact ((blueTargetSet α M).orderIsoOfFin (card_blueTargetSet α hM) ⟨x, Nat.lt_succ_of_le hx⟩).2

private lemma shiftVal_lt_iff {n m : ℕ} (α : ColouredInvSeq n m) {M : ℕ} (hM : m ≤ M)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) : shiftVal α hM x < shiftVal α hM y ↔ x < y := by
  rw [shiftVal_of_le α hM hx, shiftVal_of_le α hM hy]
  let e := (blueTargetSet α M).orderIsoOfFin (card_blueTargetSet α hM)
  exact (e.lt_iff_lt (x := ⟨x, Nat.lt_succ_of_le hx⟩) (y := ⟨y, Nat.lt_succ_of_le hy⟩)).trans
    Fin.mk_lt_mk

private lemma card_filter_lt_orderIsoOfFin {S : Finset ℕ} {k : ℕ} (hk : S.card = k) (i : Fin k) :
    (S.filter (· < (S.orderIsoOfFin hk i).1)).card = i.1 := by
  let e := S.orderIsoOfFin hk
  have himg : S.filter (· < (e i).1) =
      (Finset.univ : Finset (Fin i.1)).image fun j ↦ (e ⟨j.1, lt_trans j.2 i.2⟩).1 := by
    ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hwS, hwlt⟩
      let j := e.symm ⟨w, hwS⟩
      have hj_val : (e j).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwS⟩)
      have hj_lt : j.1 < i.1 := Fin.mk_lt_mk.mp (e.lt_iff_lt.mp (hj_val.symm ▸ hwlt))
      exact ⟨⟨j.1, hj_lt⟩, by convert hj_val⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(e _).2, e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr j.2)⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ hab ↦
    Fin.ext (Fin.mk.inj (e.injective (Subtype.ext hab)))), Finset.card_univ, Fintype.card_fin]

private lemma shiftVal_le_add {n m : ℕ} (α : ColouredInvSeq n m) {M : ℕ} (hM : m ≤ M)
    {x : ℕ} (hx : x ≤ M) : shiftVal α hM x ≤ x + (n - m) := by
  have hflt : ((blueTargetSet α M).filter (· < shiftVal α hM x)).card = x := by
    rw [shiftVal_of_le α hM hx]
    exact card_filter_lt_orderIsoOfFin (card_blueTargetSet α hM) ⟨x, Nat.lt_succ_of_le hx⟩
  have hsub : Finset.range (shiftVal α hM x) ⊆
      (blueTargetSet α M).filter (· < shiftVal α hM x) ∪ redValSet α := fun w hw ↦ by
    rw [Finset.mem_range] at hw
    by_cases hwr : w ∈ redValSet α
    · exact Finset.mem_union_right _ hwr
    · have htop : shiftVal α hM x < M + 1 + (n - m) :=
        Finset.mem_range.mp (Finset.mem_sdiff.mp (shiftVal_mem α hM hx)).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (lt_trans hw htop), hwr⟩, hw⟩)
  have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  rwa [Finset.card_range, hflt, card_redValSet] at hc

private lemma shiftVal_eq_n {n m : ℕ} (α : ColouredInvSeq n m) {M : ℕ} (hM : m ≤ M) :
    shiftVal α hM m = n := by
  let S := blueTargetSet α M
  let e := S.orderIsoOfFin (card_blueTargetSet α hM)
  have hm_le_n : m ≤ n := α.le_length
  have hn_mem : n ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hr ↦ by
    obtain ⟨hlt, _⟩ := (mem_redValSet_iff α n).mp hr; omega⟩
  have hflt : (S.filter (· < n)).card = m := by
    have heq : S.filter (· < n) = Finset.range n \ redValSet α := by
      ext w; simp only [S, blueTargetSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
      exact ⟨fun ⟨⟨_, hnr⟩, hlt⟩ ↦ ⟨hlt, hnr⟩, fun ⟨hlt, hnr⟩ ↦ ⟨⟨by omega, hnr⟩, hlt⟩⟩
    have hsub : redValSet α ⊆ Finset.range n := fun w hw ↦
      Finset.mem_range.mpr ((mem_redValSet_iff α w).mp hw).1
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_range, card_redValSet]; omega
  let idx := e.symm ⟨n, hn_mem⟩
  have hidx_val : (e idx).1 = n := congrArg Subtype.val (e.apply_symm_apply ⟨n, hn_mem⟩)
  have hidx_eq : idx.1 = m := by
    have h := card_filter_lt_orderIsoOfFin (card_blueTargetSet α hM) idx
    change (S.filter (· < (e idx).1)).card = idx.1 at h
    rw [hidx_val, hflt] at h; exact h.symm
  rw [shiftVal_of_le α hM hM, show (⟨m, Nat.lt_succ_of_le hM⟩ : Fin (M + 1)) = idx from
    Fin.ext hidx_eq.symm]
  exact hidx_val

private lemma colouredToMinimal_unique_occ {ρ σ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    {m n : ℕ} (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m)
    (α : ColouredInvSeq n m) (hM : m ≤ seqMax ρ)
    (hσ : σ = α.seq.1 ++ ρ.map (shiftVal α hM)) (hσ_inv : IsInvSeq σ)
    {r : Fin ρ.length ↪o Fin σ.length} (hr : IsPatternOccurrence ρ σ r) :
    ∀ j : Fin ρ.length, (r j).1 = n + j.1 := by
  classical
  have hρ_pos : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
  have hσ_len : σ.length = n + ρ.length := by simp [hσ, α.seq.2.1]
  have hr0_le : (r ⟨0, hρ_pos⟩).1 ≤ n := by
    have hgap := sub_le_orderEmb_sub_aux r (a := ⟨0, hρ_pos⟩) (b := ⟨ρ.length - 1, by omega⟩)
    have hlast : (r ⟨ρ.length - 1, by omega⟩).1 < n + ρ.length := hσ_len ▸ (r _).2
    dsimp only at hgap; omega
  rcases eq_or_lt_of_le hr0_le with hr0_eq | hlt_n
  · intro j
    have h1 := sub_le_orderEmb_sub_aux r (a := ⟨0, hρ_pos⟩) (b := j)
    have h2 := sub_le_orderEmb_sub_aux r (a := j) (b := ⟨ρ.length - 1, by omega⟩)
    have hnj : n ≤ (r j).1 := hr0_eq ▸ r.le_iff_le.mpr (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hlast : (r ⟨ρ.length - 1, by omega⟩).1 < n + ρ.length := hσ_len ▸ (r _).2
    have hj_le : (r j).1 ≤ (r ⟨ρ.length - 1, by omega⟩).1 :=
      r.le_iff_le.mpr (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.2))
    dsimp only at h1 h2; rw [hr0_eq] at h1; have := j.2; omega
  · exfalso
    let ℓ : ℕ := (r ⟨0, hρ_pos⟩).1
    have hℓ_lt : ℓ < n := hlt_n
    let v : ℕ := σ[ℓ]'(r ⟨0, hρ_pos⟩).2
    have hv_le_ℓ : v ≤ ℓ := (isInvSeq_def σ).mp hσ_inv ℓ (r ⟨0, hρ_pos⟩).2
    let V : Finset ℕ := ((Finset.univ : Finset (Fin σ.length)).filter fun i ↦
      ℓ < i.1 ∧ σ[i.1] < v).image fun i ↦ σ[i.1]
    have hm_le_V : m ≤ V.card := by
      let idx : ∀ w < m, Fin ρ.length := fun w hw ↦
        let ex := List.mem_iff_getElem.mp ((isCayleyPerm_def ρ).mp hρ m
          (hhead ▸ List.getElem_mem hρ_pos) w hw)
        ⟨ex.choose, ex.choose_spec.choose⟩
      have hidx_val : ∀ w (hw : w < m), ρ[(idx w hw).1] = w := fun w hw ↦
        (List.mem_iff_getElem.mp ((isCayleyPerm_def ρ).mp hρ m
          (hhead ▸ List.getElem_mem hρ_pos) w hw)).choose_spec.choose_spec
      have hle := Finset.card_le_card_of_injOn (s := Finset.range m) (t := V)
        (fun w ↦ if hw : w < m then σ[(r (idx w hw)).1] else 0) (fun w hw ↦ by
          have hwm : w < m := Finset.mem_range.mp hw
          simp only [hwm, ↓reduceDIte]
          have hj_ne0 : (⟨0, hρ_pos⟩ : Fin ρ.length) < idx w hwm := by
            by_contra hle; rw [not_lt] at hle
            have hj0 : (idx w hwm).1 = 0 := by have := Fin.le_def.mp hle; dsimp at this; omega
            have := (hidx_val w hwm).symm.trans (by simpa [hj0] using hhead); omega
          exact Finset.mem_image.mpr ⟨r (idx w hwm), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            r.lt_iff_lt.mpr hj_ne0, ((isPatternOccurrence_def ρ σ r).mp hr (idx w hwm)
              ⟨0, hρ_pos⟩).mp (by rw [hidx_val w hwm, hhead]; exact hwm)⟩, rfl⟩)
        (fun a ha b hb hab ↦ by
          have ham : a < m := Finset.mem_range.mp ha
          have hbm : b < m := Finset.mem_range.mp hb
          simp only [ham, hbm, ↓reduceDIte] at hab
          exact (hidx_val a ham).symm.trans
            (((isPatternOccurrence_eq_iff hr _ _).mpr hab).trans (hidx_val b hbm)))
      rwa [Finset.card_range] at hle
    let U : Finset (Fin n) := Finset.univ.filter fun u ↦
      α.colour u = .red ∧ ∀ j : Fin n, ℓ < j.1 →
        α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) ≠ u.1
    let Um : Finset (Fin n) := U.filter fun u ↦ u.1 < v
    let Up : Finset (Fin n) := U.filter fun u ↦ v ≤ u.1
    have hU_split : Um.card + Up.card = U.card := by
      simpa [Um, Up, not_lt] using
        Finset.card_filter_add_card_filter_not (s := U) (fun u : Fin n ↦ u.1 < v)
    have hV_le : V.card + Um.card ≤ v := by
      have hsub : V ⊆ Finset.range v \ Um.image Fin.val := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi.2.2, fun hmem ↦ ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
        obtain ⟨hu_red, hu_none⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        by_cases hi_n : i.1 < n
        · have hget : σ[i.1] = α.seq.1[i.1]'(by rw [α.seq.2.1]; exact hi_n) := by
            simp [hσ, List.getElem_append_left (by rw [α.seq.2.1]; exact hi_n)]
          exact hu_none ⟨i.1, hi_n⟩ hi.2.1 (hget.symm.trans hu_eq.symm)
        · have hget : σ[i.1] = (ρ.map (shiftVal α hM))[i.1 - n]'(by simp; omega) := by
            simp only [hσ]
            rw [List.getElem_append_right (show α.seq.1.length ≤ i.1 by rw [α.seq.2.1]; omega)]
            simp only [α.seq.2.1]
          have hmem_ρ' : σ[i.1] ∈ ρ.map (shiftVal α hM) := hget ▸ List.getElem_mem _
          rcases List.mem_map.mp hmem_ρ' with ⟨y, hy, hy_eq⟩
          have hmemS := shiftVal_mem α hM (le_seqMax_of_mem hy)
          rw [hy_eq, ← hu_eq] at hmemS
          exact (Finset.mem_sdiff.mp hmemS).2 ((mem_redValSet_iff α u.1).mpr ⟨u.2, hu_red⟩)
      have hUm_sub : Um.image Fin.val ⊆ Finset.range v := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      have hc := Finset.card_le_card hsub
      have hUm_le := Finset.card_le_card hUm_sub
      rw [Finset.card_sdiff_of_subset hUm_sub, Finset.card_range,
        Finset.card_image_of_injective _ Fin.val_injective] at hc
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hUm_le
      omega
    have hU_ge : ℓ + 1 ≤ U.card + m := by
      let Rall := Finset.univ.filter fun u : Fin n ↦ α.colour u = .red
      let Rright := Rall \ U
      have hRright_sub : Rright.image Fin.val ⊆
          (Finset.univ.filter fun j : Fin n ↦ ℓ + 1 ≤ j.1 ∧ j.1 < n).image fun j ↦
            α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rw [Finset.mem_sdiff] at hu
        have hu_red : α.colour u = .red := (Finset.mem_filter.mp hu.1).2
        have hnotU : ¬ ∀ j : Fin n, ℓ < j.1 →
            α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) ≠ u.1 := fun hall ↦
          hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_red, hall⟩)
        push Not at hnotU; obtain ⟨j, hjℓ, hj_eq⟩ := hnotU
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, j.2⟩,
          hj_eq⟩
      have hRr_le : Rright.card ≤ n - (ℓ + 1) := by
        have hc := le_trans (Finset.card_le_card hRright_sub) Finset.card_image_le
        rwa [Finset.card_image_of_injective _ Fin.val_injective,
          card_filter_fin_Ico (le_refl n)] at hc
      have hU_sub : U ⊆ Rall := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
      have hsplit := Finset.card_sdiff_add_card_inter Rall U
      rw [Finset.inter_eq_right.mpr hU_sub] at hsplit
      have hRall_card : Rall.card = n - m := α.red_card
      change Rright.card + U.card = Rall.card at hsplit
      have hm_le_n : m ≤ n := α.le_length; omega
    have hUp_le : Up.card ≤ ℓ - v := by
      let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ v ≤ j.1 ∧ j.1 < ℓ + 1
      have hJ_card : J.card = ℓ + 1 - v := card_filter_fin_Ico (by omega)
      have hdisj : (Up : Set (Fin n)).PairwiseDisjoint fun u ↦
          J.filter fun j : Fin n ↦ α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) = u.1 :=
        fun _ _ _ _ huv ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          huv (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hfib : ∀ u ∈ Up, 2 ≤ (J.filter fun j : Fin n ↦
          α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) = u.1).card := fun u hu ↦ by
        have huv : v ≤ u.1 := (Finset.mem_filter.mp hu).2
        obtain ⟨hu_red, hu_none⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        refine le_trans (α.red_mult u hu_red) (Finset.card_le_card fun j hj ↦ ?_)
        rw [Finset.mem_filter] at hj ⊢
        have hj_ge : u.1 ≤ j.1 := hj.2 ▸ (isInvSeq_def α.seq.1).mp α.seq.2.2 j.1
          (by rw [α.seq.2.1]; exact j.2)
        have hj_le : j.1 ≤ ℓ := by by_contra hgt; exact hu_none j (Nat.not_le.mp hgt) hj.2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_trans huv hj_ge, by omega⟩, hj.2⟩
      have hsub : Up.biUnion (fun u ↦ J.filter fun j : Fin n ↦
          α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) = u.1) ⊆ J := fun _ hj ↦ by
        rcases Finset.mem_biUnion.mp hj with ⟨_, _, hj'⟩; exact (Finset.mem_filter.mp hj').1
      have h2Up : 2 * Up.card ≤ J.card := calc
        2 * Up.card = ∑ _u ∈ Up, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ u ∈ Up, (J.filter fun j : Fin n ↦
              α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) = u.1).card := Finset.sum_le_sum hfib
        _ = (Up.biUnion fun u ↦ J.filter fun j : Fin n ↦
              α.seq.1[j.1]'(by rw [α.seq.2.1]; exact j.2) = u.1).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ J.card := Finset.card_le_card hsub
      rw [hJ_card] at h2Up; omega
    omega

private lemma colouredToMinimal_isInvSeq {ρ : List ℕ} (hρ_ne : ρ ≠ []) {m : ℕ}
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ)
    (α : ColouredInvSeq n m) :
    IsInvSeq (α.seq.1 ++ ρ.map (shiftVal α (hhead ▸ le_seqMax_of_mem
      (List.getElem_mem (List.length_pos_of_ne_nil hρ_ne))))) := by
  have hM : m ≤ seqMax ρ :=
    hhead ▸ le_seqMax_of_mem (List.getElem_mem (List.length_pos_of_ne_nil hρ_ne))
  have hm_le_n : m ≤ n := α.le_length
  rw [isInvSeq_def]; intro i hi
  have hi' : i < n + ρ.length := by simpa [α.seq.2.1] using hi
  by_cases hin : i < n
  · rw [List.getElem_append_left (by rw [α.seq.2.1]; exact hin)]
    exact (isInvSeq_def α.seq.1).mp α.seq.2.2 i (by rw [α.seq.2.1]; exact hin)
  · have hlen_le : α.seq.1.length ≤ i := by rw [α.seq.2.1]; omega
    have hj : i - n < ρ.length := by omega
    have hget : (α.seq.1 ++ ρ.map (shiftVal α hM))[i]'hi = shiftVal α hM (ρ[i - n]'hj) := by
      rw [List.getElem_append_right hlen_le]; simp [α.seq.2.1]
    rw [hget]
    have hle1 := shiftVal_le_add α hM (le_seqMax_of_mem (List.getElem_mem hj))
    have hle2 := getElem_le_add_mdd ρ hj; rw [hmdd] at hle2; omega

private lemma map_shiftVal_toFinset {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    {n m : ℕ} (α : ColouredInvSeq n m) (hM : m ≤ seqMax ρ) :
    (ρ.map (shiftVal α hM)).toFinset = blueTargetSet α (seqMax ρ) := by
  ext y; simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact shiftVal_mem α hM (le_seqMax_of_mem hx)
  · intro hy
    let e := (blueTargetSet α (seqMax ρ)).orderIsoOfFin (card_blueTargetSet α hM)
    let idx := e.symm ⟨y, hy⟩
    have hx_le : idx.1 ≤ seqMax ρ := Nat.le_of_lt_succ idx.2
    refine ⟨idx.1, ((isCayleyPerm_iff_mem_iff_le_seqMax hρ_ne).mp hρ idx.1).mpr hx_le, ?_⟩
    rw [shiftVal_of_le α hM hx_le]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

private lemma colouredToMinimal_isMinimal {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    {m : ℕ} (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ)
    (α : ColouredInvSeq n m) :
    IsMinimalInvSeq ρ (α.seq.1 ++ ρ.map (shiftVal α (hhead ▸ le_seqMax_of_mem
      (List.getElem_mem (List.length_pos_of_ne_nil hρ_ne))))) := by
  have hρ_pos : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
  have hM : m ≤ seqMax ρ := hhead ▸ le_seqMax_of_mem (List.getElem_mem hρ_pos)
  have hm_le_n : m ≤ n := α.le_length
  set ρ' : List ℕ := ρ.map (shiftVal α hM)
  set σ : List ℕ := α.seq.1 ++ ρ'
  have hσ_len : σ.length = n + ρ.length := by simp [σ, ρ', α.seq.2.1]
  have hσ_inv : IsInvSeq σ := colouredToMinimal_isInvSeq hρ_ne hhead hmdd n α
  have hρ'_toFinset : ρ'.toFinset = blueTargetSet α (seqMax ρ) :=
    map_shiftVal_toFinset hρ_ne hρ α hM
  have hσ_cp : IsCayleyPerm σ := by
    rw [isCayleyPerm_def]; intro x hx v hv
    have hx_lt : x < seqMax ρ + 1 + (n - m) := by
      rcases List.mem_append.mp hx with hxα | hxρ'
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxα
        have := (isInvSeq_def α.seq.1).mp α.seq.2.2 i hi; have := α.seq.2.1; omega
      · exact Finset.mem_range.mp (Finset.mem_sdiff.mp
          (hρ'_toFinset ▸ List.mem_toFinset.mpr hxρ')).1
    rw [List.mem_append]
    by_cases hvr : v ∈ redValSet α
    · left; obtain ⟨hv_lt, hv_red⟩ := (mem_redValSet_iff α v).mp hvr
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
        have h2 := α.red_mult ⟨v, hv_lt⟩ hv_red; dsimp only at h2; omega :
        0 < (Finset.univ.filter fun i : Fin n ↦
          α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = v).card)
      exact (Finset.mem_filter.mp hj).2 ▸ List.getElem_mem _
    · right; exact List.mem_toFinset.mp (hρ'_toFinset.symm ▸
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (lt_trans hv hx_lt), hvr⟩)
  have hget_suf : ∀ j : Fin ρ.length, σ[n + j.1]'(by omega) = shiftVal α hM ρ[j.1] := fun j ↦ by
    have hlen_le : α.seq.1.length ≤ n + j.1 := by rw [α.seq.2.1]; omega
    simp [σ, ρ', List.getElem_append_right hlen_le, α.seq.2.1]
  have hρ_occ : ContainsPattern ρ σ := by
    refine (containsPattern_def ρ σ).mpr ⟨OrderEmbedding.ofStrictMono
      (fun j : Fin ρ.length ↦ ⟨n + j.1, by omega⟩)
      (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h n)),
      (isPatternOccurrence_def _ _ _).mpr fun i j ↦ ?_⟩
    change ρ[i.1] < ρ[j.1] ↔ σ[n + i.1]'(by omega) < σ[n + j.1]'(by omega)
    rw [hget_suf i, hget_suf j]
    exact (shiftVal_lt_iff α hM (le_seqMax_of_mem (List.getElem_mem i.2))
      (le_seqMax_of_mem (List.getElem_mem j.2))).symm
  have hn_sat : (⟨n, by omega⟩ : Fin σ.length) ∈ satPositions σ := by
    rw [mem_satPositions_iff, (mdd_eq_zero_iff_isInvSeq σ).mpr hσ_inv, add_zero]
    have h0 := hget_suf ⟨0, hρ_pos⟩; simp only [add_zero] at h0
    rw [h0, hhead, shiftVal_eq_n α hM]
  rw [prop_minimal_characterization hρ_ne hσ_inv hσ_cp hρ_occ]
  intro r hr
  have hr_eq := colouredToMinimal_unique_occ hρ_ne hρ hhead α hM rfl hσ_inv hr
  refine ⟨fun i hi ↦ ?_, fun v hv hnot ↦ ?_⟩
  · have hle_max : n ≤ ((satPositions σ).max'
        (satPositions_nonempty (ne_nil_of_containsPattern hρ_ne hρ_occ))).1 :=
      Fin.le_def.mp (Finset.le_max' (satPositions σ) ⟨n, by omega⟩ hn_sat)
    have hi_ge : n ≤ i.1 := le_trans hle_max hi
    refine ⟨⟨i.1 - n, by have := i.2; omega⟩, Fin.ext ?_⟩
    rw [hr_eq ⟨i.1 - n, by have := i.2; omega⟩]; dsimp only; omega
  · have hv_not_ρ' : v ∉ ρ' := fun hmem ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hj' : j < ρ.length := by simpa [ρ'] using hj
      have hget : σ[(r ⟨j, hj'⟩).1] = ρ'[j]'hj := by
        have h1 := hget_suf ⟨j, hj'⟩
        have h2 : σ[(r ⟨j, hj'⟩).1] = σ[n + j]'(by omega) := by simp only [hr_eq ⟨j, hj'⟩]
        rw [h2, h1]; simp [ρ']
      exact hnot ⟨j, hj'⟩ hget
    have hv_in_α : v ∈ α.seq.1 := (List.mem_append.mp hv).resolve_right hv_not_ρ'
    have hv_lt_n : v < n := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_in_α
      have := (isInvSeq_def α.seq.1).mp α.seq.2.2 i hi; have := α.seq.2.1; omega
    have hv_red : α.colour ⟨v, hv_lt_n⟩ = .red := by
      cases hc : α.colour ⟨v, hv_lt_n⟩
      · exfalso
        have hmemS : v ∈ blueTargetSet α (seqMax ρ) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hvr ↦ by
            obtain ⟨_, hred⟩ := (mem_redValSet_iff α v).mp hvr
            have : SeqColour.blue = .red := hc.symm.trans hred; cases this⟩
        exact hv_not_ρ' (List.mem_toFinset.mp (hρ'_toFinset.symm ▸ hmemS))
      · rfl
    have hcnt_α : 2 ≤ α.seq.1.count v := by
      rw [count_eq_card_filter_fin α.seq.2.1]; exact α.red_mult ⟨v, hv_lt_n⟩ hv_red
    rw [show σ = α.seq.1 ++ ρ' from rfl, List.count_append]; omega

private def colouredToMinimal {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    {m : ℕ} (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ)
    (α : ColouredInvSeq n m) : {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1} :=
  ⟨⟨α.seq.1 ++ ρ.map (shiftVal α (hhead ▸ le_seqMax_of_mem
      (List.getElem_mem (List.length_pos_of_ne_nil hρ_ne)))),
    by simp [α.seq.2.1],
    colouredToMinimal_isInvSeq hρ_ne hhead hmdd n α⟩,
   colouredToMinimal_isMinimal hρ_ne hρ hhead hmdd n α⟩

/-! ### Bijection, Cardinality, EGF, and Explicit Witness -/

/-- For a nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = m`, extracting the length-`n`
prefix coloured blue on values appearing in the suffix `σ.drop n` and red otherwise is a bijection
between `ρ`-minimal inversion sequences of length `n + ρ.length` and `ColouredInvSeq n m`. -/
def minimalInvSeqEquivColouredInvSeq (ρ : List ℕ) (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) (m : ℕ) (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m)
    (hmdd : mdd ρ = m) (n : ℕ) :
    {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1} ≃ ColouredInvSeq n m where
  toFun := minimalToColoured hρ_ne hρ hhead hmdd n
  invFun := colouredToMinimal hρ_ne hρ hhead hmdd n
  left_inv σ := by
    let α := minimalToColoured hρ_ne hρ hhead hmdd n σ
    have hρ_pos : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
    have hM : m ≤ seqMax ρ := hhead ▸ le_seqMax_of_mem (List.getElem_mem hρ_pos)
    refine Subtype.ext (Subtype.ext ?_)
    change σ.1.1.take n ++ ρ.map (shiftVal α hM) = σ.1.1
    conv_rhs => rw [← List.take_append_drop n σ.1.1]
    congr 1
    let ρ₁ := ρ.map (shiftVal α hM)
    let ρ₂ := σ.1.1.drop n
    have hσ_ip := isMinimalInvSeq_ipSet σ.2
    obtain ⟨r, hr⟩ := (containsPattern_def ρ σ.1.1).mp hσ_ip.2.2
    obtain ⟨hr_eq, hge_n, _⟩ := head_sat_unique_occ hρ_ne hρ hhead hmdd σ.1.2.1 σ.2 hr
    have h1 : ρ₁.length = ρ.length := by simp [ρ₁]
    have h2 : ρ₂.length = ρ.length := by simp [ρ₂, σ.1.2.1]
    have ho1 : ∀ i j : Fin ρ.length,
        ρ[i.1] < ρ[j.1] ↔ ρ₁[i.1]'(by omega) < ρ₁[j.1]'(by omega) := fun i j ↦ by
      simp only [ρ₁, List.getElem_map]
      exact (shiftVal_lt_iff α hM (le_seqMax_of_mem (List.getElem_mem i.2))
        (le_seqMax_of_mem (List.getElem_mem j.2))).symm
    have ho2 : ∀ i j : Fin ρ.length,
        ρ[i.1] < ρ[j.1] ↔ ρ₂[i.1]'(by omega) < ρ₂[j.1]'(by omega) := fun i j ↦ by
      simp only [ρ₂, List.getElem_drop]
      simpa [hr_eq i, hr_eq j] using (isPatternOccurrence_def ρ σ.1.1 r).mp hr i j
    have hset2 : ρ₂.toFinset = blueTargetSet α (seqMax ρ) := by
      have hlem := lem_len_dist_mdd_add hρ_ne hρ σ.2
      have hσ_ne : σ.1.1 ≠ [] := ne_nil_of_containsPattern hρ_ne hσ_ip.2.2
      rw [σ.1.2.1, hmdd, distCount_of_isCayleyPerm hρ_ne hρ,
        distCount_of_isCayleyPerm hσ_ne hσ_ip.2.1] at hlem
      have hm_le_n : m ≤ n := α.le_length
      have hmax_σ : seqMax σ.1.1 = seqMax ρ + (n - m) := by omega
      ext y; simp only [List.mem_toFinset, blueTargetSet, Finset.mem_sdiff, Finset.mem_range,
        mem_redValSet_iff]
      refine ⟨fun hy ↦ ⟨by have := le_seqMax_of_mem (List.mem_of_mem_drop hy); omega,
          fun ⟨_, hy_red⟩ ↦ by
            change (if y ∈ ρ₂ then SeqColour.blue else .red) = .red at hy_red
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h] at hy_red; cases hy_red⟩,
        fun ⟨hy_lt, hnotr⟩ ↦ ?_⟩
      have hy_σ : y ∈ σ.1.1 :=
        ((isCayleyPerm_iff_mem_iff_le_seqMax hσ_ne).mp hσ_ip.2.1 y).mpr (by omega)
      by_cases hyn : y < n
      · by_contra hy_not
        refine hnotr ⟨hyn, ?_⟩
        change (if y ∈ ρ₂ then SeqColour.blue else .red) = .red
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hy_not
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy_σ
        have hi_ge : n ≤ i := hge_n ⟨i, hi⟩ (Nat.not_lt.mp hyn)
        have hσlen : σ.1.1.length = n + ρ.length := σ.1.2.1
        exact List.mem_iff_getElem.mpr ⟨i - n, by rw [h2]; omega,
          by simp [ρ₂, Nat.add_sub_cancel' hi_ge]⟩
    exact eq_of_orderIso_and_toFinset_eq h1 h2 ho1 ho2
      ((map_shiftVal_toFinset hρ_ne hρ α hM).trans hset2.symm)
  right_inv α := by
    have hρ_pos : 0 < ρ.length := List.length_pos_of_ne_nil hρ_ne
    have hM : m ≤ seqMax ρ := hhead ▸ le_seqMax_of_mem (List.getElem_mem hρ_pos)
    ext1
    · ext1; change (α.seq.1 ++ ρ.map (shiftVal α hM)).take n = α.seq.1
      rw [List.take_left' α.seq.2.1]
    · funext v
      change (if v.1 ∈ (α.seq.1 ++ ρ.map (shiftVal α hM)).drop n then SeqColour.blue else .red) =
        α.colour v
      rw [List.drop_left' α.seq.2.1]
      have hmem_iff : v.1 ∈ ρ.map (shiftVal α hM) ↔ α.colour v = .blue := by
        rw [← List.mem_toFinset, map_shiftVal_toFinset hρ_ne hρ α hM, blueTargetSet,
          Finset.mem_sdiff, Finset.mem_range, mem_redValSet_iff]
        have hm_le_n : m ≤ n := α.le_length
        cases hc : α.colour v <;> simp [hc, show v.1 < seqMax ρ + 1 + (n - m) by have := v.2; omega]
      cases hc : α.colour v
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (hmem_iff.mpr hc) h
      · exact ite_eq_right_iff.mpr fun h ↦ by have := hmem_iff.mp h; rw [hc] at this; cases this

/-- The underlying sequence of `minimalInvSeqEquivColouredInvSeq` is the length-`n` prefix of `σ`.
-/
@[simp] theorem minimalInvSeqEquivColouredInvSeq_apply_seq (ρ : List ℕ) (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) (m : ℕ) (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m)
    (hmdd : mdd ρ = m) (n : ℕ)
    (σ : {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1}) :
    (minimalInvSeqEquivColouredInvSeq ρ hρ_ne hρ m hhead hmdd n σ).seq.1 = σ.1.1.take n := by rfl

/-- The colouring of `minimalInvSeqEquivColouredInvSeq` colours `v : Fin n` blue iff `v` occurs in
the suffix `σ.drop n`. -/
@[simp] theorem minimalInvSeqEquivColouredInvSeq_apply_colour (ρ : List ℕ) (hρ_ne : ρ ≠ [])
    (hρ : IsCayleyPerm ρ) (m : ℕ) (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m)
    (hmdd : mdd ρ = m) (n : ℕ)
    (σ : {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1}) (v : Fin n) :
    (minimalInvSeqEquivColouredInvSeq ρ hρ_ne hρ m hhead hmdd n σ).colour v =
      if v.1 ∈ σ.1.1.drop n then .blue else .red := by rfl

/-- For a nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = m`, the number of `ρ`-minimal
inversion sequences of length `n + ρ.length` equals `Fintype.card (ColouredInvSeq n m)`. -/
theorem prop_coloured_prefix (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) (m : ℕ)
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ) :
    Fintype.card {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1} =
      Fintype.card (ColouredInvSeq n m) :=
  Fintype.card_congr (minimalInvSeqEquivColouredInvSeq ρ hρ_ne hρ m hhead hmdd n)

/-- For a nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = m`, the number of `ρ`-minimal
inversion sequences of length `n + ρ.length` equals the number of increasing coloured trees on
`n + 1` vertices with `m + 1` blue vertices. -/
theorem card_minimalInvSeq_eq_card_colouredTree (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (m : ℕ) (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ) :
    Fintype.card {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1} =
      Fintype.card (IncreasingColouredTree (n + 1) (m + 1)) := by
  rw [prop_coloured_prefix ρ hρ_ne hρ m hhead hmdd n,
    Fintype.card_congr (colouredInvSeqEquivTree n m)]

/-- For a nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = m`, the number of `ρ`-minimal
inversion sequences of length `n + ρ.length` equals `(n + 1)!` times the coefficient of
`x^(n+1) y^(m+1)` in `colouredTreeBivEGF`. -/
theorem card_minimalInvSeq_eq_coeff_egf (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (m : ℕ) (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) (n : ℕ) :
    (Fintype.card {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1} : ℚ) =
      ((n + 1).factorial : ℚ) *
        (PowerSeries.coeff (n + 1) colouredTreeBivEGF).coeff (m + 1) := by
  rw [prop_coloured_prefix ρ hρ_ne hρ m hhead hmdd n, card_colouredInvSeq_eq_coeff_egf]

/-- For a nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = m`, the total number of
`ρ`-minimal inversion sequences equals `∑ n ∈ Finset.Icc m (2 * m), |ColouredInvSeq n m|`. -/
theorem card_minimalInvSeq_total_eq_sum (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (m : ℕ) (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) :
    {σ : List ℕ | IsMinimalInvSeq ρ σ}.ncard =
      ∑ n ∈ Finset.Icc m (2 * m), Fintype.card (ColouredInvSeq n m) := by
  let e : ↥{σ : List ℕ | IsMinimalInvSeq ρ σ} ≃
      Σ n : Finset.Icc m (2 * m),
        {σ : InvSeq (n.1 + ρ.length) // IsMinimalInvSeq ρ σ.1} :=
    { toFun := fun ⟨σ, hmin⟩ ↦
        have hbd := corol_length hρ_ne hρ hmin
        ⟨⟨σ.length - ρ.length, Finset.mem_Icc.mpr (by rw [hmdd] at hbd; omega)⟩,
          ⟨⟨σ, by dsimp only; rw [hmdd] at hbd; omega, (isMinimalInvSeq_ipSet hmin).1⟩, hmin⟩⟩
      invFun := fun ⟨_, ⟨σ, hmin⟩⟩ ↦ ⟨σ.1, hmin⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨n, _⟩, ⟨⟨σ, hlen, _⟩, _⟩⟩ ↦ by
        dsimp only at hlen; have hsub : σ.length - ρ.length = n := by omega
        refine Sigma.ext (Subtype.ext hsub) ?_; subst hsub; rfl }
  have : Fintype ↥{σ : List ℕ | IsMinimalInvSeq ρ σ} := (finite_isMinimalInvSeq hρ_ne hρ).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_sigma, Finset.sum_coe_sort (Finset.Icc m (2 * m))
      (fun n ↦ Fintype.card {σ : InvSeq (n + ρ.length) // IsMinimalInvSeq ρ σ.1})]
  exact Finset.sum_congr rfl fun n _ ↦ prop_coloured_prefix ρ hρ_ne hρ m hhead hmdd n

/-- Explicit witness for the coloured-prefix bijection: the coloured inversion sequence
`α = [0, 0, 2, 3, 0, 3]` with red values `{0, 3}` and `ρ = [4, 5, 4, 0, 3, 1, 2]` yield the
`ρ`-minimal inversion sequence `[0, 0, 2, 3, 0, 3, 6, 7, 6, 1, 5, 2, 4]`. -/
theorem fig_coloured_prefix_witness :
    ∃ α : ColouredInvSeq 6 4,
      α.seq.1 = [0, 0, 2, 3, 0, 3] ∧
      (∀ v : Fin 6, α.colour v = .red ↔ v.1 = 0 ∨ v.1 = 3) ∧
      ((minimalInvSeqEquivColouredInvSeq [4, 5, 4, 0, 3, 1, 2] (by decide) (by decide) 4
        rfl (by decide) 6).symm α).1.1 = [0, 0, 2, 3, 0, 3, 6, 7, 6, 1, 5, 2, 4] ∧
      IsMinimalInvSeq [4, 5, 4, 0, 3, 1, 2] [0, 0, 2, 3, 0, 3, 6, 7, 6, 1, 5, 2, 4] := by
  let α : ColouredInvSeq 6 4 :=
    { seq := ⟨[0, 0, 2, 3, 0, 3], rfl, by decide⟩
      colour := fun v ↦ if v.1 = 0 ∨ v.1 = 3 then .red else .blue
      blue_card := by decide
      red_card := by decide
      red_mult := fun v hv ↦ by fin_cases v <;> first | exact absurd hv (by decide) | decide }
  let ρ : List ℕ := [4, 5, 4, 0, 3, 1, 2]
  let e := minimalInvSeqEquivColouredInvSeq ρ (by decide) (by decide) 4 rfl (by decide) 6
  have hM : 4 ≤ seqMax ρ := by decide
  have hσ_eq : (e.symm α).1.1 = [0, 0, 2, 3, 0, 3, 6, 7, 6, 1, 5, 2, 4] := by
    change α.seq.1 ++ ρ.map (shiftVal α hM) = [0, 0, 2, 3, 0, 3, 6, 7, 6, 1, 5, 2, 4]
    have hB : blueTargetSet α (seqMax ρ) = {1, 2, 4, 5, 6, 7} := by decide
    have hval : ∀ x y : ℕ, x ≤ 5 →
        (({1, 2, 4, 5, 6, 7} : Finset ℕ).filter (· < y)).card = x →
        y ∈ ({1, 2, 4, 5, 6, 7} : Finset ℕ) → shiftVal α hM x = y := fun x y hx hcy hy ↦
      eq_of_card_filter_lt_eq (hB ▸ shiftVal_mem α hM hx) hy (by
        rw [hcy, ← hB, shiftVal_of_le α hM hx]
        exact card_filter_lt_orderIsoOfFin (card_blueTargetSet α hM) ⟨x, Nat.lt_succ_of_le hx⟩)
    have hmap : ρ.map (shiftVal α hM) = [6, 7, 6, 1, 5, 2, 4] := by
      simp only [ρ, List.map_cons, List.map_nil,
        hval 4 6 (by decide) (by decide) (by decide), hval 5 7 (by decide) (by decide) (by decide),
        hval 0 1 (by decide) (by decide) (by decide), hval 3 5 (by decide) (by decide) (by decide),
        hval 1 2 (by decide) (by decide) (by decide), hval 2 4 (by decide) (by decide) (by decide)]
    rw [hmap]; rfl
  exact ⟨α, rfl, fun v ↦ by fin_cases v <;> decide, hσ_eq, hσ_eq ▸ (e.symm α).2⟩

/-! ### Inversion Sequence Basis Type (`ISBT`) -/

/-- The inversion sequence basis type `isbt ρ`: the list of counts of `ρ`-minimal inversion
sequences of lengths `ρ.length + mdd ρ` through `ρ.length + 2 * mdd ρ`. -/
noncomputable def isbt (ρ : List ℕ) : List ℕ :=
  (List.range (mdd ρ + 1)).map fun d ↦
    Fintype.card {σ : InvSeq (ρ.length + mdd ρ + d) // IsMinimalInvSeq ρ σ.1}

/-- Definitional unfolding of `isbt`. -/
theorem isbt_def (ρ : List ℕ) :
    isbt ρ = (List.range (mdd ρ + 1)).map fun d ↦
      Fintype.card {σ : InvSeq (ρ.length + mdd ρ + d) // IsMinimalInvSeq ρ σ.1} := by rfl

/-- The length of `isbt ρ` is `mdd ρ + 1`. -/
@[simp] theorem length_isbt (ρ : List ℕ) : (isbt ρ).length = mdd ρ + 1 := by
  rw [isbt_def, List.length_map, List.length_range]

/-- The `d`-th entry of `isbt ρ` counts `ρ`-minimal inversion sequences of length
`ρ.length + mdd ρ + d`. -/
@[simp] theorem getElem_isbt (ρ : List ℕ) {d : ℕ} (hd : d < (isbt ρ).length) :
    (isbt ρ)[d] = Fintype.card {σ : InvSeq (ρ.length + mdd ρ + d) // IsMinimalInvSeq ρ σ.1} := by
  simp only [isbt_def, List.getElem_map]
  exact congrArg (fun k ↦ Fintype.card {σ : InvSeq (ρ.length + mdd ρ + k) //
    IsMinimalInvSeq ρ σ.1}) (List.getElem_range _)

private def minimalInvSeqCastEquiv (ρ : List ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    {σ : InvSeq n₁ // IsMinimalInvSeq ρ σ.1} ≃ {σ : InvSeq n₂ // IsMinimalInvSeq ρ σ.1} :=
  ⟨fun σ ↦ ⟨⟨σ.1.1, σ.1.2.1.trans h, σ.1.2.2⟩, σ.2⟩,
   fun σ ↦ ⟨⟨σ.1.1, σ.1.2.1.trans h.symm, σ.1.2.2⟩, σ.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Infinite-Family Basis Types (`ρ[0] = mdd(ρ) = m`) -/

/-- For a nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = m`, the `d`-th entry of `isbt ρ`
equals `Fintype.card (ColouredInvSeq (m + d) m)`. -/
theorem isbt_of_head_eq_mdd (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) (m : ℕ)
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = m) (hmdd : mdd ρ = m) :
    isbt ρ = (List.range (m + 1)).map fun d ↦ Fintype.card (ColouredInvSeq (m + d) m) := by
  rw [isbt_def, hmdd]
  refine List.map_congr_left fun d _ ↦ ?_
  rw [Fintype.card_congr (minimalInvSeqCastEquiv ρ (by omega : ρ.length + m + d =
    (m + d) + ρ.length))]
  exact prop_coloured_prefix ρ hρ_ne hρ m hhead hmdd (m + d)

private lemma card_colouredInvSeq_of_table {n m : ℕ} (hn : n < 8) (hm : m < 8) :
    Fintype.card (ColouredInvSeq n m) =
      (([ [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0],
          [0, 1, 2, 0, 0, 0, 0, 0], [0, 0, 5, 6, 0, 0, 0, 0],
          [0, 0, 4, 27, 24, 0, 0, 0], [0, 0, 0, 49, 168, 120, 0, 0],
          [0, 0, 0, 34, 515, 1200, 720, 0], [0, 0, 0, 0, 790, 5471, 9720, 5040] ] :
        List (List ℕ)).getD n []).getD m 0 := by
  have h := congrArg (fun L : List (List ℕ) ↦ (L.getD n []).getD m 0) table_coloured_inv
  have h1 : (((List.range 8).map fun k ↦ (List.range 8).map fun j ↦
      Fintype.card (ColouredInvSeq k j)).getD n []).getD m 0 =
      Fintype.card (ColouredInvSeq n m) := by simp [List.getD_eq_getElem?_getD, hn, hm]
  exact h1.symm.trans h

private lemma card_colouredInvSeq_8_4 : Fintype.card (ColouredInvSeq 8 4) = 496 := by
  have h4 : ∑ n ∈ Finset.Icc 4 8, Fintype.card (ColouredInvSeq n 4) = 1993 := by
    simpa [List.getD_eq_getElem?_getD] using congrArg (fun L : List ℕ ↦ L.getD 4 0) a393524_sums
  rw [show Finset.Icc 4 8 = ({4, 5, 6, 7, 8} : Finset ℕ) from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    card_colouredInvSeq_of_table (by decide : 4 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 5 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 6 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 7 < 8) (by decide)] at h4
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h4
  omega

/-- Any nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = 0` has `isbt ρ = [1]`. -/
theorem isbt_head_eq_mdd_zero (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = 0) (hmdd : mdd ρ = 0) :
    isbt ρ = [1] := by
  rw [isbt_of_head_eq_mdd ρ hρ_ne hρ 0 hhead hmdd, show List.range 1 = [0] from rfl,
    List.map_singleton, card_colouredInvSeq_of_table (by decide : 0 + 0 < 8) (by decide)]; rfl

/-- For a nonempty Cayley permutation `ρ`, `isbt ρ = [1]` if and only if `ρ` is an inversion
sequence. -/
theorem isbt_eq_singleton_one_iff {ρ : List ℕ} (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ) :
    isbt ρ = [1] ↔ IsInvSeq ρ := by
  refine ⟨fun h ↦ ?_, fun hinv ↦ isbt_head_eq_mdd_zero ρ hρ_ne hρ
    (Nat.le_zero.mp ((isInvSeq_def ρ).mp hinv 0 (List.length_pos_of_ne_nil hρ_ne)))
    ((mdd_eq_zero_iff_isInvSeq ρ).mpr hinv)⟩
  have hlen : (isbt ρ).length = 1 := by rw [h]; rfl
  rw [length_isbt] at hlen; exact (mdd_eq_zero_iff_isInvSeq ρ).mp (by omega)

/-- Any nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = 1` has `isbt ρ = [1, 1]`. -/
theorem isbt_head_eq_mdd_one (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = 1) (hmdd : mdd ρ = 1) :
    isbt ρ = [1, 1] := by
  rw [isbt_of_head_eq_mdd ρ hρ_ne hρ 1 hhead hmdd, show List.range 2 = [0, 1] from rfl,
    List.map_cons, List.map_cons, List.map_nil,
    card_colouredInvSeq_of_table (by decide : 1 + 0 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 1 + 1 < 8) (by decide)]; rfl

/-- Any nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = 2` has `isbt ρ = [2, 5, 4]`. -/
theorem isbt_head_eq_mdd_two (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = 2) (hmdd : mdd ρ = 2) :
    isbt ρ = [2, 5, 4] := by
  rw [isbt_of_head_eq_mdd ρ hρ_ne hρ 2 hhead hmdd, show List.range 3 = [0, 1, 2] from rfl,
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    card_colouredInvSeq_of_table (by decide : 2 + 0 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 2 + 1 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 2 + 2 < 8) (by decide)]; rfl

/-- Any nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = 3` has `isbt ρ = [6, 27, 49, 34]`. -/
theorem isbt_head_eq_mdd_three (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = 3) (hmdd : mdd ρ = 3) :
    isbt ρ = [6, 27, 49, 34] := by
  rw [isbt_of_head_eq_mdd ρ hρ_ne hρ 3 hhead hmdd, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    card_colouredInvSeq_of_table (by decide : 3 + 0 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 3 + 1 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 3 + 2 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 3 + 3 < 8) (by decide)]; rfl

/-- Any nonempty Cayley permutation `ρ` with `ρ[0] = mdd(ρ) = 4` has
`isbt ρ = [24, 168, 515, 790, 496]`. -/
theorem isbt_head_eq_mdd_four (ρ : List ℕ) (hρ_ne : ρ ≠ []) (hρ : IsCayleyPerm ρ)
    (hhead : ρ[0]'(List.length_pos_of_ne_nil hρ_ne) = 4) (hmdd : mdd ρ = 4) :
    isbt ρ = [24, 168, 515, 790, 496] := by
  rw [isbt_of_head_eq_mdd ρ hρ_ne hρ 4 hhead hmdd, show List.range 5 = [0, 1, 2, 3, 4] from rfl,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    card_colouredInvSeq_of_table (by decide : 4 + 0 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 4 + 1 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 4 + 2 < 8) (by decide),
    card_colouredInvSeq_of_table (by decide : 4 + 3 < 8) (by decide),
    show 4 + 4 = 8 from rfl, card_colouredInvSeq_8_4]; rfl

/-! ### Explicit `ISBT` Computations and Length-Range Verification for `[0, 3, 1, 2]` -/

private lemma card_minimal_eq_finset_card (ρ : List ℕ) (n : ℕ) (S : Finset (List ℕ))
    (hS : ∀ σ : List ℕ, (σ.length = n ∧ IsInvSeq σ ∧ IsMinimalInvSeq ρ σ) ↔ σ ∈ S) :
    Fintype.card {σ : InvSeq n // IsMinimalInvSeq ρ σ.1} = S.card := by
  let e : {σ : InvSeq n // IsMinimalInvSeq ρ σ.1} ≃ S :=
    { toFun := fun σ ↦ ⟨σ.1.1, (hS σ.1.1).mp ⟨σ.1.2.1, σ.1.2.2, σ.2⟩⟩
      invFun := fun s ↦ have h := (hS s.1).mpr s.2; ⟨⟨s.1, h.1, h.2.1⟩, h.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- The inversion sequence basis type of `[1, 0]` is `[1, 1]`. -/
theorem isbt_10 : isbt [1, 0] = [1, 1] :=
  isbt_head_eq_mdd_one [1, 0] (by decide) (by decide) rfl (by decide)

/-- The inversion sequence basis type of `[0, 2, 0, 1]` is `[2, 3]`. -/
theorem isbt_0201 : isbt [0, 2, 0, 1] = [2, 3] := by
  rw [isbt_def, show mdd [0, 2, 0, 1] = 1 from by decide, show List.range 2 = [0, 1] from rfl,
    List.map_cons, List.map_cons, List.map_nil]
  have h5 : Fintype.card {σ : InvSeq 5 // IsMinimalInvSeq [0, 2, 0, 1] σ.1} = 2 := by
    rw [card_minimal_eq_finset_card [0, 2, 0, 1] 5 ({[0, 0, 2, 0, 1], [0, 1, 2, 0, 1]} :
        Finset (List ℕ))]
    · decide
    · intro σ; rw [minimalInvSeq_0201_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hlen, _, h⟩ ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp at hlen ⊢,
        fun h ↦ by rcases h with rfl | rfl <;> exact ⟨rfl, by decide, by simp⟩⟩
  have h6 : Fintype.card {σ : InvSeq 6 // IsMinimalInvSeq [0, 2, 0, 1] σ.1} = 3 := by
    rw [card_minimal_eq_finset_card [0, 2, 0, 1] 6
        ({[0, 0, 1, 3, 1, 2], [0, 1, 0, 3, 1, 2], [0, 1, 1, 3, 0, 2]} : Finset (List ℕ))]
    · decide
    · intro σ; rw [minimalInvSeq_0201_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hlen, _, h⟩ ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp at hlen ⊢,
        fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨rfl, by decide, by simp⟩⟩
  exact congrArg₂ List.cons h5 (congrArg₂ List.cons h6 rfl)

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp

private lemma mk0312Occ {σ : List ℕ} {k p₁ p₂ p₃ : ℕ}
    (hk : k < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < σ.length)
    (h02 : σ[k]'(by omega) < σ[p₂]'(by omega))
    (h23v : σ[p₂]'(by omega) < σ[p₃]'(by omega))
    (h31 : σ[p₃]'(by omega) < σ[p₁]'(by omega)) :
    ∃ r : Fin 4 ↪o Fin σ.length, IsPatternOccurrence [0, 3, 1, 2] σ r ∧
      (r 0).1 = k ∧ (r 1).1 = p₁ ∧ (r 2).1 = p₂ ∧ (r 3).1 = p₃ := by
  let f : Fin 4 → Fin σ.length
    | ⟨0, _⟩ => ⟨k, by omega⟩
    | ⟨1, _⟩ => ⟨p₁, by omega⟩
    | ⟨2, _⟩ => ⟨p₂, by omega⟩
    | ⟨3, _⟩ => ⟨p₃, h3⟩
  have hf : StrictMono f := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | exact Fin.mk_lt_mk.mpr (by omega)
  refine ⟨⟨⟨f, hf.injective⟩, hf.le_iff_le⟩, (isPatternOccurrence_def _ _ _).mpr fun a b ↦ ?_,
    rfl, rfl, rfl, rfl⟩
  fin_cases a <;> fin_cases b <;>
    (dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, f];
     simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega)

private lemma minimal_0312_shape {σ : List ℕ} (hmin : IsMinimalInvSeq [0, 3, 1, 2] σ) :
    (6 ≤ σ.length ∧ σ.length ≤ 8) ∧
      ∀ r : Fin 4 ↪o Fin σ.length, IsPatternOccurrence [0, 3, 1, 2] σ r →
        (r 1).1 = σ.length - 3 ∧ (r 2).1 = σ.length - 2 ∧ (r 3).1 = σ.length - 1 ∧
        σ[σ.length - 3]'(by have := (corol_length (by decide : [0, 3, 1, 2] ≠ [])
          (by decide) hmin).1; simp [show mdd [0, 3, 1, 2] = 2 by decide] at this; omega) =
            σ.length - 3 ∧
        (r 0).1 < σ.length - 3 ∧
        σ[(r 0).1] < σ[(r 2).1] ∧ σ[(r 2).1] < σ[(r 3).1] ∧ σ[(r 3).1] < σ.length - 3 := by
  have hbd := corol_length (ρ := [0, 3, 1, 2]) (by decide) (by decide) hmin
  have hmdd : mdd [0, 3, 1, 2] = 2 := by decide
  rw [hmdd] at hbd; simp only [List.length_cons, List.length_nil] at hbd
  refine ⟨⟨by omega, by omega⟩, fun r hr ↦ ?_⟩
  have hsat1 : (⟨[0, 3, 1, 2].length - 1 - 2, by decide⟩ : Fin [0, 3, 1, 2].length) ∈
      satPositions [0, 3, 1, 2] := by rw [mem_satPositions_iff, hmdd]; decide
  have hip := isMinimalInvSeq_ipSet hmin
  have hprop := prop_sat_pattern (by decide : [0, 3, 1, 2] ≠ []) (by decide) hip.1 hmin
    (l := 2) (by decide) hsat1 hr
  have hr1 : (r 1).1 = σ.length - 3 := by simpa [Nat.sub_sub] using hprop.2.1 2 (by omega)
  have hr2 : (r 2).1 = σ.length - 2 := by simpa [Nat.sub_sub] using hprop.2.1 1 (by omega)
  have hr3 : (r 3).1 = σ.length - 1 := by simpa using hprop.2.1 0 (by omega)
  have htop : σ[σ.length - 3]'(by omega) = σ.length - 3 := by
    simpa [(mdd_eq_zero_iff_isInvSeq σ).mpr hip.1, Nat.sub_sub] using
      mem_satPositions_iff.mp hprop.2.2
  have hr' := (isPatternOccurrence_def [0, 3, 1, 2] σ r).mp hr
  have h01 : (r 0).1 < (r 1).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide))
  have hσr1 : σ[(r 1).1] = σ.length - 3 := by simpa [hr1] using htop
  exact ⟨hr1, hr2, hr3, htop, by omega, (hr' 0 2).mp (by decide),
    (hr' 2 3).mp (by decide), hσr1 ▸ (hr' 3 1).mp (by decide)⟩

private lemma card_minimal_0312_six :
    Fintype.card {σ : InvSeq 6 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 6 := by
  have hge6 : ∀ τ ∈ IPSet [0, 3, 1, 2], 6 ≤ τ.length := fun τ hτ ↦ by
    have hip := mem_ipSet_iff.mp hτ
    obtain ⟨τ₀, hmin₀, hτ₀τ⟩ := (containsPattern_iff_exists_minimal hip.1).mp hip.2.2
    have := (minimal_0312_shape hmin₀).1.1; have := length_le_of_containsPattern hτ₀τ; omega
  let e : {σ : InvSeq 6 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} ≃ InvSeq 3 :=
    { toFun := fun σ ↦ ⟨σ.1.1.take 3, by simp [σ.1.2.1], (isInvSeq_def _).mpr fun i hi ↦ by
        have hi3 : i < 3 := by simp only [List.length_take, σ.1.2.1] at hi; omega
        simpa [List.getElem_take] using
          (isInvSeq_def σ.1.1).mp σ.1.2.2 i (by have := σ.1.2.1; omega)⟩
      invFun := fun p ↦
        have hlen6 : (p.1 ++ [3, 1, 2]).length = 6 := by simp [p.2.1]
        have hinv : IsInvSeq (p.1 ++ [3, 1, 2]) := (isInvSeq_def _).mpr fun i hi ↦ by
          by_cases hi3 : i < 3
          · rw [List.getElem_append_left (by rw [p.2.1]; exact hi3)]
            exact (isInvSeq_def p.1).mp p.2.2 i (by rw [p.2.1]; exact hi3)
          · rw [List.getElem_append_right (by rw [p.2.1]; omega)]
            rcases (by omega : i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl <;> simp [p.2.1]
        have hp0 : p.1[0]'(by rw [p.2.1]; decide) = 0 :=
          Nat.le_zero.mp ((isInvSeq_def p.1).mp p.2.2 0 (by rw [p.2.1]; decide))
        have hcp : IsCayleyPerm (p.1 ++ [3, 1, 2]) := (isCayleyPerm_def _).mpr fun x hx v hv ↦ by
          have hx3 : x ≤ 3 := by
            rcases List.mem_append.mp hx with hxp | hx3'
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxp
              have := (isInvSeq_def p.1).mp p.2.2 i hi; have := p.2.1; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3'; omega
          rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
          · exact List.mem_append_left _ (hp0 ▸ List.getElem_mem _)
          · exact List.mem_append_right _ (by decide)
          · exact List.mem_append_right _ (by decide)
        have hpat : ContainsPattern [0, 3, 1, 2] (p.1 ++ [3, 1, 2]) := by
          have hg0 : (p.1 ++ [3, 1, 2])[0]'(by omega) = 0 := by
            rw [List.getElem_append_left (by rw [p.2.1]; decide)]; exact hp0
          have hg3 : (p.1 ++ [3, 1, 2])[3]'(by omega) = 3 := by
            rw [List.getElem_append_right (by rw [p.2.1])]; simp [p.2.1]
          have hg4 : (p.1 ++ [3, 1, 2])[4]'(by omega) = 1 := by
            rw [List.getElem_append_right (by rw [p.2.1]; decide)]; simp [p.2.1]
          have hg5 : (p.1 ++ [3, 1, 2])[5]'(by omega) = 2 := by
            rw [List.getElem_append_right (by rw [p.2.1]; decide)]; simp [p.2.1]
          obtain ⟨r, hr, _⟩ := mk0312Occ (σ := p.1 ++ [3, 1, 2]) (by omega : 0 < 3)
            (by omega : 3 < 4) (by omega : 4 < 5) (by omega)
            (by rw [hg0, hg4]; omega) (by rw [hg4, hg5]; omega) (by rw [hg5, hg3]; omega)
          exact (containsPattern_def _ _).mpr ⟨r, hr⟩
        have hmin : IsMinimalInvSeq [0, 3, 1, 2] (p.1 ++ [3, 1, 2]) :=
          (isMinimalInvSeq_def _ _).mpr ⟨mem_ipSet_iff.mpr ⟨hinv, hcp, hpat⟩, fun τ hτ hτp ↦ by
            have := hge6 τ hτ; have := length_le_of_containsPattern hτp
            exact eq_of_containsPattern_of_length_eq (mem_ipSet_iff.mp hτ).2.1 hcp hτp (by omega)⟩
        ⟨⟨p.1 ++ [3, 1, 2], hlen6, hinv⟩, hmin⟩
      left_inv := fun σ ↦ Subtype.ext (Subtype.ext <| by
        change σ.1.1.take 3 ++ [3, 1, 2] = σ.1.1
        obtain ⟨r, hr⟩ := (containsPattern_def _ _).mp (isMinimalInvSeq_ipSet σ.2).2.2
        obtain ⟨_, hr2, hr3, htop, _, h02, h23, h3t⟩ := (minimal_0312_shape σ.2).2 r hr
        have hlen : σ.1.1.length = 6 := σ.1.2.1; simp only [hlen] at hr2 hr3 htop h3t
        have he4 : σ.1.1[(r 2).1] = σ.1.1[4]'(by omega) := by simp [hr2]
        have he5 : σ.1.1[(r 3).1] = σ.1.1[5]'(by omega) := by simp [hr3]
        have h4 : σ.1.1[4]'(by omega) = 1 := by omega
        have h5 : σ.1.1[5]'(by omega) = 2 := by omega
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 _
        by_cases hi3 : i < 3
        · rw [List.getElem_append_left (by simp [hlen, hi3]), List.getElem_take]
        · have htl : (σ.1.1.take 3).length = 3 := by simp [hlen]
          rw [List.getElem_append_right (by omega)]
          rcases (by omega : i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl <;>
            simp [htl, htop, h4, h5])
      right_inv := fun p ↦ Subtype.ext (List.take_left' p.2.1) }
  rw [Fintype.card_congr e, card_invSeq]; rfl

private lemma isMinimal_0312_seven_of_cond (p₁ p₂ p₃ a : ℕ)
    (hp1 : p₁ ≤ 1) (hp2 : p₂ ≤ 2) (hp3 : p₃ ≤ 2) (ha : a = 1 ∨ a = 2)
    (hm0 : a = 2 → 2 ≤ ([0, p₁, p₂, p₃, 4, a, 3] : List ℕ).count 0)
    (hm1 : a ≠ 1 → 2 ≤ ([0, p₁, p₂, p₃, 4, a, 3] : List ℕ).count 1)
    (hm2 : a ≠ 2 → 2 ≤ ([0, p₁, p₂, p₃, 4, a, 3] : List ℕ).count 2) :
    IsMinimalInvSeq [0, 3, 1, 2] [0, p₁, p₂, p₃, 4, a, 3] := by
  let σ : List ℕ := [0, p₁, p₂, p₃, 4, a, 3]
  have hne : σ ≠ [] := List.cons_ne_nil _ _
  have hinv : IsInvSeq σ := (isInvSeq_def σ).mpr fun i hi ↦ by
    simp only [σ, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [σ] <;> omega
  have hcp : IsCayleyPerm σ := (isCayleyPerm_def σ).mpr fun x hx v hv ↦ by
    have hx4 : x ≤ 4 := by simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
    · simp [σ]
    · rcases ha with rfl | rfl
      · simp [σ]
      · exact List.count_pos_iff.mp (lt_of_lt_of_le (by decide) (hm1 (by omega)))
    · rcases ha with rfl | rfl
      · exact List.count_pos_iff.mp (lt_of_lt_of_le (by decide) (hm2 (by omega)))
      · simp [σ]
    · simp [σ]
  have hpat : ContainsPattern [0, 3, 1, 2] σ := by
    obtain ⟨r, hr, _⟩ := mk0312Occ (σ := σ) (by omega : 0 < 4) (by omega : 4 < 5)
      (by omega : 5 < 6) (by simp [σ]) (by simp [σ]; omega) (by simp [σ]; omega) (by simp [σ])
    exact (containsPattern_def _ _).mpr ⟨r, hr⟩
  rw [prop_minimal_characterization (by decide) hinv hcp hpat]
  intro r hr
  have hr' := (isPatternOccurrence_def [0, 3, 1, 2] σ r).mp hr
  have h01 : (r 0).1 < (r 1).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide))
  have h12 : (r 1).1 < (r 2).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide))
  have h23 : (r 2).1 < (r 3).1 := Fin.lt_def.mp (r.lt_iff_lt.mpr (by decide))
  have h3lt : (r 3).1 < 7 := (r 3).2
  have hv1 : 3 ≤ σ[(r 1).1] := by
    have := (hr' 0 2).mp (by decide); have := (hr' 2 3).mp (by decide)
    have := (hr' 3 1).mp (by decide); omega
  have hr1 : (r 1).1 = 4 := by
    rcases (by omega : (r 1).1 = 1 ∨ (r 1).1 = 2 ∨ (r 1).1 = 3 ∨ (r 1).1 = 4) with h | h | h | h
      <;> first | exact h | (simp [σ, h] at hv1; omega)
  have hr2 : (r 2).1 = 5 := by omega
  have hr3 : (r 3).1 = 6 := by omega
  have hmax_sat : ((satPositions σ).max' (satPositions_nonempty hne)).1 = 4 := by
    have h4 : (4 : Fin σ.length) ∈ satPositions σ := by
      rw [mem_satPositions_iff, (mdd_eq_zero_iff_isInvSeq σ).mpr hinv]; simp [σ]
    have hge : 4 ≤ ((satPositions σ).max' (satPositions_nonempty hne)).1 :=
      Fin.le_def.mp (Finset.le_max' (satPositions σ) (4 : Fin σ.length) h4)
    have hmem := mem_satPositions_iff.mp
      (Finset.max'_mem (satPositions σ) (satPositions_nonempty hne))
    rw [(mdd_eq_zero_iff_isInvSeq σ).mpr hinv, add_zero] at hmem
    have hlt7 : ((satPositions σ).max' (satPositions_nonempty hne)).1 < 7 :=
      ((satPositions σ).max' (satPositions_nonempty hne)).2
    rcases (by omega : ((satPositions σ).max' _).1 = 4 ∨ ((satPositions σ).max' _).1 = 5 ∨
      ((satPositions σ).max' _).1 = 6) with h | h | h
    · exact h
    · exfalso; simp only [h] at hmem; simp [σ] at hmem; omega
    · exfalso; simp only [h] at hmem; simp [σ] at hmem
  refine ⟨fun i hi ↦ ?_, fun v hv hnot ↦ ?_⟩
  · rw [hmax_sat] at hi; have : i.1 < 7 := i.2
    rcases (by omega : i.1 = 4 ∨ i.1 = 5 ∨ i.1 = 6) with h | h | h <;>
      [exact ⟨1, Fin.ext (by omega)⟩; exact ⟨2, Fin.ext (by omega)⟩;
       exact ⟨3, Fin.ext (by omega)⟩]
  · have hv4 : v ≤ 4 := by simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hv; omega
    have hne4 : v ≠ 4 := fun h ↦ hnot 1 (by simp [σ, hr1, h])
    have hnea : v ≠ a := fun h ↦ hnot 2 (by simp [σ, hr2, h])
    have hne3 : v ≠ 3 := fun h ↦ hnot 3 (by simp [σ, hr3, h])
    have hσ0 : σ[(r 0).1] < a := by simpa [σ, hr2] using (hr' 0 2).mp (by decide)
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      [exact hm0 (by have := hnot 0; omega); exact hm1 hnea.symm; exact hm2 hnea.symm]

private lemma card_minimal_0312_seven :
    Fintype.card {σ : InvSeq 7 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 5 := by
  let S₇ : Finset (List ℕ) :=
    {[0, 0, 1, 1, 4, 2, 3], [0, 1, 0, 1, 4, 2, 3], [0, 1, 1, 0, 4, 2, 3],
     [0, 0, 2, 2, 4, 1, 3], [0, 1, 2, 2, 4, 1, 3]}
  rw [card_minimal_eq_finset_card [0, 3, 1, 2] 7 S₇]
  · decide
  · intro σ; refine ⟨fun ⟨hlen, hinv, hmin⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have hip := isMinimalInvSeq_ipSet hmin
      obtain ⟨r, hr⟩ := (containsPattern_def _ _).mp hip.2.2
      obtain ⟨hr1, hr2, hr3, htop, hr0, h02, h23, h3t⟩ := (minimal_0312_shape hmin).2 r hr
      simp only [hlen] at hr1 hr2 hr3 htop hr0 h3t
      have hchar := (prop_minimal_characterization (by decide) hinv hip.2.1 hip.2.2).mp hmin
      have h0 : σ[0]'(by omega) = 0 := Nat.le_zero.mp ((isInvSeq_def σ).mp hinv 0 (by omega))
      have h1 : σ[1]'(by omega) ≤ 1 := (isInvSeq_def σ).mp hinv 1 (by omega)
      have h2 : σ[2]'(by omega) ≤ 2 := (isInvSeq_def σ).mp hinv 2 (by omega)
      have h3 : σ[3]'(by omega) ≤ 3 := (isInvSeq_def σ).mp hinv 3 (by omega)
      set a := σ[5]'(by omega); set b := σ[6]'(by omega); set c := σ[(r 0).1]
      set pre : List ℕ := [0, σ[1]'(by omega), σ[2]'(by omega), σ[3]'(by omega)]
      have hca : c < a := by simpa [a, hr2] using h02
      have hab : a < b := by simpa [a, b, hr2, hr3] using h23
      have hb4 : b < 4 := by simpa [b, hr3] using h3t
      have hlist : σ = pre ++ [4, a, b] := List.ext_getElem (by simp [pre, hlen]) fun i hi _ ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact htop | rfl
      have hmiss : ∀ u < 4, u ≠ c → u ≠ a → u ≠ b → 2 ≤ σ.count u := fun u hu huc hua hub ↦ by
        refine (hchar r hr).2 u ((isCayleyPerm_def σ).mp hip.2.1 (σ[4]'(by omega))
          (List.getElem_mem _) u (by rw [htop]; exact hu)) fun j hj ↦ ?_
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · exact huc hj.symm
        · have := (by simpa [hr1] using htop : σ[(r 1).1] = 4); omega
        · exact hua (by simpa [a, hr2] using hj.symm)
        · exact hub (by simpa [b, hr3] using hj.symm)
      have hcnt_pre : ∀ v, v ≠ 4 → v ≠ a → v ≠ b → σ.count v = pre.count v := fun v h4 ha hb' ↦ by
        conv_lhs => rw [hlist]
        rw [List.count_append, List.count_eq_zero.mpr (show v ∉ [4, a, b] by simp [h4, ha, hb']),
          add_zero]
      rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)) with
        ⟨ha1, hb2⟩ | ⟨ha1, hb3⟩ | ⟨ha2, hb3⟩
      · exfalso
        have hcnt3 : 2 ≤ pre.count 3 := (hcnt_pre 3 (by omega) (by omega) (by omega)) ▸
          hmiss 3 (by omega) (by omega) (by omega) (by omega)
        simp only [pre, List.count_cons, List.count_nil, beq_iff_eq, OfNat.zero_ne_ofNat,
          ite_false] at hcnt3
        split_ifs at hcnt3 <;> omega
      · have hcnt2 : 2 ≤ pre.count 2 := (hcnt_pre 2 (by omega) (by omega) (by omega)) ▸
          hmiss 2 (by omega) (by omega) (by omega) (by omega)
        simp only [pre, List.count_cons, List.count_nil, beq_iff_eq, OfNat.zero_ne_ofNat,
          ite_false] at hcnt2
        have h23_eq : σ[2]'(by omega) = 2 ∧ σ[3]'(by omega) = 2 := by split_ifs at hcnt2 <;> omega
        rw [hlist, ha1, hb3]; simp only [pre, List.cons_append, List.nil_append, h23_eq.1, h23_eq.2]
        rcases (by omega : σ[1]'(by omega) = 0 ∨ σ[1]'(by omega) = 1) with h1e | h1e <;>
          simp [S₇, h1e]
      · have hcnt_both : 2 ≤ pre.count 0 ∧ 2 ≤ pre.count 1 := by
          obtain ⟨u, hu2, huc⟩ : ∃ u < 2, u ≠ c := by
            rcases (by omega : c = 0 ∨ c = 1) with hc | hc <;> [exact ⟨1, by omega, by omega⟩;
              exact ⟨0, by omega, by omega⟩]
          have hcu : 2 ≤ pre.count u := (hcnt_pre u (by omega) (by omega) (by omega)) ▸
            hmiss u (by omega) huc (by omega) (by omega)
          obtain ⟨k, hk4, hku⟩ := List.mem_iff_getElem.mp
            (List.count_pos_iff.mp (by omega : 0 < pre.count u))
          have hk4' : k < 4 := by simpa [pre] using hk4
          have hσk : σ[k]'(by omega) = u := by
            have : pre[k]'hk4 = σ[k]'(by omega) := by
              rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
                simp [pre, h0]
            exact this.symm.trans hku
          obtain ⟨r', hr', hr'0, hr'1, hr'2, hr'3⟩ := mk0312Occ (σ := σ) (k := k)
            (p₁ := 4) (p₂ := 5) (p₃ := 6) (by omega) (by omega) (by omega) (by omega)
            (by rw [hσk]; omega) (by omega) (by rw [htop]; omega)
          have hcc : 2 ≤ pre.count c := by
            rw [← hcnt_pre c (by omega) (by omega) (by omega)]
            refine (hchar r' hr').2 c (List.getElem_mem _) fun j hj ↦ ?_
            rcases fin4_cases j with rfl | rfl | rfl | rfl
            · have := (by simpa [hr'0] using hσk : σ[(r' 0).1] = u); omega
            · have := (by simpa [hr'1] using htop : σ[(r' 1).1] = 4); omega
            · have := (by simp only [hr'2, a] : σ[(r' 2).1] = a); omega
            · have := (by simp only [hr'3, b] : σ[(r' 3).1] = b); omega
          rcases (by omega : (c = 0 ∧ u = 1) ∨ (c = 1 ∧ u = 0)) with ⟨hc0, hu1⟩ | ⟨hc1, hu0⟩
          · exact ⟨hc0 ▸ hcc, hu1 ▸ hcu⟩
          · exact ⟨hu0 ▸ hcu, hc1 ▸ hcc⟩
        rcases hcnt_both with ⟨hc0, hc1⟩
        simp only [pre, List.count_cons, List.count_nil, beq_iff_eq, ite_true,
          Nat.zero_ne_one, ite_false] at hc0 hc1
        rw [hlist, ha2, hb3]; simp only [pre, List.cons_append, List.nil_append]
        have hcases : (σ[1]'(by omega) = 0 ∧ σ[2]'(by omega) = 1 ∧ σ[3]'(by omega) = 1) ∨
            (σ[1]'(by omega) = 1 ∧ σ[2]'(by omega) = 0 ∧ σ[3]'(by omega) = 1) ∨
            (σ[1]'(by omega) = 1 ∧ σ[2]'(by omega) = 1 ∧ σ[3]'(by omega) = 0) := by
          split_ifs at hc0 hc1 <;> omega
        rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> simp [S₇, e1, e2, e3]
    · simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide, isMinimal_0312_seven_of_cond _ _ _ _ (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma not_isMinimal_0312_eight {σ : List ℕ} (hlen : σ.length = 8) :
    ¬ IsMinimalInvSeq [0, 3, 1, 2] σ := fun hmin ↦ by
  have hip := isMinimalInvSeq_ipSet hmin
  obtain ⟨r, hr⟩ := (containsPattern_def _ _).mp hip.2.2
  obtain ⟨hr1, hr2, hr3, htop, hr0, h02, h23, h3t⟩ := (minimal_0312_shape hmin).2 r hr
  simp only [hlen] at hr1 hr2 hr3 htop hr0 h3t
  have hchar := (prop_minimal_characterization (by decide) hip.1 hip.2.1 hip.2.2).mp hmin
  set c := σ[(r 0).1]; set a := σ[6]'(by omega); set b := σ[7]'(by omega)
  have hca : c < a := by simpa [a, hr2] using h02
  have hab : a < b := by simpa [a, b, hr2, hr3] using h23
  have hb5 : b < 5 := by simpa [b, hr3] using h3t
  let V : Finset ℕ := Finset.range 5 \ {c, a, b}
  have hV_card : V.card = 2 := by
    rw [Finset.card_sdiff_of_subset (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact Finset.mem_range.mpr (by omega)),
      Finset.card_range, Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  let fib : ℕ → Finset (Fin 5) := fun v ↦ Finset.univ.filter fun i : Fin 5 ↦ σ[i.1]'(by omega) = v
  have hidx_lt5 : ∀ (v : ℕ) (i : Fin σ.length), v < 5 → v ≠ a → v ≠ b → σ[i.1] = v → i.1 < 5 :=
    fun v i hv5 hva hvb hi ↦ by
      have hi8 : i.1 < 8 := hlen ▸ i.2; by_contra hge
      rcases (by omega : i.1 = 5 ∨ i.1 = 6 ∨ i.1 = 7) with h5 | h6 | h7
      · have := (by simpa [h5] using htop : σ[i.1] = 5); omega
      · have := (by simp [a, h6] : σ[i.1] = a); omega
      · have := (by simp [b, h7] : σ[i.1] = b); omega
  have hfib_ge2 : ∀ v ∈ V, 2 ≤ (fib v).card := fun v hv ↦ by
    rw [Finset.mem_sdiff, Finset.mem_range] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hcnt : 2 ≤ σ.count v := (hchar r hr).2 v
      ((isCayleyPerm_def σ).mp hip.2.1 (σ[5]'(by omega)) (List.getElem_mem _) v
        (by rw [htop]; exact hv.1)) fun j hj ↦ by
      rcases fin4_cases j with rfl | rfl | rfl | rfl
      · exact hv.2.1 hj.symm
      · have := (by simpa [hr1] using htop : σ[(r 1).1] = 5); omega
      · exact hv.2.2.1 (by simpa [a, hr2] using hj.symm)
      · exact hv.2.2.2 (by simpa [b, hr3] using hj.symm)
    rw [count_eq_card_filter_fin_prefix] at hcnt
    have hcard_eq : (Finset.univ.filter fun i : Fin σ.length ↦ σ[i.1] = v).card = (fib v).card :=
      Finset.card_bij
        (fun i hi ↦ ⟨i.1, hidx_lt5 v i hv.1 hv.2.2.1 hv.2.2.2 (Finset.mem_filter.mp hi).2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨⟨i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    omega
  have hdisj : (V : Set ℕ).PairwiseDisjoint fib := fun _ _ _ _ huv ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  let r0fin : Fin 5 := ⟨(r 0).1, hr0⟩
  have hr0_not : r0fin ∉ V.biUnion fib := fun hmem ↦ by
    rcases Finset.mem_biUnion.mp hmem with ⟨v, hv, hfv⟩
    exact (Finset.mem_sdiff.mp hv).2
      (((Finset.mem_filter.mp hfv).2 : c = v) ▸ Finset.mem_insert_self c {a, b})
  have hcard_bi : (V.biUnion fib).card = 4 := by
    have h1 : 4 ≤ (V.biUnion fib).card := by
      rw [Finset.card_biUnion hdisj]
      calc 4 = ∑ _v ∈ V, 2 := by rw [Finset.sum_const, smul_eq_mul, hV_card]
        _ ≤ ∑ v ∈ V, (fib v).card := Finset.sum_le_sum hfib_ge2
    have h2 : (insert r0fin (V.biUnion fib)).card ≤ 5 := by
      simpa using Finset.card_le_univ (insert r0fin (V.biUnion fib))
    rw [Finset.card_insert_of_notMem hr0_not] at h2; omega
  have huniv : insert r0fin (V.biUnion fib) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem hr0_not, hcard_bi]; rfl)
  have hall_pre : ∀ i : Fin 5, i = r0fin ∨ σ[i.1]'(by omega) ∈ V := fun i ↦ by
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ i) with rfl | hbi
    · exact Or.inl rfl
    · obtain ⟨v, hv, hfv⟩ := Finset.mem_biUnion.mp hbi
      exact Or.inr ((Finset.mem_filter.mp hfv).2 ▸ hv)
  have hc_cnt1 : σ.count c ≤ 1 := by
    rw [count_eq_card_filter_fin_prefix]
    refine le_trans (Finset.card_le_card (t := {r 0}) fun i hi ↦ ?_) (by simp)
    have hi_eq : σ[i.1] = c := (Finset.mem_filter.mp hi).2
    rcases hall_pre ⟨i.1, hidx_lt5 c i (by omega) (by omega) (by omega) hi_eq⟩ with heq | hV
    · exact Finset.mem_singleton.mpr (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq))
    · exfalso; rw [hi_eq] at hV
      exact (Finset.mem_sdiff.mp hV).2 (Finset.mem_insert_self c {a, b})
  have hV_gt_a : ∀ v ∈ V, a < v := fun v hv ↦ by
    have hv_ne_a : v ≠ a := fun h ↦ by
      subst h; exact (Finset.mem_sdiff.mp hv).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_self a {b}))
    by_contra hle; rw [not_lt] at hle
    have hva : v < a := lt_of_le_of_ne hle hv_ne_a
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by have := hfib_ge2 v hv; omega : 0 < (fib v).card)
    have hσk : σ[k.1]'(by omega) = v := (Finset.mem_filter.mp hk).2
    obtain ⟨r', hr', hr'0, hr'1, hr'2, hr'3⟩ := mk0312Occ (σ := σ) (k := k.1)
      (p₁ := 5) (p₂ := 6) (p₃ := 7) (by omega) (by omega) (by omega) (by omega)
      (by rw [hσk]; exact hva) hab (by rw [htop]; exact hb5)
    have h2c : 2 ≤ σ.count c := (hchar r' hr').2 c (List.getElem_mem _) fun j hj ↦ by
      rcases fin4_cases j with rfl | rfl | rfl | rfl
      · have hvc : v = c := (by simpa [hr'0] using hσk : σ[(r' 0).1] = v).symm.trans hj
        exact (Finset.mem_sdiff.mp hv).2 (hvc ▸ Finset.mem_insert_self c {a, b})
      · have := (by simpa [hr'1] using htop : σ[(r' 1).1] = 5); omega
      · have := (by simp only [hr'2, a] : σ[(r' 2).1] = a); omega
      · have := (by simp only [hr'3, b] : σ[(r' 3).1] = b); omega
    omega
  have h0_val : σ[0]'(by omega) = 0 := Nat.le_zero.mp ((isInvSeq_def σ).mp hip.1 0 (by omega))
  have h1_le : σ[1]'(by omega) ≤ 1 := (isInvSeq_def σ).mp hip.1 1 (by omega)
  have hr0_zero : (0 : Fin 5) = r0fin := by
    rcases hall_pre 0 with h | hV
    · exact h
    · have := hV_gt_a _ hV; simp only [Fin.val_zero, h0_val] at this; omega
  rcases hall_pre 1 with h | hV
  · have := hr0_zero.trans h.symm; simp at this
  · have := hV_gt_a _ hV; simp only [Fin.val_one] at this; omega

/-- The inversion sequence basis type of `[0, 3, 1, 2]` is `[6, 5, 0]`. -/
theorem isbt_0312 : isbt [0, 3, 1, 2] = [6, 5, 0] := by
  rw [isbt_def, show mdd [0, 3, 1, 2] = 2 from by decide, show List.range 3 = [0, 1, 2] from rfl,
    List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  have h8 : Fintype.card {σ : InvSeq 8 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 0 :=
    @Fintype.card_eq_zero _ _ ⟨fun σ ↦ not_isMinimal_0312_eight σ.1.2.1 σ.2⟩
  exact congrArg₂ List.cons card_minimal_0312_six
    (congrArg₂ List.cons card_minimal_0312_seven (congrArg₂ List.cons h8 rfl))

/-- Length-range and exact counts for `[0, 3, 1, 2]`-minimal inversion sequences: every such
sequence has length between `6` and `8`, with `0` of lengths `4` and `5`, `6` of length `6`, `5`
of length `7`, and `0` of length `8`. -/
theorem isbt_0312_length_range_errata :
    (∀ σ : List ℕ, IsMinimalInvSeq [0, 3, 1, 2] σ → 6 ≤ σ.length ∧ σ.length ≤ 8) ∧
      Fintype.card {σ : InvSeq 4 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 0 ∧
      Fintype.card {σ : InvSeq 5 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 0 ∧
      Fintype.card {σ : InvSeq 6 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 6 ∧
      Fintype.card {σ : InvSeq 7 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 5 ∧
      Fintype.card {σ : InvSeq 8 // IsMinimalInvSeq [0, 3, 1, 2] σ.1} = 0 :=
  ⟨fun _ hmin ↦ (minimal_0312_shape hmin).1,
    @Fintype.card_eq_zero _ _ ⟨fun σ ↦ by
      have := (minimal_0312_shape σ.2).1.1; have := σ.1.2.1; omega⟩,
    @Fintype.card_eq_zero _ _ ⟨fun σ ↦ by
      have := (minimal_0312_shape σ.2).1.1; have := σ.1.2.1; omega⟩,
    card_minimal_0312_six, card_minimal_0312_seven,
    @Fintype.card_eq_zero _ _ ⟨fun σ ↦ not_isMinimal_0312_eight σ.1.2.1 σ.2⟩⟩

end Papers.arxiv_2602_12130
