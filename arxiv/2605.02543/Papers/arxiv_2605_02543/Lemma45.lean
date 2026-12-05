module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Nguyen's Single-Class Reduction Lemma (Lemma 4.5)

This module proves Nguyen's single-class coloring/partitioning lemma (Lemma 4.5 of Nguyen 2024,
used in Lemma `\ref{lem:nguyen-reduction-package}` of Section 4 in
`main.tex`) via iterative merging and pigeonhole.

## Main declarations

- `Papers.arxiv_2605_02543.pigeonhole_two_parts_avoid_color`: if `m ≥ 2` parts have total
  forbidden weight `< (m - 1) * |C''|`, then some color in `C''` is available on two distinct parts.
- `Papers.arxiv_2605_02543.nguyen_lemma45_single`: decomposes a color class `P` of weight
  `p * k + r` (`0 ≤ r < k`) into a colored part `P'` using `q ≤ p` colors from a palette `C'` of
  size `≥ k + p` and `t + 1` residual pieces of weight `< k` (`q + t = p`) with `w(P') ≥ q * k`
  and `w(X) ≥ t * k`.

## Source correspondence

- `main.tex`:
  - Section 4, Lemma `\ref{lem:nguyen-reduction-package}` (Nguyen's Lemma 4.5):
    `nguyen_lemma45_single`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section Lemma45

variable {V : Type*} {C : Type*}

private lemma exists_pairwise_heavy_light_partition {k : ℕ} (hk : 1 ≤ k) (w : V → ℕ)
    (hwt : ∀ v, w v ≤ k - 1) (R : Finset V) :
    ∃ (m : ℕ) (B : Fin m → Finset V),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ v ∈ R, ∃ i, v ∈ B i) ∧
      (∀ i, B i ⊆ R) ∧
      (∀ i, ∑ v ∈ B i, w v < k) ∧
      (∀ i j, i ≠ j → k ≤ ∑ v ∈ B i, w v + ∑ v ∈ B j, w v) := by
  classical
  have hmerge : ∀ (m : ℕ) (B : Fin m → Finset V),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      (∀ v ∈ R, ∃ i, v ∈ B i) →
      (∀ i, B i ⊆ R) →
      (∀ i, ∑ v ∈ B i, w v < k) →
      ∃ (m' : ℕ) (B' : Fin m' → Finset V),
        Pairwise (fun i j ↦ Disjoint (B' i) (B' j)) ∧
        (∀ v ∈ R, ∃ i, v ∈ B' i) ∧
        (∀ i, B' i ⊆ R) ∧
        (∀ i, ∑ v ∈ B' i, w v < k) ∧
        (∀ i j, i ≠ j → k ≤ ∑ v ∈ B' i, w v + ∑ v ∈ B' j, w v) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hdisj hcov hsub hlight
      by_cases hex : ∃ i j : Fin m, i ≠ j ∧ ∑ v ∈ B i, w v + ∑ v ∈ B j, w v < k
      · obtain ⟨i₀, j₀, hij, hsum_lt⟩ := hex
        let Sidx := (Finset.univ.erase j₀ : Finset (Fin m))
        let m1 := Sidx.card
        have hm1_lt : m1 < m := by
          dsimp only [m1, Sidx]
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          omega
        let e : Fin m1 ≃ Sidx := Sidx.equivFin.symm
        let B1 : Fin m1 → Finset V := fun a ↦
          if (e a).1 = i₀ then B i₀ ∪ B j₀ else B (e a).1
        refine ih m1 hm1_lt B1 ?_ ?_ ?_ ?_
        · intro a b hab
          have hea_ne : e a ≠ e b := fun h ↦ hab (e.injective h)
          have hval_ne : (e a).1 ≠ (e b).1 := fun h ↦ hea_ne (Subtype.ext h)
          dsimp only [B1]
          split_ifs with ha hb1 hb2
          · exact absurd (ha.trans hb1.symm) hval_ne
          · refine Finset.disjoint_union_left.mpr ⟨hdisj (ha ▸ hval_ne), ?_⟩
            refine hdisj ?_
            intro heq
            exact (Finset.mem_erase.mp (e b).2).1 heq.symm
          · refine Finset.disjoint_union_right.mpr
              ⟨hdisj (fun heq ↦ hval_ne (heq.trans hb2.symm)), ?_⟩
            refine hdisj ?_
            intro heq
            exact (Finset.mem_erase.mp (e a).2).1 heq
          · exact hdisj hval_ne
        · intro v hv
          obtain ⟨t, ht⟩ := hcov v hv
          by_cases htj : t = j₀
          · have hi₀_mem : i₀ ∈ Sidx := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
            refine ⟨e.symm ⟨i₀, hi₀_mem⟩, ?_⟩
            dsimp only [B1]
            rw [e.apply_symm_apply]
            simp only [↓reduceIte]
            exact Finset.mem_union_right _ (htj ▸ ht)
          · have ht_mem : t ∈ Sidx := Finset.mem_erase.mpr ⟨htj, Finset.mem_univ _⟩
            refine ⟨e.symm ⟨t, ht_mem⟩, ?_⟩
            dsimp only [B1]
            rw [e.apply_symm_apply]
            split_ifs with ht_eq
            · exact Finset.mem_union_left _ (ht_eq ▸ ht)
            · exact ht
        · intro a
          dsimp only [B1]
          split_ifs
          · exact Finset.union_subset (hsub i₀) (hsub j₀)
          · exact hsub _
        · intro a
          dsimp only [B1]
          split_ifs
          · rw [Finset.sum_union (hdisj hij)]
            exact hsum_lt
          · exact hlight _
      · push Not at hex
        exact ⟨m, B, hdisj, hcov, hsub, hlight, hex⟩
  let m₀ := R.card
  let e₀ := R.equivFin
  let B₀ : Fin m₀ → Finset V := fun i ↦ {(e₀.symm i).1}
  exact hmerge m₀ B₀
    (fun i j hij ↦ by
      simp only [B₀, Finset.disjoint_singleton]
      intro heq
      exact hij (e₀.symm.injective (Subtype.ext heq)))
    (fun v hv ↦ ⟨e₀ ⟨v, hv⟩, by simp [B₀]⟩)
    (fun i ↦ Finset.singleton_subset_iff.mpr (e₀.symm i).2)
    (fun i ↦ by
      simp only [B₀, Finset.sum_singleton]
      exact (hwt _).trans_lt (Nat.sub_lt hk Nat.one_pos))

/-- Pigeonhole on `m ≥ 2` parts: if the sum of forbidden list sizes over `m` parts is strictly
less than `(m - 1) * |C''|`, then some color `α ∈ C''` is avoided by all vertices in two
distinct parts `B a` and `B b`. -/
theorem pigeonhole_two_parts_avoid_color {m : ℕ} (hm : 2 ≤ m)
    (F : V → Finset C) (B : Fin m → Finset V) (C'' : Finset C)
    (hw_lt : ∑ i : Fin m, ∑ v ∈ B i, (F v).card < (m - 1) * C''.card) :
    ∃ (α : C) (a b : Fin m), α ∈ C'' ∧ a ≠ b ∧
      (∀ v ∈ B a, α ∉ F v) ∧ (∀ v ∈ B b, α ∉ F v) := by
  classical
  let A : Fin m → Finset C := fun i ↦ C''.filter (fun α ↦ ∀ v ∈ B i, α ∉ F v)
  have hA_ge : ∀ i : Fin m, C''.card ≤ (A i).card + ∑ v ∈ B i, (F v).card := fun i ↦ by
    have hcomp : C'' \ A i ⊆ (B i).biUnion F := by
      intro α hα
      rw [Finset.mem_sdiff] at hα
      by_contra hnot
      apply hα.2
      refine Finset.mem_filter.mpr ⟨hα.1, fun v hv hFv ↦ hnot ?_⟩
      exact Finset.mem_biUnion.mpr ⟨v, hv, hFv⟩
    have hdiff : C''.card - (A i).card ≤ ((B i).biUnion F).card := by
      have hsub : A i ⊆ C'' := Finset.filter_subset _ _
      rw [← Finset.card_sdiff_of_subset hsub]
      exact Finset.card_le_card hcomp
    have hle : ((B i).biUnion F).card ≤ ∑ v ∈ B i, (F v).card := Finset.card_biUnion_le
    omega
  have hsum_gt : C''.card < ∑ i : Fin m, (A i).card := by
    have hsum1 : m * C''.card ≤ (∑ i : Fin m, (A i).card) + ∑ i : Fin m, ∑ v ∈ B i, (F v).card := by
      calc
        m * C''.card = ∑ _i : Fin m, C''.card := by simp
        _ ≤ ∑ i : Fin m, ((A i).card + ∑ v ∈ B i, (F v).card) :=
              Finset.sum_le_sum (fun i _ ↦ hA_ge i)
        _ = (∑ i : Fin m, (A i).card) + ∑ i : Fin m, ∑ v ∈ B i, (F v).card :=
              Finset.sum_add_distrib
    have hmul : (m - 1) * C''.card + C''.card = m * C''.card := by
      cases m with
      | zero => omega
      | succ m1 => rw [Nat.add_sub_cancel, Nat.succ_mul]
    omega
  have hsum_eq : ∑ i : Fin m, (A i).card =
      ∑ α ∈ C'', (Finset.univ.filter (fun i : Fin m ↦ α ∈ A i)).card := by
    have h1 : ∑ i : Fin m, (A i).card =
        ∑ i : Fin m, ∑ α ∈ C'', if α ∈ A i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hAi : A i ⊆ C'' := Finset.filter_subset _ _
      rw [Finset.sum_boole]
      congr 1
      ext α
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hAi h, h⟩, fun h ↦ h.2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_boole]
    simp
  rw [hsum_eq] at hsum_gt
  have hex : ∃ α ∈ C'', 1 < (Finset.univ.filter (fun i : Fin m ↦ α ∈ A i)).card := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ α ∈ C'', (Finset.univ.filter (fun i : Fin m ↦ α ∈ A i)).card ≤ C''.card := by
      calc
        ∑ α ∈ C'', (Finset.univ.filter (fun i : Fin m ↦ α ∈ A i)).card
            ≤ ∑ _α ∈ C'', 1 := Finset.sum_le_sum hnone
        _ = C''.card := by simp
    omega
  obtain ⟨α, hαC, hcard_gt⟩ := hex
  let Sα := Finset.univ.filter (fun i : Fin m ↦ α ∈ A i)
  have h1 : 1 < Sα.card := hcard_gt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  rw [Finset.mem_filter] at ha hb
  exact ⟨α, a, b, hαC, hab, (Finset.mem_filter.mp ha.2).2, (Finset.mem_filter.mp hb.2).2⟩

/-- **Single-class coloring and partition lemma**: given `k ≥ 1`, vertex weights
`|(F v)| ≤ k - 1`, and a palette `C'` with `k + ⌊w(P)/k⌋ ≤ |C'|`, `P` decomposes into `P' ⊔ X`
with `X` partitioned into `t + 1` pieces of weight `< k` and `P'` colored with at most `q` colors
from `C'` avoiding `F` (`q + t = ⌊w(P)/k⌋` and `q * k ≤ w(P')`). -/
theorem nguyen_lemma45_single [DecidableEq V] [DecidableEq C] {k : ℕ} (hk : 1 ≤ k)
    (F : V → Finset C) (hF : ∀ v, (F v).card ≤ k - 1) (C' : Finset C) (P : Finset V)
    (hC'_ge : k + (∑ v ∈ P, (F v).card) / k ≤ C'.card) :
    ∃ (q t : ℕ) (P' X : Finset V) (parts : Fin (t + 1) → Finset V)
      (colP' : V → C),
      q + t = (∑ v ∈ P, (F v).card) / k ∧
      P' ⊆ P ∧ X = P \ P' ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (parts j₁) (parts j₂)) ∧
      (∀ v ∈ X, ∃ j, v ∈ parts j) ∧
      (∀ j, parts j ⊆ X) ∧
      (∀ j, ∑ v ∈ parts j, (F v).card < k) ∧
      (∀ v ∈ P', colP' v ∈ C' ∧ colP' v ∉ F v) ∧
      ((P'.image colP').card ≤ q) ∧
      q * k ≤ ∑ v ∈ P', (F v).card ∧
      t * k ≤ ∑ v ∈ X, (F v).card := by
  let p := (∑ v ∈ P, (F v).card) / k
  have hkpos : 0 < k := hk
  have hstep : ∀ (u : ℕ) (usedC : Finset C) (P' R : Finset V) (colP' : V → C),
      usedC ⊆ C' → usedC.card ≤ u →
      P' ⊆ P → R = P \ P' →
      (∀ v ∈ P', colP' v ∈ usedC ∧ colP' v ∉ F v) →
      u * k ≤ ∑ v ∈ P', (F v).card →
      u + (∑ v ∈ R, (F v).card) / k ≤ p →
      ∃ (q t : ℕ) (P'' X : Finset V) (parts : Fin (t + 1) → Finset V) (colP'' : V → C),
        q + t = p ∧
        P'' ⊆ P ∧ X = P \ P'' ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (parts j₁) (parts j₂)) ∧
        (∀ v ∈ X, ∃ j, v ∈ parts j) ∧
        (∀ j, parts j ⊆ X) ∧
        (∀ j, ∑ v ∈ parts j, (F v).card < k) ∧
        (∀ v ∈ P'', colP'' v ∈ C' ∧ colP'' v ∉ F v) ∧
        ((P''.image colP'').card ≤ q) ∧
        q * k ≤ ∑ v ∈ P'', (F v).card ∧
        t * k ≤ ∑ v ∈ X, (F v).card := by
    intro u
    have hrec : ∀ (n : ℕ) (u : ℕ) (usedC : Finset C) (P' R : Finset V) (colP' : V → C),
        p - u = n →
        usedC ⊆ C' → usedC.card ≤ u →
        P' ⊆ P → R = P \ P' →
        (∀ v ∈ P', colP' v ∈ usedC ∧ colP' v ∉ F v) →
        u * k ≤ ∑ v ∈ P', (F v).card →
        u + (∑ v ∈ R, (F v).card) / k ≤ p →
        ∃ (q t : ℕ) (P'' X : Finset V) (parts : Fin (t + 1) → Finset V) (colP'' : V → C),
          q + t = p ∧
          P'' ⊆ P ∧ X = P \ P'' ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (parts j₁) (parts j₂)) ∧
          (∀ v ∈ X, ∃ j, v ∈ parts j) ∧
          (∀ j, parts j ⊆ X) ∧
          (∀ j, ∑ v ∈ parts j, (F v).card < k) ∧
          (∀ v ∈ P'', colP'' v ∈ C' ∧ colP'' v ∉ F v) ∧
          ((P''.image colP'').card ≤ q) ∧
          q * k ≤ ∑ v ∈ P'', (F v).card ∧
          t * k ≤ ∑ v ∈ X, (F v).card := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro u usedC P' R colP' hn husedC hused_card hP'sub hR_eq hcolP' huP' hbudget
        let r := (∑ v ∈ R, (F v).card) / k
        have hR_lt : ∑ v ∈ R, (F v).card < (r + 1) * k := by
          simpa only [r, Nat.add_mul, Nat.one_mul] using
            Nat.lt_div_mul_add hkpos (a := ∑ v ∈ R, (F v).card)
        obtain ⟨m, B, hdisjB, hcovB, hsubB, hlightB, hpairB⟩ :=
          exists_pairwise_heavy_light_partition hk (fun v ↦ (F v).card) hF R
        by_cases hm_le : m ≤ r + 1
        · by_cases hgap : u + r < p
          · by_cases hm0 : m = 0
            · have hR_empty : R = ∅ := by
                ext v
                simp only [Finset.notMem_empty, iff_false]
                intro hv
                obtain ⟨i, -⟩ := hcovB v hv
                exact False.elim (Nat.not_lt_zero i.1 (hm0 ▸ i.2))
              have hwP' : p * k ≤ ∑ v ∈ P', (F v).card := by
                have hP_eq : P = P' ∪ R := by
                  rw [hR_eq]
                  exact (Finset.union_sdiff_of_subset hP'sub).symm
                have hdisjPR : Disjoint P' R := by
                  rw [hR_eq]
                  exact Finset.disjoint_left.mpr fun _ hv hdiff ↦ (Finset.mem_sdiff.mp hdiff).2 hv
                have hsum_eq : ∑ v ∈ P, (F v).card = ∑ v ∈ P', (F v).card := by
                  conv_lhs => rw [hP_eq, Finset.sum_union hdisjPR, hR_empty, Finset.sum_empty,
                    Nat.add_zero]
                have hdiv : p * k ≤ ∑ v ∈ P, (F v).card := Nat.div_mul_le_self _ k
                omega
              refine ⟨p, 0, P', R, fun _ ↦ ∅, colP', rfl, hP'sub, hR_eq,
                fun i j hij ↦ absurd (Fin.ext (by
                  have hi := i.isLt
                  have hj := j.isLt
                  omega)) hij,
                fun v hv ↦ absurd (hR_empty ▸ hv) (Finset.notMem_empty _),
                fun _ ↦ hR_empty.symm ▸ Finset.Subset.rfl,
                fun _ ↦ by simpa using hkpos,
                fun v hv ↦ ⟨husedC (hcolP' v hv).1, (hcolP' v hv).2⟩, ?_, hwP',
                by simp⟩
              have him : P'.image colP' ⊆ usedC := fun c hc ↦ by
                rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
                exact (hcolP' v hv).1
              have hup : u ≤ p := Nat.le_trans (Nat.le_add_right _ _) hbudget
              exact (Finset.card_le_card him).trans (hused_card.trans hup)
            · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
              let C'' := C' \ usedC
              have hC''_ge : k + r ≤ C''.card := by
                have h1 : C''.card = C'.card - usedC.card :=
                  Finset.card_sdiff_of_subset husedC
                have hpk : k + p ≤ C'.card := hC'_ge
                have hru : r + u ≤ p := Nat.add_comm r u ▸ hbudget
                omega
              have hpiece_avail : ∀ i : Fin m, ∃ α ∈ C'', ∀ v ∈ B i, α ∉ F v := fun i ↦ by
                have hbi_lt : ((B i).biUnion F).card < C''.card := by
                  calc
                    ((B i).biUnion F).card ≤ ∑ v ∈ B i, (F v).card := Finset.card_biUnion_le
                    _ < k := hlightB i
                    _ ≤ k + r := Nat.le_add_right _ _
                    _ ≤ C''.card := hC''_ge
                by_contra hnone
                push Not at hnone
                have hsubC : C'' ⊆ (B i).biUnion F := fun α hα ↦ by
                  rcases hnone α hα with ⟨v, hv, hFv⟩
                  exact Finset.mem_biUnion.mpr ⟨v, hv, hFv⟩
                exact hbi_lt.not_ge (Finset.card_le_card hsubC)
              choose colB hcolB_mem hcolB_av using hpiece_avail
              have hR_cov : ∀ v ∈ R, ∃! i : Fin m, v ∈ B i := fun v hv ↦ by
                obtain ⟨i, hi⟩ := hcovB v hv
                refine ⟨i, hi, fun j hj ↦ ?_⟩
                by_contra hne
                exact Finset.disjoint_left.mp (hdisjB hne) hj hi
              let colP'' : V → C := fun v ↦
                if hv : v ∈ R then colB (hR_cov v hv).choose else colP' v
              have hcol_sub : (P.image colP'').card ≤ p := by
                have him_sub : P.image colP'' ⊆ usedC ∪ Finset.univ.image colB := by
                  intro α hα
                  rcases Finset.mem_image.mp hα with ⟨v, hv, rfl⟩
                  dsimp only [colP'']
                  split_ifs with hvR
                  · exact Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
                  · have hvP' : v ∈ P' := by
                      by_contra hvnot
                      exact hvR (hR_eq ▸ Finset.mem_sdiff.mpr ⟨hv, hvnot⟩)
                    exact Finset.mem_union_left _ (hcolP' v hvP').1
                calc
                  (P.image colP'').card
                      ≤ (usedC ∪ Finset.univ.image colB).card := Finset.card_le_card him_sub
                  _ ≤ usedC.card + (Finset.univ.image colB).card := Finset.card_union_le _ _
                  _ ≤ u + m := Nat.add_le_add hused_card
                        (Finset.card_image_le.trans (by simp))
                  _ ≤ p := by dsimp only [r] at hgap; omega
              have hP''_col : ∀ v ∈ P, colP'' v ∈ C' ∧ colP'' v ∉ F v := fun v hv ↦ by
                dsimp only [colP'']
                split_ifs with hvR
                · exact ⟨Finset.sdiff_subset (hcolB_mem _),
                    hcolB_av _ _ (hR_cov v hvR).choose_spec.1⟩
                · have hvP' : v ∈ P' := by
                    by_contra hvnot
                    exact hvR (hR_eq ▸ Finset.mem_sdiff.mpr ⟨hv, hvnot⟩)
                  exact ⟨husedC (hcolP' v hvP').1, (hcolP' v hvP').2⟩
              have hwP : p * k ≤ ∑ v ∈ P, (F v).card := Nat.div_mul_le_self _ k
              refine ⟨p, 0, P, ∅, fun _ ↦ ∅, colP'', rfl, Finset.Subset.rfl,
                (Finset.sdiff_self P).symm,
                fun i j hij ↦ absurd (Fin.ext (by
                  have hi := i.isLt
                  have hj := j.isLt
                  omega)) hij,
                fun _ hv ↦ absurd hv (Finset.notMem_empty _),
                fun _ ↦ Finset.Subset.rfl,
                fun _ ↦ by simpa using hkpos,
                hP''_col, hcol_sub, hwP, by simp⟩
          · have hur_eq : u + r = p := by dsimp only [r] at hbudget hgap ⊢; omega
            have hparts_ex : ∃ parts : Fin (r + 1) → Finset V,
                Pairwise (fun j₁ j₂ ↦ Disjoint (parts j₁) (parts j₂)) ∧
                (∀ v ∈ R, ∃ j, v ∈ parts j) ∧
                (∀ j, parts j ⊆ R) ∧
                (∀ j, ∑ v ∈ parts j, (F v).card < k) := by
              refine ⟨fun j ↦ if hj : j.1 < m then B ⟨j.1, hj⟩ else ∅, ?_, ?_, ?_, ?_⟩
              · intro j₁ j₂ hjne
                dsimp only
                split_ifs with h1 h2
                · exact hdisjB (fun heq ↦ hjne (Fin.ext (by
                    have := congrArg Fin.val heq
                    simpa using this)))
                · simp
                · simp
                · simp
              · intro v hv
                obtain ⟨i, hi⟩ := hcovB v hv
                have hi_lt : i.1 < r + 1 := lt_of_lt_of_le i.2 hm_le
                refine ⟨⟨i.1, hi_lt⟩, ?_⟩
                simp only [i.2, ↓reduceDIte]
                exact hi
              · intro j
                dsimp only
                split_ifs with hj
                · exact hsubB _
                · exact Finset.empty_subset R
              · intro j
                dsimp only
                split_ifs with hj
                · exact hlightB _
                · simpa using hkpos
            obtain ⟨parts, hdisj_p, hcov_p, hsub_p, hlight_p⟩ := hparts_ex
            have him_sub : P'.image colP' ⊆ usedC := fun c hc ↦ by
              rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
              exact (hcolP' v hv).1
            exact ⟨u, r, P', R, parts, colP', hur_eq, hP'sub, hR_eq,
              hdisj_p, hcov_p, hsub_p, hlight_p,
              fun v hv ↦ ⟨husedC (hcolP' v hv).1, (hcolP' v hv).2⟩,
              (Finset.card_le_card him_sub).trans hused_card, huP',
              Nat.div_mul_le_self _ k⟩
        · have hr_nonneg : 0 ≤ (∑ v ∈ R, (F v).card) / k := Nat.zero_le _
          have hm2 : 2 ≤ m := by dsimp only [r] at hm_le; omega
          let C'' := C' \ usedC
          have hC''_ge : k + r ≤ C''.card := by
            have h1 : C''.card = C'.card - usedC.card :=
              Finset.card_sdiff_of_subset husedC
            have hpk : k + p ≤ C'.card := hC'_ge
            have hru : r + u ≤ p := by dsimp only [r]; exact Nat.add_comm _ _ ▸ hbudget
            omega
          have hw_lt : ∑ i : Fin m, ∑ v ∈ B i, (F v).card < (m - 1) * C''.card := by
            have hsum_R : ∑ i : Fin m, ∑ v ∈ B i, (F v).card = ∑ v ∈ R, (F v).card := by
              have hR_eq' : R = (Finset.univ : Finset (Fin m)).biUnion B := by
                ext v
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨hcovB v, fun ⟨i, hi⟩ ↦ hsubB i hi⟩
              conv_rhs => rw [hR_eq']
              exact (Finset.sum_biUnion (fun i _ j _ hij ↦ hdisjB hij)).symm
            have hmul1 : (r + 1) * k ≤ (m - 1) * (k + r) := by
              have hm1_ge : r + 1 ≤ m - 1 := by dsimp only [r] at hm_le ⊢; omega
              have hkr : k ≤ k + r := Nat.le_add_right k r
              exact Nat.mul_le_mul hm1_ge hkr
            have hmul2 : (m - 1) * (k + r) ≤ (m - 1) * C''.card :=
              Nat.mul_le_mul_left (m - 1) hC''_ge
            omega
          obtain ⟨α, a, b, hαC'', hab, hα_a, hα_b⟩ :=
            pigeonhole_two_parts_avoid_color hm2 F B C'' hw_lt
          have hαC' : α ∈ C' := Finset.sdiff_subset hαC''
          let piece : Finset V := B a ∪ B b
          have hpiece_R : piece ⊆ R := Finset.union_subset (hsubB a) (hsubB b)
          have hpiece_disj_P' : Disjoint P' piece := by
            have hdisjPR : Disjoint P' R := by
              rw [hR_eq]
              exact Finset.disjoint_left.mpr fun _ hv hdiff ↦ (Finset.mem_sdiff.mp hdiff).2 hv
            exact hdisjPR.mono_right hpiece_R
          have hpiece_wt : k ≤ ∑ v ∈ piece, (F v).card := by
            rw [Finset.sum_union (hdisjB hab)]
            exact hpairB a b hab
          let P'next := P' ∪ piece
          let Rnext := R \ piece
          let usedCnext := insert α usedC
          let colP'next : V → C := fun v ↦ if v ∈ piece then α else colP' v
          have hu_lt_p : u < p := by
            by_contra hle
            have hu_ge : p ≤ u := by omega
            have hsum_R0 : (∑ v ∈ R, (F v).card) / k = 0 := by
              have hdiv_le0 : (∑ v ∈ R, (F v).card) / k ≤ 0 := by omega
              exact Nat.le_zero.mp hdiv_le0
            have hR_lt_k : ∑ v ∈ R, (F v).card < k := by
              have h1 := Nat.lt_div_mul_add hkpos (a := ∑ v ∈ R, (F v).card)
              rw [hsum_R0, Nat.zero_mul, Nat.zero_add] at h1
              exact h1
            have hpiece_le_R : ∑ v ∈ piece, (F v).card ≤ ∑ v ∈ R, (F v).card :=
              Finset.sum_le_sum_of_subset hpiece_R
            omega
          have hn_pos : 0 < n := by omega
          have hn_next : p - (u + 1) < n := by omega
          have hP'next_sub : P'next ⊆ P := Finset.union_subset hP'sub (hpiece_R.trans (by
            rw [hR_eq]; exact Finset.sdiff_subset))
          have hRnext_eq : Rnext = P \ P'next := by
            ext v
            simp only [Rnext, P'next, Finset.mem_sdiff, Finset.mem_union]
            rw [hR_eq, Finset.mem_sdiff]
            tauto
          have huP'next : (u + 1) * k ≤ ∑ v ∈ P'next, (F v).card := by
            rw [Finset.sum_union hpiece_disj_P', Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add huP' hpiece_wt
          have hbudget_next : (u + 1) + (∑ v ∈ Rnext, (F v).card) / k ≤ p := by
            have hsum_split : ∑ v ∈ R, (F v).card =
                (∑ v ∈ Rnext, (F v).card) + ∑ v ∈ piece, (F v).card := by
              have hR_eq'' : R = Rnext ∪ piece := (Finset.sdiff_union_of_subset hpiece_R).symm
              have hdisjRp : Disjoint Rnext piece := Finset.disjoint_left.mpr fun _ hx hp ↦
                (Finset.mem_sdiff.mp hx).2 hp
              conv_lhs => rw [hR_eq'', Finset.sum_union hdisjRp]
            have hdiv_step : k + ∑ v ∈ Rnext, (F v).card ≤ ∑ v ∈ R, (F v).card := by omega
            have hdiv_le : (∑ v ∈ Rnext, (F v).card) / k + 1 ≤ (∑ v ∈ R, (F v).card) / k := by
              have h1 := Nat.div_le_div_right (c := k) hdiv_step
              rw [Nat.add_comm k _, Nat.add_div_right _ hkpos] at h1
              exact h1
            omega
          refine ih (p - (u + 1)) hn_next (u + 1) usedCnext P'next Rnext colP'next rfl
            (Finset.insert_subset_iff.mpr ⟨hαC', husedC⟩)
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hused_card 1))
            hP'next_sub hRnext_eq (fun v hv ↦ ?_) huP'next hbudget_next
          dsimp only [colP'next]
          rcases Finset.mem_union.mp hv with hvP' | hvpiece
          · have hv_not : v ∉ piece := Finset.disjoint_left.mp hpiece_disj_P' hvP'
            simp only [hv_not, ↓reduceIte]
            exact ⟨Finset.mem_insert_of_mem (hcolP' v hvP').1, (hcolP' v hvP').2⟩
          · simp only [hvpiece, ↓reduceIte]
            refine ⟨Finset.mem_insert_self _ _, ?_⟩
            rcases Finset.mem_union.mp hvpiece with hva | hvb
            · exact hα_a v hva
            · exact hα_b v hvb
    exact fun usedC P' R colP' h1 h2 h3 h4 h5 h6 h7 ↦
      hrec (p - u) u usedC P' R colP' rfl h1 h2 h3 h4 h5 h6 h7
  have hC_nonempty : Nonempty C := by
    have hpos : 0 < C'.card := lt_of_lt_of_le hkpos (hC'_ge.trans' (Nat.le_add_right _ _))
    obtain ⟨α, _⟩ := Finset.card_pos.mp hpos
    exact ⟨α⟩
  have hinit_emp : (∅ : Finset C) ⊆ C' := Finset.empty_subset _
  have hinit_card : (∅ : Finset C).card ≤ 0 := by simp
  have hinit_sub : (∅ : Finset V) ⊆ P := Finset.empty_subset _
  have hinit_R : P = P \ (∅ : Finset V) := Finset.sdiff_empty.symm
  have hinit_col : ∀ v ∈ (∅ : Finset V), (fun _ : V ↦ Classical.arbitrary C) v ∈ (∅ : Finset C) ∧
      (fun _ : V ↦ Classical.arbitrary C) v ∉ F v := fun _ hv ↦ absurd hv (Finset.notMem_empty _)
  have hinit_uk : 0 * k ≤ ∑ v ∈ (∅ : Finset V), (F v).card := by simp
  have hinit_bud : 0 + (∑ v ∈ P, (F v).card) / k ≤ p := by simp [p]
  exact hstep 0 (∅ : Finset C) (∅ : Finset V) P (fun _ ↦ Classical.arbitrary C)
    hinit_emp hinit_card hinit_sub hinit_R hinit_col hinit_uk hinit_bud

end Lemma45

end Papers.arxiv_2605_02543
