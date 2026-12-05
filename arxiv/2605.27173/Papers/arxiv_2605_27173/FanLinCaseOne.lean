module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import Papers.arxiv_2605_27173.FanLinSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Case 1 (`s ≥ δ + 1`) Spectral Radius Comparison for Theorem 1.5

This module formalizes the Case 1 (`s ≥ δ + 1`) spectral radius comparison supporting
Theorem 1.5 of Fan and Lin (2026), as cited in Zhong and Lu
(`arXiv:2605.27173`):

- `adjSpectralRadius_fanLin_lt_of_gt`: for `1 ≤ k ≤ δ < s`, `2 * s + 2 ≤ n + k`, and
  `8 * δ + 4 ≤ n + 5 * k`,
  `ρ(extremalFanLinGraph n s k) < ρ(extremalFanLinGraph n δ k)`.

## Main declarations

- `adjSpectralRadius_fanLin_lt_of_gt`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 1 (`\label{th:1.5.}`, Fan and Lin [BY]): Case 1 (`s ≥ δ + 1`) spectral comparison
  between `extremalFanLinGraph n s k` and `extremalFanLinGraph n δ k`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Internal Helpers and Algebraic Inequality -/

section Helpers

private lemma nat_cast_sub_real {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) :=
  Nat.cast_sub h

private lemma card_filter_ge_fin {n d : ℕ} (hd : d ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ d ≤ u.val).card = n - d := by
  let emb : Fin (n - d) ↪ Fin n :=
    ⟨fun r ↦ ⟨r.val + d, Nat.add_lt_of_lt_sub r.isLt⟩,
     fun _ _ h ↦ Fin.ext (Nat.add_right_cancel (Fin.mk.inj h))⟩
  have hfil : (Finset.univ.filter fun u : Fin n ↦ d ≤ u.val) = Finset.univ.image emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    refine ⟨fun hu ↦ ⟨⟨u.val - d, by omega⟩, Fin.ext (Nat.sub_add_cancel hu)⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    rw [← hr]
    exact Nat.le_add_left _ _
  rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_lt_fin {n d : ℕ} (hd : d ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < d).card = d := by
  let emb : Fin d ↪ Fin n :=
    ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hd⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hfil : (Finset.univ.filter fun j : Fin n ↦ j.val < d) = Finset.univ.image emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

private lemma card_part_sum {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (part : V → Option ι) :
    Fintype.card {v : V // part v = none} +
      ∑ i : ι, Fintype.card {v : V // part v = some i} = Fintype.card V := by
  classical
  simp_rw [Fintype.card_subtype]
  have hbi : (Finset.univ.filter fun v : V ↦ part v = none) ∪
      Finset.univ.biUnion (fun i : ι ↦ Finset.univ.filter fun v : V ↦ part v = some i) =
      Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, iff_true]
    cases part v with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hdisj1 : Disjoint (Finset.univ.filter fun v : V ↦ part v = none)
      (Finset.univ.biUnion fun i : ι ↦ Finset.univ.filter fun v : V ↦ part v = some i) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hv1 hv2
    rcases hv2 with ⟨i, _, _, hi⟩
    rw [hv1.2] at hi
    cases hi
  have hdisj2 : Pairwise fun i₁ i₂ : ι ↦
      Disjoint (Finset.univ.filter fun v : V ↦ part v = some i₁)
        (Finset.univ.filter fun v : V ↦ part v = some i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    rw [hv1.2] at hv2
    exact hne (Option.some.inj hv2.2)
  rw [← Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ hdisj2 hne,
    ← Finset.card_union_of_disjoint hdisj1, hbi, Finset.card_univ]

private lemma fanLin_case1_alg {n δ k s ρ ρ' : ℝ}
    (hk : 1 ≤ k) (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 2 ≤ n + k) (hn_δ : 8 * δ + 4 ≤ n + 5 * k)
    (hρ_lt : ρ < n - 1) (hρ'_gt : n - δ + k - 2 < ρ') (hρ'_le : ρ' ≤ ρ) :
    0 < (2 * n - 2 * δ - 3 * s + 3 * k - 4) * (s / ρ) -
      (δ - k + 1) * ((ρ' - (n + k - 2 * δ - 2)) / ρ') := by
  have hρ'_pos : 0 < ρ' := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hs_pos : 0 < s := by linarith
  have hda'_pos : 0 < ρ' - (n + k - 2 * δ - 2) := by linarith
  have hdiff_pos : 0 < (2 * n - 2 * δ - 3 * s + 3 * k - 4) * s * ρ' -
      (δ - k + 1) * (ρ' - (n + k - 2 * δ - 2)) * ρ := by
    have h1 : (δ - k + 1) * (ρ' - (n + k - 2 * δ - 2)) * ρ <
        s * (ρ' - (n + k - 2 * δ - 2)) * ρ := by
      have hlt_s : δ - k + 1 < s := by linarith
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hlt_s hda'_pos) hρ_pos
    have h2 : ρ' * (n + k - 2 * δ - 2) ≤ ρ * (n + k - 2 * δ - 2) :=
      mul_le_mul_of_nonneg_right hρ'_le (by linarith)
    have h3 : 0 < 3 * n - 4 * δ - 3 * s + 4 * k - 6 - ρ := by linarith
    have hid : (2 * n - 2 * δ - 3 * s + 3 * k - 4) * s * ρ' -
        s * (ρ' - (n + k - 2 * δ - 2)) * ρ =
        s * ((2 * n - 2 * δ - 3 * s + 3 * k - 4 - ρ) * ρ' +
          ρ * (n + k - 2 * δ - 2)) := by ring
    have h4 : s * (ρ' * (3 * n - 4 * δ - 3 * s + 4 * k - 6 - ρ)) ≤
        s * ((2 * n - 2 * δ - 3 * s + 3 * k - 4 - ρ) * ρ' +
          ρ * (n + k - 2 * δ - 2)) := by
      nlinarith
    have hpos : 0 < s * (ρ' * (3 * n - 4 * δ - 3 * s + 4 * k - 6 - ρ)) :=
      mul_pos hs_pos (mul_pos hρ'_pos h3)
    linarith
  have hrew : (2 * n - 2 * δ - 3 * s + 3 * k - 4) * (s / ρ) -
      (δ - k + 1) * ((ρ' - (n + k - 2 * δ - 2)) / ρ') =
      ((2 * n - 2 * δ - 3 * s + 3 * k - 4) * s * ρ' -
        (δ - k + 1) * (ρ' - (n + k - 2 * δ - 2)) * ρ) / (ρ * ρ') := by
    field_simp [hρ_pos.ne', hρ'_pos.ne']
  rw [hrew]
  exact div_pos hdiff_pos (mul_pos hρ_pos hρ'_pos)

private lemma fanLin_case1_rayleigh_diff {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG : G.Connected) (hG' : G'.Connected) (hnt : Nontrivial V) :
    let x := Matrix.perronVec (G.adjMatrix ℝ)
    let y := Matrix.perronVec (G'.adjMatrix ℝ)
    (G'.adjSpectralRadius - G.adjSpectralRadius) * (y ⬝ᵥ x) =
      ∑ u : V, ∑ v : V, y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v := by
  intro x y
  have hirr_G := hG.isIrreducible_adjMatrix
  have hirr_G' := hG'.isIrreducible_adjMatrix
  have hy_eig : G'.adjMatrix ℝ *ᵥ y = G'.adjSpectralRadius • y := by
    dsimp [y]; rw [← perronRoot_adjMatrix_eq]; exact Matrix.mulVec_perronVec hirr_G'
  have hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
    dsimp [x]; rw [← perronRoot_adjMatrix_eq]; exact Matrix.mulVec_perronVec hirr_G
  have h1 : y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) = G'.adjSpectralRadius * (y ⬝ᵥ x) := by
    have hsym : (G'.adjMatrix ℝ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (G'.isSymm_adjMatrix (α := ℝ)).eq, dotProduct_comm]
    rw [← hsym, hy_eig, smul_dotProduct, smul_eq_mul]
  have h2 : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (y ⬝ᵥ x) := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul]
  have h3 : y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) - y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ u : V, ∑ v : V, y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  linarith

end Helpers

/-! ### Case 1 (`s ≥ δ + 1`) Partition Graph, Isomorphism, and Perron Identities -/

section FanLinCaseOneGraph

private abbrev flCase1Profile (n k s : ℕ) : Fin (s - k + 2) → ℕ :=
  fanLinProfile (n + k - 2 * s - 1) (s - k + 1) 1

private abbrev flCase1Vertex (n k s : ℕ) :=
  Fin s ⊕ Σ i : Fin (s - k + 2), Fin (flCase1Profile n k s i)

private abbrev flExtremalProfile (n δ k : ℕ) : Fin (δ - k + 2) → ℕ :=
  fanLinProfile (n + k - 2 * δ - 1) (δ - k + 1) 1

private def flCase1Part (δ k s : ℕ) {n : ℕ} : flCase1Vertex n k s → Option (Fin (δ - k + 2))
  | .inl u => if u.val < δ then none else some 0
  | .inr ⟨⟨0, _⟩, _⟩ => some 0
  | .inr ⟨⟨j + 1, _⟩, _⟩ =>
      if h : j < δ - k + 1 then some (⟨j, h⟩ : Fin (δ - k + 1)).succ else some 0

private lemma flCase1Part_inl {δ k s n : ℕ} (u : Fin s) :
    flCase1Part δ k s (n := n) (.inl u) = if u.val < δ then none else some 0 := rfl

private lemma flCase1Part_zero {δ k s n : ℕ} (x : Fin (flCase1Profile n k s 0)) :
    flCase1Part δ k s (n := n) (.inr ⟨0, x⟩) = some 0 := rfl

private lemma flCase1Part_succ {δ k s n : ℕ} (j : Fin (s - k + 1))
    (x : Fin (flCase1Profile n k s j.succ)) :
    flCase1Part δ k s (n := n) (.inr ⟨j.succ, x⟩) =
      if h : j.val < δ - k + 1 then some (⟨j.val, h⟩ : Fin (δ - k + 1)).succ else some 0 := rfl

private def flCase1Graph (n δ k s : ℕ) : SimpleGraph (flCase1Vertex n k s) where
  Adj a b := a ≠ b ∧ (flCase1Part δ k s a = none ∨ flCase1Part δ k s b = none ∨
    flCase1Part δ k s a = flCase1Part δ k s b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelFlCase1Graph (n δ k s : ℕ) :
    DecidableRel (flCase1Graph n δ k s).Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ (flCase1Part δ k s a = none ∨
    flCase1Part δ k s b = none ∨ flCase1Part δ k s a = flCase1Part δ k s b)))

private lemma flCase1_card_none {n δ k s : ℕ} (hs : δ + 1 ≤ s) :
    Fintype.card {v : flCase1Vertex n k s // flCase1Part δ k s v = none} = δ := by
  rw [Fintype.card_subtype]
  let emb : Fin δ ↪ flCase1Vertex n k s :=
    ⟨fun z ↦ .inl ⟨z.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))⟩
  have hfil : (Finset.univ.filter fun v : flCase1Vertex n k s ↦ flCase1Part δ k s v = none) =
      Finset.univ.image emb := by
    ext (u | ⟨i', x⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
        flCase1Part_inl]
      split_ifs with hu
      · exact ⟨fun _ ↦ ⟨⟨u.val, hu⟩, rfl⟩, fun _ ↦ rfl⟩
      · refine ⟨fun h ↦ (by cases h), ?_⟩
        rintro ⟨z, hz⟩
        have huval := Fin.mk.inj (Sum.inl.inj hz)
        omega
    · induction i' using Fin.cases with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
          flCase1Part_zero, reduceCtorEq, false_iff, not_exists]
        rintro z hz; cases hz
      | succ j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
          flCase1Part_succ]
        split_ifs
        · refine ⟨fun h ↦ (by cases h), fun ⟨_, hz⟩ ↦ (by cases hz)⟩
        · refine ⟨fun h ↦ (by cases h), fun ⟨_, hz⟩ ↦ (by cases hz)⟩
  rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

private lemma flCase1_card_succ {n δ k s : ℕ} (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (m : Fin (δ - k + 1)) :
    Fintype.card {v : flCase1Vertex n k s // flCase1Part δ k s v = some m.succ} = 1 := by
  rw [Fintype.card_subtype]
  let j₀ : Fin (s - k + 1) := ⟨m.val, by omega⟩
  have hfil : (Finset.univ.filter fun v : flCase1Vertex n k s ↦
      flCase1Part δ k s v = some m.succ) = {.inr ⟨j₀.succ, ⟨0, Nat.zero_lt_one⟩⟩} := by
    ext (u | ⟨i', x⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        flCase1Part_inl]
      split_ifs
      · refine ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
      · simp only [Option.some.injEq]
        exact ⟨fun h ↦ absurd h (Fin.succ_ne_zero m).symm, fun h ↦ (by cases h)⟩
    · induction i' using Fin.cases with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          flCase1Part_zero, Option.some.injEq]
        exact ⟨fun h ↦ absurd h (Fin.succ_ne_zero m).symm, fun h ↦ (by cases h)⟩
      | succ j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          flCase1Part_succ]
        split_ifs with hjlt
        · simp only [Option.some.injEq, Fin.succ_inj]
          constructor
          · intro hjm
            have hj_eq : j = j₀ := Fin.ext (by
              have h1 := congrArg Fin.val hjm
              dsimp [j₀] at h1 ⊢
              exact h1)
            subst hj_eq
            have hprof : flCase1Profile n k s j₀.succ = 1 := fanLinProfile_succ _ _ _ _
            have hx0 : x = ⟨0, Nat.zero_lt_one⟩ := by
              apply Fin.ext
              have hxlt : x.val < 1 := Nat.lt_of_lt_of_eq x.isLt hprof
              change x.val = 0
              omega
            subst hx0
            rfl
          · intro h
            have hm := m.isLt
            have hv := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
            dsimp only [j₀] at hv
            simp only [Fin.val_succ] at hv
            apply Fin.ext
            change j.val = m.val
            omega
        · simp only [Option.some.injEq]
          refine ⟨fun h ↦ absurd h (Fin.succ_ne_zero m).symm, fun h ↦ ?_⟩
          have hm := m.isLt
          have hv := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
          dsimp only [j₀] at hv
          simp only [Fin.val_succ] at hv
          omega
  rw [hfil, Finset.card_singleton]

private lemma flCase1_card_some {n δ k s : ℕ} (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 2 ≤ n + k) (i : Fin (δ - k + 2)) :
    Fintype.card {v : flCase1Vertex n k s // flCase1Part δ k s v = some i} =
      flExtremalProfile n δ k i := by
  induction i using Fin.cases with
  | zero =>
    dsimp only [flExtremalProfile]
    rw [fanLinProfile_zero]
    have hpart_sum := card_part_sum (flCase1Part δ k s (n := n))
    have hV_c : Fintype.card (flCase1Vertex n k s) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, sum_fanLinProfile]
      omega
    rw [flCase1_card_none hs, hV_c, Fin.sum_univ_succ] at hpart_sum
    have htail : ∑ m : Fin (δ - k + 1),
        Fintype.card {v : flCase1Vertex n k s // flCase1Part δ k s v = some m.succ} =
        δ - k + 1 := by
      simp [flCase1_card_succ hδ hs]
    rw [htail] at hpart_sum
    omega
  | succ m =>
    dsimp only [flExtremalProfile]
    rw [fanLinProfile_succ]
    exact flCase1_card_succ hδ hs m

private noncomputable def flCase1Iso {n δ k s : ℕ} (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 2 ≤ n + k) :
    flCase1Graph n δ k s ≃g joinCliqueUnion δ (flExtremalProfile n δ k) :=
  isoJoinCliqueUnionOfPart (flCase1Graph n δ k s) δ (flExtremalProfile n δ k)
    (flCase1Part δ k s) (fun _ _ ↦ Iff.rfl) (flCase1_card_none hs)
    (flCase1_card_some hδ hs hn_s)

private lemma flCase1_deg_eq {n δ k s : ℕ} (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 2 ≤ n + k) (v : flCase1Vertex n k s) :
    (flCase1Graph n δ k s).degree v = match flCase1Part δ k s v with
      | none => n - 1
      | some ⟨0, _⟩ => n + k - δ - 2
      | some ⟨_ + 1, _⟩ => δ := by
  have hV : Fintype.card (flCase1Vertex n k s) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, sum_fanLinProfile]
    omega
  cases hpv : flCase1Part δ k s v with
  | none =>
    have hnbr_eq : (flCase1Graph n δ k s).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      change (v ≠ w ∧ (flCase1Part δ k s v = none ∨ flCase1Part δ k s w = none ∨
        flCase1Part δ k s v = flCase1Part δ k s w)) ↔ w ≠ v
      rw [hpv]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, Or.inl rfl⟩⟩
    rw [← card_neighborFinset_eq_degree, hnbr_eq,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hV]
  | some i =>
    have hnbr_eq : (flCase1Graph n δ k s).neighborFinset v =
        (Finset.univ.filter fun w : flCase1Vertex n k s ↦
          flCase1Part δ k s w = none ∨ flCase1Part δ k s w = some i).erase v := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      change (v ≠ w ∧ (flCase1Part δ k s v = none ∨ flCase1Part δ k s w = none ∨
        flCase1Part δ k s v = flCase1Part δ k s w)) ↔ _
      rw [hpv]
      constructor
      · rintro ⟨hne, h1 | h2 | h3⟩
        · cases h1
        · exact ⟨hne.symm, Or.inl h2⟩
        · exact ⟨hne.symm, Or.inr h3.symm⟩
      · rintro ⟨hne, h1 | h2⟩
        · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
        · exact ⟨hne.symm, Or.inr (Or.inr h2.symm)⟩
    rw [← card_neighborFinset_eq_degree, hnbr_eq,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr hpv⟩)]
    have hdisj : Disjoint (Finset.univ.filter fun w : flCase1Vertex n k s ↦
        flCase1Part δ k s w = none)
        (Finset.univ.filter fun w : flCase1Vertex n k s ↦ flCase1Part δ k s w = some i) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    have hunion : (Finset.univ.filter fun w : flCase1Vertex n k s ↦
        flCase1Part δ k s w = none ∨ flCase1Part δ k s w = some i) =
        (Finset.univ.filter fun w : flCase1Vertex n k s ↦ flCase1Part δ k s w = none) ∪
          (Finset.univ.filter fun w : flCase1Vertex n k s ↦ flCase1Part δ k s w = some i) := by
      ext w; simp [Finset.mem_union]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← Fintype.card_subtype,
      ← Fintype.card_subtype, flCase1_card_none hs, flCase1_card_some hδ hs hn_s]
    dsimp only [flExtremalProfile]
    rcases i with ⟨_ | m, hm⟩
    · rw [show (⟨0, hm⟩ : Fin (δ - k + 2)) = 0 from rfl, fanLinProfile_zero]
      change δ + (n + k - 2 * δ - 1) - 1 = n + k - δ - 2
      omega
    · rw [show (⟨m + 1, hm⟩ : Fin (δ - k + 2)) = (⟨m, by omega⟩ : Fin (δ - k + 1)).succ from rfl,
        fanLinProfile_succ]
      change δ + 1 - 1 = δ
      omega

private lemma perronRightVal_fanLin_succ {s a b : ℕ} (hs : 1 ≤ s)
    (hρ : 0 < (joinCliqueUnion s (fanLinProfile a b 1)).adjSpectralRadius) (j₀ j : Fin b) :
    perronRightVal s (fanLinProfile a b 1) j.succ =
      perronRightVal s (fanLinProfile a b 1) j₀.succ := by
  let ns := fanLinProfile a b 1
  have hj := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) hs (i := j.succ) (by simp [ns])
  have hj₀ := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) hs (i := j₀.succ) (by simp [ns])
  have hnsj : (ns j.succ : ℝ) = 1 := by simp [ns]
  have hnsj₀ : (ns j₀.succ : ℝ) = 1 := by simp [ns]
  rw [hnsj] at hj
  rw [hnsj₀] at hj₀
  have hmul : (joinCliqueUnion s ns).adjSpectralRadius * perronRightVal s ns j.succ =
      (joinCliqueUnion s ns).adjSpectralRadius * perronRightVal s ns j₀.succ := by
    linarith
  exact mul_left_cancel₀ hρ.ne' hmul

private lemma flCase1_perron_y_val {n δ k s : ℕ} (hk : 1 ≤ k) (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 2 ≤ n + k) (hn_δ : 8 * δ + 4 ≤ n + 5 * k) (v : flCase1Vertex n k s) :
    let m₀ : Fin (δ - k + 1) := ⟨0, Nat.zero_lt_succ _⟩
    let nsδ := flExtremalProfile n δ k
    Matrix.perronVec ((flCase1Graph n δ k s).adjMatrix ℝ) v =
      match flCase1Part δ k s v with
      | none => perronLeftVal δ nsδ
      | some ⟨0, _⟩ => perronRightVal δ nsδ 0
      | some ⟨_ + 1, _⟩ => perronRightVal δ nsδ m₀.succ := by
  intro m₀ nsδ
  let hiso := flCase1Iso hδ hs hn_s
  have hnt : Nontrivial (flCase1Vertex n k s) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts, sum_fanLinProfile]
    omega
  have hconn_δ : (joinCliqueUnion δ nsδ).Connected := connected_joinCliqueUnion (by omega) nsδ
  have hconn_G' : (flCase1Graph n δ k s).Connected := hiso.symm.connected_iff.mp hconn_δ
  have hy_eq : Matrix.perronVec ((flCase1Graph n δ k s).adjMatrix ℝ) v =
      Matrix.perronVec ((joinCliqueUnion δ nsδ).adjMatrix ℝ) (hiso v) :=
    (perronVec_adjMatrix_eq_comp_iso hconn_G' hiso v).symm
  have hdeg_eq : (flCase1Graph n δ k s).degree v = (joinCliqueUnion δ nsδ).degree (hiso v) :=
    (hiso.degree_eq v).symm
  rw [flCase1_deg_eq hδ hs hn_s v] at hdeg_eq
  rw [hy_eq]
  have hρ_pos : 0 < (joinCliqueUnion δ nsδ).adjSpectralRadius := by
    have hne10 : (1 : Fin (δ - k + 2)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := δ) (ns := nsδ) (by omega)
      (i := 0) (by change 1 ≤ n + k - 2 * δ - 1; omega)
      ⟨1, hne10, by change 1 ≤ 1; omega⟩
    have hnn : (0 : ℝ) ≤ ((δ + nsδ 0 : ℕ) : ℝ) - 1 := by
      have h1 : 1 ≤ δ + nsδ 0 := by omega
      have h1' : (1 : ℝ) ≤ ((δ + nsδ 0 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    exact hnn.trans_lt hlt
  have hdeg_inl : δ + ∑ i : Fin (δ - k + 2), nsδ i - 1 = n - 1 := by
    rw [sum_fanLinProfile, mul_one]
    omega
  rcases hw : hiso v with u | ⟨⟨_ | r, hr⟩, z⟩
  · rw [hw, degree_joinCliqueUnion_inl, hdeg_inl] at hdeg_eq
    rw [perronVec_joinCliqueUnion_inl (by omega) nsδ u]
    cases hpv : flCase1Part δ k s v with
    | none => rfl
    | some i =>
      rw [hpv] at hdeg_eq
      rcases i with ⟨_ | m, hm⟩
      · have h1 : n + k - δ - 2 = n - 1 := hdeg_eq
        clear hdeg_eq; omega
      · have h1 : δ = n - 1 := hdeg_eq
        clear hdeg_eq; omega
  · have hdeg_0 : δ + nsδ ⟨0, hr⟩ - 1 = n + k - δ - 2 := by
      change δ + (n + k - 2 * δ - 1) - 1 = _
      omega
    rw [hw, degree_joinCliqueUnion_inr, hdeg_0] at hdeg_eq
    rw [perronVec_joinCliqueUnion_inr (by omega) nsδ ⟨0, hr⟩ z]
    cases hpv : flCase1Part δ k s v with
    | none =>
      rw [hpv] at hdeg_eq
      have h1 : n - 1 = n + k - δ - 2 := hdeg_eq
      clear hdeg_eq; omega
    | some i =>
      rw [hpv] at hdeg_eq
      rcases i with ⟨_ | m, hm⟩
      · rfl
      · have h1 : δ = n + k - δ - 2 := hdeg_eq
        clear hdeg_eq; omega
  · have hnsr : nsδ ⟨r + 1, hr⟩ = 1 :=
      fanLinProfile_succ (n + k - 2 * δ - 1) (δ - k + 1) 1 ⟨r, by omega⟩
    have hdeg_r : δ + nsδ ⟨r + 1, hr⟩ - 1 = δ := by rw [hnsr]; omega
    rw [hw, degree_joinCliqueUnion_inr, hdeg_r] at hdeg_eq
    rw [perronVec_joinCliqueUnion_inr (by omega) nsδ ⟨r + 1, hr⟩ z]
    have heq_y2 : perronRightVal δ nsδ ⟨r + 1, hr⟩ = perronRightVal δ nsδ m₀.succ :=
      perronRightVal_fanLin_succ (by omega : 1 ≤ δ) hρ_pos m₀ ⟨r, by omega⟩
    rw [heq_y2]
    cases hpv : flCase1Part δ k s v with
    | none =>
      rw [hpv] at hdeg_eq
      have h1 : n - 1 = δ := hdeg_eq
      clear hdeg_eq; omega
    | some i =>
      rw [hpv] at hdeg_eq
      rcases i with ⟨_ | m, hm⟩
      · have h1 : n + k - δ - 2 = δ := hdeg_eq
        clear hdeg_eq; omega
      · rfl

end FanLinCaseOneGraph

/-! ### Case 1 (`s ≥ δ + 1`) Quadratic Form Difference -/

section FanLinCaseOneDiff

private lemma flCase1_sum_diff {n δ k s : ℕ} (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (x y : flCase1Vertex n k s → ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx_inl : ∀ u : Fin s, x (.inl u) = x₁)
    (hx_0 : ∀ a : Fin (flCase1Profile n k s 0), x (.inr ⟨0, a⟩) = x₃)
    (hx_tail : ∀ (j : Fin (s - k + 1)) (a : Fin (flCase1Profile n k s j.succ)),
      x (.inr ⟨j.succ, a⟩) = x₂)
    (hy_val : ∀ v : flCase1Vertex n k s, y v = match flCase1Part δ k s v with
      | none => y₁
      | some ⟨0, _⟩ => y₃
      | some ⟨_ + 1, _⟩ => y₂) :
    ∑ u : flCase1Vertex n k s, ∑ v : flCase1Vertex n k s,
      y u * ((flCase1Graph n δ k s).adjMatrix ℝ u v -
        (joinCliqueUnion s (flCase1Profile n k s)).adjMatrix ℝ u v) * x v =
      ((s - δ : ℕ) : ℝ) *
        (((n + k - 2 * s - 1 : ℕ) : ℝ) * (x₂ * y₃ + x₃ * y₃) +
          ((s - δ - 1 : ℕ) : ℝ) * (x₂ * y₃) -
          ((δ - k + 1 : ℕ) : ℝ) * (x₁ * y₂ + x₂ * y₃)) := by
  let G := joinCliqueUnion s (flCase1Profile n k s)
  let G' := flCase1Graph n δ k s
  let diff : flCase1Vertex n k s → flCase1Vertex n k s → ℝ :=
    fun u v ↦ y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v
  have hns_0 : flCase1Profile n k s 0 = n + k - 2 * s - 1 := rfl
  have hns_tail : ∀ j : Fin (s - k + 1), flCase1Profile n k s j.succ = 1 := fun _ ↦ rfl
  have hdiff_inl_lt : ∀ (u : Fin s) (_ : u.val < δ) (v : flCase1Vertex n k s),
      diff (.inl u) v = 0 := by
    intro u hu v
    simp only [diff, adjMatrix_apply]
    by_cases huv : (Sum.inl u : flCase1Vertex n k s) = v
    · subst huv; simp
    · have hpart_u : flCase1Part δ k s (n := n) (.inl u) = none := by
        rw [flCase1Part_inl]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
      have hadj' : G'.Adj (.inl u) v := ⟨huv, Or.inl hpart_u⟩
      have hadj : G.Adj (.inl u) v := by
        rcases v with u' | p
        · exact joinCliqueUnion_adj_inl.mpr fun h ↦ huv (congrArg Sum.inl h)
        · exact joinCliqueUnion_adj_inl_inr u p
      simp [hadj', hadj]
  have hdiff_inl_ge : ∀ (u : Fin s) (_ : δ ≤ u.val),
      ∑ v : flCase1Vertex n k s, diff (.inl u) v =
        -((δ - k + 1 : ℕ) : ℝ) * (y₃ * x₂) := by
    intro u hu
    have hpart_u : flCase1Part δ k s (n := n) (.inl u) = some 0 := by
      rw [flCase1Part_inl]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)
    have hyu : y (.inl u) = y₃ := by rw [hy_val, hpart_u]; rfl
    rw [Fintype.sum_sum_type]
    have hl : ∑ b : Fin s, diff (.inl u) (.inl b) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp only [diff, adjMatrix_apply]
      by_cases hub : u = b
      · subst hub; simp
      · have hadj' : G'.Adj (.inl u) (.inl b) := by
          refine ⟨fun h ↦ hub (Sum.inl.inj h), ?_⟩
          by_cases hb : b.val < δ
          · right; left; rw [flCase1Part_inl]; exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
          · right; right; rw [hpart_u, flCase1Part_inl]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h hb).symm
        have hadj : G.Adj (.inl u) (.inl b) := joinCliqueUnion_adj_inl.mpr hub
        simp [hadj', hadj]
    rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ]
    have hs0 : ∑ b : Fin (flCase1Profile n k s 0), diff (.inl u) (.inr ⟨0, b⟩) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hadj' : G'.Adj (.inl u) (.inr ⟨0, b⟩) :=
        ⟨(by intro h; cases h), Or.inr (Or.inr hpart_u)⟩
      have hadj : G.Adj (.inl u) (.inr ⟨0, b⟩) := joinCliqueUnion_adj_inl_inr u ⟨0, b⟩
      simp [diff, adjMatrix_apply, hadj', hadj]
    have hst : ∑ j : Fin (s - k + 1), ∑ b : Fin (flCase1Profile n k s j.succ),
        diff (.inl u) (.inr ⟨j.succ, b⟩) = -((δ - k + 1 : ℕ) : ℝ) * (y₃ * x₂) := by
      have hj_term : ∀ j : Fin (s - k + 1), ∑ b : Fin (flCase1Profile n k s j.succ),
          diff (.inl u) (.inr ⟨j.succ, b⟩) =
          if j.val < δ - k + 1 then -(y₃ * x₂) else 0 := by
        intro j
        have h1 : ∀ b : Fin (flCase1Profile n k s j.succ),
            diff (.inl u) (.inr ⟨j.succ, b⟩) =
            if j.val < δ - k + 1 then -(y₃ * x₂) else 0 := by
          intro b
          by_cases hjlt : j.val < δ - k + 1
          · have hadj' : ¬ G'.Adj (.inl u) (.inr ⟨j.succ, b⟩) := by
              intro h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_u] at h1; cases h1
              · rw [flCase1Part_succ, dite_eq_left hjlt] at h2; cases h2
              · rw [hpart_u, flCase1Part_succ, dite_eq_left hjlt] at h3
                exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
            have hadj : G.Adj (.inl u) (.inr ⟨j.succ, b⟩) :=
              joinCliqueUnion_adj_inl_inr u ⟨j.succ, b⟩
            simp only [diff, adjMatrix_apply, hadj', hadj, hyu, hx_tail, hjlt, ↓reduceIte]
            ring
          · have hadj' : G'.Adj (.inl u) (.inr ⟨j.succ, b⟩) := by
              refine ⟨(by intro h; cases h), Or.inr (Or.inr ?_)⟩
              rw [hpart_u, flCase1Part_succ, dite_eq_right hjlt]
            have hadj : G.Adj (.inl u) (.inr ⟨j.succ, b⟩) :=
              joinCliqueUnion_adj_inl_inr u ⟨j.succ, b⟩
            simp [diff, adjMatrix_apply, hadj', hadj, hjlt]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail, one_nsmul]
      simp_rw [hj_term, ← Finset.sum_filter]
      rw [Finset.sum_const, card_filter_lt_fin (by omega), nsmul_eq_mul]
      ring
    rw [hs0, hst, zero_add]
  have hrow_inl : ∑ u : Fin s, ∑ v : flCase1Vertex n k s, diff (.inl u) v =
      ((s - δ : ℕ) : ℝ) * (-((δ - k + 1 : ℕ) : ℝ) * (y₃ * x₂)) := by
    have hu : ∀ u : Fin s, ∑ v : flCase1Vertex n k s, diff (.inl u) v =
        if δ ≤ u.val then -((δ - k + 1 : ℕ) : ℝ) * (y₃ * x₂) else 0 := by
      intro u
      by_cases hδu : δ ≤ u.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hδu h]
        exact hdiff_inl_ge u hδu
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδu]
        exact Finset.sum_eq_zero fun v _ ↦ hdiff_inl_lt u (by omega) v
    simp_rw [hu, ← Finset.sum_filter]
    rw [Finset.sum_const, card_filter_ge_fin (by omega), nsmul_eq_mul]
  have hrow_0 : ∑ a : Fin (flCase1Profile n k s 0), ∑ v : flCase1Vertex n k s,
      diff (.inr ⟨0, a⟩) v =
      ((n + k - 2 * s - 1 : ℕ) : ℝ) * (((s - δ : ℕ) : ℝ) * (y₃ * x₂)) := by
    have ha : ∀ a : Fin (flCase1Profile n k s 0),
        ∑ v : flCase1Vertex n k s, diff (.inr ⟨0, a⟩) v =
        ((s - δ : ℕ) : ℝ) * (y₃ * x₂) := by
      intro a
      have hya : y (.inr ⟨0, a⟩) = y₃ := hy_val _
      rw [Fintype.sum_sum_type]
      have hl : ∑ u : Fin s, diff (.inr ⟨0, a⟩) (.inl u) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inl u) := by
          refine ⟨(by intro h; cases h), ?_⟩
          by_cases hu : u.val < δ
          · right; left; rw [flCase1Part_inl]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
          · right; right; rw [flCase1Part_zero, flCase1Part_inl]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h hu).symm
        have hadj : G.Adj (.inr ⟨0, a⟩) (.inl u) := joinCliqueUnion_adj_inr_inl ⟨0, a⟩ u
        simp [diff, adjMatrix_apply, hadj', hadj]
      rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ]
      have hs0 : ∑ b : Fin (flCase1Profile n k s 0), diff (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp only [diff, adjMatrix_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) :=
            ⟨fun h ↦ hab (Fin.ext (Fin.mk.inj
              (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))), Or.inr (Or.inr rfl)⟩
          have hadj : G.Adj (.inr ⟨0, a⟩) (.inr ⟨0, b⟩) :=
            joinCliqueUnion_adj_inr.mpr ⟨fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩
          simp [hadj', hadj]
      have hst : ∑ j : Fin (s - k + 1), ∑ b : Fin (flCase1Profile n k s j.succ),
          diff (.inr ⟨0, a⟩) (.inr ⟨j.succ, b⟩) = ((s - δ : ℕ) : ℝ) * (y₃ * x₂) := by
        have hj_term : ∀ j : Fin (s - k + 1), ∑ b : Fin (flCase1Profile n k s j.succ),
            diff (.inr ⟨0, a⟩) (.inr ⟨j.succ, b⟩) =
            if δ - k + 1 ≤ j.val then y₃ * x₂ else 0 := by
          intro j
          have h1 : ∀ b : Fin (flCase1Profile n k s j.succ),
              diff (.inr ⟨0, a⟩) (.inr ⟨j.succ, b⟩) =
              if δ - k + 1 ≤ j.val then y₃ * x₂ else 0 := by
            intro b
            by_cases hjge : δ - k + 1 ≤ j.val
            · have hadj' : G'.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ, b⟩) := by
                refine ⟨(by intro h; cases h), Or.inr (Or.inr ?_)⟩
                rw [flCase1Part_zero, flCase1Part_succ, dite_eq_right (not_lt.mpr hjge)]
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ, b⟩) := by
                intro h
                exact Fin.succ_ne_zero j h.2.symm
              simp only [diff, adjMatrix_apply, hadj', hadj, hya, hx_tail, hjge, ↓reduceIte]
              ring
            · have hjlt : j.val < δ - k + 1 := by omega
              have hadj' : ¬ G'.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · rw [flCase1Part_zero] at h1; cases h1
                · rw [flCase1Part_succ, dite_eq_left hjlt] at h2; cases h2
                · rw [flCase1Part_zero, flCase1Part_succ, dite_eq_left hjlt] at h3
                  exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
              have hadj : ¬ G.Adj (.inr ⟨0, a⟩) (.inr ⟨j.succ, b⟩) := by
                intro h
                exact Fin.succ_ne_zero j h.2.symm
              simp [diff, adjMatrix_apply, hadj', hadj, hjge]
          simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail,
            one_nsmul]
        simp_rw [hj_term, ← Finset.sum_filter]
        have hcard : (Finset.univ.filter fun j : Fin (s - k + 1) ↦ δ - k + 1 ≤ j.val).card =
            s - δ := by
          rw [card_filter_ge_fin (by omega : δ - k + 1 ≤ s - k + 1)]
          omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hs0, hst, zero_add]
    simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_0, nsmul_eq_mul]
  have hrow_tail : ∑ j : Fin (s - k + 1), ∑ a : Fin (flCase1Profile n k s j.succ),
      ∑ v : flCase1Vertex n k s, diff (.inr ⟨j.succ, a⟩) v =
      ((δ - k + 1 : ℕ) : ℝ) * (-((s - δ : ℕ) : ℝ) * (y₂ * x₁)) +
      ((s - δ : ℕ) : ℝ) * (((n + k - 2 * s - 1 : ℕ) : ℝ) * (y₃ * x₃) +
        ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂)) := by
    have hj_row : ∀ j : Fin (s - k + 1), ∑ a : Fin (flCase1Profile n k s j.succ),
        ∑ v : flCase1Vertex n k s, diff (.inr ⟨j.succ, a⟩) v =
        if j.val < δ - k + 1 then -((s - δ : ℕ) : ℝ) * (y₂ * x₁)
        else ((n + k - 2 * s - 1 : ℕ) : ℝ) * (y₃ * x₃) +
          ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂) := by
      intro j
      have h1 : ∀ a : Fin (flCase1Profile n k s j.succ),
          ∑ v : flCase1Vertex n k s, diff (.inr ⟨j.succ, a⟩) v =
          if j.val < δ - k + 1 then -((s - δ : ℕ) : ℝ) * (y₂ * x₁)
          else ((n + k - 2 * s - 1 : ℕ) : ℝ) * (y₃ * x₃) +
            ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂) := by
        intro a
        by_cases hjlt : j.val < δ - k + 1
        · have hp : flCase1Part δ k s (n := n) (.inr ⟨j.succ, a⟩) =
              some (⟨j.val, hjlt⟩ : Fin (δ - k + 1)).succ := by
            rw [flCase1Part_succ, dite_eq_left hjlt]
          have hya : y (.inr ⟨j.succ, a⟩) = y₂ := by rw [hy_val, hp]; rfl
          rw [Fintype.sum_sum_type]
          have hl : ∑ u : Fin s, diff (.inr ⟨j.succ, a⟩) (.inl u) =
              -((s - δ : ℕ) : ℝ) * (y₂ * x₁) := by
            have hu : ∀ u : Fin s, diff (.inr ⟨j.succ, a⟩) (.inl u) =
                if δ ≤ u.val then -(y₂ * x₁) else 0 := by
              intro u
              by_cases hδu : δ ≤ u.val
              · have hadj' : ¬ G'.Adj (.inr ⟨j.succ, a⟩) (.inl u) := by
                  intro h
                  rcases h.2 with h1 | h2 | h3
                  · rw [hp] at h1; cases h1
                  · rw [flCase1Part_inl, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hδu)]
                      at h2
                    cases h2
                  · rw [hp, flCase1Part_inl,
                      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hδu)] at h3
                    exact Fin.succ_ne_zero _ (Option.some.inj h3)
                have hadj : G.Adj (.inr ⟨j.succ, a⟩) (.inl u) :=
                  joinCliqueUnion_adj_inr_inl _ u
                simp only [diff, adjMatrix_apply, hadj', hadj, hya, hx_inl, hδu, ↓reduceIte]
                ring
              · have hadj' : G'.Adj (.inr ⟨j.succ, a⟩) (.inl u) := by
                  refine ⟨(by intro h; cases h), Or.inr (Or.inl ?_)⟩
                  rw [flCase1Part_inl]
                  exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : u.val < δ) h
                have hadj : G.Adj (.inr ⟨j.succ, a⟩) (.inl u) :=
                  joinCliqueUnion_adj_inr_inl _ u
                simp [diff, adjMatrix_apply, hadj', hadj, hδu]
            simp_rw [hu, ← Finset.sum_filter]
            rw [Finset.sum_const, card_filter_ge_fin (by omega), nsmul_eq_mul]
            ring
          rw [hl, Fintype.sum_sigma, Fin.sum_univ_succ]
          have hs0 : ∑ b : Fin (flCase1Profile n k s 0),
              diff (.inr ⟨j.succ, a⟩) (.inr ⟨0, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hadj' : ¬ G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨0, b⟩) := by
              intro h
              rcases h.2 with h1 | h2 | h3
              · rw [hp] at h1; cases h1
              · rw [flCase1Part_zero] at h2; cases h2
              · rw [hp, flCase1Part_zero] at h3
                exact Fin.succ_ne_zero _ (Option.some.inj h3)
            have hadj : ¬ G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨0, b⟩) := by
              intro h; exact Fin.succ_ne_zero j h.2
            simp [diff, adjMatrix_apply, hadj', hadj]
          have hst : ∑ j' : Fin (s - k + 1), ∑ b : Fin (flCase1Profile n k s j'.succ),
              diff (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) = 0 := by
            refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases hjj : j = j'
            · subst hjj
              have hsub : Subsingleton (Fin (flCase1Profile n k s j.succ)) := by
                rw [hns_tail]; infer_instance
              have hab : a = b := Subsingleton.elim a b
              subst hab
              simp [diff]
            · have hadj' : ¬ G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · rw [hp] at h1; cases h1
                · rw [flCase1Part_succ] at h2
                  split_ifs at h2
                · rw [hp, flCase1Part_succ] at h3
                  split_ifs at h3 with hj'lt
                  · have hv := congrArg Fin.val (Option.some.inj h3)
                    simp only [Fin.val_succ] at hv
                    exact hjj (Fin.ext (by omega))
                  · exact Fin.succ_ne_zero _ (Option.some.inj h3)
              have hadj : ¬ G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) := by
                simp [G, hjj]
              simp [diff, adjMatrix_apply, hadj', hadj]
          rw [hs0, hst, add_zero, add_zero, ite_eq_left_iff.mpr fun h ↦ absurd hjlt h]
        · have hpart_a : flCase1Part δ k s (n := n) (.inr ⟨j.succ, a⟩) = some 0 := by
            rw [flCase1Part_succ, dite_eq_right hjlt]
          have hya : y (.inr ⟨j.succ, a⟩) = y₃ := by rw [hy_val, hpart_a]; rfl
          rw [Fintype.sum_sum_type]
          have hl : ∑ u : Fin s, diff (.inr ⟨j.succ, a⟩) (.inl u) = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have hadj' : G'.Adj (.inr ⟨j.succ, a⟩) (.inl u) := by
              refine ⟨(by intro h; cases h), ?_⟩
              by_cases hu : u.val < δ
              · right; left; rw [flCase1Part_inl]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
              · right; right; rw [hpart_a, flCase1Part_inl]
                exact (ite_eq_right_iff.mpr fun h ↦ absurd h hu).symm
            have hadj : G.Adj (.inr ⟨j.succ, a⟩) (.inl u) :=
              joinCliqueUnion_adj_inr_inl _ u
            simp [diff, adjMatrix_apply, hadj', hadj]
          rw [hl, zero_add, Fintype.sum_sigma, Fin.sum_univ_succ]
          have hs0 : ∑ b : Fin (flCase1Profile n k s 0),
              diff (.inr ⟨j.succ, a⟩) (.inr ⟨0, b⟩) =
              ((n + k - 2 * s - 1 : ℕ) : ℝ) * (y₃ * x₃) := by
            have hb : ∀ b : Fin (flCase1Profile n k s 0),
                diff (.inr ⟨j.succ, a⟩) (.inr ⟨0, b⟩) = y₃ * x₃ := by
              intro b
              have hadj' : G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨0, b⟩) :=
                ⟨(by intro h; cases h), Or.inr (Or.inr hpart_a)⟩
              have hadj : ¬ G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨0, b⟩) := by
                intro h; exact Fin.succ_ne_zero j h.2
              simp only [diff, adjMatrix_apply, hadj', hadj, hya, hx_0, ↓reduceIte]
              ring
            simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_0,
              nsmul_eq_mul]
          have hst : ∑ j' : Fin (s - k + 1), ∑ b : Fin (flCase1Profile n k s j'.succ),
              diff (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) =
              ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂) := by
            have hj'_term : ∀ j' : Fin (s - k + 1), ∑ b : Fin (flCase1Profile n k s j'.succ),
                diff (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) =
                if δ - k + 1 ≤ j'.val ∧ j' ≠ j then y₃ * x₂ else 0 := by
              intro j'
              have h2 : ∀ b : Fin (flCase1Profile n k s j'.succ),
                  diff (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) =
                  if δ - k + 1 ≤ j'.val ∧ j' ≠ j then y₃ * x₂ else 0 := by
                intro b
                by_cases hcond : δ - k + 1 ≤ j'.val ∧ j' ≠ j
                · have hadj' : G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) := by
                    refine ⟨fun h ↦ hcond.2 (Fin.succ_inj.mp
                      (Sigma.mk.inj (Sum.inr.inj h)).1).symm, Or.inr (Or.inr ?_)⟩
                    rw [hpart_a, flCase1Part_succ, dite_eq_right (not_lt.mpr hcond.1)]
                  have hadj : ¬ G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) := by
                    simp [G, hcond.2.symm]
                  simp only [diff, adjMatrix_apply,
                    ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
                    hya, hx_tail, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
                  ring
                · by_cases hjj : j' = j
                  · subst hjj
                    have hsub : Subsingleton (Fin (flCase1Profile n k s j'.succ)) := by
                      rw [hns_tail]; infer_instance
                    have hab : a = b := Subsingleton.elim a b
                    subst hab
                    simp [diff]
                  · have hj'lt : j'.val < δ - k + 1 := by omega
                    have hadj' : ¬ G'.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) := by
                      intro h
                      rcases h.2 with h1 | h2 | h3
                      · rw [hpart_a] at h1; cases h1
                      · rw [flCase1Part_succ, dite_eq_left hj'lt] at h2; cases h2
                      · rw [hpart_a, flCase1Part_succ, dite_eq_left hj'lt] at h3
                        exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
                    have hadj : ¬ G.Adj (.inr ⟨j.succ, a⟩) (.inr ⟨j'.succ, b⟩) := by
                      simp [G, Ne.symm hjj]
                    simp only [diff, adjMatrix_apply,
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
                      sub_self, mul_zero, zero_mul]
              simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail,
                one_nsmul]
            simp_rw [hj'_term, ← Finset.sum_filter]
            have hcard : (Finset.univ.filter fun j' : Fin (s - k + 1) ↦
                δ - k + 1 ≤ j'.val ∧ j' ≠ j).card = s - δ - 1 := by
              have hsub : (Finset.univ.filter fun j' : Fin (s - k + 1) ↦
                  δ - k + 1 ≤ j'.val ∧ j' ≠ j) =
                  (Finset.univ.filter fun j' : Fin (s - k + 1) ↦ δ - k + 1 ≤ j'.val).erase j := by
                ext j'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                tauto
              have hj_mem : j ∈ Finset.univ.filter fun j' : Fin (s - k + 1) ↦
                  δ - k + 1 ≤ j'.val := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hcard0 : (Finset.univ.filter fun j' : Fin (s - k + 1) ↦
                  δ - k + 1 ≤ j'.val).card = s - δ := by
                rw [card_filter_ge_fin (by omega : δ - k + 1 ≤ s - k + 1)]
                omega
              rw [hsub, Finset.card_erase_of_mem hj_mem, hcard0]
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
          rw [hs0, hst, ite_eq_right_iff.mpr fun h ↦ absurd h hjlt]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns_tail, one_nsmul]
    simp_rw [hj_row]
    have hsplit : ∑ j : Fin (s - k + 1),
        (if j.val < δ - k + 1 then -((s - δ : ℕ) : ℝ) * (y₂ * x₁)
         else ((n + k - 2 * s - 1 : ℕ) : ℝ) * (y₃ * x₃) +
           ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂)) =
        (∑ _ ∈ Finset.univ.filter (fun j : Fin (s - k + 1) ↦ j.val < δ - k + 1),
          (-((s - δ : ℕ) : ℝ) * (y₂ * x₁))) +
        (∑ _ ∈ Finset.univ.filter (fun j : Fin (s - k + 1) ↦ ¬ j.val < δ - k + 1),
          (((n + k - 2 * s - 1 : ℕ) : ℝ) * (y₃ * x₃) +
            ((s - δ - 1 : ℕ) : ℝ) * (y₃ * x₂))) := by
      rw [Finset.sum_ite]
    have hc1 : (Finset.univ.filter fun j : Fin (s - k + 1) ↦ j.val < δ - k + 1).card =
        δ - k + 1 :=
      card_filter_lt_fin (by omega : δ - k + 1 ≤ s - k + 1)
    have hc2 : (Finset.univ.filter fun j : Fin (s - k + 1) ↦ ¬ j.val < δ - k + 1).card =
        s - δ := by
      have hfil : (Finset.univ.filter fun j : Fin (s - k + 1) ↦ ¬ j.val < δ - k + 1) =
          Finset.univ.filter fun j : Fin (s - k + 1) ↦ δ - k + 1 ≤ j.val := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hfil, card_filter_ge_fin (by omega : δ - k + 1 ≤ s - k + 1)]
      omega
    rw [hsplit, Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
  rw [Fintype.sum_sum_type, hrow_inl, Fintype.sum_sigma, Fin.sum_univ_succ, hrow_0, hrow_tail]
  ring

end FanLinCaseOneDiff

/-! ### Main Theorem: Case 1 (`s ≥ δ + 1`) Spectral Comparison -/

section MainTheorem

/-- **Case 1 (`s ≥ δ + 1`) spectral radius comparison for Theorem 1.5 (Fan and Lin [BY])**:
for `1 ≤ k ≤ δ < s`, `2 * s + 2 ≤ n + k`, and `8 * δ + 4 ≤ n + 5 * k`,
`ρ(extremalFanLinGraph n s k) < ρ(extremalFanLinGraph n δ k)`. -/
theorem adjSpectralRadius_fanLin_lt_of_gt {n δ k s : ℕ}
    (hk : 1 ≤ k) (hδ : k ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 2 ≤ n + k) (hn_δ : 8 * δ + 4 ≤ n + 5 * k) :
    (extremalFanLinGraph n s k).adjSpectralRadius <
      (extremalFanLinGraph n δ k).adjSpectralRadius := by
  let ns := flCase1Profile n k s
  let G := joinCliqueUnion s ns
  let G' := flCase1Graph n δ k s
  let nsδ := flExtremalProfile n δ k
  have hiso : G' ≃g joinCliqueUnion δ nsδ := flCase1Iso hδ hs hn_s
  have hlhs : G.adjSpectralRadius = (extremalFanLinGraph n s k).adjSpectralRadius :=
    adjSpectralRadius_joinCliqueUnion_fanLin_eq s (n + k - 2 * s - 1) (s - k + 1) 1
  have hrhs : G'.adjSpectralRadius = (extremalFanLinGraph n δ k).adjSpectralRadius :=
    hiso.adjSpectralRadius_eq.trans
      (adjSpectralRadius_joinCliqueUnion_fanLin_eq δ (n + k - 2 * δ - 1) (δ - k + 1) 1)
  rw [← hlhs, ← hrhs]
  have hV_card : Fintype.card (flCase1Vertex n k s) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, sum_fanLinProfile]
    omega
  have hnt : Nontrivial (flCase1Vertex n k s) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hV_card]
    omega
  have hconn_G : G.Connected := connected_joinCliqueUnion (by omega : 1 ≤ s) ns
  have hconn_G' : G'.Connected :=
    hiso.symm.connected_iff.mp (connected_joinCliqueUnion (by omega : 1 ≤ δ) nsδ)
  have hirr_G := hconn_G.isIrreducible_adjMatrix
  have hirr_G' := hconn_G'.isIrreducible_adjMatrix
  obtain ⟨x, hx_def⟩ : ∃ x : flCase1Vertex n k s → ℝ, x = Matrix.perronVec (G.adjMatrix ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y : flCase1Vertex n k s → ℝ, y = Matrix.perronVec (G'.adjMatrix ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = G.adjSpectralRadius := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'_def⟩ : ∃ ρ', ρ' = G'.adjSpectralRadius := ⟨_, rfl⟩
  have hρ'_iso : ρ' = (joinCliqueUnion δ nsδ).adjSpectralRadius :=
    hρ'_def.trans hiso.adjSpectralRadius_eq
  rw [← hρ_def, ← hρ'_def]
  have hx_pos : ∀ v, 0 < x v := fun v ↦ hx_def ▸ Matrix.perronVec_pos hirr_G v
  have hy_pos : ∀ v, 0 < y v := fun v ↦ hy_def ▸ Matrix.perronVec_pos hirr_G' v
  have hyx_pos : 0 < y ⬝ᵥ x := by
    have hterm : 0 < y (.inl ⟨0, by omega⟩) * x (.inl ⟨0, by omega⟩) :=
      mul_pos (hy_pos _) (hx_pos _)
    have hle : y (.inl ⟨0, by omega⟩) * x (.inl ⟨0, by omega⟩) ≤ y ⬝ᵥ x :=
      Finset.single_le_sum (fun v _ ↦ mul_nonneg (hy_pos v).le (hx_pos v).le) (Finset.mem_univ _)
    exact lt_of_lt_of_le hterm hle
  have hρ_gt : (n : ℝ) - (s : ℝ) + (k : ℝ) - 2 < ρ := by
    have hne10 : (1 : Fin (s - k + 2)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := s) (ns := ns)
      (by omega) (i := 0) (by change 1 ≤ n + k - 2 * s - 1; omega)
      ⟨1, hne10, by change 1 ≤ 1; omega⟩
    change ((s + (n + k - 2 * s - 1) : ℕ) : ℝ) - 1 < G.adjSpectralRadius at hlt
    rw [← hρ_def] at hlt
    have hcast : ((s + (n + k - 2 * s - 1) : ℕ) : ℝ) - 1 = (n : ℝ) - (s : ℝ) + (k : ℝ) - 2 := by
      rw [Nat.cast_add, nat_cast_sub_real (by omega : 1 ≤ n + k - 2 * s),
        nat_cast_sub_real (by omega : 2 * s ≤ n + k)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [hcast] at hlt
  have hρ'_gt : (n : ℝ) - (δ : ℝ) + (k : ℝ) - 2 < ρ' := by
    have hne10 : (1 : Fin (δ - k + 2)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := δ) (ns := nsδ)
      (by omega) (i := 0) (by change 1 ≤ n + k - 2 * δ - 1; omega)
      ⟨1, hne10, by change 1 ≤ 1; omega⟩
    change ((δ + (n + k - 2 * δ - 1) : ℕ) : ℝ) - 1 <
      (joinCliqueUnion δ nsδ).adjSpectralRadius at hlt
    rw [← hρ'_iso] at hlt
    have hcast : ((δ + (n + k - 2 * δ - 1) : ℕ) : ℝ) - 1 = (n : ℝ) - (δ : ℝ) + (k : ℝ) - 2 := by
      rw [Nat.cast_add, nat_cast_sub_real (by omega : 1 ≤ n + k - 2 * δ),
        nat_cast_sub_real (by omega : 2 * δ ≤ n + k)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [hcast] at hlt
  have hρ_lt : ρ < (n : ℝ) - 1 := by
    rw [hρ_def]
    have hlt := adjSpectralRadius_lt_sub_one_of_not_adj hconn_G
      (u := .inr ⟨0, ⟨0, by change 0 < n + k - 2 * s - 1; omega⟩⟩)
      (v := .inr ⟨1, ⟨0, by change 0 < 1; omega⟩⟩)
      (by intro h; cases h) (fun h ↦ by have hv := congrArg Fin.val h.2; simp at hv)
    rwa [hV_card] at hlt
  have hρ_pos : 0 < ρ := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) - (s : ℝ) + (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ ((n + k - s - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ n + k - s - 2)
      rw [nat_cast_sub_real (by omega : 2 ≤ n + k - s),
        nat_cast_sub_real (by omega : s ≤ n + k), Nat.cast_add, Nat.cast_ofNat] at this
      linarith only [this]
    linarith only [hρ_gt, h2]
  have hρ'_pos : 0 < ρ' := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) - (δ : ℝ) + (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ ((n + k - δ - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ n + k - δ - 2)
      rw [nat_cast_sub_real (by omega : 2 ≤ n + k - δ),
        nat_cast_sub_real (by omega : δ ≤ n + k), Nat.cast_add, Nat.cast_ofNat] at this
      linarith only [this]
    linarith only [hρ'_gt, h2]
  by_contra hle
  push Not at hle
  let j₀ : Fin (s - k + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let m₀ : Fin (δ - k + 1) := ⟨0, Nat.zero_lt_succ _⟩
  obtain ⟨x₁, hx₁_def⟩ : ∃ x₁, x₁ = perronLeftVal s ns := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂_def⟩ : ∃ x₂, x₂ = perronRightVal s ns j₀.succ := ⟨_, rfl⟩
  obtain ⟨x₃, hx₃_def⟩ : ∃ x₃, x₃ = perronRightVal s ns 0 := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁_def⟩ : ∃ y₁, y₁ = perronLeftVal δ nsδ := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂_def⟩ : ∃ y₂, y₂ = perronRightVal δ nsδ m₀.succ := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃_def⟩ : ∃ y₃, y₃ = perronRightVal δ nsδ 0 := ⟨_, rfl⟩
  have hx₁_pos : 0 < x₁ := by
    rw [hx₁_def]
    exact perronLeftVal_pos (by omega)
      (by rw [sum_fanLinProfile]; omega)
  have hy₃_pos : 0 < y₃ := by
    rw [hy₃_def]
    exact perronRightVal_pos (by omega) (by change 1 ≤ n + k - 2 * δ - 1; omega)
  have hx₂_le_x₃ : x₂ ≤ x₃ := by
    rw [hx₂_def, hx₃_def]
    exact perronRightVal_le_of_le (by omega) (by change 1 ≤ 1; omega)
      (by change 1 ≤ n + k - 2 * s - 1; omega)
  have hx₂_eq : x₂ = (s : ℝ) * x₁ / ρ := by
    have heq := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) (by omega)
      (i := j₀.succ) (by change 1 ≤ 1; omega)
    have hnsj : (ns j₀.succ : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [hnsj, ← hρ_def, ← hx₁_def, ← hx₂_def] at heq
    rw [eq_div_iff hρ_pos.ne']
    linarith only [heq]
  have hy₂_eq : y₂ = (δ : ℝ) * y₁ / ρ' := by
    have heq := perron_joinCliqueUnion_eq_right (s := δ) (ns := nsδ) (by omega)
      (i := m₀.succ) (by change 1 ≤ 1; omega)
    have hnsm : (nsδ m₀.succ : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [hnsm, ← hρ'_iso, ← hy₁_def, ← hy₂_def] at heq
    rw [eq_div_iff hρ'_pos.ne']
    linarith only [heq]
  have hden' : ρ' - ((n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2) ≠ 0 := by
    have hδ_r : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ δ)
    linarith only [hρ'_gt, hδ_r]
  have hy₃_eq : y₃ = (δ : ℝ) * y₁ / (ρ' - ((n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2)) := by
    have heq := perron_joinCliqueUnion_eq_right (s := δ) (ns := nsδ) (by omega) (i := 0)
      (by change 1 ≤ n + k - 2 * δ - 1; omega)
    have hns0r : (nsδ 0 : ℝ) - 1 = (n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2 := by
      have h1 : ((n + k - 2 * δ - 1 : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 1 := by
        rw [nat_cast_sub_real (by omega : 1 ≤ n + k - 2 * δ),
          nat_cast_sub_real (by omega : 2 * δ ≤ n + k)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      change ((n + k - 2 * δ - 1 : ℕ) : ℝ) - 1 = _
      linarith only [h1]
    rw [hns0r, ← hρ'_iso, ← hy₁_def, ← hy₃_def] at heq
    rw [eq_div_iff hden']
    linarith only [heq]
  have hray_diff : (ρ' - ρ) * (y ⬝ᵥ x) =
      ∑ u, ∑ v, y u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * x v := by
    have h := fanLin_case1_rayleigh_diff hconn_G hconn_G' hnt
    dsimp only at h
    rw [← hx_def, ← hy_def, ← hρ_def, ← hρ'_def] at h
    exact h
  have hy_val : ∀ v, y v = match flCase1Part δ k s v with
      | none => y₁
      | some ⟨0, _⟩ => y₃
      | some ⟨_ + 1, _⟩ => y₂ := fun v ↦ by
    rw [hy_def, hy₁_def, hy₂_def, hy₃_def]
    exact flCase1_perron_y_val hk hδ hs hn_s hn_δ v
  have hx_inl : ∀ u : Fin s, x (.inl u) = x₁ := fun u ↦ by
    rw [hx_def, hx₁_def]; exact perronVec_joinCliqueUnion_inl (by omega) ns u
  have hx_0 : ∀ a : Fin (ns 0), x (.inr ⟨0, a⟩) = x₃ := fun a ↦ by
    rw [hx_def, hx₃_def]; exact perronVec_joinCliqueUnion_inr (by omega) ns 0 a
  have hx_tail : ∀ (j : Fin (s - k + 1)) (a : Fin (ns j.succ)),
      x (.inr ⟨j.succ, a⟩) = x₂ := fun j a ↦ by
    rw [hx_def, perronVec_joinCliqueUnion_inr (by omega) ns j.succ a,
      perronRightVal_fanLin_succ (by omega : 1 ≤ s) (hρ_def ▸ hρ_pos) j₀ j, ← hx₂_def]
  have hsum_diff := flCase1_sum_diff hδ hs x y x₁ x₂ x₃ y₁ y₂ y₃
    hx_inl hx_0 hx_tail hy_val
  have halg := fanLin_case1_alg
    (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
    (show (k : ℝ) ≤ (δ : ℝ) by exact_mod_cast hδ)
    (show (δ : ℝ) + 1 ≤ (s : ℝ) by exact_mod_cast hs)
    (show 2 * (s : ℝ) + 2 ≤ (n : ℝ) + (k : ℝ) by exact_mod_cast hn_s)
    (show 8 * (δ : ℝ) + 4 ≤ (n : ℝ) + 5 * (k : ℝ) by exact_mod_cast hn_δ)
    hρ_lt hρ'_gt hle
  have hcast_a : ((n + k - 2 * s - 1 : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) - 2 * (s : ℝ) - 1 := by
    rw [nat_cast_sub_real (by omega : 1 ≤ n + k - 2 * s),
      nat_cast_sub_real (by omega : 2 * s ≤ n + k)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hcast_sδ : ((s - δ : ℕ) : ℝ) = (s : ℝ) - (δ : ℝ) := nat_cast_sub_real (by omega)
  have hcast_sδ1 : ((s - δ - 1 : ℕ) : ℝ) = (s : ℝ) - (δ : ℝ) - 1 := by
    rw [nat_cast_sub_real (by omega : 1 ≤ s - δ), nat_cast_sub_real (by omega : δ ≤ s)]
    simp only [Nat.cast_one]
  have hcast_δk1 : ((δ - k + 1 : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, nat_cast_sub_real (by omega), Nat.cast_one]
  have ha_nn : 0 ≤ (n : ℝ) + (k : ℝ) - 2 * (s : ℝ) - 1 := by
    rw [← hcast_a]
    exact Nat.cast_nonneg _
  have hstep1 : (2 * (n : ℝ) - 2 * (δ : ℝ) - 3 * (s : ℝ) + 3 * (k : ℝ) - 4) * (x₂ * y₃) -
      ((δ : ℝ) - (k : ℝ) + 1) * (x₁ * y₂) ≤
      ((n : ℝ) + (k : ℝ) - 2 * (s : ℝ) - 1) * (x₂ * y₃ + x₃ * y₃) +
        ((s : ℝ) - (δ : ℝ) - 1) * (x₂ * y₃) -
        ((δ : ℝ) - (k : ℝ) + 1) * (x₁ * y₂ + x₂ * y₃) := by
    have hxy : 2 * (x₂ * y₃) ≤ x₂ * y₃ + x₃ * y₃ := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hxy ha_nn
    linarith
  have hy2_rel : x₁ * y₂ = x₁ * y₃ * ((ρ' - ((n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2)) / ρ') := by
    rw [hy₂_eq, hy₃_eq]
    have hdiv : (δ : ℝ) * y₁ / (ρ' - ((n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2)) *
        ((ρ' - ((n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2)) / ρ') = (δ : ℝ) * y₁ / ρ' :=
      div_mul_div_cancel₀ hden'
    rw [mul_assoc x₁, hdiv]
  have hx2_rel : x₂ * y₃ = x₁ * y₃ * ((s : ℝ) / ρ) := by
    rw [hx₂_eq]
    ring
  have hfac_pos : 0 < ((s : ℝ) - (δ : ℝ)) * (x₁ * y₃ *
      ((2 * (n : ℝ) - 2 * (δ : ℝ) - 3 * (s : ℝ) + 3 * (k : ℝ) - 4) * ((s : ℝ) / ρ) -
        ((δ : ℝ) - (k : ℝ) + 1) *
          ((ρ' - ((n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2)) / ρ'))) := by
    have hsδ_pos : 0 < (s : ℝ) - (δ : ℝ) := by
      have : (δ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    exact mul_pos hsδ_pos (mul_pos (mul_pos hx₁_pos hy₃_pos) halg)
  have hprod_pos : 0 < (ρ' - ρ) * (y ⬝ᵥ x) := by
    rw [hray_diff, hsum_diff, hcast_sδ, hcast_a, hcast_sδ1, hcast_δk1]
    have hle_rhs : x₁ * y₃ *
        ((2 * (n : ℝ) - 2 * (δ : ℝ) - 3 * (s : ℝ) + 3 * (k : ℝ) - 4) * ((s : ℝ) / ρ) -
          ((δ : ℝ) - (k : ℝ) + 1) *
            ((ρ' - ((n : ℝ) + (k : ℝ) - 2 * (δ : ℝ) - 2)) / ρ')) ≤
        ((n : ℝ) + (k : ℝ) - 2 * (s : ℝ) - 1) * (x₂ * y₃ + x₃ * y₃) +
          ((s : ℝ) - (δ : ℝ) - 1) * (x₂ * y₃) -
          ((δ : ℝ) - (k : ℝ) + 1) * (x₁ * y₂ + x₂ * y₃) := by
      calc _ = (2 * (n : ℝ) - 2 * (δ : ℝ) - 3 * (s : ℝ) + 3 * (k : ℝ) - 4) * (x₂ * y₃) -
            ((δ : ℝ) - (k : ℝ) + 1) * (x₁ * y₂) := by
              rw [hx2_rel, hy2_rel]; ring
        _ ≤ _ := hstep1
    have hsδ_nn : 0 ≤ (s : ℝ) - (δ : ℝ) := by
      have : (δ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    exact lt_of_lt_of_le hfac_pos (mul_le_mul_of_nonneg_left hle_rhs hsδ_nn)
  exact absurd (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hyx_pos.le)
    (not_le_of_gt hprod_pos)

end MainTheorem

end Papers.arxiv_2605_27173
