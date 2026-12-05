module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import Papers.arxiv_2610_09810.EquinormedSets

import Mathlib.Data.Nat.Log

/-!
# Classes of Directedness and Equinormedness of Difference Sets

This module formalizes the directedness-class theory in Section 6 (lines 819–855) of
Jacek Gulgowski and Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond*
(`arXiv:2610.09810v1`, `combinatorial_paper.tex`): Definition 7
(`tailFamily`, `InDirectednessClass`), monotonicity and basic examples/non-examples, Theorem 12
(`(0, c)`-directedness implies equinormedness of `A - A` for `c > 0`), Theorem 13 (sequences of
directedness classes converging to `(0, c)` with `c > 0`, together with the `c = 0` sharpness
counterexample `atMostOneHeavyDyadicCover`), and Theorem 14 (failure of `(λ, 0)`-directedness
for `λ > 0` yields a bounded equinormed set `A` with `A - A` not equinormed).

## Main declarations

* **Directedness classes (§6, Def. 7)**: `tailFamily`, `mem_tailFamily_iff`,
  `InDirectednessClass`, `inDirectednessClass_def`, `nonempty_inter_of_inDirectednessClass`,
  `not_inDirectednessClass_strictSingletonCover`, `not_inDirectednessClass_atMostOneCover`,
  `InDirectednessClass.mono`, `inDirectednessClass_zero_one_of_forall_union`,
  `inDirectednessClass_zero_one_finiteSetCover`.
* **Equinormedness of `A - A` & sharpness (§6, Thms. 12–14)**:
  `isEquinormed_sub_of_inDirectednessClass_zero_pos`,
  `isEquinormed_sub_combExh_of_inDirectednessClass_zero_pos`,
  `inDirectednessClass_zero_of_tendsto`,
  `isEquinormed_sub_of_tendsto_inDirectednessClass`,
  `isEquinormed_sub_combExh_of_tendsto_inDirectednessClass`,
  `dyadicBlock`, `card_dyadicBlock`, `atMostOneHeavyDyadicCover`,
  `mem_atMostOneHeavyDyadicCover_iff`, `inDirectednessClass_atMostOneHeavyDyadicCover`,
  `not_isEquinormed_sub_atMostOneHeavyDyadicCover`,
  `exists_equinormed_not_isEquinormed_sub_of_not_inDirectednessClass`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 6:
  lines 821–827 (Definition 7: `tailFamily`, `InDirectednessClass`,
  `nonempty_inter_of_inDirectednessClass`, `not_inDirectednessClass_strictSingletonCover`,
  `not_inDirectednessClass_atMostOneCover`, `InDirectednessClass.mono`,
  `inDirectednessClass_zero_one_of_forall_union`, `inDirectednessClass_zero_one_finiteSetCover`);
  lines 829–838 (Theorem 12: `isEquinormed_sub_of_inDirectednessClass_zero_pos`,
  `isEquinormed_sub_combExh_of_inDirectednessClass_zero_pos`);
  lines 840–845 & 855 (Theorem 13: `inDirectednessClass_zero_of_tendsto`,
  `isEquinormed_sub_of_tendsto_inDirectednessClass`,
  `isEquinormed_sub_combExh_of_tendsto_inDirectednessClass`, and `c = 0` sharpness witness
  `atMostOneHeavyDyadicCover`, `inDirectednessClass_atMostOneHeavyDyadicCover`,
  `not_isEquinormed_sub_atMostOneHeavyDyadicCover`);
  lines 847–852 (Theorem 14: `exists_equinormed_not_isEquinormed_sub_of_not_inDirectednessClass`).

## Formalization Notes

* Theorem 13 (`arXiv:2610.09810v1`, line 840) omits the hypothesis `c > 0`, though the proof on
  line 844 chooses `δ ∈ (0, c)` and divides by `c`, and line 855 poses `(0, 0)` as an open
  question. At `c = 0`, `atMostOneHeavyDyadicCover` belongs to the `(0, 0)`-class of directedness
  (hence to the constant sequence `(0, 0) → (0, 0)`), yet
  `not_isEquinormed_sub_atMostOneHeavyDyadicCover` constructs a nonempty bounded equinormed set `A`
  with `A - A` not equinormed.
-/

public section

open Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2610_09810

private lemma coversByWeight_one_singleton {C : Finset ℕ} (hC : C.Nonempty) :
    CoversByWeight 1 C {C} :=
  coversByWeight_iff.2 ⟨by rintro _ rfl; exact ⟨Finset.Subset.rfl, hC⟩,
    fun x ↦ ⟨C, Set.mem_singleton C, by simp⟩⟩

private lemma toFinset_coe_eq (ℱ : CoveringFamily) {P : Finset ℕ} (hP : (P : Set ℕ) ∈ ℱ) :
    (ℱ.finite_of_mem hP).toFinset = P := by ext k; simp

private lemma memCombFin_of_support_subset_finset (ℱ : CoveringFamily) (S : Finset ℕ)
    {f : ℕ → ℝ} (hf : ∀ n, n ∉ S → f n = 0) : MemCombFin ℱ f := by
  rw [memCombFin_def]; refine (combExtNorm_le_tsum ℱ f).trans_lt ?_
  rw [tsum_eq_sum (s := S) fun n hn ↦ by simp [hf n hn]]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top

private lemma sum_abs_indicator_inter (S U : Finset ℕ) (x : ℕ → ℝ) :
    ∑ k ∈ U, |(S : Set ℕ).indicator x k| = ∑ k ∈ U ∩ S, |x k| := by
  rw [← Finset.sum_subset Finset.inter_subset_left]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_inter.1 hk).2]
  · exact fun k hkU hi ↦ by simp [show k ∉ S from fun h ↦ hi (Finset.mem_inter.2 ⟨hkU, h⟩)]

/-! ### Classes of directedness -/

section DirectednessClass

/-- The `N`-th tail family `ℱ_N` of `ℱ` (`F ∩ [N + 1, ∞)` nonempty for `F ∈ ℱ`). -/
def tailFamily (ℱ : CoveringFamily) (N : ℕ) : Set (Finset ℕ) :=
  {B : Finset ℕ | B.Nonempty ∧
    ∃ (F : Set ℕ) (hF : F ∈ ℱ), B = (ℱ.finite_of_mem hF).toFinset.filter (N + 1 ≤ ·)}

/-- Membership characterization for `tailFamily`. -/
@[simp, grind =]
theorem mem_tailFamily_iff {ℱ : CoveringFamily} {N : ℕ} {B : Finset ℕ} :
    B ∈ tailFamily ℱ N ↔ B.Nonempty ∧
      ∃ (F : Set ℕ) (hF : F ∈ ℱ), B = (ℱ.finite_of_mem hF).toFinset.filter (N + 1 ≤ ·) :=
  Iff.rfl

private lemma ge_of_mem_tailFamily {ℱ : CoveringFamily} {N : ℕ} {B : Finset ℕ}
    (hB : B ∈ tailFamily ℱ N) {b : ℕ} (hb : b ∈ B) : N + 1 ≤ b := by
  obtain ⟨-, F, hF, rfl⟩ := mem_tailFamily_iff.1 hB; exact (Finset.mem_filter.1 hb).2

/-- Membership of `ℱ` in the `(lam, gam)`-class of directedness: every nonempty `D ∈ ℱ` has
`N : ℕ` so every `B ∈ tailFamily ℱ N` admits `(1 - lam)`-weight cover `ℰD` of `D` and `gam`-weight
cover `ℰB` of `B` with `D' ∪ B'` contained in some `C ∈ ℱ`. -/
def InDirectednessClass (lam gam : ℝ) (ℱ : CoveringFamily) : Prop :=
  ∀ ⦃D : Set ℕ⦄ (hD : D ∈ ℱ), D.Nonempty →
    ∃ N : ℕ, ∀ B ∈ tailFamily ℱ N, ∃ ℰD ℰB : Set (Finset ℕ),
      CoversByWeight (1 - lam) (ℱ.finite_of_mem hD).toFinset ℰD ∧
        CoversByWeight gam B ℰB ∧
        ∀ D' ∈ ℰD, ∀ B' ∈ ℰB, ∃ C ∈ ℱ, ((D' ∪ B' : Finset ℕ) : Set ℕ) ⊆ C

/-- Characterization unfolding `InDirectednessClass`. -/
theorem inDirectednessClass_def (lam gam : ℝ) (ℱ : CoveringFamily) :
    InDirectednessClass lam gam ℱ ↔
      ∀ ⦃D : Set ℕ⦄ (hD : D ∈ ℱ), D.Nonempty →
        ∃ N : ℕ, ∀ B ∈ tailFamily ℱ N, ∃ ℰD ℰB : Set (Finset ℕ),
          CoversByWeight (1 - lam) (ℱ.finite_of_mem hD).toFinset ℰD ∧
            CoversByWeight gam B ℰB ∧
            ∀ D' ∈ ℰD, ∀ B' ∈ ℰB, ∃ C ∈ ℱ, ((D' ∪ B' : Finset ℕ) : Set ℕ) ⊆ C :=
  Iff.rfl

/-- Every witnessing `C ⊇ D' ∪ B'` (`D' ∈ ℰD`, `B' ∈ ℰB`) meets both `D` and `B`. -/
theorem nonempty_inter_of_inDirectednessClass {ℱ : CoveringFamily} {lam gam : ℝ}
    {D C : Set ℕ} (hD : D ∈ ℱ) {B D' B' : Finset ℕ} {ℰD ℰB : Set (Finset ℕ)}
    (hℰD : CoversByWeight (1 - lam) (ℱ.finite_of_mem hD).toFinset ℰD)
    (hℰB : CoversByWeight gam B ℰB)
    (hD' : D' ∈ ℰD) (hB' : B' ∈ ℰB) (hC : ((D' ∪ B' : Finset ℕ) : Set ℕ) ⊆ C) :
    (D ∩ C).Nonempty ∧ ((B : Set ℕ) ∩ C).Nonempty := by
  obtain ⟨hD'sub, d, hd⟩ := hℰD.subset_and_nonempty hD'
  obtain ⟨hB'sub, b, hb⟩ := hℰB.subset_and_nonempty hB'
  exact ⟨⟨d, (ℱ.finite_of_mem hD).mem_toFinset.1 (hD'sub hd),
      hC (Finset.mem_coe.2 (Finset.mem_union_left B' hd))⟩,
    ⟨b, Finset.mem_coe.2 (hB'sub hb), hC (Finset.mem_coe.2 (Finset.mem_union_right D' hb))⟩⟩

private lemma not_inDirectednessClass_zero_zero_of_singleton_mem {ℱ : CoveringFamily}
    (h0 : ({0} : Set ℕ) ∈ ℱ) (hN : ∀ N : ℕ, ({N + 1} : Set ℕ) ∈ ℱ)
    (hbad : ∀ {N : ℕ} {C : Set ℕ}, C ∈ ℱ → 0 ∈ C → N + 1 ∈ C → False) :
    ¬ InDirectednessClass 0 0 ℱ := by
  rw [inDirectednessClass_def]; intro h; obtain ⟨N, hNs⟩ := h h0 (Set.singleton_nonempty 0)
  obtain ⟨ℰD, ℰB, hℰD, hℰB, hjoin⟩ := hNs {N + 1} (mem_tailFamily_iff.2
    ⟨Finset.singleton_nonempty _, {N + 1}, hN N, by ext k; simp; omega⟩)
  obtain ⟨D', hD'⟩ := hℰD.nonempty_family; obtain ⟨B', hB'⟩ := hℰB.nonempty_family
  obtain ⟨C, hCmem, hCsub⟩ := hjoin D' hD' B' hB'
  obtain ⟨⟨_, hd0, hdC⟩, ⟨_, hbN, hbC⟩⟩ :=
    nonempty_inter_of_inDirectednessClass h0 hℰD hℰB hD' hB' hCsub
  exact hbad hCmem (Set.mem_singleton_iff.1 hd0 ▸ hdC)
    (Finset.mem_singleton.1 (Finset.mem_coe.1 hbN) ▸ hbC)

/-- `strictSingletonCover` does not belong to the `(0, 0)`-class of directedness. -/
theorem not_inDirectednessClass_strictSingletonCover :
    ¬ InDirectednessClass 0 0 strictSingletonCover :=
  not_inDirectednessClass_zero_zero_of_singleton_mem (mem_strictSingletonCover_iff.2 ⟨0, rfl⟩)
    (fun N ↦ mem_strictSingletonCover_iff.2 ⟨N + 1, rfl⟩) fun hC h0 hN ↦ by
      obtain ⟨m, rfl⟩ := mem_strictSingletonCover_iff.1 hC; simp_all; omega

/-- `atMostOneCover` does not belong to the `(0, 0)`-class of directedness. -/
theorem not_inDirectednessClass_atMostOneCover :
    ¬ InDirectednessClass 0 0 atMostOneCover :=
  not_inDirectednessClass_zero_zero_of_singleton_mem
    (mem_atMostOneCover_iff.2 ⟨Set.finite_singleton 0, by simp⟩)
    (fun N ↦ mem_atMostOneCover_iff.2 ⟨Set.finite_singleton (N + 1), by simp⟩)
    fun {N C} hC h0 hN ↦ by
      obtain ⟨hCfin, hCcard⟩ := mem_atMostOneCover_iff.1 hC
      have := (Set.ncard_pair (by omega : (0 : ℕ) ≠ N + 1)).symm.trans_le
        (Set.ncard_le_ncard (Set.pair_subset h0 hN) hCfin); omega

/-- Monotonicity of directedness classes: increasing `lam` and decreasing `gam` enlarges the
`(lam, gam)`-class of directedness. -/
theorem InDirectednessClass.mono {ℱ : CoveringFamily} {lam lam' gam gam' : ℝ}
    (hlam : lam ≤ lam') (hgam : gam' ≤ gam) (hℱ : InDirectednessClass lam gam ℱ) :
    InDirectednessClass lam' gam' ℱ := fun _ hD hDne ↦
  let ⟨N, hN⟩ := (inDirectednessClass_def lam gam ℱ).1 hℱ hD hDne
  ⟨N, fun B hB ↦ let ⟨ℰD, ℰB, hℰD, hℰB, hjoin⟩ := hN B hB
    ⟨ℰD, ℰB, hℰD.anti_alpha (by linarith), hℰB.anti_alpha hgam, hjoin⟩⟩

/-- Every directed covering family belongs to the `(0, 1)`-class of directedness. -/
theorem inDirectednessClass_zero_one_of_forall_union {ℱ : CoveringFamily}
    (hdir : ∀ ⦃D : Set ℕ⦄, D ∈ ℱ → ∀ ⦃B : Set ℕ⦄, B ∈ ℱ → ∃ C ∈ ℱ, D ∪ B ⊆ C) :
    InDirectednessClass 0 1 ℱ := by
  rw [inDirectednessClass_def]; intro D hD hDne; refine ⟨0, fun B hB ↦ ?_⟩
  obtain ⟨hBne, F, hF, rfl⟩ := mem_tailFamily_iff.1 hB; obtain ⟨C, hC, hDC⟩ := hdir hD hF
  refine ⟨{(ℱ.finite_of_mem hD).toFinset}, {(ℱ.finite_of_mem hF).toFinset.filter (1 ≤ ·)},
    by simpa only [sub_zero] using
      coversByWeight_one_singleton ((Set.Finite.toFinset_nonempty _).2 hDne),
    coversByWeight_one_singleton hBne, fun D' hD' B' hB' ↦ ⟨C, hC, ?_⟩⟩
  rw [Set.mem_singleton_iff.1 hD', Set.mem_singleton_iff.1 hB', Finset.coe_union]
  exact Set.union_subset
    ((Set.Finite.coe_toFinset _).trans_subset (Set.subset_union_left.trans hDC))
    fun k hk ↦ hDC (Or.inr ((ℱ.finite_of_mem hF).mem_toFinset.1 (Finset.mem_filter.1 hk).1))

/-- `finiteSetCover` belongs to the `(0, 1)`-class of directedness. -/
theorem inDirectednessClass_zero_one_finiteSetCover :
    InDirectednessClass 0 1 finiteSetCover :=
  inDirectednessClass_zero_one_of_forall_union fun D hD B hB ↦
    ⟨D ∪ B, mem_finiteSetCover_iff.2 ((mem_finiteSetCover_iff.1 hD).union
      (mem_finiteSetCover_iff.1 hB)), Set.Subset.rfl⟩

end DirectednessClass

/-! ### Equinormedness of `A - A` and sharpness -/

section DifferenceEquinormedness

private lemma le_combFinSeminorm_of_mem (ℱ : CoveringFamily) (ℬ : CombFinSubfamily ℱ)
    {F : Finset ℕ} (hF : F ∈ ℬ.1) (x : CombFin ℱ) :
    ∑ k ∈ F, |x k| ≤ combFinSeminorm ℱ ℬ x := by
  rw [combFinSeminorm_apply]
  exact (by simp [Real.norm_eq_abs] : ∑ k ∈ F, |x k| =
    ((∑ k ∈ F, ‖x k‖₊ : ℝ≥0) : ℝ)).trans_le
    (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖x k‖₊) hF))

private lemma finset_sum_abs_le_norm (ℱ : CoveringFamily) {F : Finset ℕ} (hF : (F : Set ℕ) ∈ ℱ)
    (x : CombFin ℱ) : ∑ k ∈ F, |x k| ≤ ‖x‖ :=
  let ℬ : CombFinSubfamily ℱ := ⟨{F}, fun _ hG ↦ Finset.mem_singleton.1 hG ▸ hF⟩
  (le_combFinSeminorm_of_mem ℱ ℬ (Finset.mem_singleton_self F) x).trans
    (combFinSeminorm_le_norm ℱ ℬ x)

private lemma norm_le_of_forall_finset_sum_le (ℱ : CoveringFamily) {x : CombFin ℱ} {M : ℝ}
    (hM : 0 ≤ M) (hsum : ∀ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, |x k| ≤ M) :
    ‖x‖ ≤ M := by
  rw [CombFin.norm_def, combNorm_def]
  have hle : combExtNorm ℱ x ≤ ENNReal.ofReal M := combExtNorm_le_iff.2 fun F ↦ by
    have h1 := ENNReal.ofReal_le_ofReal (hsum F)
    rwa [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
      Finset.sum_congr rfl fun k _ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]] at h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

private lemma exists_finset_mem_norm_sub_lt (ℱ : CoveringFamily) (z : CombFin ℱ) {η : ℝ}
    (hη : 0 < η) : ∃ R : Finset ℕ, (R : Set ℕ) ∈ ℱ ∧ ‖z‖ - η < ∑ k ∈ R, |z k| := by
  have hlt : ‖z‖ - η < ⨆ ℬ : CombFinSubfamily ℱ, combFinSeminorm ℱ ℬ z := by
    rw [← norm_eq_iSup_combFinSeminorm ℱ z]; linarith
  obtain ⟨ℬ, hℬ⟩ := (lt_ciSup_iff ⟨‖z‖, Set.forall_mem_range.2 fun ℬ' ↦
    combFinSeminorm_le_norm ℱ ℬ' z⟩).1 hlt
  by_cases hne : ℬ.1.Nonempty
  · obtain ⟨R, hRmem, hRsup⟩ := Finset.exists_mem_eq_sup ℬ.1 hne (fun G ↦ ∑ k ∈ G, ‖z k‖₊)
    rw [combFinSeminorm_apply, hRsup] at hℬ
    exact ⟨R, ℬ.2 R hRmem, hℬ.trans_eq (by simp [Real.norm_eq_abs])⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [combFinSeminorm_apply, hne, Finset.sup_empty] at hℬ
    obtain ⟨F, hF⟩ := ℱ.nonempty_coe
    exact ⟨(ℱ.finite_of_mem hF).toFinset, (ℱ.finite_of_mem hF).coe_toFinset.symm ▸ hF,
      (show ‖z‖ - η < 0 by simpa using hℬ).trans_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩

private lemma tail_sum_le_of_inDirectednessClass_zero_pos {ℱ : CoveringFamily} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 ≤ δ) {ℬ : CombFinSubfamily ℱ} (hℬne : ℬ.1.Nonempty)
    (hPne : ∀ P ∈ ℬ.1, P.Nonempty) {NP : ℬ.1 → ℕ}
    (hNP : ∀ P : ℬ.1, ∀ B ∈ tailFamily ℱ (NP P), ∃ ℰD ℰB : Set (Finset ℕ),
      CoversByWeight (1 - 0) (ℱ.finite_of_mem (ℬ.2 P.1 P.2)).toFinset ℰD ∧
        CoversByWeight c B ℰB ∧
        ∀ D' ∈ ℰD, ∀ B' ∈ ℰB, ∃ C ∈ ℱ, ((D' ∪ B' : Finset ℕ) : Set ℕ) ⊆ C)
    {N : ℕ} (hN_NP : ∀ P : ℬ.1, NP P ≤ N) (hN_sup : ∀ P ∈ ℬ.1, ∀ k ∈ P, k ≤ N)
    {x : CombFin ℱ} (hx : ‖x‖ ≤ δ + combFinSeminorm ℱ ℬ x)
    {R : Finset ℕ} (hR : (R : Set ℕ) ∈ ℱ) :
    ∑ k ∈ R.filter (N + 1 ≤ ·), |x k| ≤ δ / c := by
  classical
  let S := R.filter (N + 1 ≤ ·); change ∑ k ∈ S, |x k| ≤ δ / c
  by_cases hSne : S.Nonempty
  · obtain ⟨P₀, hP₀, hP₀_sup⟩ := Finset.exists_mem_eq_sup ℬ.1 hℬne (fun G ↦ ∑ k ∈ G, ‖x k‖₊)
    have hP₀_eq : combFinSeminorm ℱ ℬ x = ∑ k ∈ P₀, |x k| := by
      rw [combFinSeminorm_apply, hP₀_sup]; simp [Real.norm_eq_abs]
    let B₀ := R.filter (NP ⟨P₀, hP₀⟩ + 1 ≤ ·)
    have hSB₀ : S ⊆ B₀ := fun k hk ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).1,
      (Nat.add_le_add_right (hN_NP ⟨P₀, hP₀⟩) 1).trans (Finset.mem_filter.1 hk).2⟩
    obtain ⟨ℰD, ℰB, hℰD, hℰB, hjoin⟩ := hNP ⟨P₀, hP₀⟩ B₀
      (mem_tailFamily_iff.2 ⟨hSne.mono hSB₀, (R : Set ℕ), hR, by rw [toFinset_coe_eq ℱ hR]⟩)
    rw [sub_zero, toFinset_coe_eq ℱ (ℬ.2 P₀ hP₀)] at hℰD
    obtain ⟨B', hB'ℰ, hB'wt⟩ := (coversByWeight_iff.1 hℰB).2 ((S : Set ℕ).indicator x)
    rw [sum_abs_indicator_inter, Finset.inter_eq_right.2 hSB₀, sum_abs_indicator_inter] at hB'wt
    obtain ⟨C, hC, hCsub⟩ := hjoin P₀ (mem_of_coversByWeight_one (hPne P₀ hP₀) hℰD) B' hB'ℰ
    have hPS_sub : P₀ ∪ (B' ∩ S) ⊆ (ℱ.finite_of_mem hC).toFinset := fun k hk ↦
      (Set.Finite.mem_toFinset _).2 <| hCsub <| Finset.mem_coe.2 <|
        (Finset.mem_union.1 hk).elim (Finset.mem_union_left _)
          fun h ↦ Finset.mem_union_right _ (Finset.mem_inter.1 h).1
    have hdisj : Disjoint P₀ (B' ∩ S) := Finset.disjoint_left.2 fun k hkP hkBS ↦ by
      have := hN_sup P₀ hP₀ k hkP; have := (Finset.mem_filter.1 (Finset.mem_inter.1 hkBS).2).2
      omega
    have hsum_le : (∑ k ∈ P₀, |x k|) + c * ∑ k ∈ S, |x k| ≤ δ + ∑ k ∈ P₀, |x k| :=
      (add_le_add_right hB'wt _).trans <| (Finset.sum_union hdisj).symm.trans_le <|
        (Finset.sum_le_sum_of_subset_of_nonneg hPS_sub fun _ _ _ ↦ abs_nonneg _).trans <|
          (finset_sum_abs_le_norm ℱ ((ℱ.finite_of_mem hC).coe_toFinset.symm ▸ hC) x).trans
            (hP₀_eq ▸ hx)
    exact (le_div_iff₀ hc).2 (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hSne, Finset.sum_empty]; exact div_nonneg hδ hc.le

/-- If `ℱ` belongs to the `(0, c)`-class of directedness for some `0 < c`, then every equinormed
subset `A ⊆ CombFin ℱ` has an equinormed difference set `A - A`. -/
theorem isEquinormed_sub_of_inDirectednessClass_zero_pos {ℱ : CoveringFamily} {c : ℝ}
    {A : Set (CombFin ℱ)} (hc : 0 < c) (hℱ : InDirectednessClass 0 c ℱ)
    (hA : Seminorm.IsEquinormed (combFinSeminorm ℱ) A) :
    Seminorm.IsEquinormed (combFinSeminorm ℱ) (A - A) := by
  classical
  rw [Seminorm.isEquinormed_def] at hA ⊢; intro ε hε
  let δ : ℝ := min (ε / 3) (c * (ε / 3))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_div : δ / c ≤ ε / 3 :=
    (div_le_iff₀ hc).2 (by linarith [min_le_right (ε / 3) (c * (ε / 3))])
  obtain ⟨ℬ₀, hℬ₀⟩ := hA δ hδ_pos
  let ℬ : CombFinSubfamily ℱ :=
    ⟨ℬ₀.1.filter (·.Nonempty), fun F hF ↦ ℬ₀.2 F (Finset.mem_filter.1 hF).1⟩
  have hPne : ∀ P ∈ ℬ.1, P.Nonempty := fun P hP ↦ (Finset.mem_filter.1 hP).2
  have hℬ : ∀ x ∈ A, ‖x‖ ≤ δ + combFinSeminorm ℱ ℬ x := fun x hx ↦ (hℬ₀ x hx).trans_eq <| by
    rw [combFinSeminorm_apply, combFinSeminorm_apply]; congr 2
    refine le_antisymm (Finset.sup_le fun F hF ↦ ?_) (Finset.sup_mono (Finset.filter_subset _ _))
    by_cases hFne : F.Nonempty
    · exact Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖x k‖₊) (Finset.mem_filter.2 ⟨hF, hFne⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hFne, Finset.sum_empty]; exact zero_le
  by_cases hℬne : ℬ.1.Nonempty
  · choose NP hNP using fun P : ℬ.1 ↦
      (inDirectednessClass_def 0 c ℱ).1 hℱ (ℬ.2 P.1 P.2) (Finset.coe_nonempty.2 (hPne P.1 P.2))
    let N : ℕ := max (ℬ.1.attach.sup NP) ((ℬ.1.biUnion id).sup id)
    let valid := (Finset.range (N + 1)).powerset.filter fun τ ↦
      ∃ T : Finset ℕ, (T : Set ℕ) ∈ ℱ ∧ τ ⊆ T
    choose rep hrep_mem hrep_sub using fun τ : {τ // τ ∈ valid} ↦ (Finset.mem_filter.1 τ.2).2
    let ℬ' : CombFinSubfamily ℱ := ⟨valid.attach.image rep, fun G hG ↦
      let ⟨τ, _, hτG⟩ := Finset.mem_image.1 hG; hτG ▸ hrep_mem τ⟩
    refine ⟨ℬ', fun z hz ↦ ?_⟩; obtain ⟨x, hxA, y, hyA, rfl⟩ := Set.mem_sub.1 hz
    obtain ⟨R, hR, hRnorm⟩ := exists_finset_mem_norm_sub_lt ℱ (x - y) (by positivity : 0 < ε / 3)
    have hτ : R.filter (· ≤ N) ∈ valid := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun k hk ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2),
      R, hR, Finset.filter_subset _ _⟩
    have hW_le : ∑ k ∈ R.filter (· ≤ N), |(x - y) k| ≤ combFinSeminorm ℱ ℬ' (x - y) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hrep_sub ⟨_, hτ⟩) fun _ _ _ ↦ abs_nonneg _).trans
        (le_combFinSeminorm_of_mem ℱ ℬ'
          (Finset.mem_image_of_mem rep (Finset.mem_attach valid ⟨_, hτ⟩)) (x - y))
    have hsplit : ∑ k ∈ R, |(x - y) k| =
        (∑ k ∈ R.filter (· ≤ N), |(x - y) k|) + ∑ k ∈ R.filter (N + 1 ≤ ·), |(x - y) k| := by
      rw [← Finset.filter_congr (fun k _ ↦ by omega : ∀ k ∈ R, (¬ k ≤ N) ↔ N + 1 ≤ k),
        Finset.sum_filter_add_sum_filter_not]
    have hS_tri : ∑ k ∈ R.filter (N + 1 ≤ ·), |(x - y) k| ≤
        (∑ k ∈ R.filter (N + 1 ≤ ·), |x k|) + ∑ k ∈ R.filter (N + 1 ≤ ·), |y k| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by rw [CombFin.sub_apply]; exact abs_sub (x k) (y k)
    have ht {w : CombFin ℱ} (hw : w ∈ A) := (tail_sum_le_of_inDirectednessClass_zero_pos hc
      hδ_pos.le hℬne hPne hNP (N := N) (fun P ↦ (Finset.le_sup (Finset.mem_attach _ P)).trans
        (le_max_left _ _)) (fun P hP k hk ↦ (Finset.le_sup (f := id) (Finset.mem_biUnion.2
          ⟨P, hP, hk⟩)).trans (le_max_right _ _)) (hℬ w hw) hR).trans hδ_div
    linarith [ht hxA, ht hyA]
  · rw [Finset.not_nonempty_iff_eq_empty] at hℬne
    let ℬ_empty : CombFinSubfamily ℱ := ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    refine ⟨ℬ_empty, fun z hz ↦ ?_⟩; obtain ⟨x, hxA, y, hyA, rfl⟩ := Set.mem_sub.1 hz
    have hzero (w : CombFin ℱ) (hw : w ∈ A) : ‖w‖ ≤ δ := by
      have h1 := hℬ w hw; rw [combFinSeminorm_apply, hℬne, Finset.sup_empty] at h1; simpa using h1
    linarith [hzero x hxA, hzero y hyA, min_le_left (ε / 3) (c * (ε / 3)),
      norm_sub_le x y, apply_nonneg (combFinSeminorm ℱ ℬ_empty) (x - y)]

/-- Exhaustive-subspace specialization: if `ℱ` belongs to the `(0, c)`-class of directedness for
some `0 < c`, then every equinormed subset `A ⊆ CombExh ℱ` has an equinormed difference set
`A - A`. -/
theorem isEquinormed_sub_combExh_of_inDirectednessClass_zero_pos {ℱ : CoveringFamily} {c : ℝ}
    {A : Set (CombExh ℱ)} (hc : 0 < c) (hℱ : InDirectednessClass 0 c ℱ)
    (hA : Seminorm.IsEquinormed (combExhSeminorm ℱ) A) :
    Seminorm.IsEquinormed (combExhSeminorm ℱ) (A - A) := by
  rw [isEquinormed_combExhSeminorm_iff_image] at hA ⊢; rw [Set.image_sub (combExhToCombFinLI ℱ)]
  exact isEquinormed_sub_of_inDirectednessClass_zero_pos hc hℱ hA

/-- Combinatorial threshold upgrade: if `ℱ` belongs to `(lam k, gam k)`-classes of directedness
with `lam k → 0` and `gam k → c > 0`, then `ℱ` already belongs to the `(0, c / 2)`-class of
directedness because any `1 - lam k` weight cover of a finite nonempty set `D` with
`lam k < 1 / |D|` contains `D` itself. -/
theorem inDirectednessClass_zero_of_tendsto {ℱ : CoveringFamily} {lam gam : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hlam : Tendsto lam atTop (𝓝 0)) (hgam : Tendsto gam atTop (𝓝 c))
    (hℱ : ∀ k : ℕ, InDirectednessClass (lam k) (gam k) ℱ) :
    InDirectednessClass 0 (c / 2) ℱ := by
  rw [inDirectednessClass_def]; intro D hD hDne
  let Dfin := (ℱ.finite_of_mem hD).toFinset
  have hDfin_ne : Dfin.Nonempty := (Set.Finite.toFinset_nonempty _).2 hDne
  have hcard_pos : (0 : ℝ) < (Dfin.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hDfin_ne)
  obtain ⟨k, hlam_k, hgam_k⟩ := ((hlam.eventually (Iio_mem_nhds (one_div_pos.2 hcard_pos))).and
    (hgam.eventually (Ioi_mem_nhds (half_lt_self hc)))).exists
  obtain ⟨N, hN⟩ := (inDirectednessClass_def (lam k) (gam k) ℱ).1 (hℱ k) hD hDne
  refine ⟨N, fun B hB ↦ ?_⟩; obtain ⟨ℰD, ℰB, hℰD, hℰB, hjoin⟩ := hN B hB
  obtain ⟨D', hD'mem, hD'wt⟩ := (coversByWeight_iff.1 hℰD).2 (fun _ ↦ (1 : ℝ))
  simp only [abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hD'wt
  have hmul_lt : lam k * (Dfin.card : ℝ) < 1 := (lt_div_iff₀ hcard_pos).1 hlam_k
  have hlt_nat : Dfin.card < D'.card + 1 :=
    by exact_mod_cast (show (Dfin.card : ℝ) < (D'.card : ℝ) + 1 by linarith)
  have hDeq : D' = Dfin :=
    Finset.eq_of_subset_of_card_le (hℰD.subset_and_nonempty hD'mem).1 (Nat.lt_succ_iff.1 hlt_nat)
  exact ⟨{Dfin}, ℰB, by simpa only [sub_zero] using coversByWeight_one_singleton hDfin_ne,
    hℰB.anti_alpha hgam_k.le,
    fun D'' hD'' B' hB' ↦ hjoin D'' (Set.mem_singleton_iff.1 hD'' ▸ hDeq ▸ hD'mem) B' hB'⟩

/-- If `ℱ` belongs to `(lam k, gam k)`-classes of directedness converging coordinatewise to `(0, c)`
with `0 < c`, then every equinormed subset `A ⊆ CombFin ℱ` has an equinormed difference set
`A - A`. -/
theorem isEquinormed_sub_of_tendsto_inDirectednessClass {ℱ : CoveringFamily} {lam gam : ℕ → ℝ}
    {c : ℝ} {A : Set (CombFin ℱ)} (hc : 0 < c) (hlam : Tendsto lam atTop (𝓝 0))
    (hgam : Tendsto gam atTop (𝓝 c)) (hℱ : ∀ k : ℕ, InDirectednessClass (lam k) (gam k) ℱ)
    (hA : Seminorm.IsEquinormed (combFinSeminorm ℱ) A) :
    Seminorm.IsEquinormed (combFinSeminorm ℱ) (A - A) :=
  isEquinormed_sub_of_inDirectednessClass_zero_pos (half_pos hc)
    (inDirectednessClass_zero_of_tendsto hc hlam hgam hℱ) hA

/-- Exhaustive-subspace specialization of `isEquinormed_sub_of_tendsto_inDirectednessClass` on
`CombExh ℱ`. -/
theorem isEquinormed_sub_combExh_of_tendsto_inDirectednessClass {ℱ : CoveringFamily}
    {lam gam : ℕ → ℝ} {c : ℝ} {A : Set (CombExh ℱ)} (hc : 0 < c)
    (hlam : Tendsto lam atTop (𝓝 0)) (hgam : Tendsto gam atTop (𝓝 c))
    (hℱ : ∀ k : ℕ, InDirectednessClass (lam k) (gam k) ℱ)
    (hA : Seminorm.IsEquinormed (combExhSeminorm ℱ) A) :
    Seminorm.IsEquinormed (combExhSeminorm ℱ) (A - A) := by
  rw [isEquinormed_combExhSeminorm_iff_image] at hA ⊢; rw [Set.image_sub (combExhToCombFinLI ℱ)]
  exact isEquinormed_sub_of_tendsto_inDirectednessClass hc hlam hgam hℱ hA

/-! #### Sharpness at `c = 0`: `atMostOneHeavyDyadicCover` -/

/-- The `k`-th shifted dyadic block `[2^(k + 1) - 2, 2^(k + 2) - 2)` of cardinality `2^(k + 1)`,
partitioning `ℕ`. -/
def dyadicBlock (k : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (k + 1) - 2) (2 ^ (k + 2) - 2)

/-- Cardinality of `dyadicBlock k` equals `2 ^ (k + 1)`. -/
@[simp]
theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ (k + 1) := by
  have h1 : 2 ≤ 2 ^ (k + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
  have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  simp only [dyadicBlock, Nat.card_Ico]; omega

private lemma dyadicBlock_nonempty (k : ℕ) : (dyadicBlock k).Nonempty := by
  rw [← Finset.card_pos, card_dyadicBlock]; exact Nat.pos_of_ne_zero (by positivity)

private lemma disjoint_dyadicBlock {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (dyadicBlock j) (dyadicBlock k) := by
  have hlt {a b : ℕ} (hab : a < b) : Disjoint (dyadicBlock a) (dyadicBlock b) :=
    Finset.disjoint_left.2 fun n hna hnb ↦ by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : a + 2 ≤ b + 1)
      rw [dyadicBlock, Finset.mem_Ico] at hna hnb; omega
  rcases lt_or_gt_of_ne hjk with h | h <;> [exact hlt h; exact (hlt h).symm]

private lemma exists_mem_dyadicBlock (n : ℕ) : ∃ k : ℕ, n ∈ dyadicBlock k := by
  let k := Nat.log 2 (n + 2) - 1
  have hlog_ge : 1 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 1 ≤ n + 2)
  have hlo : 2 ^ (k + 1) ≤ n + 2 := (by omega : k + 1 = Nat.log 2 (n + 2)) ▸
    Nat.pow_log_le_self 2 (by omega)
  have hhi : n + 2 < 2 ^ (k + 2) := (by omega : k + 2 = Nat.log 2 (n + 2) + 1) ▸
    Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)
  exact ⟨k, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩

/-- Covering family of nonempty finite subsets `F ⊆ ℕ` meeting at most one dyadic block
`dyadicBlock k` in two or more elements. -/
def atMostOneHeavyDyadicCover : CoveringFamily where
  carrier := {F : Set ℕ | F.Finite ∧ F.Nonempty ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k ≠ k₀ → (F ∩ (dyadicBlock k : Set ℕ)).ncard ≤ 1}
  finite_mem' := fun _ hF ↦ hF.1
  sUnion_eq_univ' := Set.eq_univ_of_forall fun n ↦
    ⟨{n}, ⟨Set.finite_singleton n, Set.singleton_nonempty n, 0, fun k _ ↦
      (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton n)).trans (by simp)⟩,
      Set.mem_singleton n⟩

/-- Membership characterization for `atMostOneHeavyDyadicCover`. -/
@[simp]
theorem mem_atMostOneHeavyDyadicCover_iff {F : Set ℕ} :
    F ∈ atMostOneHeavyDyadicCover ↔ F.Finite ∧ F.Nonempty ∧
      ∃ k₀ : ℕ, ∀ k : ℕ, k ≠ k₀ → (F ∩ (dyadicBlock k : Set ℕ)).ncard ≤ 1 :=
  Iff.rfl

private lemma dyadicBlock_mem_atMostOneHeavyDyadicCover (k₀ : ℕ) :
    (dyadicBlock k₀ : Set ℕ) ∈ atMostOneHeavyDyadicCover := by
  refine mem_atMostOneHeavyDyadicCover_iff.2 ⟨(dyadicBlock k₀).finite_toSet,
    Finset.coe_nonempty.2 (dyadicBlock_nonempty k₀), k₀, fun k hk ↦ ?_⟩
  rw [← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.1 (disjoint_dyadicBlock hk.symm)]
  simp

/-- `atMostOneHeavyDyadicCover` belongs to the `(0, 0)`-class of directedness (and hence to the
constant sequence `(0, 0) → (0, 0)` of directedness classes). -/
theorem inDirectednessClass_atMostOneHeavyDyadicCover :
    InDirectednessClass 0 0 atMostOneHeavyDyadicCover := by
  rw [inDirectednessClass_def]; intro D hD hDne
  obtain ⟨hDfin_set, -, k₀, hk₀⟩ := mem_atMostOneHeavyDyadicCover_iff.1 hD
  let Dfin := (atMostOneHeavyDyadicCover.finite_of_mem hD).toFinset
  let L : ℕ := max k₀ (Dfin.sup id)
  refine ⟨2 ^ (L + 2), fun B hB ↦ ?_⟩
  obtain ⟨b, hbB⟩ := (mem_tailFamily_iff.1 hB).1
  have hb_ge : 2 ^ (L + 2) + 1 ≤ b := ge_of_mem_tailFamily hB hbB
  obtain ⟨kb, hkb⟩ := exists_mem_dyadicBlock b
  have hL_lt_kb : L < kb := by
    by_contra! hkb_le
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : kb + 2 ≤ L + 2)
    have := (Finset.mem_Ico.1 hkb).2; omega
  have hD_disj_kb : D ∩ (dyadicBlock kb : Set ℕ) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun d hd ↦ by
      have hdl : d ≤ L := (Finset.le_sup (f := id)
        ((atMostOneHeavyDyadicCover.finite_of_mem hD).mem_toFinset.2 hd.1)).trans (le_max_right _ _)
      have := Nat.lt_two_pow_self (n := kb + 1)
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : L + 2 ≤ kb + 1)
      have := (Finset.mem_Ico.1 (Finset.mem_coe.1 hd.2)).1; omega
  have hDb_mem : D ∪ {b} ∈ atMostOneHeavyDyadicCover := by
    refine mem_atMostOneHeavyDyadicCover_iff.2 ⟨hDfin_set.union (Set.finite_singleton b),
      hDne.mono Set.subset_union_left, k₀, fun k hk ↦ ?_⟩
    by_cases hkkb : k = kb
    · subst hkkb; rw [Set.union_inter_distrib_right, hD_disj_kb, Set.empty_union,
        Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hkb))]; simp
    · have hb_not : b ∉ (dyadicBlock k : Set ℕ) := fun hbk ↦
        Finset.disjoint_left.1 (disjoint_dyadicBlock hkkb) (Finset.mem_coe.1 hbk) hkb
      rw [Set.union_inter_distrib_right, (Set.disjoint_singleton_left.2 hb_not).inter_eq,
        Set.union_empty]; exact hk₀ k hk
  refine ⟨{Dfin}, {{b}}, by simpa only [sub_zero] using
      coversByWeight_one_singleton ((Set.Finite.toFinset_nonempty _).2 hDne),
    coversByWeight_zero_of_nonempty (by rintro _ rfl; exact ⟨by simpa, by simp⟩)
      (Set.singleton_nonempty {b}),
    fun D' hD' B' hB' ↦ ⟨D ∪ {b}, hDb_mem, ?_⟩⟩
  rw [Set.mem_singleton_iff.1 hD', Set.mem_singleton_iff.1 hB', Finset.coe_union,
    Finset.coe_singleton]
  exact Set.union_subset_union_left _ (Set.Finite.coe_toFinset _).le

private noncomputable def dyadicWitnessSeq (m n : ℕ) : ℝ :=
  if n ∈ dyadicBlock 0 then 1
  else if n ∈ dyadicBlock (m + 1) then (1 / 2 : ℝ) ^ (m + 2) else 0

private noncomputable def dyadicWitness (m : ℕ) : CombFin atMostOneHeavyDyadicCover :=
  ⟨dyadicWitnessSeq m, memCombFin_of_support_subset_finset atMostOneHeavyDyadicCover
    (dyadicBlock 0 ∪ dyadicBlock (m + 1)) fun n hn ↦ by
      rw [Finset.mem_union, not_or] at hn; simp [dyadicWitnessSeq, hn.1, hn.2]⟩

private lemma dyadicWitness_sum_le (m : ℕ) (F : atMostOneHeavyDyadicCover) :
    ∑ n ∈ (atMostOneHeavyDyadicCover.finite_of_mem F.2).toFinset, |dyadicWitness m n| ≤
      2 + (1 / 2 : ℝ) ^ (m + 2) := by
  classical
  let Ffin := (atMostOneHeavyDyadicCover.finite_of_mem F.2).toFinset
  obtain ⟨-, -, k₀, hk₀⟩ := mem_atMostOneHeavyDyadicCover_iff.1 F.2
  have hdisj := disjoint_dyadicBlock (Nat.succ_ne_zero m).symm
  have heq (n : ℕ) : |dyadicWitness m n| = (if n ∈ dyadicBlock 0 then (1 : ℝ) else 0) +
      if n ∈ dyadicBlock (m + 1) then (1 / 2 : ℝ) ^ (m + 2) else 0 := by
    change |dyadicWitnessSeq m n| = _
    rw [abs_of_nonneg (by simp only [dyadicWitnessSeq]; split_ifs <;> positivity)]
    simp only [dyadicWitnessSeq]; by_cases h0 : n ∈ dyadicBlock 0
    · simp [h0, Finset.disjoint_left.1 hdisj h0]
    · by_cases hm : n ∈ dyadicBlock (m + 1) <;> simp [h0, hm]
  have hsplit : ∑ n ∈ Ffin, |dyadicWitness m n| = ((Ffin ∩ dyadicBlock 0).card : ℝ) +
      ((Ffin ∩ dyadicBlock (m + 1)).card : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsplit]
  have hncard (k : ℕ) : (Ffin ∩ dyadicBlock k).card = (F.1 ∩ (dyadicBlock k : Set ℕ)).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, Set.Finite.coe_toFinset]
  by_cases hk0 : k₀ = 0
  · subst hk0
    have hc0 : ((Ffin ∩ dyadicBlock 0).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_dyadicBlock 0)
    have hcm : ((Ffin ∩ dyadicBlock (m + 1)).card : ℝ) ≤ 1 := by
      exact_mod_cast (hncard (m + 1)).trans_le (hk₀ (m + 1) (Nat.succ_ne_zero m))
    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 2) by positivity]
  · have hc0 : ((Ffin ∩ dyadicBlock 0).card : ℝ) ≤ 1 := by
      exact_mod_cast (hncard 0).trans_le (hk₀ 0 (Ne.symm hk0))
    have hsub : ((Ffin ∩ dyadicBlock (m + 1)).card : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq
        (card_dyadicBlock (m + 1))
    have hcm : ((Ffin ∩ dyadicBlock (m + 1)).card : ℝ) * (1 / 2 : ℝ) ^ (m + 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hsub (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 2) by positivity]

private lemma combFinSeminorm_eq_zero_of_forall_mem_zero (ℱ : CoveringFamily)
    (ℬ : CombFinSubfamily ℱ) (z : CombFin ℱ) (hz : ∀ k ∈ ℬ.1.biUnion id, z k = 0) :
    combFinSeminorm ℱ ℬ z = 0 := by
  rw [combFinSeminorm_apply]
  have hsup0 : (ℬ.1.sup fun F ↦ ∑ k ∈ F, ‖z k‖₊) = 0 := le_antisymm (Finset.sup_le fun F hF ↦
    le_of_eq (Finset.sum_eq_zero fun k hkF ↦ by
      rw [hz k (Finset.mem_biUnion.2 ⟨F, hF, hkF⟩), nnNorm_zero])) zero_le
  simp [hsup0]

private lemma not_isEquinormed_sub_of_disjoint_spikes {ℱ : CoveringFamily} {A : Set (CombFin ℱ)}
    {η : ℝ} (hη : 0 < η) (hdisj_spike : ∀ ℬ : CombFinSubfamily ℱ, ∃ z ∈ A - A,
      (∀ k ∈ ℬ.1.biUnion id, z k = 0) ∧ η ≤ ‖z‖) :
    ¬ Seminorm.IsEquinormed (combFinSeminorm ℱ) (A - A) := by
  rw [Seminorm.isEquinormed_def]; intro hAA; obtain ⟨ℬ, hℬ⟩ := hAA (η / 2) (half_pos hη)
  obtain ⟨z, hz, hz0, hnorm⟩ := hdisj_spike ℬ
  have := hℬ z hz; rw [combFinSeminorm_eq_zero_of_forall_mem_zero ℱ ℬ z hz0, add_zero] at this
  linarith

/-- Sharpness counterexample at `c = 0`: there exists a nonempty bounded equinormed set
`A ⊆ CombFin atMostOneHeavyDyadicCover` whose difference set `A - A` is not equinormed, even though
`atMostOneHeavyDyadicCover` belongs to the `(0, 0)`-class of directedness. -/
theorem not_isEquinormed_sub_atMostOneHeavyDyadicCover :
    ∃ A : Set (CombFin atMostOneHeavyDyadicCover), A.Nonempty ∧ Bornology.IsBounded A ∧
      Seminorm.IsEquinormed (combFinSeminorm atMostOneHeavyDyadicCover) A ∧
      ¬ Seminorm.IsEquinormed (combFinSeminorm atMostOneHeavyDyadicCover) (A - A) := by
  classical
  have hnorm_le : ∀ m, ‖dyadicWitness m‖ ≤ 2 + (1 / 2 : ℝ) ^ (m + 2) := fun m ↦
    norm_le_of_forall_finset_sum_le atMostOneHeavyDyadicCover (by positivity)
      (dyadicWitness_sum_le m)
  refine ⟨Set.range dyadicWitness, ⟨dyadicWitness 0, 0, rfl⟩,
    (Metric.isBounded_iff_subset_closedBall _).2 ⟨3, by
      rintro _ ⟨m, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hnorm_le m, show (1 / 2 : ℝ) ^ (m + 2) ≤ 1 from
        pow_le_one₀ (by positivity) (by norm_num)]⟩, ?_, ?_⟩
  · rw [Seminorm.isEquinormed_def]; intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 2)).eventually (Iio_mem_nhds hε))
    choose R hR_mem hR_lt using fun m : ℕ ↦
      exists_finset_mem_norm_sub_lt atMostOneHeavyDyadicCover (dyadicWitness m) hε
    let ℬ : CombFinSubfamily atMostOneHeavyDyadicCover :=
      ⟨insert (dyadicBlock 0) ((Finset.range M).image R), fun G hG ↦
        (Finset.mem_insert.1 hG).elim (fun h ↦ h ▸ dyadicBlock_mem_atMostOneHeavyDyadicCover 0)
          fun h ↦ let ⟨m, _, hm⟩ := Finset.mem_image.1 h; hm ▸ hR_mem m⟩
    refine ⟨ℬ, ?_⟩; rintro _ ⟨m, rfl⟩
    by_cases hm : m < M
    · linarith [hR_lt m, le_combFinSeminorm_of_mem atMostOneHeavyDyadicCover ℬ
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem R (Finset.mem_range.2 hm)))
        (dyadicWitness m)]
    · have hsum0 : ∑ n ∈ dyadicBlock 0, |dyadicWitness m n| = 2 := by
        rw [Finset.sum_congr rfl fun n hn ↦ by
            change |dyadicWitnessSeq m n| = (1 : ℝ); simp [dyadicWitnessSeq, hn],
          Finset.sum_const, card_dyadicBlock 0]; norm_num
      have hm_lt : (1 / 2 : ℝ) ^ (m + 2) < ε := hM m (Nat.le_of_not_lt hm)
      have := hsum0 ▸ le_combFinSeminorm_of_mem atMostOneHeavyDyadicCover ℬ
        (Finset.mem_insert_self _ _) (dyadicWitness m)
      linarith [hnorm_le m]
  · refine not_isEquinormed_sub_of_disjoint_spikes zero_lt_one fun ℬ ↦ ?_
    let M : ℕ := (ℬ.1.biUnion id).sup id
    refine ⟨dyadicWitness M - dyadicWitness (M + 1), Set.sub_mem_sub ⟨M, rfl⟩ ⟨M + 1, rfl⟩,
      fun n hnU ↦ ?_, ?_⟩
    · have hltM : M < 2 ^ M := Nat.lt_two_pow_self
      have : n ≤ M := Finset.le_sup (f := id) hnU
      have : 2 ^ (M + 1 + 1) = 4 * 2 ^ M := by ring
      have : 2 ^ (M + 2 + 1) = 8 * 2 ^ M := by ring
      have hn1 : n ∉ dyadicBlock (M + 1) := fun h ↦ by simp [dyadicBlock] at h; omega
      have hn2 : n ∉ dyadicBlock (M + 2) := fun h ↦ by simp [dyadicBlock] at h; omega
      change dyadicWitnessSeq M n - dyadicWitnessSeq (M + 1) n = 0
      by_cases hn0 : n ∈ dyadicBlock 0 <;> simp [dyadicWitnessSeq, hn0, hn1, hn2]
    · have hsum1 : ∑ n ∈ dyadicBlock (M + 1), |(dyadicWitness M - dyadicWitness (M + 1)) n| = 1 :=
        by
          have hc : ∑ n ∈ dyadicBlock (M + 1), |(dyadicWitness M - dyadicWitness (M + 1)) n| =
              ∑ _n ∈ dyadicBlock (M + 1), (1 / 2 : ℝ) ^ (M + 2) := Finset.sum_congr rfl fun n hn ↦
            by
              have hn0 := Finset.disjoint_left.1 (disjoint_dyadicBlock (Nat.succ_ne_zero M)) hn
              have hn2 :=
                Finset.disjoint_left.1 (disjoint_dyadicBlock (by omega : M + 1 ≠ M + 2)) hn
              change |dyadicWitnessSeq M n - dyadicWitnessSeq (M + 1) n| = _
              simp only [dyadicWitnessSeq, hn0, hn, hn2, ↓reduceIte, sub_zero]
              exact abs_of_nonneg (by positivity)
          rw [hc, Finset.sum_const, card_dyadicBlock (M + 1), nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, ← mul_pow]; norm_num
      exact hsum1 ▸ finset_sum_abs_le_norm atMostOneHeavyDyadicCover
        (dyadicBlock_mem_atMostOneHeavyDyadicCover (M + 1))
        (dyadicWitness M - dyadicWitness (M + 1))

/-! #### Failure of `(lam, 0)`-directedness refutes `A - A` equinormedness -/

private lemma exists_weight_of_not_coversByWeight {Dfin : Finset ℕ} (hDfin : Dfin.Nonempty)
    {ℰ₀ : Finset (Finset ℕ)} (hsub : ∀ F' ∈ ℰ₀, F' ⊆ Dfin ∧ F'.Nonempty) {lam' : ℝ}
    (hnot : ¬ CoversByWeight (1 - lam') Dfin (ℰ₀ : Set (Finset ℕ))) :
    ∃ y : ℕ → ℝ, (∀ n, 0 ≤ y n) ∧ (∀ n, n ∉ Dfin → y n = 0) ∧
      ∑ n ∈ Dfin, y n = 1 ∧ ∀ F' ∈ ℰ₀, ∑ n ∈ F', y n ≤ 1 - lam' := by
  classical
  by_cases hℰ₀_ne : ℰ₀.Nonempty
  · have hnot_wt : ¬ ∀ w : ℕ → ℝ, ∃ F' ∈ (ℰ₀ : Set (Finset ℕ)),
        (1 - lam') * (∑ i ∈ Dfin, |w i|) ≤ ∑ i ∈ F', |w i| :=
      fun h ↦ hnot (coversByWeight_iff.2 ⟨fun F' hF' ↦ hsub F' (Finset.mem_coe.1 hF'), h⟩)
    push Not at hnot_wt; obtain ⟨w, hw⟩ := hnot_wt; obtain ⟨F₀, hF₀⟩ := hℰ₀_ne
    let W : ℝ := ∑ i ∈ Dfin, |w i|
    have hW_pos : 0 < W := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).lt_of_ne' fun hW0 ↦ by
      have hlt := hw F₀ (Finset.mem_coe.2 hF₀)
      have : 0 ≤ ∑ i ∈ F₀, |w i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [show ∑ i ∈ Dfin, |w i| = 0 from hW0, mul_zero] at hlt; linarith
    refine ⟨fun n ↦ if n ∈ Dfin then |w n| / W else 0,
      fun n ↦ by dsimp only; split_ifs <;> positivity, fun n hn ↦ by simp [hn],
      by rw [Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn, ← Finset.sum_div, div_self hW_pos.ne'],
      fun F' hF' ↦ by
        rw [Finset.sum_congr rfl fun n hn ↦ ite_eq_left ((hsub F' hF').1 hn), ← Finset.sum_div,
          div_le_iff₀ hW_pos]
        exact (hw F' (Finset.mem_coe.2 hF')).le⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hℰ₀_ne; obtain ⟨d₀, hd₀⟩ := hDfin
    exact ⟨fun n ↦ if n = d₀ then 1 else 0, fun n ↦ by dsimp only; split_ifs <;> positivity,
      fun n hn ↦ by simp [show n ≠ d₀ from fun h ↦ hn (h ▸ hd₀)], by simp [hd₀],
      fun F' hF' ↦ (Finset.notMem_empty _ (hℰ₀_ne ▸ hF')).elim⟩

/-- If `ℱ` does not belong to the `(lam, 0)`-class of directedness for some `0 < lam`, then there
exists a nonempty bounded equinormed subset `A ⊆ CombFin ℱ` whose difference set `A - A` is not
equinormed. -/
theorem exists_equinormed_not_isEquinormed_sub_of_not_inDirectednessClass
    {ℱ : CoveringFamily} {lam : ℝ} (hlam : 0 < lam) (hnot : ¬ InDirectednessClass lam 0 ℱ) :
    ∃ A : Set (CombFin ℱ), A.Nonempty ∧ Bornology.IsBounded A ∧
      Seminorm.IsEquinormed (combFinSeminorm ℱ) A ∧
      ¬ Seminorm.IsEquinormed (combFinSeminorm ℱ) (A - A) := by
  classical
  let lam' : ℝ := min lam (1 / 2)
  have hlam'_pos : 0 < lam' := lt_min hlam (by norm_num)
  have hnot' : ¬ InDirectednessClass lam' 0 ℱ := fun h ↦ hnot (h.mono (min_le_left _ _) le_rfl)
  rw [inDirectednessClass_def] at hnot'; push Not at hnot'; obtain ⟨D, hD, hDne, hbad⟩ := hnot'
  let Dfin := (ℱ.finite_of_mem hD).toFinset
  have hDfin_ne : Dfin.Nonempty := (Set.Finite.toFinset_nonempty _).2 hDne
  choose B hBN hBN_bad using hbad
  choose b hb_mem using fun N : ℕ ↦ (mem_tailFamily_iff.1 (hBN N)).1
  have hb_ge : ∀ N : ℕ, N + 1 ≤ b N := fun N ↦ ge_of_mem_tailFamily (hBN N) (hb_mem N)
  let Efin (N : ℕ) : Finset (Finset ℕ) := Dfin.powerset.filter fun F' ↦
    F'.Nonempty ∧ ∃ C ∈ ℱ, ((F' ∪ {b N} : Finset ℕ) : Set ℕ) ⊆ C
  obtain ⟨E₀_sub, hS_inf⟩ := Finite.exists_infinite_fiber
    (fun N : ℕ ↦ (⟨Efin N, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩ :
      ↥(Dfin.powerset.powerset)))
  let ℰ₀ : Finset (Finset ℕ) := E₀_sub.1
  have hS_inf' : {N : ℕ | Efin N = ℰ₀}.Infinite := by
    rw [← Set.infinite_coe_iff]
    simpa only [Set.preimage, Set.mem_singleton_iff, Subtype.ext_iff] using hS_inf
  obtain ⟨N₀, hN₀_eq⟩ := hS_inf'.nonempty
  have hℰ₀_sub : ∀ F' ∈ ℰ₀, F' ⊆ Dfin ∧ F'.Nonempty := fun F' hF' ↦ by
    obtain ⟨hpow, hne, -⟩ := Finset.mem_filter.1 (hN₀_eq ▸ hF')
    exact ⟨Finset.mem_powerset.1 hpow, hne⟩
  have hℰ₀_not_cov : ¬ CoversByWeight (1 - lam') Dfin (ℰ₀ : Set (Finset ℕ)) := fun hcov ↦ by
    obtain ⟨D', hD'mem, B', hB'mem, hnoC⟩ := hBN_bad N₀ (ℰ₀ : Set (Finset ℕ)) {{b N₀}} hcov
      (coversByWeight_zero_of_nonempty (by rintro _ rfl; exact ⟨by simpa using hb_mem N₀,
        Finset.singleton_nonempty _⟩) (Set.singleton_nonempty _))
    rw [Set.mem_singleton_iff.1 hB'mem] at hnoC
    obtain ⟨-, -, C, hC, hCsub⟩ := Finset.mem_filter.1 (hN₀_eq.symm ▸ Finset.mem_coe.1 hD'mem)
    exact hnoC C hC hCsub
  obtain ⟨y, hy_nn, hy_supp, hy_sum, hy_cap⟩ :=
    exists_weight_of_not_coversByWeight hDfin_ne hℰ₀_sub hℰ₀_not_cov
  let T : Set ℕ := {N : ℕ | Efin N = ℰ₀} \ Set.Iio (Dfin.sup id)
  have hT_inf : T.Infinite := hS_inf'.sdiff (Set.finite_Iio _)
  let xSeq (N n : ℕ) : ℝ := y n + if n = b N then lam' else 0
  let u (N : ℕ) : CombFin ℱ := ⟨xSeq N, memCombFin_of_support_subset_finset ℱ (insert (b N) Dfin)
    fun n hn ↦ by rw [Finset.mem_insert, not_or] at hn; simp [xSeq, hy_supp n hn.2, hn.1]⟩
  let ℬ_D : CombFinSubfamily ℱ :=
    ⟨{Dfin}, fun G hG ↦ Finset.mem_singleton.1 hG ▸ (ℱ.finite_of_mem hD).coe_toFinset.symm ▸ hD⟩
  have hu_norm : ∀ N ∈ T, ‖u N‖ = 1 ∧ combFinSeminorm ℱ ℬ_D (u N) = 1 := fun N hNT ↦ by
    have hN_sup : Dfin.sup id ≤ N := not_lt.1 hNT.2
    have hb_not_Dfin : b N ∉ Dfin := fun hbD ↦ by
      have h1 : b N ≤ Dfin.sup id := Finset.le_sup (f := id) hbD
      have h2 : N + 1 ≤ b N := hb_ge N
      omega
    have hsum_Dfin : ∑ n ∈ Dfin, |u N n| = 1 := (Finset.sum_congr rfl fun n hn ↦ by
      change |xSeq N n| = y n
      simp [xSeq, show n ≠ b N from fun h ↦ hb_not_Dfin (h ▸ hn), abs_of_nonneg (hy_nn n)]).trans
      hy_sum
    have hsemi_le : 1 ≤ combFinSeminorm ℱ ℬ_D (u N) :=
      hsum_Dfin ▸ le_combFinSeminorm_of_mem ℱ ℬ_D (Finset.mem_singleton_self Dfin) (u N)
    have hnorm_le : ‖u N‖ ≤ 1 := norm_le_of_forall_finset_sum_le ℱ zero_le_one fun C ↦ by
      let Cfin := (ℱ.finite_of_mem C.2).toFinset
      have hc : ∑ n ∈ Cfin, |u N n| = ∑ n ∈ Cfin, (y n + if n = b N then lam' else 0) :=
        Finset.sum_congr rfl fun n _ ↦ by
          change |xSeq N n| = _; dsimp only [xSeq]
          exact abs_of_nonneg (by have := hy_nn n; split_ifs <;> linarith)
      rw [hc, Finset.sum_add_distrib, ← (Finset.sum_subset Finset.inter_subset_left fun n hnC hni ↦
        hy_supp n fun hnD ↦ hni (Finset.mem_inter.2 ⟨hnC, hnD⟩))]
      by_cases hbC : b N ∈ Cfin
      · rw [show (∑ n ∈ Cfin, if n = b N then lam' else 0) = lam' by simp [hbC]]
        by_cases hF'ne : (Cfin ∩ Dfin).Nonempty
        · have hF'_in : Cfin ∩ Dfin ∈ ℰ₀ := hNT.1 ▸ Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 Finset.inter_subset_right, hF'ne, C.1, C.2, fun k hk ↦
              (Finset.mem_union.1 (Finset.mem_coe.1 hk)).elim
                (fun hkF ↦ (ℱ.finite_of_mem C.2).mem_toFinset.1 (Finset.mem_inter.1 hkF).1)
                fun hkb ↦ Finset.mem_singleton.1 hkb ▸ (ℱ.finite_of_mem C.2).mem_toFinset.1 hbC⟩
          linarith [hy_cap (Cfin ∩ Dfin) hF'_in]
        · rw [Finset.not_nonempty_iff_eq_empty.1 hF'ne, Finset.sum_empty]
          linarith [min_le_right lam (1 / 2)]
      · have hsec : (∑ n ∈ Cfin, if n = b N then lam' else 0) = 0 :=
          Finset.sum_eq_zero fun n hnC ↦ by simp [show n ≠ b N from fun h ↦ hbC (h ▸ hnC)]
        have hfir : ∑ n ∈ Cfin ∩ Dfin, y n ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.inter_subset_right fun _ _ _ ↦ hy_nn _).trans_eq hy_sum
        linarith
    have hsn := combFinSeminorm_le_norm ℱ ℬ_D (u N)
    exact ⟨le_antisymm hnorm_le (hsemi_le.trans hsn), le_antisymm (hsn.trans hnorm_le) hsemi_le⟩
  refine ⟨u '' T, hT_inf.nonempty.image u,
    (Metric.isBounded_iff_subset_closedBall _).2 ⟨1, fun _ ⟨N, hNT, hNeq⟩ ↦ by
      rw [← hNeq, Metric.mem_closedBall, dist_zero_right, (hu_norm N hNT).1]⟩,
    by rw [Seminorm.isEquinormed_def]; refine fun ε hε ↦ ⟨ℬ_D, ?_⟩
       rintro _ ⟨N, hNT, rfl⟩; rw [(hu_norm N hNT).1, (hu_norm N hNT).2]; linarith,
    not_isEquinormed_sub_of_disjoint_spikes hlam'_pos fun ℬ ↦ ?_⟩
  let M : ℕ := (ℬ.1.biUnion id).sup id
  obtain ⟨N₁, hN₁T, hN₁_gt⟩ := (hT_inf.sdiff (Set.finite_Iic M)).nonempty
  obtain ⟨N₂, hN₂T, hN₂_gt⟩ := (hT_inf.sdiff (Set.finite_Iic (b N₁))).nonempty
  have hb₁_gt_M : M < b N₁ := by
    have h1 : M < N₁ := by simpa using hN₁_gt
    have h2 : N₁ + 1 ≤ b N₁ := hb_ge N₁
    omega
  have hb₁_lt_b₂ : b N₁ < b N₂ := by
    have h1 : b N₁ < N₂ := by simpa using hN₂_gt
    have h2 : N₂ + 1 ≤ b N₂ := hb_ge N₂
    omega
  refine ⟨u N₁ - u N₂, Set.sub_mem_sub ⟨N₁, hN₁T, rfl⟩ ⟨N₂, hN₂T, rfl⟩, fun k hkU ↦ ?_, ?_⟩
  · have hk_le : k ≤ M := Finset.le_sup (f := id) hkU
    change xSeq N₁ k - xSeq N₂ k = 0
    simp [xSeq, show k ≠ b N₁ by omega, show k ≠ b N₂ by omega]
  · have hcoord := CombFin.coord_norm_le_norm (u N₁ - u N₂) (b N₁)
    have hval : (u N₁ - u N₂) (b N₁) = lam' := by
      change xSeq N₁ (b N₁) - xSeq N₂ (b N₁) = lam'; simp [xSeq, hb₁_lt_b₂.ne]
    rwa [hval, Real.norm_of_nonneg hlam'_pos.le] at hcoord

end DifferenceEquinormedness

end Papers.arxiv_2610_09810
