module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27059.CaseTwoBlocks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Case `s₁ ≥ 2` for Coprime Difference Sets

This module completes the formalization of Section 3.2 (Case 2: `s₁ ≥ 2`) of `arXiv:2607.27059v1`:
for any finite set `S : Finset ℕ` with `2 ≤ S.card`, `∀ s ∈ S, 2 ≤ s`, and `S.gcd id = 1`, there
exists an infinite, not eventually periodic (INEP) `S`-difference set `W ⊆ ℕ` admitting a minimal
additive complement `C ⊆ ℤ`.

Building on the inductive parameters, block constructions, FACT II, and stage bounds in
`Papers.arxiv_2607_27059.CaseTwoParams` and `Papers.arxiv_2607_27059.CaseTwoBlocks`, we form
`W = ⋃ₙ Wₙ ⊆ ℕ` and `C = ⋃ₙ {cₙ^{(1)}, …, cₙ^{(s₁)}} ⊆ ℤ`, verify that `W` realizes every
element of `S` infinitely often as a consecutive gap and contains arbitrarily long arithmetic
progressions of step `s₁` (yielding aperiodicity), prove `C + W = ℤ` across negative, initial, and
positive stage intervals, and establish minimality of `C` via the explicit witness targets
`gₙ^{(δ)} = dₙ - λ sⱼ + r'`.

## Main declarations

- `exists_isInepDiffSet_and_hasMinimalAddComplement_of_gcd_eq_one_of_forall_ge_two` (in
  `Papers.arxiv_2607_27059`): existence of an INEP `S`-difference set `W : Set ℕ` with a
  minimal additive complement whenever `2 ≤ S.card`, `∀ s ∈ S, 2 ≤ s`, and `S.gcd id = 1`.

## Source correspondence

Corresponds to Section 3.2 of `arXiv:2607.27059v1` (Case 2: `s₁ ≥ 2` of `\label{thm1}`,
including the INEP `S`-difference set verification, additive complement coverage, and minimal
complement uniqueness Equations `\label{eq2.7}`–`\label{eq2.17}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27059

namespace CaseTwo

open scoped Pointwise

/-! ### 1. Limit `S`-difference set `W` and INEP verification -/

private noncomputable def wIntSet (S : Finset ℕ) : Set ℤ := {x : ℤ | ∃ n, x ∈ WSeq S n}

private lemma mem_WSeq_of_mem_wIntSet_of_lt {S : Finset ℕ} (hS : IsCaseTwo S) {m : ℕ} {z : ℤ}
    (hz : z ∈ wIntSet S) (hlt : z < -2 * cVal S m (sMin S) + (sPick S : ℤ)) :
    z ∈ WSeq S m := by
  obtain ⟨N, hzN⟩ := hz
  suffices ∀ K : ℕ, z ∈ WSeq S K → z ∈ WSeq S m from this N hzN
  intro K
  induction K with
  | zero => intro hz0; exact WSeq_subset_of_le (Nat.zero_le m) hz0
  | succ K ih =>
    intro hzK1
    by_cases hKm : K + 1 ≤ m
    · exact WSeq_subset_of_le hKm hzK1
    · by_cases hzK : z ∈ WSeq S K
      · exact ih hzK
      · exfalso
        have hge := WSeq_end_ext hS K hzK1 hzK
        have hc_le := cVal_last_le_of_le hS (show m ≤ K by omega) le_rfl
        linarith

private lemma WSeq_exists_consecutive_of_mem {S : Finset ℕ} (hS : IsCaseTwo S)
    (s : ℕ) (hs : s ∈ S) (m : ℕ) :
    ∃ hne : (WSeq S m).Nonempty,
      ∃ x ∈ WSeq S (m + 1), ∃ y ∈ WSeq S (m + 1),
        (WSeq S m).max' hne ≤ x ∧ x < y ∧
        (∀ z ∈ WSeq S (m + 1), x < z → y ≤ z) ∧ y - x = (s : ℤ) := by
  have hsj_pos := sPick_pos_z hS
  obtain ⟨hneW, hminW, hmaxW, hdiffW⟩ := WSeq_props hS m
  obtain ⟨hnePref, _, hmaxP, _⟩ := pref_props hS m hminW hmaxW hdiffW
  let Pref := WSeq S m ∪ V1 S m ∪ V2 S m
  let anchor0 : ℤ := -1 - c1Seq S (m + 1) - 1
  have hmaxPref : Pref.max' hnePref = anchor0 := by rw [hmaxP, dSeq_zero]
  let span3 : ℤ := mid3 S m - anchor0
  obtain ⟨hc_pos, hc_sum⟩ := brauerPick_spec hS.1 (posS hS) hS.2.2 (mid3_span_gt_brauer hS m)
  let C3 := apChain anchor0 (brauerPick S span3) (sOrder S (sPick S))
  let T3 := apFinset (mid3 S m) (sMin S : ℤ) 0 (q3Val S m)
  obtain ⟨x, hx, y, hy, hax, hxy, hcon, hdiff⟩ :=
    apChain_exists_consecutive_of_mem_union (sOrder S (sPick S)) hnePref hmaxPref
      (fun t ht ↦ posS hS t ((mem_sOrder_iff (sPick_mem hS)).mp ht))
      (fun t ht ↦ hc_pos t ((mem_sOrder_iff (sPick_mem hS)).mp ht))
      s ((mem_sOrder_iff (sPick_mem hS)).mpr hs)
  obtain ⟨hneC3, hminC3, hmaxC3, _⟩ := apChain_props (S := S) (coeff := brauerPick S span3)
    (sOrder S (sPick S)) anchor0 (List.cons_ne_nil _ _)
    (fun t ht ↦ (mem_sOrder_iff (sPick_mem hS)).mp ht)
    (fun t ht ↦ posS hS t ((mem_sOrder_iff (sPick_mem hS)).mp ht))
    (fun t ht ↦ hc_pos t ((mem_sOrder_iff (sPick_mem hS)).mp ht))
  rw [apChainSpan_sOrder (sPick_mem hS), hc_sum] at hmaxC3
  have hlePrefC3 : Pref.max' hnePref ≤ C3.min' hneC3 := by
    rw [hmaxPref, hminC3]; simp only [sOrder_def, List.head_cons]; omega
  have hnePC : (Pref ∪ C3).Nonempty := hnePref.mono Finset.subset_union_left
  have hmaxPC : (Pref ∪ C3).max' hnePC = mid3 S m := by
    rw [max'_union_of_max'_le_min' hnePref hneC3 hlePrefC3, hmaxC3]
    change anchor0 + (mid3 S m - anchor0) = mid3 S m; ring
  have hneT3 : T3.Nonempty := apFinset_nonempty (Nat.zero_le _)
  have hminT3 : T3.min' hneT3 = mid3 S m := by
    simpa [T3] using min'_apFinset (by positivity) (Nat.zero_le (q3Val S m))
  have hW_eq : WSeq S (m + 1) = (Pref ∪ C3) ∪ T3 := by
    rw [WSeq_succ, V3_eq_union]
    simp only [Pref, C3, T3, span3, anchor0, Finset.union_assoc]
  have hmaxW_le_a0 : (WSeq S m).max' hneW ≤ anchor0 :=
    hmaxPref ▸ Finset.le_max' Pref _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.max'_mem _ hneW)))
  refine ⟨hneW, x, hW_eq ▸ Finset.mem_union_left _ hx, y, hW_eq ▸ Finset.mem_union_left _ hy,
    hmaxW_le_a0.trans hax, hxy, ?_, hdiff⟩
  rw [hW_eq]
  exact consecutive_union_left hnePC hneT3 (by rw [hmaxPC, hminT3]) hy hcon

private noncomputable def wNatSet (S : Finset ℕ) : Set ℕ := {w : ℕ | ∃ n, (w : ℤ) ∈ WSeq S n}

private lemma wNatSet_isInepDiffSet {S : Finset ℕ} (hS : IsCaseTwo S) :
    IsInepDiffSet S (wNatSet S) := by
  have hs₁ := sMin_ge_two hS
  have hsj := sMin_lt_sPick hS
  have hdiff_set : IsDiffSet S (wNatSet S) :=
    isDiffSet_iUnion_of_chain (hneS hS) (WSeq S) (fun n ↦ (WSeq_props hS n).1)
      (fun n x hx ↦ ((stage_bounds hS n).1 x hx).1)
      (fun n ↦ (WSeq_succ_subsets S n).1)
      (fun n x hx y hy hynot ↦ by
        have hx_le := ((stage_bounds hS n).1 x hx).2
        have hy_ge := WSeq_end_ext hS n hy hynot
        omega)
      (fun n ↦ (WSeq_props hS n).2.2.2)
      (fun s hs n ↦ (WSeq_exists_consecutive_of_mem hS s hs n).2)
  refine isInepDiffSet_of_unbounded_ap hdiff_set (s₁ := sMin S) (s₂ := sPick S)
    (by omega) (sPick_mem hS) hsj ?_
  intro L N
  let m := max L N
  obtain ⟨hx_gt, _⟩ := xLenSeq_spec hS m
  have hc_bound := cVal_last_le_zero_sub hS m
  let bInt : ℤ := wBase S m + (sMin S : ℤ)
  have hb_ge_N : (N : ℤ) ≤ bInt := by
    have hmN : (N : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right L N
    dsimp only [bInt]; rw [wBase_def]; nlinarith
  have hb_nn : 0 ≤ bInt := by linarith [Int.natCast_nonneg N]
  refine ⟨bInt.toNat, by omega, fun t htL ↦ ⟨m + 1, ?_⟩⟩
  have hmem_V1 : bInt + (t : ℤ) * (sMin S : ℤ) ∈ V1 S m := by
    rw [V1_eq_union]
    have hmL : L ≤ m := le_max_left L N
    refine Finset.mem_union_right _ (mem_apFinset_iff.mpr ⟨t + 1, by omega, by omega, ?_⟩)
    dsimp only [bInt]; push_cast; ring
  have hcast : ((bInt.toNat + t * sMin S : ℕ) : ℤ) = bInt + (t : ℤ) * (sMin S : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hb_nn]
  rw [hcast]
  exact (WSeq_succ_subsets S m).2.1 hmem_V1

/-! ### 2. Additive complement `C` and minimality via witness targets -/

private noncomputable def cSet (S : Finset ℕ) : Set ℤ :=
  {c : ℤ | ∃ n : ℕ, ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ sMin S ∧ c = cVal S n δ}

private lemma image_natCast_wNatSet {S : Finset ℕ} (hS : IsCaseTwo S) :
    (((↑) : ℕ → ℤ) '' wNatSet S) = wIntSet S := by
  ext x
  simp only [Set.mem_image, wNatSet, wIntSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨w, ⟨n, hw⟩, hwx⟩ ↦ ⟨n, hwx ▸ hw⟩, fun ⟨n, hx⟩ ↦ ?_⟩
  have hnn := ((stage_bounds hS n).1 x hx).1
  exact ⟨x.toNat, ⟨n, by simpa [Int.toNat_of_nonneg hnn] using hx⟩, Int.toNat_of_nonneg hnn⟩

private lemma exists_stage_for_pos {S : Finset ℕ} (hS : IsCaseTwo S) (z : ℤ)
    (hz : -cVal S 0 (sMin S) ≤ z) :
    ∃ m : ℕ, -cVal S m (sMin S) ≤ z ∧ z < -cVal S (m + 1) (sMin S) := by
  let K : ℕ := (z - (-cVal S 0 (sMin S))).toNat + 1
  have hltK : z < -cVal S K (sMin S) := by
    have hcK := cVal_last_le_zero_sub hS K
    have hc0 : cVal S 0 (sMin S) = -(sMin S : ℤ) * (S.brauerPosBound : ℤ) - (sMin S : ℤ) := by
      rw [cVal_def, c1Seq_zero]; ring
    omega
  suffices ∀ M : ℕ, z < -cVal S M (sMin S) →
      ∃ m : ℕ, -cVal S m (sMin S) ≤ z ∧ z < -cVal S (m + 1) (sMin S) from this K hltK
  intro M
  induction M with
  | zero => intro hlt0; omega
  | succ M ih =>
    intro hltM1
    by_cases hgeM : -cVal S M (sMin S) ≤ z
    · exact ⟨M, hgeM, hltM1⟩
    · exact ih (by omega)

private lemma isAddComplement_cSet_wInt {S : Finset ℕ} (hS : IsCaseTwo S) :
    (cSet S).IsAddComplement (wIntSet S) := by
  have hs₁ := sMin_ge_two hS; have hsB := sPick_lt_brauer hS
  rw [PaperLib.MinimalAddComplement.isAddComplement_iff]; intro z
  have hsub_fin : ∀ n : ℕ, ∀ y ∈ WSeq S n + CSeq S n,
      ∃ c ∈ cSet S, ∃ w ∈ wIntSet S, c + w = y := fun n y hy ↦ by
    obtain ⟨w, hw, c, hc, rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨t, _, δ, hδ₁, hδ₂, rfl⟩ := (mem_CSeq_iff S).mp hc
    exact ⟨cVal S t δ, ⟨t, δ, hδ₁, hδ₂, rfl⟩, w, ⟨n, hw⟩, add_comm _ _⟩
  by_cases hz_neg : z < 0
  · let M : ℕ := (-z).toNat + 1
    have hdM1 : maxNegNotMem (WSeq S M + CSeq S M) < z := by
      have hM_bound : ∀ k : ℕ, dSeq S (k + 1) ≤ -(k : ℤ) - (rParam S : ℤ) - 2 := fun k ↦ by
        induction k with
        | zero => rw [dSeq_one_eq hS]; push_cast; nlinarith
        | succ k ih => have := dSeq_sub_le hS (k + 1); have := rParam_pos hS; push_cast; nlinarith
      have hspec := hM_bound M; rw [dSeq_succ] at hspec; omega
    exact hsub_fin M z (mem_of_maxNegNotMem_lt hdM1 hz_neg)
  · by_cases hz_mid : z < -cVal S 0 (sMin S)
    · refine hsub_fin 0 z ?_
      rw [W0_add_C0_eq_Icc hS, Finset.mem_Icc]
      rw [cVal_def, c1Seq_zero] at hz_mid; exact ⟨by nlinarith, by linarith⟩
    · obtain ⟨m, hlo, hhi⟩ := exists_stage_for_pos hS z (by omega)
      obtain ⟨_, _, _, _, hT_sub, hq3_mul⟩ := V3_props hS m
      have htiling := Icc_subset_apFinset_add_cBlock (s₁ := sMin S) (K := q3Val S m)
        (by omega) (mid3 S m) (c1Seq S (m + 1))
      have hz_in : z ∈ Finset.Icc (mid3 S m + c1Seq S (m + 1) - (sMin S : ℤ) + 1)
          (mid3 S m + c1Seq S (m + 1) + (sMin S : ℤ) * (q3Val S m : ℤ)) := by
        rw [Finset.mem_Icc]; refine ⟨?_, ?_⟩
        · rw [mid3_def]; dsimp only
          have : (-2 * cVal S (m + 1) (sMin S) + cVal S m (sMin S) + c1Seq S (m + 1)) %
              (sMin S : ℤ) < (sMin S : ℤ) := Int.emod_lt_of_pos _ (by omega)
          linarith
        · have : cVal S (m + 1) (sMin S) = c1Seq S (m + 1) - (sMin S : ℤ) + 1 :=
            cVal_def S (m + 1) (sMin S)
          linarith [hq3_mul]
      exact hsub_fin (m + 1) z (Finset.add_subset_add
        (hT_sub.trans (WSeq_succ_subsets S m).2.2) (CSeq_succ_subsets S m).2 (htiling hz_in))

private noncomputable def witTarget (S : Finset ℕ) (n δ : ℕ) : ℤ :=
  dSeq S n - (sPick S : ℤ) * (lamVal (rParam S) δ : ℤ) + remShift (rParam S) δ

private lemma witTarget_def (S : Finset ℕ) (n δ : ℕ) :
    witTarget S n δ =
      dSeq S n - (sPick S : ℤ) * (lamVal (rParam S) δ : ℤ) + remShift (rParam S) δ := rfl

private lemma witTarget_eq_sub_ks1 {S : Finset ℕ} (hS : IsCaseTwo S) (n : ℕ) {δ : ℕ}
    (hδ₁ : 1 ≤ δ) : witTarget S n δ =
      dSeq S n - (kParam S : ℤ) * (sMin S : ℤ) * (lamVal (rParam S) δ : ℤ) - ((δ : ℤ) - 1) := by
  have hid := sj_mul_lamVal_sub_remShift (rParam_pos hS) (sPick_eq_div (S := S)) hδ₁
  rw [witTarget_def]; linarith

private lemma mem_WSeq_add_CSeq_lt_A {S : Finset ℕ} (hS : IsCaseTwo S) (p : ℕ) {z : ℤ}
    (hz_lt : z < wBase S p + cVal S (p + 1) (sMin S))
    (hmem : z ∈ WSeq S (p + 1) + CSeq S (p + 1)) :
    let A : ℤ := wBase S p + cVal S (p + 1) (sMin S)
    z ≤ A - (sMin S : ℤ) * (sPick S : ℤ) + (sMin S : ℤ) - 1 ∨
      ∃ kap : ℕ, 1 ≤ kap ∧ kap ≤ sMin S - 1 ∧ A - (sPick S : ℤ) * (kap : ℤ) ≤ z ∧
        z ≤ A - (sPick S : ℤ) * (kap : ℤ) + (sMin S : ℤ) - 1 := by
  have hs₁_z := sMin_ge_two_z hS
  have hsj_gt : (sMin S : ℤ) < (sPick S : ℤ) := by exact_mod_cast sMin_lt_sPick hS
  let A : ℤ := wBase S p + cVal S (p + 1) (sMin S)
  have hA_le_cp : A ≤ cVal S p (sMin S) := by
    have hc_le := (c1Seq_succ_props hS p).2.1
    dsimp only [A]; simp only [wBase_def, cVal_def]; linarith
  obtain ⟨hx_gt, hx_eq⟩ := xLenSeq_spec hS p
  have hx_ge1 : (1 : ℤ) ≤ (xLenSeq S p : ℤ) := by omega
  obtain ⟨hbW, _, hb2, hb3, hle2, _⟩ := stage_bounds hS p
  obtain ⟨w, hw, c, hc, hsum⟩ := Finset.mem_add.mp hmem
  rw [CSeq_succ, Finset.mem_union] at hc
  rcases hc with hc_old | hc_new
  · obtain ⟨t, htp, ν, _, hν₂, rfl⟩ := (mem_CSeq_iff S).mp hc_old
    have hw_nn := ((stage_bounds hS (p + 1)).1 w hw).1
    have hc_ge := cVal_last_le_of_le hS htp hν₂
    dsimp only [A] at hA_le_cp; linarith
  · rw [cBlock_def, Finset.mem_Icc] at hc_new
    have hc_lo : cVal S (p + 1) (sMin S) ≤ c := hc_new.1
    have hc_hi : c ≤ cVal S (p + 1) (sMin S) + (sMin S : ℤ) - 1 := by
      rw [cVal_def]; linarith [hc_new.2]
    rw [WSeq_succ, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hw
    rcases hw with ((hw_old | hw_v1) | hw_v2) | hw_v3
    · exact Or.inl (by rw [wBase_def]; linarith [(hbW w hw_old).2])
    · rw [V1_eq_union, Finset.mem_union] at hw_v1
      rcases hw_v1 with hw_a | hw_b
      · obtain ⟨θ, _, hθ₂, rfl⟩ := mem_apFinset_iff.mp hw_a
        by_cases hθ_eq : θ = sMin S
        · subst hθ_eq; rw [wBase_def] at hz_lt; linarith
        · refine Or.inr ⟨sMin S - θ, by omega, by omega, ?_, ?_⟩ <;>
            (rw [Nat.cast_sub hθ₂, wBase_def]; linarith)
      · obtain ⟨t, ht₁, _, rfl⟩ := mem_apFinset_iff.mp hw_b
        have : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht₁
        nlinarith
    · have : wBase S p < w := by nlinarith [hx_eq, (hb2 w hw_v2).1]
      linarith
    · have : wBase S p < w := by nlinarith [hx_eq, hle2, (hb3 w hw_v3).1]
      linarith

private lemma dSeq_succ_succ_eq {S : Finset ℕ} (hS : IsCaseTwo S) (p : ℕ) :
    dSeq S (p + 2) = wBase S p + cVal S (p + 1) (sMin S) - (rParam S : ℤ) := by
  have hs₁_z := sMin_ge_two_z hS
  have hsj_gt : (sMin S : ℤ) + 1 ≤ (sPick S : ℤ) := by exact_mod_cast sMin_lt_sPick hS
  let A : ℤ := wBase S p + cVal S (p + 1) (sMin S)
  have hA_lt0 : A - 1 < 0 := by
    have := (c1Seq_succ_props hS p).2.1; have := (c1Seq_lt_cVal_last hS p).2
    dsimp only [A]; simp only [wBase_def, cVal_def]; linarith
  have hmax_eq : maxNegNotMem (WSeq S (p + 1) + CSeq S (p + 1)) = A - 1 := by
    apply le_antisymm
    · by_contra! hgt
      exact maxNegNotMem_notMem (WSeq S (p + 1) + CSeq S (p + 1))
        (mem_WSeq_add_CSeq_of_ge_A hS p (by omega) (maxNegNotMem_lt_zero _))
    · refine le_maxNegNotMem_of_notMem hA_lt0 fun hmem ↦ ?_
      rcases mem_WSeq_add_CSeq_lt_A hS p (by linarith) hmem with hle | ⟨kap, hkap1, _, _, hhi⟩
      · nlinarith
      · have : (1 : ℤ) ≤ (kap : ℤ) := by exact_mod_cast hkap1
        nlinarith
  rw [dSeq_succ S (p + 1), hmax_eq]; dsimp only [A]; ring

private lemma witTarget_notMem_WSeq_add_CSeq {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) {δ : ℕ}
    (hδ₁ : 1 ≤ δ) (hδ₂ : δ ≤ sMin S) : witTarget S (m + 1) δ ∉ WSeq S m + CSeq S m := by
  have hs₁ := sMin_ge_two hS; have hsj_pos := sPick_pos_z hS
  have hlam_le : lamVal (rParam S) δ ≤ sMin S - 1 :=
    (lamVal_le_hVal (rParam_pos hS) hδ₁ hδ₂).trans (hParam_le hS)
  obtain ⟨hu_lo, hu_hi⟩ := sub_remShift_bounds (δ := δ) (rParam_pos hS)
  let lam : ℤ := (lamVal (rParam S) δ : ℤ)
  let u : ℤ := (rParam S : ℤ) - remShift (rParam S) δ
  have hg_eq : witTarget S (m + 1) δ =
      (dSeq S (m + 1) + (rParam S : ℤ)) - (sPick S : ℤ) * lam - u := by
    rw [witTarget_def]; dsimp only [lam, u]; ring
  rcases m with _ | p
  · rw [W0_add_C0_eq_Icc hS, Finset.mem_Icc, hg_eq, dSeq_one_eq hS]
    have : 0 ≤ (sPick S : ℤ) * lam := by positivity
    omega
  · intro hmem
    let A : ℤ := wBase S p + cVal S (p + 1) (sMin S)
    have hd_eq : dSeq S (p + 2) + (rParam S : ℤ) = A := by rw [dSeq_succ_succ_eq hS p]; ring
    rw [hd_eq] at hg_eq
    have hsj_gt_rs1 : (rParam S : ℤ) + (sMin S : ℤ) - 1 < (sPick S : ℤ) := by
      have := Nat.le_mul_of_pos_left (sMin S) (kParam_pos hS)
      have := sPick_eq_div (S := S); omega
    have hlam_le_z : lam ≤ (sMin S : ℤ) - 1 := by dsimp only [lam]; omega
    have hg_lt_A : witTarget S (p + 2) δ < A := by
      have : 0 ≤ (sPick S : ℤ) * lam := by positivity
      linarith
    rcases mem_WSeq_add_CSeq_lt_A hS p hg_lt_A hmem with hle | ⟨kap, _, _, hlo, hhi⟩
    · have : A - ((sMin S : ℤ) - 1) * (sPick S : ℤ) - (rParam S : ℤ) ≤
          witTarget S (p + 2) δ := by rw [hg_eq]; nlinarith
      linarith
    · have h1 : (sPick S : ℤ) * ((kap : ℤ) - lam) ≤ u + (sMin S : ℤ) - 1 := by linarith
      have h2 : u ≤ (sPick S : ℤ) * ((kap : ℤ) - lam) := by linarith
      have hpos_diff : 1 ≤ (kap : ℤ) - lam := by by_contra! hle0; nlinarith
      nlinarith

/-- Unified Regime 3 gap-exclusion lemma covering `(iv-c)`, `(iv-d)`, `(iv-f-1)`, `(iv-g-1)`,
`(iv-f-2)`, and `(iv-g-2)`. -/
private lemma notMem_wInt_of_anchor_offset {S : Finset ℕ} (hS : IsCaseTwo S) {n m lam : ℕ}
    {off : ℤ} (hnm : n ≤ m) (hlam : lam ≤ hParam S) (hoff₁ : 1 ≤ off)
    (hoff₂ : off < (sPick S : ℤ)) :
    (dSeq S n - c1Seq S (m + 1) - 1) - (sPick S : ℤ) * (lam : ℤ) + off ∉ wIntSet S := by
  have hsj_pos := sPick_pos_z hS
  have hs1_lt_sB : (sMin S : ℤ) < (S.brauerPosBound : ℤ) := by
    exact_mod_cast (sMin_lt_sPick hS).trans (sPick_lt_brauer hS)
  let anchor (k : ℕ) : ℤ := dSeq S k - c1Seq S (m + 1) - 1
  let z : ℤ := anchor n - (sPick S : ℤ) * (lam : ℤ) + off
  have hlam_le_h : (lam : ℤ) ≤ (hParam S : ℤ) := by exact_mod_cast hlam
  have hz_gt : anchor n - (sPick S : ℤ) * (hParam S : ℤ) < z := by dsimp only [z]; nlinarith
  have hz_lt : z < anchor n + (sPick S : ℤ) := by
    dsimp only [z]; nlinarith [show (0 : ℤ) ≤ (sPick S : ℤ) * (lam : ℤ) by positivity]
  have hnot_tail : z ∉ apFinset (anchor n - (sPick S : ℤ) * (hParam S : ℤ))
      (sPick S : ℤ) 0 (hParam S) := by
    intro hz_in
    obtain ⟨t, _, _, heq⟩ := mem_apFinset_iff.mp hz_in
    dsimp only [z] at heq
    have hmul : (sPick S : ℤ) * ((t : ℤ) + (lam : ℤ) - (hParam S : ℤ)) = off := by linarith
    rcases le_or_gt ((t : ℤ) + (lam : ℤ) - (hParam S : ℤ)) 0 with hle0 | hgt0
    · nlinarith
    · have : 1 ≤ (t : ℤ) + (lam : ℤ) - (hParam S : ℤ) := by omega
      nlinarith
  have hanchor_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → anchor k₂ ≤ anchor k₁ := fun {k₁ k₂} hk ↦ by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · have hanti := dSeq_strictAnti hS hlt
      dsimp only [anchor]; nlinarith [sMin_ge_two hS, rParam_pos hS]
  obtain ⟨hbW, hb1, _, hb3, _, _⟩ := stage_bounds hS m
  intro hz_mem
  have hz_in_m1 : z ∈ WSeq S (m + 1) := by
    refine mem_WSeq_of_mem_wIntSet_of_lt hS hz_mem ?_
    have hn0 := hanchor_mono (Nat.zero_le n); dsimp only [anchor] at hn0 hz_lt; linarith
  have hz_gt_v1 : dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) < z := by
    have hnm_anc := hanchor_mono hnm
    have hgap_m := step2_gap_gt_brauer hS m
    dsimp only [anchor] at hnm_anc hz_gt; linarith
  rw [WSeq_succ, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hz_in_m1
  rcases hz_in_m1 with ((hz_old | hz_v1) | hz_v2) | hz_v3
  · obtain ⟨hne1, hmin1, hmax1, _⟩ := V1_props hS m
    have h1_le := Finset.min'_le_max' _ hne1
    rw [hmin1, hmax1] at h1_le; linarith [(hbW z hz_old).2]
  · linarith [(hb1 z hz_v1).2]
  · obtain ⟨_, _, _, _, hmemV2⟩ := V2_props hS m
    rcases (hmemV2 z).mp hz_v2 with hz0 | ⟨k, _, hzk⟩
    · by_cases hne_nm : n = m
      · subst hne_nm
        rcases (buildV2Zero_props hS n).2.2.2.2 z hz0 with hle | hz_tail
        · dsimp only [anchor] at hz_gt; linarith
        · exact hnot_tail hz_tail
      · obtain ⟨hne0, _, hmax0, _, _⟩ := buildV2Zero_props hS m
        have hle := hmax0 ▸ Finset.le_max' _ z hz0
        have hstep_gap := step2_gap_gt_brauer hS (m - 1)
        rw [show m - 1 + 1 = m by omega] at hstep_gap
        have hn_anc := hanchor_mono (show n ≤ m - 1 by omega)
        dsimp only [anchor] at hn_anc hz_gt; linarith [Int.natCast_nonneg S.brauerPosBound]
    · by_cases hkn_eq : k = n
      · subst hkn_eq
        rcases (buildStepBlock_props hS m k).2.2.2.2 z hzk with hle | hz_tail
        · dsimp only [anchor] at hz_gt; linarith
        · exact hnot_tail hz_tail
      · rcases Nat.lt_or_gt_of_ne hkn_eq with hkn | hnk
        · obtain ⟨hneB, hminB, _, _, _⟩ := buildStepBlock_props hS m k
          have hge := hminB ▸ Finset.min'_le _ z hzk
          have hk1_anc := hanchor_mono (show k + 1 ≤ n by omega)
          dsimp only [anchor] at hk1_anc hz_lt; linarith
        · obtain ⟨hneB, _, hmaxB, _, _⟩ := buildStepBlock_props hS m k
          have hle := hmaxB ▸ Finset.le_max' _ z hzk
          have hstep_gap := step2_gap_gt_brauer hS n
          have hk_anc := hanchor_mono (show n + 1 ≤ k by omega)
          dsimp only [anchor] at hk_anc hz_gt; linarith [Int.natCast_nonneg S.brauerPosBound]
  · have hn0 := hanchor_mono (Nat.zero_le n)
    dsimp only [anchor] at hn0 hz_lt; linarith [(hb3 z hz_v3).1]

private lemma witTarget_sub_same_stage_notMem {S : Finset ℕ} (hS : IsCaseTwo S) (n : ℕ) {δ ν : ℕ}
    (hδ₁ : 1 ≤ δ) (hδ₂ : δ ≤ sMin S) (hν₁ : 1 ≤ ν) (hν₂ : ν ≤ sMin S) (hne : ν ≠ δ) :
    witTarget S n δ - cVal S n ν ∉ wIntSet S := by
  have hs₁ := sMin_ge_two hS; have hs₁_z := sMin_ge_two_z hS
  have hsj_pos := sPick_pos_z hS; have hsB := sPick_lt_brauer hS
  let lam := lamVal (rParam S) δ
  have hlam_le : lam ≤ sMin S - 1 :=
    (lamVal_le_hVal (rParam_pos hS) hδ₁ hδ₂).trans (hParam_le hS)
  have hklam_lt_sj : kParam S * lam < sPick S := by
    have hmul : kParam S * lam ≤ kParam S * (sMin S - 1) := Nat.mul_le_mul_left _ hlam_le
    have hk := kParam_pos hS; have hr := rParam_pos hS; have hdiv := sPick_eq_div (S := S)
    have hks1 : kParam S * (sMin S - 1) + kParam S = kParam S * sMin S := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith
  have hklam_lt_sB : kParam S * lam < S.brauerPosBound := hklam_lt_sj.trans hsB
  let z := witTarget S n δ - cVal S n ν
  have hz_eq : z = dSeq S n - c1Seq S n - (sMin S : ℤ) * ((kParam S * lam : ℕ) : ℤ) +
      ((ν : ℤ) - (δ : ℤ)) := by
    dsimp only [z]; rw [witTarget_eq_sub_ks1 hS n hδ₁, cVal_def]; push_cast; ring
  have hnot_mul : ∀ q : ℤ, (sMin S : ℤ) * q ≠ (ν : ℤ) - (δ : ℤ) := fun q hmul ↦ by
    rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
    · have : q ≤ -1 := by omega
      nlinarith
    · simp at hmul; omega
    · have : 1 ≤ q := by omega
      nlinarith
  intro hz_mem
  rcases n with _ | m
  · have hz_in_0 : z ∈ WSeq S 0 := mem_WSeq_of_mem_wIntSet_of_lt hS hz_mem (by
      rw [hz_eq, dSeq_zero, c1Seq_zero, cVal_def, c1Seq_zero]
      nlinarith [Int.natCast_nonneg (kParam S * lam)])
    rw [WSeq_zero, mem_apFinset_iff] at hz_in_0
    obtain ⟨t, _, _, ht_eq⟩ := hz_in_0
    rw [hz_eq, dSeq_zero, c1Seq_zero] at ht_eq
    exact hnot_mul ((t : ℤ) - (S.brauerPosBound : ℤ) + ((kParam S * lam : ℕ) : ℤ)) (by linarith)
  · obtain ⟨hx_gt, hx_eq⟩ := xLenSeq_spec hS m
    obtain ⟨hbW, _, hb2, hb3, _, _⟩ := stage_bounds hS m
    let t0 : ℤ := (xLenSeq S m : ℤ) - ((kParam S * lam : ℕ) : ℤ)
    have ht0_ge2 : 2 ≤ t0 := by dsimp only [t0]; omega
    have ht0_le_x : t0 ≤ (xLenSeq S m : ℤ) := by
      dsimp only [t0]; linarith [Int.natCast_nonneg (kParam S * lam)]
    have hz_eq' : z = wBase S m + (sMin S : ℤ) * t0 + ((ν : ℤ) - (δ : ℤ)) := by
      rw [hz_eq]; dsimp only [t0]; linarith
    have hz_gt_base : wBase S m < z := by rw [hz_eq']; nlinarith
    have hz_lt_v2 : z < dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) := by
      rw [hz_eq', ← hx_eq]; nlinarith
    have hz_in_m1 : z ∈ WSeq S (m + 1) := mem_WSeq_of_mem_wIntSet_of_lt hS hz_mem (by linarith)
    rw [WSeq_succ, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hz_in_m1
    rcases hz_in_m1 with ((hz_old | hz_v1) | hz_v2) | hz_v3
    · rw [wBase_def] at hz_gt_base; nlinarith [(hbW z hz_old).2]
    · rw [V1_eq_union, Finset.mem_union] at hz_v1
      rcases hz_v1 with hz_a | hz_b
      · obtain ⟨θ, _, hθ₂, hθ_eq⟩ := mem_apFinset_iff.mp hz_a
        have : (θ : ℤ) ≤ (sMin S : ℤ) := by exact_mod_cast hθ₂
        rw [wBase_def] at hz_gt_base; nlinarith
      · obtain ⟨t, _, _, ht_eq⟩ := mem_apFinset_iff.mp hz_b
        rw [hz_eq'] at ht_eq; exact hnot_mul ((t : ℤ) - t0) (by linarith)
    · linarith [(hb2 z hz_v2).1]
    · linarith [(hb3 z hz_v3).1]

private lemma isMinimalAddComplement_cSet_wInt {S : Finset ℕ} (hS : IsCaseTwo S) :
    (cSet S).IsMinimalAddComplement (wIntSet S) := by
  refine PaperLib.MinimalAddComplement.IsMinimalAddComplement.of_unique_sum
    (isAddComplement_cSet_wInt hS) ?_
  rintro c ⟨n, δ, hδ₁, hδ₂, rfl⟩
  refine ⟨witTarget S n δ, ?_⟩
  rintro c' ⟨t, ν, hν₁, hν₂, rfl⟩ w hw hsum
  have hmem : witTarget S n δ - cVal S t ν ∈ wIntSet S := by
    have heq : witTarget S n δ - cVal S t ν = w := by linarith
    rwa [heq]
  by_cases htn_eq : t = n
  · subst htn_eq
    by_cases hνδ : ν = δ
    · rw [hνδ]
    · exact absurd hmem (witTarget_sub_same_stage_notMem hS t hδ₁ hδ₂ hν₁ hν₂ hνδ)
  · exfalso
    rcases Nat.lt_or_gt_of_ne htn_eq with htn | hnt
    · rcases n with _ | m
      · omega
      · have htm : t ≤ m := Nat.lt_succ_iff.mp htn
        have hg_le_d : witTarget S (m + 1) δ ≤ dSeq S (m + 1) := by
          rw [witTarget_eq_sub_ks1 hS (m + 1) hδ₁]
          have : 0 ≤ (kParam S : ℤ) * (sMin S : ℤ) * (lamVal (rParam S) δ : ℤ) := by positivity
          linarith
        have hd_neg := dSeq_lt_zero hS (m + 1)
        have hc_ge := cVal_last_le_of_le hS htm hν₂
        have hcm_neg : cVal S m (sMin S) < 0 := by
          have h := (c1Seq_lt_cVal_last hS m).2; rw [cVal_def]; linarith [sMin_ge_two hS]
        have hz_in_m : witTarget S (m + 1) δ - cVal S t ν ∈ WSeq S m :=
          mem_WSeq_of_mem_wIntSet_of_lt hS hmem (by linarith [sPick_pos_z hS])
        have hc_in_Cm : cVal S t ν ∈ CSeq S m :=
          (mem_CSeq_iff S).mpr ⟨t, htm, ν, hν₁, hν₂, rfl⟩
        exact witTarget_notMem_WSeq_add_CSeq hS m hδ₁ hδ₂
          (Finset.mem_add.mpr ⟨_, hz_in_m, _, hc_in_Cm, sub_add_cancel _ _⟩)
    · rcases t with _ | m
      · omega
      · have hnm : n ≤ m := Nat.lt_succ_iff.mp hnt
        have hlam_le : lamVal (rParam S) δ ≤ hParam S :=
          lamVal_le_hVal (rParam_pos hS) hδ₁ hδ₂
        obtain ⟨hoff₁, hoff₂⟩ := add_remShift_bounds (δ := δ) (rParam_pos hS) (kParam_pos hS)
          (sPick_eq_div (S := S)) hν₁ hν₂
        have heq : witTarget S n δ - cVal S (m + 1) ν =
            (dSeq S n - c1Seq S (m + 1) - 1) - (sPick S : ℤ) * (lamVal (rParam S) δ : ℤ) +
              ((ν : ℤ) + remShift (rParam S) δ) := by rw [witTarget_def, cVal_def]; ring
        rw [heq] at hmem
        exact notMem_wInt_of_anchor_offset hS hnm hlam_le hoff₁ hoff₂ hmem

end CaseTwo

/-- **Section 3.2 (Case 2: `s₁ ≥ 2`)**: for any finite set `S : Finset ℕ` of at least two integers
all at least `2` with `S.gcd id = 1`, there exists an infinite, not eventually periodic
`S`-difference set `W : Set ℕ` admitting a minimal additive complement in `ℤ`. -/
theorem exists_isInepDiffSet_and_hasMinimalAddComplement_of_gcd_eq_one_of_forall_ge_two
    {S : Finset ℕ} (hcard : 2 ≤ S.card) (hge2 : ∀ s ∈ S, 2 ≤ s) (hgcd : S.gcd id = 1) :
    ∃ W : Set ℕ, IsInepDiffSet S W ∧ HasMinimalAddComplement W := by
  have hS : CaseTwo.IsCaseTwo S := CaseTwo.isCaseTwo_iff.mpr ⟨hcard, hge2, hgcd⟩
  refine ⟨CaseTwo.wNatSet S, CaseTwo.wNatSet_isInepDiffSet hS, ?_⟩
  rw [hasMinimalAddComplement_iff, CaseTwo.image_natCast_wNatSet hS]
  exact ⟨CaseTwo.cSet S, CaseTwo.isMinimalAddComplement_cSet_wInt hS⟩

end Papers.arxiv_2607_27059
