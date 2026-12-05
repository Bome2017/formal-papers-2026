module

/- Source paper attribution (adapted work):
   Adapted from: Shi-Qiang Chen, "On a problem of Nathanson related to minimal asymptotic bases and
   maximal asymptotic nonbases", arXiv:2609.07361 (v1, 2026-09-07),
   https://arxiv.org/abs/2609.07361. Copyright © 2026 Shi-Qiang Chen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic
public import PaperLib.Combinatorics.Additive.AsymptoticBasis.OrderTwo

import Mathlib.Data.Nat.Pairing
import Papers.arxiv_2609_07361.StageTwo

/-!
# Partition of `ℕ` into a Minimal Asymptotic Basis and a Maximal Asymptotic Nonbasis

This module formalizes Section 3 and Theorem 1.1 (`\label{thm1}`) of Shi-Qiang Chen's preprint
*"On a problem of Nathanson related to minimal asymptotic bases and maximal asymptotic nonbases"*
(`arXiv:2609.07361v1`), proving that for every integer `h ≥ 2` there exists a partition
`ℕ = A ⊔ B` such that `A` is a minimal asymptotic basis of order `h` and `B` is a maximal
asymptotic nonbasis of order `h`.

For `h = 2`, the result invokes `Set.exists_partition_isMinAsymptoticBasisOfOrder_two` (the
Erdős–Nathanson theorem of 1976). For `h ≥ 3`, it constructs an increasing tower of finite
partitions `A_k ⊔ B_k = [0, T_k]` using the two-stage extension lemmas in
`Papers.«arxiv-2609.07361».StageOne` and `Papers.«arxiv-2609.07361».StageTwo`, indexing the
minimal-basis exclusion schedule via Cantor unpairing (`Nat.unpair`) and rank selection
(`Finset.orderEmbOfFin`).

## Main declarations

* `Papers.arxiv_2609_07361.exists_partition_isMinAsymptoticBasisOfOrder`: Theorem 1.1 for every
  integer `h ≥ 2`.

## Source correspondence

Corresponds to Section 3 and Theorem 1.1 of `Chen20260907.tex` (`arXiv:2609.07361v1`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_07361

private structure PaperBlock (h : ℕ) where
  T : ℕ
  U : ℕ
  A : Set ℕ
  B : Set ℕ
  hT : 100 * h ^ 2 ≤ T
  hTU : 2 * U = T + 1
  hpart : A ∪ B = Set.Icc 0 T
  hdisj : Disjoint A B
  h0 : 0 ∈ B
  hd : Set.Icc (10 * h) (12 * h) ⊆ B
  h1 : 1 ∈ A
  h2 : 2 ∈ A
  hUT : Set.Icc U T ⊆ B
  hseed : Set.Icc (T + 1) (T + h - 1) ⊆ h • A

private structure PaperStep (h k : ℕ) (blk : PaperBlock h) where
  Q : ℕ
  F : Set ℕ
  S : ℕ
  C' : Set ℕ
  W : ℕ
  E' : Set ℕ
  c : ℕ
  next : PaperBlock h
  hTQ : blk.T < Q
  hQS : Q < S
  hSW : S < W
  hWT : W < next.T
  hcoverA : Set.Icc (blk.T + 1) next.T ⊆ h • next.A
  hcoverB : Set.Icc (blk.T + 1) next.T \ {Q} ⊆ h • next.B
  hQ_not : Q ∉ h • F
  hQ_ins : ∀ a ∈ blk.A, Q ∈ h • insert a F
  hW_not : W ∉ h • (E' \ {c})
  hc_mem : c ∈ C'
  hc_rank : ∀ a ∈ C', ∀ (Fc : Finset ℕ), (∀ x, x ∈ Fc ↔ x ∈ C') →
    (Fc.filter (· < a)).card = (Nat.unpair k).1 → c = a
  hC_fin : ∀ x ∈ C', x ≤ S
  hF_sub : F ⊆ next.B
  hF_inter : next.B ∩ Set.Iic Q = F
  hC_inter : next.A ∩ Set.Iic S = C'
  hE'_inter : next.A ∩ Set.Iic W = E'
  hA_inter : next.A ∩ Set.Iic blk.T = blk.A
  hB_inter : next.B ∩ Set.Iic blk.T = blk.B

private lemma PaperBlock.mem_Icc {h : ℕ} {blk : PaperBlock h} {x : ℕ}
    (hx : x ∈ blk.A ∪ blk.B) : x ≤ blk.T := by
  rw [blk.hpart] at hx
  exact (Set.mem_Icc.mp hx).2

private def baseBlock (h : ℕ) (hh : 3 ≤ h) : PaperBlock h :=
  let W₀ := 100 * h ^ 2
  let R₀ := 2 * W₀ + 2
  let T₁ := 2 * R₀ + 1
  let U₁ := R₀ + 1
  let A₁ : Set ℕ := {1, 2, 3, 4} ∪ Set.Icc (W₀ + 1) R₀
  let B₁ : Set ℕ := {0} ∪ Set.Icc 5 W₀ ∪ Set.Icc (R₀ + 1) T₁
  have hW₀_ge : 900 ≤ W₀ := by
    have hsq : 9 ≤ h ^ 2 := by nlinarith
    dsimp [W₀]; omega
  have h12h : 12 * h < W₀ := by
    have h1 : 100 * (h * h) = W₀ := by dsimp [W₀]; ring
    nlinarith
  { T := T₁
    U := U₁
    A := A₁
    B := B₁
    hT := by dsimp [T₁, R₀, W₀]; omega
    hTU := by dsimp [T₁, U₁]; omega
    hpart := by
      ext x
      simp only [A₁, B₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
      dsimp [T₁, U₁, R₀, W₀] at hW₀_ge ⊢
      omega
    hdisj := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      simp only [A₁, B₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hxA hxB
      dsimp [T₁, R₀, W₀] at hW₀_ge ⊢
      omega
    h0 := Or.inl (Or.inl rfl)
    hd := fun x ⟨hx1, hx2⟩ ↦ Or.inl (Or.inr ⟨by omega, hx2.trans h12h.le⟩)
    h1 := Or.inl (Or.inl rfl)
    h2 := Or.inl (Or.inr (Or.inl rfl))
    hUT := fun _ hx ↦ Or.inr hx
    hseed := by
      have h1A : 1 ∈ A₁ := Or.inl (Or.inl rfl)
      have hIcc : Set.Icc (W₀ + 1) R₀ ⊆ A₁ := fun _ hx ↦ Or.inr hx
      have hcov := Set.Icc_add_mul_subset_nsmul (S := A₁) (p := 1) (u := W₀ + 1) (v := R₀)
        (m := h) (by dsimp [R₀]; omega) h1A hIcc (by dsimp [R₀]; omega) (by omega)
      have hlo : W₀ + 1 + (h - 1) * 1 ≤ T₁ + 1 := by
        dsimp [T₁, R₀]; omega
      have hhi : T₁ + h - 1 ≤ h * R₀ := by
        have hT1_eq : T₁ + h - 1 = 2 * R₀ + h := by dsimp [T₁]; omega
        have h3R : 3 * R₀ ≤ h * R₀ := Nat.mul_le_mul_right R₀ hh
        dsimp [R₀] at h3R ⊢
        omega
      intro z ⟨hz1, hz2⟩
      exact hcov ⟨hz1.trans' hlo, hz2.trans hhi⟩ }

private lemma inter_Iic_of_inter_le {X Y : Set ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : X ∩ Set.Iic n = Y) : X ∩ Set.Iic m = Y ∩ Set.Iic m := by
  rw [← h, Set.inter_assoc, Set.inter_eq_self_of_subset_right (Set.Iic_subset_Iic.mpr hmn)]

private noncomputable def stepBlock (h k : ℕ) (hh : 3 ≤ h) (blk : PaperBlock h)
    (hk : k < stepFourR h blk.T) : PaperStep h k blk := by
  classical
  have hTU_le : 2 * blk.U ≤ blk.T + 1 := blk.hTU.le
  have hQ_gt : blk.T < stepQ h blk.T := stepQ_gt hh blk.hT
  have hR_eq : stepFourR h blk.T = 2 * stepQ h blk.T + 2 := stepFourR_def h blk.T
  have hS_ge : 100 * h ^ 2 ≤ 2 * stepFourR h blk.T := by
    have := blk.hT; omega
  have hSU' : 2 * stepFourR h blk.T + 2 = 2 * (stepFourR h blk.T + 1) := by ring
  have hCD'_part := stepFourX_union_stepFourY hh blk.hT blk.h0 blk.hpart blk.hdisj
  have hCD'_disj := disjoint_stepFourX_stepFourY hh blk.hT blk.h0 blk.hpart blk.hdisj
  have hC'_sub := stepFourX_subset_Icc hh blk.hT blk.h0 blk.hpart blk.hdisj
  have h0D' : 0 ∈ stepFourY h blk.T blk.A blk.B :=
    stepTwoF_subset_stepFourY h blk.T blk.A blk.B (D_subset_stepTwoF h blk.T blk.A blk.B blk.h0)
  have hdD' : Set.Icc (10 * h) (12 * h) ⊆ stepFourY h blk.T blk.A blk.B :=
    blk.hd.trans ((D_subset_stepTwoF h blk.T blk.A blk.B).trans
      (stepTwoF_subset_stepFourY h blk.T blk.A blk.B))
  have h1C' : 1 ∈ stepFourX h blk.T blk.A :=
    stepTwoE_subset_stepFourX h blk.T blk.A (C_subset_stepTwoE h blk.T blk.A blk.h1)
  have hUC' : Set.Icc (stepFourR h blk.T + 1) (2 * stepFourR h blk.T) ⊆ stepFourX h blk.T blk.A :=
    Icc_subset_stepFourX h blk.T blk.A
  let FC : Finset ℕ :=
    (Finset.Icc 0 (2 * stepFourR h blk.T)).filter (· ∈ stepFourX h blk.T blk.A)
  have hFC_mem : ∀ x, x ∈ FC ↔ x ∈ stepFourX h blk.T blk.A := fun x ↦ by
    simp only [FC, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(hC'_sub hx).2, hx⟩⟩
  have hFC_card : k < FC.card := by
    have hsub : Finset.Icc (stepFourR h blk.T + 1) (2 * stepFourR h blk.T) ⊆ FC := fun x hx ↦
      (hFC_mem x).mpr (hUC' (Finset.mem_Icc.mp hx))
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  have hk_unpair : (Nat.unpair k).1 < FC.card := lt_of_le_of_lt (Nat.unpair_left_le k) hFC_card
  let c : ℕ := FC.orderEmbOfFin rfl ⟨(Nat.unpair k).1, hk_unpair⟩
  have hc_mem : c ∈ stepFourX h blk.T blk.A := (hFC_mem c).mp (Finset.orderEmbOfFin_mem FC rfl _)
  have hc_le : c ≤ 2 * stepFourR h blk.T := (hC'_sub hc_mem).2
  let S := 2 * stepFourR h blk.T
  let W := stepQ h S
  let P := stepFiveR h S
  have hS_eq : S = 2 * stepFourR h blk.T := rfl
  have hW_gt : S < W := stepQ_gt hh hS_ge
  have hP_eq : P = 2 * W + 2 := stepFiveR_def h S
  have h2R_gt : W < 2 * P + 1 := by omega
  have hnext_part := stepFiveX_union_stepFiveY hh hS_ge h0D' hCD'_part hCD'_disj hc_mem
  have hnext_disj := disjoint_stepFiveX_stepFiveY hh hS_ge h0D' hCD'_part hCD'_disj hc_mem
  have h1nxt : 1 ∈ stepFiveX h S c (stepFourX h blk.T blk.A) :=
    stepThreeE_subset_stepFiveX h S c _ (C_subset_stepThreeE h S c _ h1C')
  have h2nxt : 2 ∈ stepFiveX h S c (stepFourX h blk.T blk.A) :=
    stepThreeE_subset_stepFiveX h S c _ (C_subset_stepThreeE h S c _
      (stepTwoE_subset_stepFourX h blk.T blk.A (C_subset_stepTwoE h blk.T blk.A blk.h2)))
  have hseed_next : Set.Icc (2 * P + 1 + 1) (2 * P + 1 + h - 1) ⊆
      h • stepFiveX h S c (stepFourX h blk.T blk.A) := by
    have hcov : Set.Icc (2 * P + 2) (2 * P + h) ⊆
        h • stepFiveX h S c (stepFourX h blk.T blk.A) :=
      Icc_add_two_subset_nsmul_stepFiveX (c := c) (C := stepFourX h blk.T blk.A) hh hS_ge h1C'
    intro z ⟨hz1, hz2⟩
    exact hcov ⟨by omega, by omega⟩
  let nxt : PaperBlock h :=
    { T := 2 * P + 1
      U := P + 1
      A := stepFiveX h S c (stepFourX h blk.T blk.A)
      B := stepFiveY h S c (stepFourY h blk.T blk.A blk.B)
      hT := by omega
      hTU := by omega
      hpart := hnext_part
      hdisj := hnext_disj
      h0 := stepThreeF_subset_stepFiveY h S c _ (D_subset_stepThreeF h S c _ h0D')
      hd := hdD'.trans ((D_subset_stepThreeF h S c _).trans (stepThreeF_subset_stepFiveY h S c _))
      h1 := h1nxt
      h2 := h2nxt
      hUT := Icc_subset_stepFiveY h S c _
      hseed := hseed_next }
  have hnxtT : nxt.T = 2 * P + 1 := rfl
  have hE_cov := Icc_subset_nsmul_stepTwoE hh blk.hT hTU_le blk.h0 blk.h1 blk.h2 blk.hpart
    blk.hdisj blk.hUT blk.hseed
  have hF_cov := Icc_subset_nsmul_stepTwoF hh blk.hT hTU_le blk.h0 blk.h1 blk.hpart
    blk.hdisj blk.hUT
  have hXY4 := Icc_subset_nsmul_stepFourX_inter_stepFourY hh blk.hT hTU_le blk.h0 blk.h1
    blk.hpart blk.hdisj blk.hUT
  have hEF3 : Set.Icc (S + 1) W ⊆
      h • stepThreeE h S c (stepFourX h blk.T blk.A) ∩
        h • stepThreeF h S c (stepFourY h blk.T blk.A blk.B) :=
    Icc_subset_nsmul_stepThreeE_inter_stepThreeF hh hS_ge hSU' h0D' h1C'
      hdD' hCD'_part hCD'_disj hUC' hc_mem
  have hXY5 : Set.Icc (W + 1) (2 * P + 1) ⊆
      h • stepFiveX h S c (stepFourX h blk.T blk.A) ∩
        h • stepFiveY h S c (stepFourY h blk.T blk.A blk.B) :=
    Icc_subset_nsmul_stepFiveX_inter_stepFiveY hh hS_ge h0D' h1C' hCD'_part hCD'_disj hc_mem
  have hE'_int : nxt.A ∩ Set.Iic W = stepThreeE h S c (stepFourX h blk.T blk.A) :=
    stepFiveX_inter_Iic hh hS_ge h0D' hCD'_part hCD'_disj hc_mem
  have hC'_int : nxt.A ∩ Set.Iic S = stepFourX h blk.T blk.A := by
    rw [inter_Iic_of_inter_le hW_gt.le hE'_int]
    exact stepThreeE_inter_Iic hh hS_ge h0D' hCD'_part hCD'_disj hc_mem
  have hA_int : nxt.A ∩ Set.Iic blk.T = blk.A := by
    rw [inter_Iic_of_inter_le (by omega) hC'_int]
    exact stepFourX_inter_Iic hh blk.hT blk.h0 blk.hpart blk.hdisj
  have hD'_int : nxt.B ∩ Set.Iic S = stepFourY h blk.T blk.A blk.B :=
    stepFiveY_inter_Iic hh hS_ge hCD'_part
  have hF_int : nxt.B ∩ Set.Iic (stepQ h blk.T) = stepTwoF h blk.T blk.A blk.B := by
    rw [inter_Iic_of_inter_le (by omega) hD'_int]
    exact stepFourY_inter_Iic hh blk.hT blk.h0 blk.hpart blk.hdisj
  have hB_int : nxt.B ∩ Set.Iic blk.T = blk.B := by
    rw [inter_Iic_of_inter_le hQ_gt.le hF_int]
    exact stepTwoF_inter_Iic hh blk.hT blk.h0 blk.hpart blk.hdisj
  refine
    { Q := stepQ h blk.T
      F := stepTwoF h blk.T blk.A blk.B
      S := S
      C' := stepFourX h blk.T blk.A
      W := W
      E' := stepThreeE h S c (stepFourX h blk.T blk.A)
      c := c
      next := nxt
      hTQ := hQ_gt
      hQS := by omega
      hSW := hW_gt
      hWT := by omega
      hcoverA := fun z ⟨hz1, hz2⟩ ↦ by
        by_cases c1 : z ≤ stepQ h blk.T
        · exact Set.nsmul_subset_nsmul_left ((stepTwoE_subset_stepFourX h blk.T blk.A).trans
            ((C_subset_stepThreeE h S c _).trans (stepThreeE_subset_stepFiveX h S c _)))
            (hE_cov ⟨hz1, c1⟩)
        · by_cases c2 : z ≤ S
          · exact Set.nsmul_subset_nsmul_left ((C_subset_stepThreeE h S c _).trans
              (stepThreeE_subset_stepFiveX h S c _)) (hXY4 ⟨by omega, c2⟩).1
          · by_cases c3 : z ≤ W
            · exact Set.nsmul_subset_nsmul_left (stepThreeE_subset_stepFiveX h S c _)
                (hEF3 ⟨by omega, c3⟩).1
            · exact (hXY5 ⟨by omega, hz2⟩).1
      hcoverB := fun z ⟨⟨hz1, hz2⟩, hzQ⟩ ↦ by
        simp only [Set.mem_singleton_iff] at hzQ
        by_cases c1 : z ≤ stepQ h blk.T - 1
        · exact Set.nsmul_subset_nsmul_left ((stepTwoF_subset_stepFourY h blk.T blk.A blk.B).trans
            ((D_subset_stepThreeF h S c _).trans (stepThreeF_subset_stepFiveY h S c _)))
            (hF_cov ⟨hz1, c1⟩)
        · by_cases c2 : z ≤ S
          · exact Set.nsmul_subset_nsmul_left ((D_subset_stepThreeF h S c _).trans
              (stepThreeF_subset_stepFiveY h S c _)) (hXY4 ⟨by omega, c2⟩).2
          · by_cases c3 : z ≤ W
            · exact Set.nsmul_subset_nsmul_left (stepThreeF_subset_stepFiveY h S c _)
                (hEF3 ⟨by omega, c3⟩).2
            · exact (hXY5 ⟨by omega, hz2⟩).2
      hQ_not := stepQ_notMem_nsmul_stepTwoF hh blk.hT blk.h0 blk.hpart blk.hdisj
      hQ_ins := fun a ha ↦ stepQ_mem_nsmul_insert_stepTwoF hh blk.hT blk.h0 blk.hpart blk.hdisj ha
      hW_not := stepQ_notMem_nsmul_stepThreeE_sdiff hh hS_ge h0D' hCD'_part hCD'_disj hc_mem
      hc_mem := hc_mem
      hc_rank := fun a haC' Fc hFc hcard ↦ by
        have hFeq : FC = Fc := Finset.ext fun x ↦ by rw [hFC_mem, hFc]
        have haFC : a ∈ FC := (hFC_mem a).mpr haC'
        have hcard' : (FC.filter (· < a)).card = (Nat.unpair k).1 := by simpa [hFeq] using hcard
        have hpick := FC.orderEmbOfFin_card_filter_lt haFC
        have hfin : (⟨(Nat.unpair k).1, hk_unpair⟩ : Fin FC.card) =
            ⟨(FC.filter (· < a)).card, Finset.card_filter_lt_lt_card haFC⟩ :=
          Fin.ext hcard'.symm
        change FC.orderEmbOfFin rfl ⟨(Nat.unpair k).1, hk_unpair⟩ = a
        rw [hfin, hpick]
      hC_fin := fun _ hx ↦ (hC'_sub hx).2
      hF_sub := (stepTwoF_subset_stepFourY h blk.T blk.A blk.B).trans
        ((D_subset_stepThreeF h S c _).trans (stepThreeF_subset_stepFiveY h S c _))
      hF_inter := hF_int
      hC_inter := hC'_int
      hE'_inter := hE'_int
      hA_inter := hA_int
      hB_inter := hB_int }

private noncomputable def blockSeq (h : ℕ) (hh : 3 ≤ h) :
    (k : ℕ) → { blk : PaperBlock h // 100 * h ^ 2 + k ≤ blk.T }
  | 0 => ⟨baseBlock h hh, by simpa using (baseBlock h hh).hT⟩
  | k + 1 =>
    let prev := blockSeq h hh k
    have hkR : k < stepFourR h prev.1.T := by
      have hQ := stepQ_gt hh prev.1.hT
      have hR := stepFourR_def h prev.1.T
      have hT := prev.2
      omega
    let out := stepBlock h k hh prev.1 hkR
    ⟨out.next, by
      have := out.hTQ; have := out.hQS; have := out.hSW; have := out.hWT; have := prev.2; omega⟩

private lemma blockSeq_T_ge (h k : ℕ) (hh : 3 ≤ h) :
    100 * h ^ 2 + k ≤ (blockSeq h hh k).1.T := (blockSeq h hh k).2

private noncomputable def stepAt {h : ℕ} (hh : 3 ≤ h) (k : ℕ) :
    PaperStep h k (blockSeq h hh k).1 :=
  stepBlock h k hh (blockSeq h hh k).1 (by
    have hQ := stepQ_gt hh (blockSeq h hh k).1.hT
    have hR := stepFourR_def h (blockSeq h hh k).1.T
    have hT := blockSeq_T_ge h k hh
    omega)

private lemma blockSeq_succ_eq {h : ℕ} (hh : 3 ≤ h) (k : ℕ) :
    (blockSeq h hh (k + 1)).1 = (stepAt hh k).next := rfl

private lemma stepAt_T_lt {h : ℕ} (hh : 3 ≤ h) (k : ℕ) :
    (blockSeq h hh k).1.T < (blockSeq h hh (k + 1)).1.T := by
  rw [blockSeq_succ_eq hh k]
  have := (stepAt hh k).hTQ; have := (stepAt hh k).hQS; have := (stepAt hh k).hSW
  have := (stepAt hh k).hWT; omega

private lemma blockSeq_A_mono {h : ℕ} (hh : 3 ≤ h) {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq h hh k).1.A ⊆ (blockSeq h hh m).1.A := by
  induction hkm with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    intro x hx
    have hmem := ih hx
    rw [blockSeq_succ_eq hh m]
    have hx' : x ∈ (stepAt hh m).next.A ∩ Set.Iic (blockSeq h hh m).1.T := by
      rw [(stepAt hh m).hA_inter]
      exact hmem
    exact hx'.1

private lemma blockSeq_B_mono {h : ℕ} (hh : 3 ≤ h) {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq h hh k).1.B ⊆ (blockSeq h hh m).1.B := by
  induction hkm with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    intro x hx
    have hmem := ih hx
    rw [blockSeq_succ_eq hh m]
    have hx' : x ∈ (stepAt hh m).next.B ∩ Set.Iic (blockSeq h hh m).1.T := by
      rw [(stepAt hh m).hB_inter]
      exact hmem
    exact hx'.1

private lemma blockSeq_T_mono {h : ℕ} (hh : 3 ≤ h) {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq h hh k).1.T ≤ (blockSeq h hh m).1.T := by
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (le_of_lt (stepAt_T_lt hh m))

private lemma blockSeq_A_inter {h : ℕ} (hh : 3 ≤ h) {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq h hh m).1.A ∩ Set.Iic (blockSeq h hh k).1.T = (blockSeq h hh k).1.A := by
  induction hkm with
  | refl =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, (blockSeq h hh k).1.mem_Icc (Or.inl hx)⟩⟩
  | @step m hkm ih =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨hxAm1, hxTk⟩
      have hxAm : x ∈ (blockSeq h hh m).1.A := by
        have hxstep : x ∈ (stepAt hh m).next.A ∩ Set.Iic (blockSeq h hh m).1.T :=
          ⟨hxAm1, hxTk.trans (blockSeq_T_mono hh hkm)⟩
        rwa [(stepAt hh m).hA_inter] at hxstep
      exact ih.subset ⟨hxAm, hxTk⟩
    · intro hxAk
      exact ⟨blockSeq_A_mono hh (Nat.le_succ_of_le hkm) hxAk,
        (blockSeq h hh k).1.mem_Icc (Or.inl hxAk)⟩

private lemma blockSeq_B_inter {h : ℕ} (hh : 3 ≤ h) {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq h hh m).1.B ∩ Set.Iic (blockSeq h hh k).1.T = (blockSeq h hh k).1.B := by
  induction hkm with
  | refl =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, (blockSeq h hh k).1.mem_Icc (Or.inr hx)⟩⟩
  | @step m hkm ih =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨hxBm1, hxTk⟩
      have hxBm : x ∈ (blockSeq h hh m).1.B := by
        have hxstep : x ∈ (stepAt hh m).next.B ∩ Set.Iic (blockSeq h hh m).1.T :=
          ⟨hxBm1, hxTk.trans (blockSeq_T_mono hh hkm)⟩
        rwa [(stepAt hh m).hB_inter] at hxstep
      exact ih.subset ⟨hxBm, hxTk⟩
    · intro hxBk
      exact ⟨blockSeq_B_mono hh (Nat.le_succ_of_le hkm) hxBk,
        (blockSeq h hh k).1.mem_Icc (Or.inr hxBk)⟩

private lemma iUnion_A_inter_step {h : ℕ} (hh : 3 ≤ h) (k : ℕ) :
    (⋃ m : ℕ, (blockSeq h hh m).1.A) ∩ Set.Iic (stepAt hh k).next.T = (stepAt hh k).next.A := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iic]
  constructor
  · rintro ⟨⟨m, hm⟩, hxT⟩
    rcases le_or_gt m (k + 1) with hmk | hkm
    · exact blockSeq_A_mono hh hmk hm
    · exact (blockSeq_A_inter hh (le_of_lt hkm)).subset ⟨hm, hxT⟩
  · intro hxA
    exact ⟨⟨k + 1, hxA⟩, (stepAt hh k).next.mem_Icc (Or.inl hxA)⟩

private lemma iUnion_B_inter_step {h : ℕ} (hh : 3 ≤ h) (k : ℕ) :
    (⋃ m : ℕ, (blockSeq h hh m).1.B) ∩ Set.Iic (stepAt hh k).next.T = (stepAt hh k).next.B := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iic]
  constructor
  · rintro ⟨⟨m, hm⟩, hxT⟩
    rcases le_or_gt m (k + 1) with hmk | hkm
    · exact blockSeq_B_mono hh hmk hm
    · exact (blockSeq_B_inter hh (le_of_lt hkm)).subset ⟨hm, hxT⟩
  · intro hxB
    exact ⟨⟨k + 1, hxB⟩, (stepAt hh k).next.mem_Icc (Or.inr hxB)⟩

private lemma find_step_index {h : ℕ} (hh : 3 ≤ h) {n : ℕ}
    (hn : (blockSeq h hh 0).1.T + 1 ≤ n) :
    ∃ k : ℕ, (blockSeq h hh k).1.T + 1 ≤ n ∧ n ≤ (blockSeq h hh (k + 1)).1.T := by
  have hex : ∃ m : ℕ, n ≤ (blockSeq h hh (m + 1)).1.T :=
    ⟨n, by have := blockSeq_T_ge h (n + 1) hh; omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hk : Nat.find hex with
  | zero => exact hn
  | succ j =>
    have hnot := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self j)
    omega

private lemma stepAt_Q_lt {h : ℕ} (hh : 3 ≤ h) {k m : ℕ} (hkm : k < m) :
    (stepAt hh k).Q < (stepAt hh m).Q := by
  have h1 := (stepAt hh k).hQS
  have h2 := (stepAt hh k).hSW
  have h3 := (stepAt hh k).hWT
  have hT_eq : (stepAt hh k).next.T = (blockSeq h hh (k + 1)).1.T := rfl
  have hk1 : k + 1 ≤ m := hkm
  have h4 := blockSeq_T_mono hh hk1
  have h5 := (stepAt hh m).hTQ
  omega

private theorem exists_partition_isMinAsymptoticBasisOfOrder_ge_three {h : ℕ} (hh : 3 ≤ h) :
    ∃ A B : Set ℕ, A ∪ B = Set.univ ∧ Disjoint A B ∧
      A.IsMinAsymptoticBasisOfOrder h ∧ B.IsMaxAsymptoticNonbasisOfOrder h := by
  classical
  let A : Set ℕ := ⋃ k : ℕ, (blockSeq h hh k).1.A
  let B : Set ℕ := ⋃ k : ℕ, (blockSeq h hh k).1.B
  have hAB_part : A ∪ B = Set.univ := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hxI : x ∈ (blockSeq h hh x).1.A ∪ (blockSeq h hh x).1.B := by
      rw [(blockSeq h hh x).1.hpart]
      exact ⟨Nat.zero_le x, le_trans (Nat.le_add_left x (100 * h ^ 2)) (blockSeq_T_ge h x hh)⟩
    rcases hxI with hxA | hxB
    · exact Or.inl ⟨x, hxA⟩
    · exact Or.inr ⟨x, hxB⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨k, hkA⟩ := Set.mem_iUnion.mp hxA
    obtain ⟨m, hmB⟩ := Set.mem_iUnion.mp hxB
    exact Set.disjoint_left.mp (blockSeq h hh (max k m)).1.hdisj
      (blockSeq_A_mono hh (le_max_left k m) hkA) (blockSeq_B_mono hh (le_max_right k m) hmB)
  have hA_basis : A.IsAsymptoticBasisOfOrder h := by
    rw [Set.isAsymptoticBasisOfOrder_iff]
    refine ⟨(blockSeq h hh 0).1.T + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, hk1, hk2⟩ := find_step_index hh hn
    exact Set.nsmul_subset_nsmul_left (s := (stepAt hh k).next.A) (t := A)
      (fun _ hx ↦ Set.mem_iUnion.mpr ⟨k + 1, hx⟩) ((stepAt hh k).hcoverA ⟨hk1, hk2⟩)
  have hQ_not_B : ∀ k, (stepAt hh k).Q ∉ h • B := by
    intro k hmem
    have hle : (stepAt hh k).Q ≤ (stepAt hh k).next.T := by
      have := (stepAt hh k).hQS; have := (stepAt hh k).hSW; have := (stepAt hh k).hWT; omega
    have hmem' := (Set.mem_nsmul_iff_inter_Iic le_rfl B).mp hmem
    have hsub : B ∩ Set.Iic (stepAt hh k).Q = (stepAt hh k).F := by
      rw [inter_Iic_of_inter_le hle (iUnion_B_inter_step hh k), (stepAt hh k).hF_inter]
    rw [hsub] at hmem'
    exact (stepAt hh k).hQ_not hmem'
  have hB_nonbasis : B.IsAsymptoticNonbasisOfOrder h := by
    rw [Set.isAsymptoticNonbasisOfOrder_iff]
    intro N
    refine ⟨(stepAt hh N).Q, ?_, hQ_not_B N⟩
    have := blockSeq_T_ge h N hh; have := (stepAt hh N).hTQ; omega
  have hB_max : B.IsMaxAsymptoticNonbasisOfOrder h := by
    refine ⟨hB_nonbasis, fun b hb ↦ ?_⟩
    have hbA : b ∈ A := by
      have hmem : b ∈ A ∪ B := by rw [hAB_part]; exact Set.mem_univ b
      exact hmem.resolve_right hb
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hbA
    rw [Set.isAsymptoticBasisOfOrder_iff]
    refine ⟨max ((blockSeq h hh 0).1.T + 1) (stepAt hh k₀).Q, fun n hn ↦ ?_⟩
    by_cases hQ : ∃ k, n = (stepAt hh k).Q
    · obtain ⟨k, rfl⟩ := hQ
      have hk_ge : k₀ ≤ k := by
        by_contra hlt
        exact absurd (stepAt_Q_lt hh (Nat.lt_of_not_le hlt))
          (not_lt_of_ge (le_trans (le_max_right _ _) hn))
      have hsub : insert b (stepAt hh k).F ⊆ insert b B :=
        Set.insert_subset_insert fun _ hx ↦ Set.mem_iUnion.mpr ⟨k + 1, (stepAt hh k).hF_sub hx⟩
      exact Set.nsmul_subset_nsmul_left hsub ((stepAt hh k).hQ_ins b (blockSeq_A_mono hh hk_ge hk₀))
    · push Not at hQ
      obtain ⟨k, hk1, hk2⟩ := find_step_index hh (le_trans (le_max_left _ _) hn)
      exact Set.nsmul_subset_nsmul_left (s := (stepAt hh k).next.B) (t := insert b B)
        (fun _ hx ↦ Set.mem_insert_of_mem b (Set.mem_iUnion.mpr ⟨k + 1, hx⟩))
        ((stepAt hh k).hcoverB ⟨⟨hk1, hk2⟩, hQ k⟩)
  have hA_min : A.IsMinAsymptoticBasisOfOrder h := by
    refine ⟨hA_basis, fun a ha ↦ ?_⟩
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp ha
    have hA_inter_S : ∀ k, A ∩ Set.Iic (stepAt hh k).S = (stepAt hh k).C' := fun k ↦ by
      have hST : (stepAt hh k).S ≤ (stepAt hh k).next.T := by
        have := (stepAt hh k).hSW; have := (stepAt hh k).hWT; omega
      rw [inter_Iic_of_inter_le hST (iUnion_A_inter_step hh k), (stepAt hh k).hC_inter]
    have hA_inter_W : ∀ k, A ∩ Set.Iic (stepAt hh k).W = (stepAt hh k).E' := fun k ↦ by
      rw [inter_Iic_of_inter_le (stepAt hh k).hWT.le (iUnion_A_inter_step hh k),
        (stepAt hh k).hE'_inter]
    have ha_C0 : a ∈ (stepAt hh k₀).C' := by
      have ha_le : a ≤ (stepAt hh k₀).S := by
        have := (blockSeq h hh k₀).1.mem_Icc (Or.inl hk₀)
        have := (stepAt hh k₀).hTQ; have := (stepAt hh k₀).hQS; omega
      exact (hA_inter_S k₀).subset ⟨ha, ha_le⟩
    let F₀ : Finset ℕ := (Finset.Icc 0 (stepAt hh k₀).S).filter (· ∈ (stepAt hh k₀).C')
    let i := (F₀.filter (· < a)).card
    rw [Set.isAsymptoticNonbasisOfOrder_iff]
    intro N
    let k := Nat.pair i (max N k₀)
    have hk_ge_N : N ≤ k := le_trans (le_max_left N k₀) (Nat.right_le_pair i (max N k₀))
    have hk_ge_k₀ : k₀ ≤ k := le_trans (le_max_right N k₀) (Nat.right_le_pair i (max N k₀))
    have hW_ge : N ≤ (stepAt hh k).W := by
      have := blockSeq_T_ge h k hh; have := (stepAt hh k).hTQ
      have := (stepAt hh k).hQS; have := (stepAt hh k).hSW; omega
    refine ⟨(stepAt hh k).W, hW_ge, fun hmem ↦ ?_⟩
    rw [Set.mem_nsmul_iff_inter_Iic le_rfl (A \ {a})] at hmem
    have hdiff_inter : (A \ {a}) ∩ Set.Iic (stepAt hh k).W = (stepAt hh k).E' \ {a} := by
      rw [← Set.inter_sdiff_right_comm, hA_inter_W k]
    rw [hdiff_inter] at hmem
    let Fk : Finset ℕ := (Finset.Icc 0 (stepAt hh k).S).filter (· ∈ (stepAt hh k).C')
    have hFk_mem : ∀ x, x ∈ Fk ↔ x ∈ (stepAt hh k).C' := fun x ↦ by
      simp only [Fk, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(stepAt hh k).hC_fin x hx, hx⟩⟩
    have hF₀_mem : ∀ x, x ∈ F₀ ↔ x ∈ (stepAt hh k₀).C' := fun x ↦ by
      simp only [F₀, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(stepAt hh k₀).hC_fin x hx, hx⟩⟩
    have hS_le : (stepAt hh k₀).S ≤ (stepAt hh k).S := by
      rcases eq_or_lt_of_le hk_ge_k₀ with heq | hlt
      · exact le_of_eq (congrArg (fun m ↦ (stepAt hh m).S) heq)
      · have hk₀1 : k₀ + 1 ≤ k := hlt
        have := (stepAt hh k₀).hSW; have := (stepAt hh k₀).hWT; have := blockSeq_T_mono hh hk₀1
        have := (stepAt hh k).hTQ; have := (stepAt hh k).hQS
        have heq : (stepAt hh k₀).next.T = (blockSeq h hh (k₀ + 1)).1.T := rfl
        omega
    have ha_Ck : a ∈ (stepAt hh k).C' :=
      (hA_inter_S k).subset ⟨ha, le_trans ((stepAt hh k₀).hC_fin a ha_C0) hS_le⟩
    have hfilt_eq : Fk.filter (· < a) = F₀.filter (· < a) := by
      ext x
      simp only [Finset.mem_filter, hFk_mem, hF₀_mem]
      constructor
      · rintro ⟨hxCk, hxa⟩
        rw [← hA_inter_S k] at hxCk; rw [← hA_inter_S k₀]
        exact ⟨⟨hxCk.1, (le_of_lt hxa).trans ((stepAt hh k₀).hC_fin a ha_C0)⟩, hxa⟩
      · rintro ⟨hxC0, hxa⟩
        rw [← hA_inter_S k₀] at hxC0; rw [← hA_inter_S k]
        exact ⟨⟨hxC0.1, hxC0.2.trans hS_le⟩, hxa⟩
    have hi_eq : (Fk.filter (· < a)).card = (Nat.unpair k).1 := by
      rw [hfilt_eq]; simp only [k, Nat.unpair_pair, i]
    have hc_eq_a : (stepAt hh k).c = a := (stepAt hh k).hc_rank a ha_Ck Fk hFk_mem hi_eq
    rw [← hc_eq_a] at hmem
    exact (stepAt hh k).hW_not hmem
  exact ⟨A, B, hAB_part, hAB_disj, hA_min, hB_max⟩

/-- **Nathanson's partition problem**: for every integer `h ≥ 2`, there exists a partition
`ℕ = A ⊔ B` such that `A` is a minimal asymptotic basis of order `h` and `B` is a maximal
asymptotic nonbasis of order `h`. -/
theorem exists_partition_isMinAsymptoticBasisOfOrder {h : ℕ} (hh : 2 ≤ h) :
    ∃ A B : Set ℕ, A ∪ B = Set.univ ∧ Disjoint A B ∧
      A.IsMinAsymptoticBasisOfOrder h ∧ B.IsMaxAsymptoticNonbasisOfOrder h := by
  rcases eq_or_lt_of_le hh with rfl | hh3
  · exact Set.exists_partition_isMinAsymptoticBasisOfOrder_two
  · exact exists_partition_isMinAsymptoticBasisOfOrder_ge_three hh3

end Papers.arxiv_2609_07361
