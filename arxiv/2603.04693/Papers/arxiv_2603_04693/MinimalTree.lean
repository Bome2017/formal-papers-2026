module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.MinimalLocal

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Tree Representation of Minimal Locally Regulated Partitions

Formalizes the existence of an $e_j$-pair, labelled full simple trees,
canonical tree partitions, and the tree representation theorem from
Section 3 of Su Gao and Steve Jackson, *On regulated partitions*
(`arXiv:2603.04693v1`).

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 3: `\label{lem:ejpair}` and `\label{thm:minimalrep}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

/-! ### 1. Existence of an $e_j$-Pair in Minimal Partitions -/

section ExistsEjPair

variable {n : ℕ}

private lemma not_disjoint_of_boundaryIncidence_le {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hcov : IsLocallyRegulatedCover R Ps) (hab : IsAbout R x Ps)
    {B₁ B₂ : Box (Fin n)} (hB₁ : B₁ ∈ Ps) (hB₂ : B₂ ∈ Ps)
    (hle : ∀ i : Fin n, boundaryIncidence B₁ x i = boundaryIncidence B₂ x i ∨
      boundaryIncidence B₂ x i = 0) :
    ¬ Disjoint (Box.Ioo B₁) (Box.Ioo B₂) := by
  have hxR := ((isAbout_iff_coords hcov).mp hab).1
  have hsub : Box.Ioo B₁ ⊆ Box.Ioo B₂ := fun y hy ↦ mem_boxIoo_iff.mpr fun i ↦ by
    have hyi := mem_boxIoo_iff.mp hy i
    have h1 := coords_of_boundaryIncidence hcov hab hB₁ i
    have h2 := coords_of_boundaryIncidence hcov hab hB₂ i
    have hxi := mem_boxIoo_iff.mp hxR i
    rcases hle i with heq | h0
    · rcases boundaryIncidence_mem_sign B₁ x i with h | h | h
      · rw [(h1.2.2 h).1, (h1.2.2 h).2] at hyi
        rwa [(h2.2.2 (heq.symm.trans h)).1, (h2.2.2 (heq.symm.trans h)).2]
      · rw [(h1.1 h).1, (h1.1 h).2] at hyi
        rwa [(h2.1 (heq.symm.trans h)).1, (h2.1 (heq.symm.trans h)).2]
      · rw [(h1.2.1 h).1, (h1.2.1 h).2] at hyi
        rwa [(h2.2.1 (heq.symm.trans h)).1, (h2.2.1 (heq.symm.trans h)).2]
    · rw [(h2.2.2 h0).1, (h2.2.2 h0).2]
      rcases boundaryIncidence_mem_sign B₁ x i with h | h | h
      · rwa [(h1.2.2 h).1, (h1.2.2 h).2] at hyi
      · rw [(h1.1 h).1, (h1.1 h).2] at hyi; exact ⟨by linarith, hyi.2⟩
      · rw [(h1.2.1 h).1, (h1.2.1 h).2] at hyi; exact ⟨hyi.1, by linarith⟩
  intro hdisj; obtain ⟨y, hy⟩ := exists_mem_boxIoo B₁
  exact Set.disjoint_left.mp hdisj hy (hsub hy)

private lemma not_ejPair_of_third_nonzero {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps)
    {X Y Z : Box (Fin n)} (hX : X ∈ Ps) (hY : Y ∈ Ps) (hZ : Z ∈ Ps)
    (hZX : Z ≠ X) (hZY : Z ≠ Y) {c : Fin n} (hZc : boundaryIncidence Z x c ≠ 0) :
    ¬ IsEjPair x c X Y := by
  classical
  intro hXY
  have hpart := hmin.isPartition; have hab := hmin.isAbout
  obtain ⟨hpartH, habH, -, hcardH⟩ :=
    isLocallyRegulatedPartition_and_isAbout_mergeEjPair hpart hab hX hY hXY
  obtain ⟨-, hBother⟩ := boundaryVecs_mergeEjPair hpart hab hX hY hXY
  set Ps' : Finset (Box (Fin n)) := insert (mergeEjPairBox X Y) ((Ps.erase X).erase Y)
  have hZ' : Z ∈ Ps' :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hZY, Finset.mem_erase.mpr ⟨hZX, hZ⟩⟩)
  have hBeq : boundaryVecs (Ps' : Set (Box (Fin n))) x =
      boundaryVecs (Ps : Set (Box (Fin n))) x := by
    ext d; by_cases hdc : d = c
    · subst hdc
      simp only [mem_boundaryVecs_iff_of_isAbout hpart.isCover hab,
        mem_boundaryVecs_iff_of_isAbout hpartH.isCover habH]
      exact ⟨fun _ ↦ ⟨Z, hZ, hZc⟩, fun _ ↦ ⟨Z, hZ', hZc⟩⟩
    · exact hBother d hdc
  have hlb := boundaryRank_add_one_le_partitionNum_of_isAbout hpartH habH
  rw [partitionNum_eq_card_of_isAbout hpartH.isCover habH,
    boundaryRank_def, hBeq, ← boundaryRank_def] at hlb
  have := hmin.card_eq_boundaryRank_add_one; change Ps'.card + 1 = Ps.card at hcardH; omega

private lemma ejPair_surgery_step {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps)
    {j₀ j₁ : Fin n} (hj₁ne : j₁ ≠ j₀) {A B : Box (Fin n)} (hAP : A ∈ Ps) (hBP : B ∈ Ps)
    (hAj₀ : boundaryIncidence A x j₀ = 1) (hBj₀ : boundaryIncidence B x j₀ = 0)
    (hABj₁ : boundaryIncidence A x j₁ * boundaryIncidence B x j₁ = -1)
    (hABrest : ∀ c : Fin n, c ≠ j₀ → c ≠ j₁ → boundaryIncidence A x c = boundaryIncidence B x c)
    (hIH : ∀ PsT : Finset (Box (Fin n)), IsMinimalAbout R x PsT → PsT.card = Ps.card →
      j₀ ∈ boundaryVecs (PsT : Set (Box (Fin n))) x →
      (by classical exact (PsT.filter fun Q ↦ boundaryIncidence Q x j₀ = 0).card) <
        (by classical exact (Ps.filter fun Q ↦ boundaryIncidence Q x j₀ = 0).card) →
      ∃ j P Q, P ∈ PsT ∧ Q ∈ PsT ∧ IsEjPair x j P Q) :
    ∃ j P Q, P ∈ Ps ∧ Q ∈ Ps ∧ IsEjPair x j P Q := by
  classical
  have hpart := hmin.isPartition; have hab := hmin.isAbout; have hxR := hmin.mem_boxIoo
  have hABne : A ≠ B := fun h ↦ by rw [h] at hAj₀; omega
  set Ppos := halfBoxPos R x hxR B j₀; set Pneg := halfBoxNeg R x hxR B j₀
  set Ps₁ : Finset (Box (Fin n)) := insert Ppos (insert Pneg (Ps.erase B))
  obtain ⟨hpart₁, hab₁, hPpn_ne, hPpos_not, hcard₁⟩ := splitBox_partition hpart hab hBP hBj₀
  change IsLocallyRegulatedPartition R Ps₁ at hpart₁; change IsAbout R x Ps₁ at hab₁
  have hA_in_1 : A ∈ Ps₁ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hABne, hAP⟩))
  have hPpos_in_1 : Ppos ∈ Ps₁ := Finset.mem_insert_self _ _
  have hAPpos_pair : IsEjPair x j₁ A Ppos := (isEjPair_def _ _ _ _).mpr
    ⟨fun c hc ↦ by
      rw [boundaryIncidence_halfBoxPos hxR B j₀ c]; by_cases hc0 : c = j₀
      · subst hc0; simp [hAj₀]
      · simp [hc0, hABrest c hc0 hc],
    by rw [boundaryIncidence_halfBoxPos hxR B j₀ j₁,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj₁ne)]; exact hABj₁⟩
  set Qtilde := mergeEjPairBox A Ppos
  set Pstilde : Finset (Box (Fin n)) := insert Qtilde ((Ps₁.erase A).erase Ppos)
  obtain ⟨hpartT, habT, -, hcardT⟩ :=
    isLocallyRegulatedPartition_and_isAbout_mergeEjPair hpart₁ hab₁ hA_in_1 hPpos_in_1 hAPpos_pair
  change IsLocallyRegulatedPartition R Pstilde at hpartT; change IsAbout R x Pstilde at habT
  have hcardT_eq : Pstilde.card = Ps.card := by
    change Pstilde.card + 1 = Ps₁.card at hcardT; change Ps₁.card = Ps.card + 1 at hcard₁; omega
  have hQtilde_bi :=
    boundaryIncidence_mergeEjPairBox hpart₁.isCover hab₁ hA_in_1 hPpos_in_1 hAPpos_pair
  have hPneg_bi := boundaryIncidence_halfBoxNeg hxR B j₀
  have hQtilde_j₀ : boundaryIncidence Qtilde x j₀ = 1 := by
    rw [hQtilde_bi j₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₁ne.symm), hAj₀]
  have hQtilde_j₁ : boundaryIncidence Qtilde x j₁ = 0 := by rw [hQtilde_bi j₁]; simp
  have hPneg_j₀ : boundaryIncidence Pneg x j₀ = -1 := by rw [hPneg_bi j₀]; simp
  have hPneg_j₁_ne : boundaryIncidence Pneg x j₁ ≠ 0 := by
    rw [hPneg_bi j₁, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₁ne)]
    intro h0; rw [h0, mul_zero] at hABj₁; norm_num at hABj₁
  have hPneg_ne_A : Pneg ≠ A := fun h ↦ by
    have := congr_arg (boundaryIncidence · x j₀) h; rw [hPneg_j₀, hAj₀] at this; omega
  have hPstilde_eq : Pstilde = insert Qtilde (insert Pneg ((Ps.erase A).erase B)) := by
    ext X; simp only [Pstilde, Ps₁, Finset.mem_insert, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨h1, h2, rfl | rfl | ⟨h3, h4⟩⟩)
      · exact Or.inl rfl
      · exact absurd rfl h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h3, h2, h4⟩)
    · rintro (rfl | rfl | ⟨h1, h2, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hPpn_ne.symm, hPneg_ne_A, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨hPpos_not X h3 h1, h2, Or.inr (Or.inr ⟨h1, h3⟩)⟩
  have hQtilde_in : Qtilde ∈ Pstilde := Finset.mem_insert_self _ _
  have hPneg_in : Pneg ∈ Pstilde :=
    hPstilde_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hQtilde_ne_Pneg : Qtilde ≠ Pneg := fun h ↦ by
    have := congr_arg (boundaryIncidence · x j₀) h; rw [hQtilde_j₀, hPneg_j₀] at this; omega
  have hBvecs_eq : boundaryVecs (Pstilde : Set (Box (Fin n))) x =
      boundaryVecs (Ps : Set (Box (Fin n))) x := by
    ext c; rw [mem_boundaryVecs_iff_of_isAbout hpartT.isCover habT,
      mem_boundaryVecs_iff_of_isAbout hpart.isCover hab]
    refine ⟨fun ⟨X, hX, hne⟩ ↦ ?_, fun ⟨X, hX, hne⟩ ↦ ?_⟩
    · rw [hPstilde_eq] at hX; simp only [Finset.mem_insert, Finset.mem_erase] at hX
      rcases hX with rfl | rfl | ⟨-, -, hXP⟩
      · rw [hQtilde_bi c] at hne
        split_ifs at hne
        · exact absurd rfl hne
        · exact ⟨A, hAP, hne⟩
      · rw [hPneg_bi c] at hne
        split_ifs at hne with hc0
        · exact ⟨A, hAP, by rw [hc0, hAj₀]; omega⟩
        · exact ⟨B, hBP, hne⟩
      · exact ⟨X, hXP, hne⟩
    · by_cases hc0 : c = j₀
      · exact ⟨Qtilde, hQtilde_in, by rw [hc0, hQtilde_j₀]; omega⟩
      · by_cases hc1 : c = j₁
        · exact ⟨Pneg, hPneg_in, hc1 ▸ hPneg_j₁_ne⟩
        · by_cases hXA : X = A
          · exact ⟨Qtilde, hQtilde_in, by
              rw [hQtilde_bi c, ite_eq_right_iff.mpr (fun h ↦ absurd h hc1)]; exact hXA ▸ hne⟩
          · by_cases hXB : X = B
            · exact ⟨Pneg, hPneg_in, by
                rw [hPneg_bi c, ite_eq_right_iff.mpr (fun h ↦ absurd h hc0)]; exact hXB ▸ hne⟩
            · exact ⟨X, hPstilde_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hXB, Finset.mem_erase.mpr ⟨hXA, hX⟩⟩)), hne⟩
  have hminT : IsMinimalAbout R x Pstilde := (isMinimalAbout_def _ _ _).mpr ⟨hpartT, habT, by
    rw [partitionNum_eq_card_of_isAbout hpartT.isCover habT, hcardT_eq,
      boundaryRank_def, hBvecs_eq, ← boundaryRank_def]; exact hmin.card_eq_boundaryRank_add_one⟩
  have hj₀T : j₀ ∈ boundaryVecs (Pstilde : Set (Box (Fin n))) x :=
    (mem_boundaryVecs_iff_of_isAbout hpartT.isCover habT j₀).mpr ⟨Qtilde, hQtilde_in, by omega⟩
  have hc₀_lt : (Pstilde.filter fun Q ↦ boundaryIncidence Q x j₀ = 0).card <
      (Ps.filter fun Q ↦ boundaryIncidence Q x j₀ = 0).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
      ⟨B, Finset.mem_filter.mpr ⟨hBP, hBj₀⟩, fun hBT ↦ ?_⟩)
    · intro X hX; obtain ⟨hXT, hX0⟩ := Finset.mem_filter.mp hX
      rw [hPstilde_eq] at hXT; simp only [Finset.mem_insert, Finset.mem_erase] at hXT
      rcases hXT with rfl | rfl | ⟨-, -, hXP⟩
      · omega
      · omega
      · exact Finset.mem_filter.mpr ⟨hXP, hX0⟩
    · have hBT' := (Finset.mem_filter.mp hBT).1
      rw [hPstilde_eq] at hBT'; simp only [Finset.mem_insert, Finset.mem_erase] at hBT'
      rcases hBT' with hBQ | hBPn | ⟨hBB, -, -⟩
      · rw [hBQ] at hBj₀; omega
      · rw [hBPn] at hBj₀; omega
      · exact hBB rfl
  obtain ⟨c, X₁, X₂, hX₁T, hX₂T, hXpair⟩ := hIH Pstilde hminT hcardT_eq hj₀T hc₀_lt
  have hother : ∀ d, d ≠ j₀ → d ≠ j₁ → boundaryIncidence Qtilde x d = boundaryIncidence Pneg x d :=
    fun d hd0 hd1 ↦ by
      rw [hQtilde_bi d, ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
        hPneg_bi d, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), hABrest d hd0 hd1]
  have hcontra_other : ∀ U V Y, U ∈ Pstilde → V ∈ Pstilde → Y ∈ Pstilde → U ≠ V →
      c ≠ j₀ → boundaryIncidence U x j₀ ≠ boundaryIncidence V x j₀ →
      boundaryIncidence U x c = boundaryIncidence V x c → ¬ IsEjPair x c U Y :=
      fun U V Y hU hV hY hUV hc0 hneq0 heqc hUY ↦ by
    have hVY : V ≠ Y := fun h ↦ by
      have := (isEjPair_def x c U Y ▸ hUY).1 j₀ (Ne.symm hc0)
      rw [← h] at this; exact hneq0 this
    have hUc : boundaryIncidence U x c ≠ 0 := fun h0 ↦ by
      have := (isEjPair_def x c U Y ▸ hUY).2; rw [h0, zero_mul] at this; norm_num at this
    exact not_ejPair_of_third_nonzero hminT hU hY hV hUV.symm hVY (heqc ▸ hUc) hUY
  have handle_Pneg : ∀ Y ∈ (Ps.erase A).erase B, IsEjPair x c Pneg Y →
      ∃ j P Q, P ∈ Ps ∧ Q ∈ Ps ∧ IsEjPair x j P Q := fun Y hYer hPY ↦ by
    have hYP := Finset.mem_of_mem_erase (Finset.mem_erase.mp hYer).2
    have hYT : Y ∈ Pstilde := hPstilde_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hYer)
    by_cases hc0 : c = j₀
    · rw [hc0] at hPY
      have hYj₀ : boundaryIncidence Y x j₀ = 1 := by
        have := (isEjPair_def x j₀ Pneg Y ▸ hPY).2; rw [hPneg_j₀] at this; omega
      have hYneQ : Y ≠ Qtilde := fun h ↦ by
        have := (isEjPair_def x j₀ Pneg Y ▸ hPY).1 j₁ hj₁ne
        rw [h, hQtilde_j₁] at this; exact hPneg_j₁_ne this
      exfalso; refine not_disjoint_of_boundaryIncidence_le hpartT.isCover habT hYT hQtilde_in
        (fun d ↦ ?_) (hpartT.pairwiseDisjoint hYT hQtilde_in hYneQ)
      by_cases hd0 : d = j₀
      · subst hd0; left; rw [hYj₀, hQtilde_j₀]
      · by_cases hd1 : d = j₁
        · exact Or.inr (hd1 ▸ hQtilde_j₁)
        · left; have hEq := (isEjPair_def x j₀ Pneg Y ▸ hPY).1 d hd0; rw [← hEq, hother d hd0 hd1]
    · by_cases hc1 : c = j₁
      · rw [hc1] at hPY
        have hYj₀ : boundaryIncidence Y x j₀ = -1 := by
          have hEq := (isEjPair_def x j₁ Pneg Y ▸ hPY).1 j₀ hj₁ne.symm; rw [← hEq, hPneg_j₀]
        have hYj₁ : boundaryIncidence Y x j₁ = boundaryIncidence A x j₁ := by
          have hmul := (isEjPair_def x j₁ Pneg Y ▸ hPY).2
          rw [hPneg_bi j₁, ite_eq_right_iff.mpr (fun h ↦ absurd h hj₁ne)] at hmul
          rcases boundaryIncidence_mem_sign A x j₁ with hA | hA | hA <;>
            rcases boundaryIncidence_mem_sign B x j₁ with hB | hB | hB <;>
            rcases boundaryIncidence_mem_sign Y x j₁ with hY | hY | hY <;>
            rw [hA, hB] at hABj₁ <;> rw [hB, hY] at hmul
          all_goals first | (norm_num at hABj₁; done) | (norm_num at hmul; done) | rw [hA, hY]
        refine ⟨j₀, A, Y, hAP, hYP, (isEjPair_def _ _ _ _).mpr ⟨fun d hd0 ↦ ?_, by
          rw [hAj₀, hYj₀]; norm_num⟩⟩
        by_cases hd1 : d = j₁
        · exact hd1 ▸ hYj₁.symm
        · have h1 := (isEjPair_def x j₁ Pneg Y ▸ hPY).1 d hd1
          rw [hPneg_bi d, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)] at h1
          exact (hABrest d hd0 hd1).trans h1
      · exact absurd hPY (hcontra_other Pneg Qtilde Y hPneg_in hQtilde_in hYT hQtilde_ne_Pneg.symm
          hc0 (by omega) (hother c hc0 hc1).symm)
  have handle_Qtilde : ∀ Y ∈ (Ps.erase A).erase B, IsEjPair x c Qtilde Y →
      ∃ j P Q, P ∈ Ps ∧ Q ∈ Ps ∧ IsEjPair x j P Q := fun Y hYer hQY ↦ by
    have hYT : Y ∈ Pstilde := hPstilde_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hYer)
    by_cases hc0 : c = j₀
    · rw [hc0] at hQY
      have hYj₀ : boundaryIncidence Y x j₀ = -1 := by
        have := (isEjPair_def x j₀ Qtilde Y ▸ hQY).2; rw [hQtilde_j₀] at this; omega
      have hYj₁ : boundaryIncidence Y x j₁ = 0 := by
        have hEq := (isEjPair_def x j₀ Qtilde Y ▸ hQY).1 j₁ hj₁ne; rw [← hEq, hQtilde_j₁]
      have hPneg_ne_Y : Pneg ≠ Y := fun h ↦ by rw [← h] at hYj₁; exact hPneg_j₁_ne hYj₁
      exfalso; refine not_disjoint_of_boundaryIncidence_le hpartT.isCover habT hPneg_in hYT
        (fun d ↦ ?_) (hpartT.pairwiseDisjoint hPneg_in hYT hPneg_ne_Y)
      by_cases hd0 : d = j₀
      · subst hd0; left; rw [hPneg_j₀, hYj₀]
      · by_cases hd1 : d = j₁
        · exact Or.inr (hd1 ▸ hYj₁)
        · left; have hEq := (isEjPair_def x j₀ Qtilde Y ▸ hQY).1 d hd0; rw [← hEq, hother d hd0 hd1]
    · by_cases hc1 : c = j₁
      · rw [hc1] at hQY; have := (isEjPair_def x j₁ Qtilde Y ▸ hQY).2
        rw [hQtilde_j₁, zero_mul] at this; norm_num at this
      · exact absurd hQY (hcontra_other Qtilde Pneg Y hQtilde_in hPneg_in hYT hQtilde_ne_Pneg
          hc0 (by omega) (hother c hc0 hc1))
  rw [hPstilde_eq] at hX₁T hX₂T; simp only [Finset.mem_insert] at hX₁T hX₂T
  have hno_QP : ¬ IsEjPair x c Qtilde Pneg := fun h ↦ by
    by_cases hc0 : c = j₀
    · have := (isEjPair_def x c Qtilde Pneg ▸ h).1 j₁ (hc0 ▸ hj₁ne)
      rw [hQtilde_j₁] at this; exact hPneg_j₁_ne this.symm
    · have := (isEjPair_def x c Qtilde Pneg ▸ h).1 j₀ (Ne.symm hc0)
      rw [hQtilde_j₀, hPneg_j₀] at this; omega
  rcases hX₁T with rfl | rfl | hX₁er <;> rcases hX₂T with rfl | rfl | hX₂er
  all_goals first
    | exact absurd rfl hXpair.ne | exact absurd hXpair hno_QP | exact absurd hXpair.symm hno_QP
    | exact handle_Qtilde _ ‹_› hXpair | exact handle_Pneg _ ‹_› hXpair
    | exact handle_Qtilde _ ‹_› hXpair.symm | exact handle_Pneg _ ‹_› hXpair.symm
    | exact ⟨c, X₁, X₂, Finset.mem_of_mem_erase (Finset.mem_erase.mp hX₁er).2,
        Finset.mem_of_mem_erase (Finset.mem_erase.mp hX₂er).2, hXpair⟩

private lemma lift_face_ejPair {k : ℕ} {x : Fin (k + 1) → ℝ} {j₀ : Fin (k + 1)} {η : Fin k}
    {Q₁ Q₂ : Box (Fin (k + 1))} (hpair : IsEjPair (x ∘ j₀.succAbove) η (Q₁.face j₀) (Q₂.face j₀)) :
    (∀ c : Fin (k + 1), c ≠ j₀ → c ≠ j₀.succAbove η →
      boundaryIncidence Q₁ x c = boundaryIncidence Q₂ x c) ∧
    boundaryIncidence Q₁ x (j₀.succAbove η) * boundaryIncidence Q₂ x (j₀.succAbove η) = -1 :=
  ⟨fun c hc0 hc1 ↦ by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hc0
    have h := (isEjPair_def _ _ _ _ ▸ hpair).1 a (fun h ↦ hc1 (congr_arg j₀.succAbove h))
    rwa [boundaryIncidence_boxFace, boundaryIncidence_boxFace] at h,
  by have h := (isEjPair_def _ _ _ _ ▸ hpair).2
     rwa [boundaryIncidence_boxFace, boundaryIncidence_boxFace] at h⟩

private lemma exists_ejPair_aux :
    ∀ m : ℕ, ∀ {k : ℕ} {R : Box (Fin (k + 1))} {x : Fin (k + 1) → ℝ}
      {Ps : Finset (Box (Fin (k + 1)))},
      IsMinimalAbout R x Ps → Ps.card = m → 0 < boundaryRank (Ps : Set (Box (Fin (k + 1)))) x →
      ∃ j P Q, P ∈ Ps ∧ Q ∈ Ps ∧ IsEjPair x j P Q := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ihOuter =>
    intro k R x Ps hmin hm hrank; classical
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < (boundaryVecs _ x).card by
      rwa [← boundaryRank_def])
    have inner : ∀ c₀ : ℕ, ∀ {Ps' : Finset (Box (Fin (k + 1)))},
        IsMinimalAbout R x Ps' → Ps'.card = m →
        j₀ ∈ boundaryVecs (Ps' : Set (Box (Fin (k + 1)))) x →
        (Ps'.filter fun Q ↦ boundaryIncidence Q x j₀ = 0).card = c₀ →
        ∃ j P Q, P ∈ Ps' ∧ Q ∈ Ps' ∧ IsEjPair x j P Q := by
      intro c₀; induction c₀ using Nat.strongRecOn with
      | ind c₀ ihInner =>
        intro Ps' hmin' hm' hj₀' hc₀
        have hpart' := hmin'.isPartition; have hab' := hmin'.isAbout
        obtain ⟨⟨Bpos, hBposP, hBpos1⟩, ⟨Bneg, hBnegP, hBneg1⟩⟩ :=
          exists_pos_neg_of_mem_boundaryVecs hpart' hab' hj₀'
        have hPos_lt : (projBoxesPos Ps' x j₀).card < m := by
          rw [card_projBoxesPos_eq hpart' hab' j₀, ← hm']
          exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
            (fun Q hQ ↦ (mem_boxesPos_iff.mp hQ).1)).mpr
            ⟨Bneg, hBnegP, fun h ↦ (mem_boxesPos_iff.mp h).2 hBneg1⟩)
        have hNeg_lt : (projBoxesNeg Ps' x j₀).card < m := by
          rw [card_projBoxesNeg_eq hpart' hab' j₀, ← hm']
          exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
            (fun Q hQ ↦ (mem_boxesNeg_iff.mp hQ).1)).mpr
            ⟨Bpos, hBposP, fun h ↦ (mem_boxesNeg_iff.mp h).2 hBpos1⟩)
        have hminPos := isMinimalAbout_projBoxesPos hmin' j₀
        have hminNeg := isMinimalAbout_projBoxesNeg hmin' j₀
        have hPos_pos : 1 ≤ (boxesPos Ps' x j₀).card :=
          Finset.card_pos.mpr ⟨Bpos, mem_boxesPos_iff.mpr ⟨hBposP, by omega⟩⟩
        have hNeg_pos : 1 ≤ (boxesNeg Ps' x j₀).card :=
          Finset.card_pos.mpr ⟨Bneg, mem_boxesNeg_iff.mpr ⟨hBnegP, by omega⟩⟩
        by_cases hPos1 : (boxesPos Ps' x j₀).card = 1
        · have hboxesPos_eq : boxesPos Ps' x j₀ = {Bpos} := by
            obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hPos1
            have hBp : Bpos ∈ boxesPos Ps' x j₀ := mem_boxesPos_iff.mpr ⟨hBposP, by omega⟩
            rw [hQ, Finset.mem_singleton] at hBp; subst hBp; exact hQ
          have hC0_empty : ∀ Q ∈ Ps', boundaryIncidence Q x j₀ ≠ 0 := fun Q hQP h0 ↦ by
            have hQpos : Q ∈ boxesPos Ps' x j₀ := mem_boxesPos_iff.mpr ⟨hQP, by omega⟩
            rw [hboxesPos_eq, Finset.mem_singleton] at hQpos; subst hQpos; omega
          by_cases hNeg1 : (boxesNeg Ps' x j₀).card = 1
          · have hzero_of_one : ∀ (B : Box (Fin (k + 1))) (S : Finset (Box (Fin k))),
                IsMinimalAbout (R.face j₀) (x ∘ j₀.succAbove) S → S.card = 1 → B.face j₀ ∈ S →
                ∀ c : Fin (k + 1), c ≠ j₀ → boundaryIncidence B x c = 0 := by
              intro B S hminS hS1 hBS c hcj; obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hcj
              have := hminS.card_eq_boundaryRank_add_one; by_contra hne
              have : 0 < boundaryRank (S : Set (Box (Fin k))) (x ∘ j₀.succAbove) := by
                rw [boundaryRank_def]; exact Finset.card_pos.mpr ⟨a,
                  (mem_boundaryVecs_iff_of_isAbout hminS.isPartition.isCover hminS.isAbout a).mpr
                    ⟨B.face j₀, hBS, by rwa [boundaryIncidence_boxFace]⟩⟩
              omega
            refine ⟨j₀, Bpos, Bneg, hBposP, hBnegP, (isEjPair_def _ _ _ _).mpr ⟨fun c hc ↦ ?_,
              by rw [hBpos1, hBneg1]; norm_num⟩⟩
            rw [hzero_of_one Bpos _ hminPos (by rw [card_projBoxesPos_eq hpart' hab' j₀, hPos1])
              (mem_projBoxesPos_iff.mpr ⟨Bpos, mem_boxesPos_iff.mpr ⟨hBposP, by omega⟩, rfl⟩) c hc,
              hzero_of_one Bneg _ hminNeg (by rw [card_projBoxesNeg_eq hpart' hab' j₀, hNeg1])
              (mem_projBoxesNeg_iff.mpr ⟨Bneg, mem_boxesNeg_iff.mpr ⟨hBnegP, by omega⟩, rfl⟩) c hc]
          · have hrankNeg : 0 < boundaryRank (projBoxesNeg Ps' x j₀ : Set (Box (Fin k)))
                (x ∘ j₀.succAbove) := by
              have := hminNeg.card_eq_boundaryRank_add_one
              rw [card_projBoxesNeg_eq hpart' hab' j₀] at this; omega
            cases k with
            | zero =>
              have := boundaryRank_le (projBoxesNeg Ps' x j₀ : Set (Box (Fin 0)))
                (x ∘ j₀.succAbove)
              omega
            | succ k' =>
              obtain ⟨η, F₁, F₂, hF₁, hF₂, hFpair⟩ :=
                ihOuter (projBoxesNeg Ps' x j₀).card hNeg_lt hminNeg rfl hrankNeg
              obtain ⟨Q₁, hQ₁neg, rfl⟩ := mem_projBoxesNeg_iff.mp hF₁
              obtain ⟨Q₂, hQ₂neg, rfl⟩ := mem_projBoxesNeg_iff.mp hF₂
              obtain ⟨hQ₁P, hQ₁ne1⟩ := mem_boxesNeg_iff.mp hQ₁neg
              obtain ⟨hQ₂P, hQ₂ne1⟩ := mem_boxesNeg_iff.mp hQ₂neg
              obtain ⟨hQ_agree, hQ_mul⟩ := lift_face_ejPair hFpair
              have hm1 : ∀ Q ∈ Ps', boundaryIncidence Q x j₀ ≠ 1 →
                  boundaryIncidence Q x j₀ = -1 := fun Q hQP hne1 ↦ by
                rcases boundaryIncidence_mem_sign Q x j₀ with h | h | h
                · exact absurd h (hC0_empty Q hQP)
                · exact absurd h hne1
                · exact h
              refine ⟨j₀.succAbove η, Q₁, Q₂, hQ₁P, hQ₂P, (isEjPair_def _ _ _ _).mpr
                ⟨fun c hc ↦ ?_, hQ_mul⟩⟩
              by_cases hcj : c = j₀
              · exact hcj ▸ (hm1 Q₁ hQ₁P hQ₁ne1).trans (hm1 Q₂ hQ₂P hQ₂ne1).symm
              · exact hQ_agree c hcj hc
        · have hrankPos : 0 < boundaryRank (projBoxesPos Ps' x j₀ : Set (Box (Fin k)))
              (x ∘ j₀.succAbove) := by
            have := hminPos.card_eq_boundaryRank_add_one
            rw [card_projBoxesPos_eq hpart' hab' j₀] at this; omega
          cases k with
          | zero =>
            have := boundaryRank_le (projBoxesPos Ps' x j₀ : Set (Box (Fin 0))) (x ∘ j₀.succAbove)
            omega
          | succ k' =>
            obtain ⟨η, F₁, F₂, hF₁, hF₂, hFpair⟩ :=
              ihOuter (projBoxesPos Ps' x j₀).card hPos_lt hminPos rfl hrankPos
            obtain ⟨Q₁, hQ₁pos, rfl⟩ := mem_projBoxesPos_iff.mp hF₁
            obtain ⟨Q₂, hQ₂pos, rfl⟩ := mem_projBoxesPos_iff.mp hF₂
            obtain ⟨hQ₁P, hQ₁nem1⟩ := mem_boxesPos_iff.mp hQ₁pos
            obtain ⟨hQ₂P, hQ₂nem1⟩ := mem_boxesPos_iff.mp hQ₂pos
            obtain ⟨hQ_agree, hQ_mul⟩ := lift_face_ejPair hFpair
            by_cases hEqj₀ : boundaryIncidence Q₁ x j₀ = boundaryIncidence Q₂ x j₀
            · refine ⟨j₀.succAbove η, Q₁, Q₂, hQ₁P, hQ₂P, (isEjPair_def _ _ _ _).mpr
                ⟨fun c hc ↦ ?_, hQ_mul⟩⟩
              by_cases hc0 : c = j₀
              · exact hc0 ▸ hEqj₀
              · exact hQ_agree c hc0 hc
            · rcases boundaryIncidence_mem_sign Q₁ x j₀ with h1 | h1 | h1 <;>
                rcases boundaryIncidence_mem_sign Q₂ x j₀ with h2 | h2 | h2
              all_goals first
                | exact absurd (h1.trans h2.symm) hEqj₀ | exact absurd h1 hQ₁nem1
                | exact absurd h2 hQ₂nem1
                | exact ejPair_surgery_step hmin' (j₀.succAbove_ne η) hQ₂P hQ₁P h2 h1
                    (by rw [mul_comm]; exact hQ_mul) (fun c hc0 hc1 ↦ (hQ_agree c hc0 hc1).symm)
                    fun PsT hminT hcardT hj₀T hlt ↦
                      ihInner _ (hc₀ ▸ hlt) hminT (hcardT.trans hm') hj₀T rfl
                | exact ejPair_surgery_step hmin' (j₀.succAbove_ne η) hQ₁P hQ₂P h1 h2
                    hQ_mul hQ_agree fun PsT hminT hcardT hj₀T hlt ↦
                      ihInner _ (hc₀ ▸ hlt) hminT (hcardT.trans hm') hj₀T rfl
    exact inner _ hmin hm hj₀ rfl

/-- Lemma (`lem:ejpair`): every nontrivial minimal locally regulated partition `Ps` of `R` about
`x` (with `0 < boundaryRank Ps x`) contains an $e_j$-pair for some coordinate `j`. -/
theorem exists_ejPair_of_isMinimalAbout {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps)
    (hrank : 0 < boundaryRank (Ps : Set (Box (Fin n))) x) :
    ∃ (j : Fin n) (P Q : Box (Fin n)), P ∈ Ps ∧ Q ∈ Ps ∧ IsEjPair x j P Q := by
  cases n with
  | zero => have := boundaryRank_le (Ps : Set (Box (Fin 0))) x; omega
  | succ k => exact exists_ejPair_aux Ps.card hmin rfl hrank

/-- Equivalent formulation of Lemma (`lem:ejpair`) with hypothesis `1 < Ps.card`. -/
theorem exists_ejPair_of_isMinimalAbout_of_one_lt_card {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps) (hcard : 1 < Ps.card) :
    ∃ (j : Fin n) (P Q : Box (Fin n)), P ∈ Ps ∧ Q ∈ Ps ∧ IsEjPair x j P Q :=
  exists_ejPair_of_isMinimalAbout hmin (by have := hmin.card_eq_boundaryRank_add_one; omega)

end ExistsEjPair

/-! ### 2. Labelled Full Simple Trees and Representation Theorem -/

section TreeRepresentation

variable {n : ℕ}

/-- A labelled full simple tree of `k + 1` levels (`k` splitting steps). `root` is the trivial
1-level tree; `extend T leaf` splits terminal node `leaf : Fin (k + 1)` into `-1` and `+1`
children while giving every other terminal node a single `0`-labelled child. -/
inductive LabelledFullSimpleTree : ℕ → Type
  | root : LabelledFullSimpleTree 0
  | extend {k : ℕ} (T : LabelledFullSimpleTree k) (leaf : Fin (k + 1)) :
      LabelledFullSimpleTree (k + 1)

/-- The root-to-leaf label sequence in `{-1, 0, 1}` of terminal node `m : Fin (k + 1)` across
splitting levels `0, ..., k - 1`. -/
def LabelledFullSimpleTree.leafLabelPath :
    ∀ {k : ℕ}, LabelledFullSimpleTree k → Fin (k + 1) → Fin k → ℤ
  | 0, .root, _, ℓ => ℓ.elim0
  | _ + 1, .extend T leaf, m, ℓ =>
    Fin.lastCases (Fin.lastCases (1 : ℤ) (fun ℓ' ↦ T.leafLabelPath leaf ℓ') ℓ)
      (fun m' ↦ Fin.lastCases (if m' = leaf then (-1 : ℤ) else 0)
        (fun ℓ' ↦ T.leafLabelPath m' ℓ') ℓ) m

lemma LabelledFullSimpleTree.leafLabelPath_extend_last {k : ℕ} (T : LabelledFullSimpleTree k)
    (leaf : Fin (k + 1)) (ℓ : Fin (k + 1)) :
    (T.extend leaf).leafLabelPath (Fin.last (k + 1)) ℓ =
      Fin.lastCases (1 : ℤ) (fun ℓ' ↦ T.leafLabelPath leaf ℓ') ℓ := by
  simp [LabelledFullSimpleTree.leafLabelPath]

lemma LabelledFullSimpleTree.leafLabelPath_extend_castSucc {k : ℕ} (T : LabelledFullSimpleTree k)
    (leaf m' : Fin (k + 1)) (ℓ : Fin (k + 1)) :
    (T.extend leaf).leafLabelPath m'.castSucc ℓ =
      Fin.lastCases (if m' = leaf then (-1 : ℤ) else 0) (fun ℓ' ↦ T.leafLabelPath m' ℓ') ℓ := by
  simp [LabelledFullSimpleTree.leafLabelPath]

lemma LabelledFullSimpleTree.leafLabelPath_mem_sign :
    ∀ {k : ℕ} (T : LabelledFullSimpleTree k) (m : Fin (k + 1)) (ℓ : Fin k),
      T.leafLabelPath m ℓ = -1 ∨ T.leafLabelPath m ℓ = 0 ∨ T.leafLabelPath m ℓ = 1
  | 0, .root, _, ℓ => ℓ.elim0
  | _ + 1, .extend T leaf, m, ℓ =>
    Fin.lastCases
      (by rw [LabelledFullSimpleTree.leafLabelPath_extend_last]
          exact Fin.lastCases (by simp)
            (fun ℓ' ↦ by simpa using T.leafLabelPath_mem_sign leaf ℓ') ℓ)
      (fun m' ↦ by
        rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc]
        exact Fin.lastCases (by simp only [Fin.lastCases_last]; split_ifs <;> simp)
          (fun ℓ' ↦ by simpa using T.leafLabelPath_mem_sign m' ℓ') ℓ) m

/-- At level `0` of any labelled full simple tree of at least two levels, every leaf has label
`±1` (never `0`). -/
lemma LabelledFullSimpleTree.leafLabelPath_zero_ne_zero :
    ∀ {k : ℕ} (T : LabelledFullSimpleTree (k + 1)) (m : Fin (k + 2)),
      T.leafLabelPath m 0 = -1 ∨ T.leafLabelPath m 0 = 1
  | 0, .extend .root leaf, m => by
    have hleaf : leaf = 0 := Fin.ext (by omega); subst hleaf
    exact Fin.lastCases (Or.inr rfl) (fun m' ↦ by
      have hm' : m' = 0 := Fin.ext (by omega); subst hm'; exact Or.inl rfl) m
  | k + 1, .extend T leaf, m => by
    change (T.extend leaf).leafLabelPath m (0 : Fin (k + 1)).castSucc = -1 ∨
      (T.extend leaf).leafLabelPath m (0 : Fin (k + 1)).castSucc = 1
    exact Fin.lastCases
      (by rw [LabelledFullSimpleTree.leafLabelPath_extend_last, Fin.lastCases_castSucc]
          exact T.leafLabelPath_zero_ne_zero leaf)
      (fun m' ↦ by
        rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_castSucc]
        exact T.leafLabelPath_zero_ne_zero m') m

/-- The box of terminal node `m : Fin (k + 1)` in the tree partition of `R` about `x ∈ Box.Ioo R`
determined by splitting coordinates `idx : Fin k → Fin n` and `T : LabelledFullSimpleTree k`. -/
noncomputable def treeBox (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R) :
    ∀ {k : ℕ}, (Fin k → Fin n) → LabelledFullSimpleTree k → Fin (k + 1) → Box (Fin n)
  | 0, _, .root, _ => R
  | k + 1, idx, .extend T leaf, m =>
    let prev := treeBox R x hx (idx ∘ Fin.castSucc) T
    Fin.lastCases (halfBoxPos R x hx (prev leaf) (idx (Fin.last k)))
      (fun m' ↦ if m' = leaf then halfBoxNeg R x hx (prev leaf) (idx (Fin.last k)) else prev m') m

@[simp] lemma treeBox_root (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (idx : Fin 0 → Fin n) (m : Fin 1) : treeBox R x hx idx .root m = R := by rfl

@[simp] lemma treeBox_extend_last {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ)
    (hx : x ∈ Box.Ioo R) (idx : Fin (k + 1) → Fin n) (T : LabelledFullSimpleTree k)
    (leaf : Fin (k + 1)) :
    treeBox R x hx idx (.extend T leaf) (Fin.last (k + 1)) =
      halfBoxPos R x hx (treeBox R x hx (idx ∘ Fin.castSucc) T leaf) (idx (Fin.last k)) := by
  simp [treeBox]

@[simp] lemma treeBox_extend_castSucc {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ)
    (hx : x ∈ Box.Ioo R) (idx : Fin (k + 1) → Fin n) (T : LabelledFullSimpleTree k)
    (leaf m' : Fin (k + 1)) :
    treeBox R x hx idx (.extend T leaf) m'.castSucc =
      if m' = leaf then
        halfBoxNeg R x hx (treeBox R x hx (idx ∘ Fin.castSucc) T leaf) (idx (Fin.last k))
      else treeBox R x hx (idx ∘ Fin.castSucc) T m' := by
  simp [treeBox]

/-- The canonical partition $\mathcal{P}(i_1, \dots, i_k; T)$ of `R` about `x ∈ Box.Ioo R`. -/
noncomputable def treePartition {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (idx : Fin k → Fin n) (T : LabelledFullSimpleTree k) : Finset (Box (Fin n)) :=
  by classical exact Finset.univ.image (treeBox R x hx idx T)

lemma treePartition_def {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (idx : Fin k → Fin n) (T : LabelledFullSimpleTree k) :
    treePartition R x hx idx T = (by classical exact Finset.univ.image (treeBox R x hx idx T)) := by
  rfl

@[simp] lemma mem_treePartition_iff {k : ℕ} {R : Box (Fin n)} {x : Fin n → ℝ}
    {hx : x ∈ Box.Ioo R} {idx : Fin k → Fin n} {T : LabelledFullSimpleTree k} {Q : Box (Fin n)} :
    Q ∈ treePartition R x hx idx T ↔ ∃ m : Fin (k + 1), treeBox R x hx idx T m = Q := by
  classical
  rw [treePartition_def, Finset.mem_image]; simp

@[simp] lemma treePartition_root (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    (idx : Fin 0 → Fin n) : treePartition R x hx idx .root = {R} := by
  ext Q; simp only [mem_treePartition_iff, treeBox_root, Finset.mem_singleton, exists_const]
  exact ⟨Eq.symm, Eq.symm⟩

/-- For injective `idx : Fin k → Fin n`, the boundary incidence of `treeBox R x hx idx T m` at `x`
matches `T.leafLabelPath m` on `idx ℓ` and is `0` outside `Set.range idx`. -/
theorem boundaryIncidence_treeBox_eq {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ)
    (hx : x ∈ Box.Ioo R) {idx : Fin k → Fin n} (hidx : Function.Injective idx)
    (T : LabelledFullSimpleTree k) (m : Fin (k + 1)) :
    (∀ ℓ : Fin k, boundaryIncidence (treeBox R x hx idx T m) x (idx ℓ) = T.leafLabelPath m ℓ) ∧
    (∀ c : Fin n, c ∉ Set.range idx → boundaryIncidence (treeBox R x hx idx T m) x c = 0) := by
  induction T with
  | root =>
    refine ⟨fun ℓ ↦ ℓ.elim0, fun c _ ↦ ?_⟩
    rw [treeBox_root, boundaryIncidence_eq_zero_iff]
    have hxc := mem_boxIoo_iff.mp hx c; exact ⟨hxc.1.ne', hxc.2.ne⟩
  | @extend k' T' leaf ih =>
    have hidx' : Function.Injective (idx ∘ Fin.castSucc) := hidx.comp (Fin.castSucc_injective k')
    have hlast_not : idx (Fin.last k') ∉ Set.range (idx ∘ Fin.castSucc) :=
      fun ⟨ℓ', hEq⟩ ↦ (Fin.castSucc_ne_last ℓ') (hidx hEq)
    refine Fin.lastCases ?_ (fun m' ↦ ?_) m
    · rw [treeBox_extend_last]; refine ⟨fun ℓ ↦ ?_, fun c hc ↦ ?_⟩
      · rw [LabelledFullSimpleTree.leafLabelPath_extend_last]
        refine Fin.lastCases (by simp [boundaryIncidence_halfBoxPos hx]) (fun ℓ' ↦ by
          rw [Fin.lastCases_castSucc, boundaryIncidence_halfBoxPos hx,
            ite_eq_right_iff.mpr (fun h ↦ absurd (hidx h) (Fin.castSucc_ne_last ℓ'))]
          exact (ih hidx' leaf).1 ℓ') ℓ
      · rw [boundaryIncidence_halfBoxPos hx,
          ite_eq_right_iff.mpr (fun h ↦ absurd ⟨Fin.last k', h.symm⟩ hc)]
        exact (ih hidx' leaf).2 c (fun ⟨ℓ', hEq⟩ ↦ hc ⟨ℓ'.castSucc, hEq⟩)
    · rw [treeBox_extend_castSucc]; by_cases hm' : m' = leaf
      · subst hm'; simp only [↓reduceIte]; refine ⟨fun ℓ ↦ ?_, fun c hc ↦ ?_⟩
        · rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc]
          refine Fin.lastCases (by simp [boundaryIncidence_halfBoxNeg hx]) (fun ℓ' ↦ by
            rw [Fin.lastCases_castSucc, boundaryIncidence_halfBoxNeg hx,
              ite_eq_right_iff.mpr (fun h ↦ absurd (hidx h) (Fin.castSucc_ne_last ℓ'))]
            exact (ih hidx' m').1 ℓ') ℓ
        · rw [boundaryIncidence_halfBoxNeg hx,
            ite_eq_right_iff.mpr (fun h ↦ absurd ⟨Fin.last k', h.symm⟩ hc)]
          exact (ih hidx' m').2 c (fun ⟨ℓ', hEq⟩ ↦ hc ⟨ℓ'.castSucc, hEq⟩)
      · simp only [hm', ↓reduceIte]
        refine ⟨fun ℓ ↦ ?_, fun c hc ↦ (ih hidx' m').2 c (fun ⟨ℓ', hEq⟩ ↦ hc ⟨ℓ'.castSucc, hEq⟩)⟩
        rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc]
        refine Fin.lastCases (by simp [hm', (ih hidx' m').2 _ hlast_not])
          (fun ℓ' ↦ by rw [Fin.lastCases_castSucc]; exact (ih hidx' m').1 ℓ') ℓ

/-- For injective `idx : Fin k → Fin n`, distinct leaves of `T` yield distinct boxes. -/
theorem treeBox_injective {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    {idx : Fin k → Fin n} (hidx : Function.Injective idx) (T : LabelledFullSimpleTree k) :
    Function.Injective (treeBox R x hx idx T) := by
  induction T with
  | root => intro _ _ _; exact Fin.ext (by omega)
  | @extend k' T' leaf ih =>
    have hidx' : Function.Injective (idx ∘ Fin.castSucc) := hidx.comp (Fin.castSucc_injective k')
    have hbi := fun m ↦ (boundaryIncidence_treeBox_eq R x hx hidx (.extend T' leaf) m).1
      (Fin.last k')
    have hcast : ∀ a : Fin (k' + 1),
        treeBox R x hx idx (.extend T' leaf) (Fin.last (k' + 1)) ≠
        treeBox R x hx idx (.extend T' leaf) a.castSucc := fun a hEq ↦ by
      have h := (hbi (Fin.last (k' + 1))).symm.trans ((congr_arg (boundaryIncidence · x
        (idx (Fin.last k'))) hEq).trans (hbi a.castSucc))
      rw [LabelledFullSimpleTree.leafLabelPath_extend_last, Fin.lastCases_last,
        LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_last] at h; omega
    intro m₁ m₂; induction m₁ using Fin.lastCases with
    | last =>
      induction m₂ using Fin.lastCases with
      | last => exact fun _ ↦ rfl
      | cast a₂ => exact fun h ↦ absurd h (hcast a₂)
    | cast a₁ =>
      induction m₂ using Fin.lastCases with
      | last => exact fun h ↦ absurd h.symm (hcast a₁)
      | cast a₂ =>
        intro hEq
        have h := (hbi a₁.castSucc).symm.trans ((congr_arg (boundaryIncidence · x
          (idx (Fin.last k'))) hEq).trans (hbi a₂.castSucc))
        rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_last,
          LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_last] at h
        rw [treeBox_extend_castSucc, treeBox_extend_castSucc] at hEq
        by_cases ha₁ : a₁ = leaf <;> by_cases ha₂ : a₂ = leaf
        · rw [ha₁, ha₂]
        · simp [ha₁, ha₂] at h
        · simp [ha₁, ha₂] at h
        · simp only [ha₁, ha₂, ↓reduceIte] at hEq; exact congr_arg Fin.castSucc (ih hidx' hEq)

/-- A tree partition of `k + 1` levels with injective `idx` has cardinality `k + 1`. -/
theorem treePartition_card {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    {idx : Fin k → Fin n} (hidx : Function.Injective idx) (T : LabelledFullSimpleTree k) :
    (treePartition R x hx idx T).card = k + 1 := by
  classical
  rw [treePartition_def, Finset.card_image_of_injective _ (treeBox_injective R x hx hidx T),
    Finset.card_univ, Fintype.card_fin]

/-- Geometric splitting formula for `treePartition R x hx idx (.extend T leaf)`. -/
theorem treePartition_extend {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    {idx : Fin (k + 1) → Fin n} (hidx : Function.Injective idx)
    (T : LabelledFullSimpleTree k) (leaf : Fin (k + 1)) :
    treePartition R x hx idx (.extend T leaf) =
      (by
        classical
        exact insert
          (halfBoxPos R x hx (treeBox R x hx (idx ∘ Fin.castSucc) T leaf) (idx (Fin.last k)))
          (insert
            (halfBoxNeg R x hx (treeBox R x hx (idx ∘ Fin.castSucc) T leaf) (idx (Fin.last k)))
            ((treePartition R x hx (idx ∘ Fin.castSucc) T).erase
              (treeBox R x hx (idx ∘ Fin.castSucc) T leaf)))) := by
  classical
  have hinj' := treeBox_injective R x hx (hidx.comp (Fin.castSucc_injective k)) T
  ext B; simp only [mem_treePartition_iff, Finset.mem_insert, Finset.mem_erase]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, ?_⟩
  · subst hm
    refine Fin.lastCases (Or.inl (treeBox_extend_last R x hx idx T leaf)) (fun m' ↦ ?_) m
    rw [treeBox_extend_castSucc]; by_cases hm' : m' = leaf
    · exact Or.inr (Or.inl (by simp [hm']))
    · simp only [hm', ↓reduceIte]; exact Or.inr (Or.inr ⟨fun h ↦ hm' (hinj' h), m', rfl⟩)
  · rintro (rfl | rfl | ⟨hBQ, m', rfl⟩)
    · exact ⟨Fin.last (k + 1), treeBox_extend_last R x hx idx T leaf⟩
    · exact ⟨leaf.castSucc, by simp⟩
    · exact ⟨m'.castSucc, by simp [show m' ≠ leaf from fun h ↦ hBQ (congr_arg _ h)]⟩

/-- The boundary vectors of `treePartition R x hx idx T` at `x` are `Finset.univ.image idx`. -/
theorem boundaryVecs_treePartition {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ) (hx : x ∈ Box.Ioo R)
    {idx : Fin k → Fin n} (hidx : Function.Injective idx) (T : LabelledFullSimpleTree k)
    (hpart : IsLocallyRegulatedPartition R (treePartition R x hx idx T))
    (hab : IsAbout R x (treePartition R x hx idx T)) :
    boundaryVecs (treePartition R x hx idx T : Set (Box (Fin n))) x =
      by classical exact Finset.univ.image idx := by
  classical
  ext c; rw [mem_boundaryVecs_iff_of_isAbout hpart.isCover hab, Finset.mem_image]
  refine ⟨fun ⟨Q, hQ, hne⟩ ↦ ?_, fun ⟨ℓ, _, hEq⟩ ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := mem_treePartition_iff.mp hQ; by_contra hnot
    exact hne ((boundaryIncidence_treeBox_eq R x hx hidx T m).2 c
      (fun ⟨ℓ, hEq⟩ ↦ hnot ⟨ℓ, Finset.mem_univ ℓ, hEq⟩))
  · subst hEq
    have hex : ∀ {k' : ℕ} (T' : LabelledFullSimpleTree k') (ℓ' : Fin k'),
        ∃ m : Fin (k' + 1), T'.leafLabelPath m ℓ' ≠ 0 := by
      intro k' T'; induction T' with
      | root => exact fun ℓ' ↦ ℓ'.elim0
      | @extend k'' T'' leaf ih =>
        exact Fin.lastCases ⟨Fin.last (k'' + 1), by
          rw [LabelledFullSimpleTree.leafLabelPath_extend_last, Fin.lastCases_last]; norm_num⟩
          fun ℓ'' ↦ let ⟨m', hm'⟩ := ih ℓ''; ⟨m'.castSucc, by
            rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_castSucc]
            exact hm'⟩
    obtain ⟨m, hm⟩ := hex T ℓ
    exact ⟨treeBox R x hx idx T m, mem_treePartition_iff.mpr ⟨m, rfl⟩,
      by rwa [(boundaryIncidence_treeBox_eq R x hx hidx T m).1 ℓ]⟩

/-- Every canonical tree partition `treePartition R x hx idx T` (with injective `idx`) is a
minimal locally regulated partition of `R` about `x`. -/
theorem isMinimalAbout_treePartition {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ)
    (hx : x ∈ Box.Ioo R) {idx : Fin k → Fin n} (hidx : Function.Injective idx)
    (T : LabelledFullSimpleTree k) :
    IsMinimalAbout R x (treePartition R x hx idx T) := by
  classical
  have hpart_hab : IsLocallyRegulatedPartition R (treePartition R x hx idx T) ∧
      IsAbout R x (treePartition R x hx idx T) := by
    induction T with
    | root =>
      rw [treePartition_root]
      have hcov : IsLocallyRegulatedCover R {R} := by rw [isLocallyRegulatedCover_def]; simp
      exact ⟨(isLocallyRegulatedPartition_def R {R}).mpr ⟨hcov, by simp⟩,
        (isAbout_iff_coords hcov).mpr ⟨hx, fun Q hQ _ ↦ by
          rw [Finset.mem_singleton.mp hQ]; exact ⟨Or.inr rfl, Or.inr rfl⟩⟩⟩
    | @extend k' T' leaf ih =>
      have hidx' : Function.Injective (idx ∘ Fin.castSucc) := hidx.comp (Fin.castSucc_injective k')
      obtain ⟨hpart', hab'⟩ := ih hidx'
      have hQ0 := (boundaryIncidence_treeBox_eq R x hx hidx' T' leaf).2 (idx (Fin.last k'))
        (fun ⟨ℓ', hEq⟩ ↦ (Fin.castSucc_ne_last ℓ') (hidx hEq))
      rw [treePartition_extend R x hx hidx T' leaf]
      obtain ⟨h1, h2, -⟩ :=
        splitBox_partition hpart' hab' (mem_treePartition_iff.mpr ⟨leaf, rfl⟩) hQ0
      exact ⟨h1, h2⟩
  refine (isMinimalAbout_def _ _ _).mpr ⟨hpart_hab.1, hpart_hab.2, ?_⟩
  rw [partitionNum_eq_card_of_isAbout hpart_hab.1.isCover hpart_hab.2,
    treePartition_card R x hx hidx T, boundaryRank_def,
    boundaryVecs_treePartition R x hx hidx T hpart_hab.1 hpart_hab.2,
    Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]

/-- Normalizing `treePartition R x hx idx T` yields `treePartition (unitBox n) 0 h0 idx T`. -/
theorem normalizeCover_treePartition {k : ℕ} (R : Box (Fin n)) (x : Fin n → ℝ)
    (hx : x ∈ Box.Ioo R) (idx : Fin k → Fin n) (T : LabelledFullSimpleTree k) :
    normalizeCover R x hx (treePartition R x hx idx T) =
      treePartition (unitBox n) 0 (mem_boxIoo_iff.mpr fun _ ↦ by simp) idx T := by
  classical
  have h0 : (0 : Fin n → ℝ) ∈ Box.Ioo (unitBox n) := mem_boxIoo_iff.mpr fun _ ↦ by simp
  have hcoord0 : ∀ c : Fin n, normalizeCoord R x c (x c) = 0 := fun c ↦ by
    rw [normalizeCoord_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), sub_self, zero_div]
  have hcoord_lo : ∀ c : Fin n, normalizeCoord R x c (R.lower c) = -1 := fun c ↦ by
    have h := congr_fun (congr_arg Box.lower (normalizeBoxEquiv_self R x hx)) c
    rwa [normalizeBoxEquiv_lower, unitBox_lower] at h
  have hcoord_up : ∀ c : Fin n, normalizeCoord R x c (R.upper c) = 1 := fun c ↦ by
    have h := congr_fun (congr_arg Box.upper (normalizeBoxEquiv_self R x hx)) c
    rwa [normalizeBoxEquiv_upper, unitBox_upper] at h
  have hnorm_box : ∀ {k' : ℕ} (idx' : Fin k' → Fin n) (T' : LabelledFullSimpleTree k')
      (m : Fin (k' + 1)),
      normalizeBoxEquiv R x hx (treeBox R x hx idx' T' m) = treeBox (unitBox n) 0 h0 idx' T' m := by
    intro k' idx' T'; induction T' with
    | root => intro _; rw [treeBox_root, treeBox_root, normalizeBoxEquiv_self]
    | @extend k'' T'' leaf ih =>
      intro m; refine Fin.lastCases ?_ (fun m' ↦ ?_) m
      · rw [treeBox_extend_last, treeBox_extend_last]
        refine box_ext (fun c ↦ ?_) (fun c ↦ ?_)
        · simp only [normalizeBoxEquiv_lower, halfBoxPos_lower, Pi.zero_apply]
          split_ifs with hc
          · exact hc ▸ hcoord0 _
          · rw [← normalizeBoxEquiv_lower R x hx, ih (idx' ∘ Fin.castSucc) leaf]
        · simp only [normalizeBoxEquiv_upper, halfBoxPos_upper, unitBox_upper]
          split_ifs with hc
          · exact hc ▸ hcoord_up _
          · rw [← normalizeBoxEquiv_upper R x hx, ih (idx' ∘ Fin.castSucc) leaf]
      · rw [treeBox_extend_castSucc, treeBox_extend_castSucc]
        by_cases hm' : m' = leaf
        · subst hm'; simp only [↓reduceIte]; refine box_ext (fun c ↦ ?_) (fun c ↦ ?_)
          · simp only [normalizeBoxEquiv_lower, halfBoxNeg_lower, unitBox_lower]
            split_ifs with hc
            · exact hc ▸ hcoord_lo _
            · rw [← normalizeBoxEquiv_lower R x hx, ih (idx' ∘ Fin.castSucc) m']
          · simp only [normalizeBoxEquiv_upper, halfBoxNeg_upper, Pi.zero_apply]
            split_ifs with hc
            · exact hc ▸ hcoord0 _
            · rw [← normalizeBoxEquiv_upper R x hx, ih (idx' ∘ Fin.castSucc) m']
        · simp only [hm', ↓reduceIte]; exact ih (idx' ∘ Fin.castSucc) m'
  ext B
  simp only [normalizeCover_def, Finset.mem_map, Equiv.coe_toEmbedding, mem_treePartition_iff]
  exact ⟨fun ⟨_, ⟨m, rfl⟩, h⟩ ↦ ⟨m, (hnorm_box idx T m).symm.trans h⟩,
    fun ⟨m, h⟩ ↦ ⟨treeBox R x hx idx T m, ⟨m, rfl⟩, (hnorm_box idx T m).trans h⟩⟩

/-- On `unitBox (m + 1)` about `0`, the tree partition for `k + 1` levels splits along `j₀ = idx 0`
into the disjoint union of its positive (`y j₀ ≥ 0`) and negative (`y j₀ ≤ 0`) halves, whose
projections onto `(unitBox (m + 1)).face j₀` are orthogonal minimal partitions. -/
theorem treePartition_unitBox_decomp {m k : ℕ} {idx : Fin (k + 1) → Fin (m + 1)}
    (hidx : Function.Injective idx) (T : LabelledFullSimpleTree (k + 1)) :
    let h0 : (0 : Fin (m + 1) → ℝ) ∈ Box.Ioo (unitBox (m + 1)) :=
      mem_boxIoo_iff.mpr fun _ ↦ by simp
    let Ps := treePartition (unitBox (m + 1)) 0 h0 idx T
    let j₀ := idx 0
    (∀ Q ∈ Ps, boundaryIncidence Q 0 j₀ ≠ 0) ∧
    IsOrthogonalAbout ((unitBox (m + 1)).face j₀) ((0 : Fin (m + 1) → ℝ) ∘ j₀.succAbove)
      (projBoxesPos Ps 0 j₀) (projBoxesNeg Ps 0 j₀) ∧
    (∀ Q ∈ boxesPos Ps 0 j₀,
      Box.Icc Q = {y ∈ Box.Icc (unitBox (m + 1)) |
        y ∘ j₀.succAbove ∈ Box.Icc (Q.face j₀) ∧ 0 ≤ y j₀}) ∧
    (∀ Q ∈ boxesNeg Ps 0 j₀,
      Box.Icc Q = {y ∈ Box.Icc (unitBox (m + 1)) |
        y ∘ j₀.succAbove ∈ Box.Icc (Q.face j₀) ∧ y j₀ ≤ 0}) ∧
    Ps = (by classical exact boxesPos Ps 0 j₀ ∪ boxesNeg Ps 0 j₀) := by
  classical
  intro h0 Ps j₀
  have hmin := isMinimalAbout_treePartition (unitBox (m + 1)) 0 h0 hidx T
  have hnozero : ∀ Q ∈ Ps, boundaryIncidence Q 0 j₀ ≠ 0 := fun Q hQ ↦ by
    obtain ⟨r, rfl⟩ := mem_treePartition_iff.mp hQ
    rw [(boundaryIncidence_treeBox_eq (unitBox (m + 1)) 0 h0 hidx T r).1 0]
    rcases T.leafLabelPath_zero_ne_zero r with h | h <;> rw [h] <;> norm_num
  have hhalf_icc : ∀ (Q : Box (Fin (m + 1))) (hQP : Q ∈ Ps) (lo hi : ℝ),
      Q.lower j₀ = lo → Q.upper j₀ = hi →
      Box.Icc Q = {y ∈ Box.Icc (unitBox (m + 1)) |
        y ∘ j₀.succAbove ∈ Box.Icc (Q.face j₀) ∧ lo ≤ y j₀ ∧ y j₀ ≤ hi} := by
    intro Q hQP lo hi hlo hup
    have hQsub := Box.le_iff_Icc.mp (hmin.isPartition.isCover.le_of_mem hQP)
    ext y; simp only [Set.mem_ofPred_eq, mem_boxIcc_iff]
    refine ⟨fun hy ↦ ⟨mem_boxIcc_iff.mp (hQsub (mem_boxIcc_iff.mpr hy)),
      fun c ↦ hy (j₀.succAbove c), by have := hy j₀; linarith, by have := hy j₀; linarith⟩,
      fun ⟨_, hyF, h1, h2⟩ c ↦ ?_⟩
    cases c using j₀.succAboveCases with
    | x => rw [hlo, hup]; exact ⟨h1, h2⟩
    | p a => exact hyF a
  refine ⟨hnozero, isOrthogonalAbout_projBoxesPos_projBoxesNeg hmin hnozero,
    fun Q hQ ↦ ?_, fun Q hQ ↦ ?_, ?_⟩
  · obtain ⟨hQP, hnem1⟩ := mem_boxesPos_iff.mp hQ
    have hQ1 : boundaryIncidence Q 0 j₀ = 1 := by
      rcases boundaryIncidence_mem_sign Q 0 j₀ with h | h | h
      · exact absurd h (hnozero Q hQP)
      · exact h
      · exact absurd h hnem1
    obtain ⟨hlo, hup⟩ :=
      (coords_of_boundaryIncidence hmin.isPartition.isCover hmin.isAbout hQP j₀).1 hQ1
    simp only [Pi.zero_apply, unitBox_upper] at hlo hup
    rw [hhalf_icc Q hQP 0 1 hlo hup]; ext y; simp only [Set.mem_ofPred_eq, mem_boxIcc_iff]
    exact ⟨fun ⟨hU, hF, h1, _⟩ ↦ ⟨hU, hF, h1⟩,
      fun ⟨hU, hF, h1⟩ ↦ ⟨hU, hF, h1, by simpa using (hU j₀).2⟩⟩
  · obtain ⟨hQP, hne1⟩ := mem_boxesNeg_iff.mp hQ
    have hQm1 : boundaryIncidence Q 0 j₀ = -1 := by
      rcases boundaryIncidence_mem_sign Q 0 j₀ with h | h | h
      · exact absurd h (hnozero Q hQP)
      · exact absurd h hne1
      · exact h
    obtain ⟨hlo, hup⟩ :=
      (coords_of_boundaryIncidence hmin.isPartition.isCover hmin.isAbout hQP j₀).2.1 hQm1
    simp only [Pi.zero_apply, unitBox_lower] at hlo hup
    rw [hhalf_icc Q hQP (-1) 0 hlo hup]; ext y; simp only [Set.mem_ofPred_eq, mem_boxIcc_iff]
    exact ⟨fun ⟨hU, hF, _, h2⟩ ↦ ⟨hU, hF, h2⟩,
      fun ⟨hU, hF, h2⟩ ↦ ⟨hU, hF, by simpa using (hU j₀).1, h2⟩⟩
  · ext Q; simp only [Finset.mem_union, mem_boxesPos_iff, mem_boxesNeg_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases h1 : boundaryIncidence Q 0 j₀ = -1
    · exact Or.inr ⟨h, by omega⟩
    · exact Or.inl ⟨h, h1⟩

/-- Theorem (`thm:minimalrep`): every minimal locally regulated partition `Ps` of `R` about `x`
with boundary rank `k = boundaryRank Ps x` equals `treePartition R x hx idx T` for some injective
`idx : Fin k → Fin n` and labelled full simple tree `T` of `k + 1` levels. -/
theorem exists_treePartition_of_isMinimalAbout {R : Box (Fin n)} {x : Fin n → ℝ}
    {Ps : Finset (Box (Fin n))} (hmin : IsMinimalAbout R x Ps) :
    ∃ (idx : Fin (boundaryRank (Ps : Set (Box (Fin n))) x) → Fin n)
      (T : LabelledFullSimpleTree (boundaryRank (Ps : Set (Box (Fin n))) x)),
      Function.Injective idx ∧ Ps = treePartition R x hmin.mem_boxIoo idx T := by
  have aux : ∀ k : ℕ, ∀ {Ps' : Finset (Box (Fin n))},
      (hmin' : IsMinimalAbout R x Ps') → boundaryRank (Ps' : Set (Box (Fin n))) x = k →
      ∃ (idx : Fin k → Fin n) (T : LabelledFullSimpleTree k),
        Function.Injective idx ∧ Ps' = treePartition R x hmin'.mem_boxIoo idx T := by
    intro k; induction k with
    | zero =>
      intro Ps' hmin' hk
      obtain ⟨Q, rfl⟩ := Finset.card_eq_one.mp (show Ps'.card = 1 by
        have := hmin'.card_eq_boundaryRank_add_one; omega)
      have hQR : Q = R := by
        have hIcc := hmin'.isPartition.isCover.biUnion_Icc
        simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at hIcc
        have hb := (Set.Icc_eq_Icc_iff (fun i ↦ (Q.lower_lt_upper i).le)).mp hIcc
        exact box_ext (fun i ↦ congr_fun hb.1 i) (fun i ↦ congr_fun hb.2 i)
      rcases hQR with rfl
      exact ⟨Fin.elim0, .root, fun a _ ↦ a.elim0, (treePartition_root Q x _ Fin.elim0).symm⟩
    | succ k' ih =>
      intro Ps' hmin' hk; classical
      have hpart' := hmin'.isPartition; have hab' := hmin'.isAbout; have hxR := hmin'.mem_boxIoo
      obtain ⟨j, P₁, P₂, hP₁, hP₂, hpair⟩ := exists_ejPair_of_isMinimalAbout hmin' (by omega)
      obtain ⟨A, B, hAP, hBP, hABpair, hAj, hBj⟩ : ∃ A B, A ∈ Ps' ∧ B ∈ Ps' ∧ IsEjPair x j A B ∧
          boundaryIncidence A x j = 1 ∧ boundaryIncidence B x j = -1 :=
        hpair.sign_cases.elim (fun ⟨h1, h2⟩ ↦ ⟨P₁, P₂, hP₁, hP₂, hpair, h1, h2⟩)
          fun ⟨h1, h2⟩ ↦ ⟨P₂, P₁, hP₂, hP₁, hpair.symm, h2, h1⟩
      set M := mergeEjPairBox A B
      set Qs : Finset (Box (Fin n)) := insert M ((Ps'.erase A).erase B)
      obtain ⟨hpartQ, habQ, -, hcardQ⟩ :=
        isLocallyRegulatedPartition_and_isAbout_mergeEjPair hpart' hab' hAP hBP hABpair
      change IsLocallyRegulatedPartition R Qs at hpartQ; change IsAbout R x Qs at habQ
      obtain ⟨-, hBother⟩ := boundaryVecs_mergeEjPair hpart' hab' hAP hBP hABpair
      have hj_in : j ∈ boundaryVecs (Ps' : Set (Box (Fin n))) x :=
        (mem_boundaryVecs_iff_of_isAbout hpart'.isCover hab' j).mpr ⟨A, hAP, by omega⟩
      have hrankQ_ge : k' ≤ boundaryRank (Qs : Set (Box (Fin n))) x := by
        have h1 := Finset.card_le_card (show (boundaryVecs (Ps' : Set (Box (Fin n))) x).erase j ⊆
            boundaryVecs (Qs : Set (Box (Fin n))) x from fun c hc ↦
          (hBother c (Finset.mem_erase.mp hc).1).mpr (Finset.mem_erase.mp hc).2)
        rw [Finset.card_erase_of_mem hj_in, ← boundaryRank_def, hk] at h1
        rw [boundaryRank_def]; omega
      have hrankQ_le : boundaryRank (Qs : Set (Box (Fin n))) x + 1 ≤ Qs.card := by
        have h := boundaryRank_add_one_le_partitionNum_of_isAbout hpartQ habQ
        rwa [partitionNum_eq_card_of_isAbout hpartQ.isCover habQ] at h
      have hcardP' : Ps'.card = k' + 2 := by have := hmin'.card_eq_boundaryRank_add_one; omega
      have hcardQ' : Qs.card + 1 = Ps'.card := hcardQ
      have hrankQ : boundaryRank (Qs : Set (Box (Fin n))) x = k' := by omega
      have hminQ : IsMinimalAbout R x Qs := (isMinimalAbout_def _ _ _).mpr ⟨hpartQ, habQ, by
        rw [partitionNum_eq_card_of_isAbout hpartQ.isCover habQ]; omega⟩
      have hj_notinQ : j ∉ boundaryVecs (Qs : Set (Box (Fin n))) x := fun hjQ ↦ by
        have hle := Finset.card_le_card (show boundaryVecs (Ps' : Set (Box (Fin n))) x ⊆
            boundaryVecs (Qs : Set (Box (Fin n))) x from fun c hc ↦ by
          by_cases hcj : c = j
          · exact hcj ▸ hjQ
          · exact (hBother c hcj).mpr hc)
        rw [← boundaryRank_def, ← boundaryRank_def, hk, hrankQ] at hle; omega
      obtain ⟨idx', T', hidx', hQeq⟩ := ih hminQ hrankQ
      have hMinQ : M ∈ Qs := Finset.mem_insert_self M _
      obtain ⟨leaf, hleaf⟩ := mem_treePartition_iff.mp (hQeq ▸ hMinQ)
      let idx : Fin (k' + 1) → Fin n := Fin.snoc idx' j
      have hj_not_range : j ∉ Set.range idx' := fun ⟨ℓ, hEq⟩ ↦ hj_notinQ (by
        rw [hQeq, boundaryVecs_treePartition R x hminQ.mem_boxIoo hidx' T'
          (hQeq ▸ hpartQ) (hQeq ▸ habQ)]
        exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, hEq⟩)
      have hidx : Function.Injective idx := fun a b hEq ↦ by
        induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => rfl
          | cast b' =>
            simp only [idx, Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact absurd ⟨b', hEq.symm⟩ hj_not_range
        | cast a' =>
          induction b using Fin.lastCases with
          | last =>
            simp only [idx, Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact absurd ⟨a', hEq⟩ hj_not_range
          | cast b' =>
            simp only [idx, Fin.snoc_castSucc] at hEq; exact congr_arg Fin.castSucc (hidx' hEq)
      obtain ⟨hposEq, hnegEq⟩ := halfBox_mergeEjPairBox hpart'.isCover hab' hAP hBP hABpair hAj hBj
      change halfBoxPos R x hxR M j = A at hposEq
      change halfBoxNeg R x hxR M j = B at hnegEq
      have hM_notin : M ∉ (Ps'.erase A).erase B := fun hMmem ↦ by
        have h1 : Qs.card = ((Ps'.erase A).erase B).card := Finset.card_insert_of_mem hMmem
        have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hABpair.ne.symm, hBP⟩)
        have h3 := Finset.card_erase_of_mem hAP; omega
      refine ⟨idx, .extend T' leaf, hidx, ?_⟩
      rw [treePartition_extend R x hxR hidx T' leaf]
      have hidx_comp : idx ∘ Fin.castSucc = idx' := funext fun i ↦ by simp [idx]
      have hidx_last : idx (Fin.last k') = j := by simp [idx]
      simp only [hidx_comp, hidx_last, hleaf, hposEq, hnegEq, ← hQeq]
      rw [show Qs.erase M = (Ps'.erase A).erase B from Finset.erase_insert hM_notin]
      ext X; simp only [Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun hX ↦ ?_, fun h ↦ by rcases h with rfl | rfl | ⟨-, -, hX⟩ <;> assumption⟩
      by_cases hXA : X = A
      · exact Or.inl hXA
      · by_cases hXB : X = B
        · exact Or.inr (Or.inl hXB)
        · exact Or.inr (Or.inr ⟨hXB, hXA, hX⟩)
  exact aux (boundaryRank (Ps : Set (Box (Fin n))) x) hmin rfl

end TreeRepresentation

end Papers.arxiv_2603_04693
