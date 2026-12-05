module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Matthew Menezes, C. Gregory Plaxton,
   "Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
   Implementation", arXiv:2607.16347 (v1), https://arxiv.org/abs/2607.16347. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16347.GreedyProps
public import PaperLib.Combinatorics.Matroid.Nested
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Combinatorics.Matroid.Sum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matroid Interpretation and Nested Structure of Processing-Time Tiers

This module formalizes Section 5 and Section 5.1
of Dean Matthew Menezes and C. Gregory Plaxton, *"Moore's Greedy Algorithm for Minimizing the Number
of Late Jobs: Structure and Implementation"* (`arXiv:2607.16347v1`), under standard Lean axioms:

* **Tier matroids**: `tierIndep`, `tierMatroid`, `tierMatroid_ground`,
  `tierMatroid_indep_coe_finset_iff`, `tierMatroid_isBase_coe_finset_iff`, and
  `instFiniteTierMatroid`.
* **Overall direct-sum matroid**:
  `overallIndep`, `overallIndep_subset_feasibleSubsets`, `overallMatroid`,
  `overallMatroid_ground`, `overallMatroid_indep_coe_finset_iff`, and `basesGreedy`.
* **Level function and incremental feasibility**: `level`, `addLevel`, `addLevelTwo`, and
  `addLevelThree`.
* **Nestedness of tier matroids**: `tierMatroid_eq_nestedMatroid` and
  `tierMatroid_isNested`.
* **Secondary-weight greedy optimality**: `greedySeq_min_secondary_weight`.

## Main declarations

* `tierIndep`, `tierMatroid`, `tierMatroid_ground`, `tierMatroid_indep_coe_finset_iff`,
  `tierMatroid_isBase_coe_finset_iff`, `instFiniteTierMatroid`.
* `overallIndep`, `overallIndep_subset_feasibleSubsets`, `overallMatroid`,
  `overallMatroid_ground`, `overallMatroid_indep_coe_finset_iff`, `basesGreedy`.
* `level`, `addLevel`, `addLevelTwo`, `addLevelThree`.
* `tierMatroid_eq_nestedMatroid`, `tierMatroid_isNested`, `greedySeq_min_secondary_weight`.

## Source correspondence

In `main.tex` (`arXiv:2607.16347v1`, Section 5 `\label{sec:matroid}`
and Section 5.1 `\label{sec:structure}`):

* Lemma 5.1 (`\label{lem:tierMatroid}`, `main.tex:867–917`): `tierIndep`, `tierMatroid`,
  `tierMatroid_ground`, `tierMatroid_indep_coe_finset_iff`,
  `tierMatroid_isBase_coe_finset_iff`, `instFiniteTierMatroid`.
* Lemma 5.2 (`\label{lem:matroidOverall}`, `main.tex:919–954`): `overallIndep`,
  `overallIndep_subset_feasibleSubsets`, `overallMatroid`, `overallMatroid_ground`,
  `overallMatroid_indep_coe_finset_iff`.
* Lemma 5.3 (`\label{lem:basesGreedy}`, `main.tex:956–964`): `basesGreedy`.
* Lemma 5.4 (`\label{lem:addLevel}`, `main.tex:970–982`): `level`, `addLevel`.
* Lemma 5.5 (`\label{lem:addLevelTwo}`, `main.tex:984–1014`): `addLevelTwo`.
* Lemma 5.6 (`\label{lem:addLevelThree}`, `main.tex:1016–1037`): `addLevelThree`.
* Theorem 1 (`\label{thm:level}`, `main.tex:1039–1082`): `tierMatroid_eq_nestedMatroid`,
  `tierMatroid_isNested`.
* Secondary-weight tie-breaking optimality (`main.tex:1085–1090`): `greedySeq_min_secondary_weight`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Function

namespace Papers.arxiv_2607_16347

/-! ### 1. Tier Matroid -/

/-- Independent sets `\mathcal{I}_{S,p} = \{X \subseteq S^{=p} \mid \exists Y \in \mathcal{B}_{S,p},
X \subseteq Y\}` of the tier-`p` matroid (`main.tex:867–871`). -/
@[expose] noncomputable def tierIndep (S : Finset Job) (p : ℝ) : Set (Finset Job) :=
  {X | X ⊆ tierEq S p ∧ ∃ Y ∈ tierBases S p, X ⊆ Y}

/-- Definitional formula for `tierIndep`. -/
theorem tierIndep_def (S : Finset Job) (p : ℝ) :
    tierIndep S p = {X | X ⊆ tierEq S p ∧ ∃ Y ∈ tierBases S p, X ⊆ Y} := rfl

@[simp, grind =] theorem mem_tierIndep_iff {S X : Finset Job} {p : ℝ} :
    X ∈ tierIndep S p ↔ X ⊆ tierEq S p ∧ ∃ Y ∈ tierBases S p, X ⊆ Y := Iff.rfl

theorem tierIndep_empty (S : Finset Job) (p : ℝ) : ∅ ∈ tierIndep S p := by
  obtain ⟨σ, hσ⟩ := sjfSet_nonempty S
  exact ⟨Finset.empty_subset _, tierEq (greedySeq σ) p,
    mem_tierBases_iff.mpr ⟨σ, hσ, rfl⟩, Finset.empty_subset _⟩

theorem tierIndep_subset {S X Y : Finset Job} {p : ℝ} (hY : Y ∈ tierIndep S p) (hXY : X ⊆ Y) :
    X ∈ tierIndep S p := by
  obtain ⟨hYsub, B, hB, hYB⟩ := mem_tierIndep_iff.mp hY
  exact mem_tierIndep_iff.mpr ⟨hXY.trans hYsub, B, hB, hXY.trans hYB⟩

theorem tierBases_subset_tierIndep {S B : Finset Job} {p : ℝ} (hB : B ∈ tierBases S p) :
    B ∈ tierIndep S p := by
  obtain ⟨σ, hσ, rfl⟩ := mem_tierBases_iff.mp hB
  refine mem_tierIndep_iff.mpr ⟨fun α hα ↦ ?_, tierEq (greedySeq σ) p,
    mem_tierBases_iff.mpr ⟨σ, hσ, rfl⟩, Finset.Subset.rfl⟩
  obtain ⟨hαG, hαp⟩ := mem_tierEq_iff.mp hα
  exact mem_tierEq_iff.mpr ⟨subset_of_mem_greedySets (mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩) hαG, hαp⟩

private lemma sjf_eq_filter_lt_append_ge (p : ℝ) :
    ∀ {σ : List Job}, IsSJF σ →
      σ = σ.filter (fun α ↦ α.p < p) ++ σ.filter (fun α ↦ p ≤ α.p)
  | [], _ => rfl
  | a :: as, hSJF => by
    rw [isSJF_iff, List.pairwise_cons] at hSJF
    by_cases hap : a.p < p
    · rw [List.filter_cons_of_pos (by simpa using hap),
        List.filter_cons_of_neg (by simpa using not_le.mpr hap), List.cons_append]
      congr 1
      exact sjf_eq_filter_lt_append_ge p (isSJF_iff.mpr hSJF.2)
    · have hpa : p ≤ a.p := not_lt.mp hap
      have hnone : as.filter (fun b ↦ b.p < p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact hap ((of_decide_eq_true hbp).trans_le' (hSJF.1 b hb))
      have hall : as.filter (fun b ↦ p ≤ b.p) = as := by
        rw [List.filter_eq_self]
        intro b hb
        simp only [decide_eq_true_eq]
        exact hpa.trans (hSJF.1 b hb)
      rw [List.filter_cons_of_neg (by simpa using hap),
        List.filter_cons_of_pos (by simpa using hpa), hnone, hall, List.nil_append]

private lemma greedySeqAux_filter_subset_of_subset {P : Job → Prop} [DecidablePred P] :
    ∀ {l : List Job} {G' G : Finset Job},
      l.Nodup → IsFeasible G → G' ⊆ G → (∀ α ∈ l, P α → α ∈ greedySeqAux G l) →
        greedySeqAux G' (l.filter P) ⊆ greedySeqAux G l
  | [], _, _, _, _, hsub, _ => by
    rw [List.filter_nil, greedySeqAux_nil, greedySeqAux_nil]
    exact hsub
  | a :: as, G', G, hnodup, hG, hsub, hacc => by
    rw [List.nodup_cons] at hnodup
    have hacc_tail : ∀ β ∈ as, P β → β ∈ greedySeqAux
        (if IsFeasible (insert a G) then insert a G else G) as := by
      intro β hβ hPβ
      have hm := hacc β (List.mem_cons_of_mem a hβ) hPβ
      rwa [greedySeqAux_cons] at hm
    by_cases hPa : P a
    · have haG : a ∈ greedySeqAux G (a :: as) := hacc a List.mem_cons_self hPa
      have hfeasG : IsFeasible (insert a G) := by
        rw [greedySeqAux_cons] at haG
        split_ifs at haG with hf
        · exact hf
        · by_cases ha_mem : a ∈ G
          · rwa [Finset.insert_eq_of_mem ha_mem]
          · exfalso
            have hm := greedySeqAux_subset_union G as haG
            rw [Finset.mem_union, List.mem_toFinset] at hm
            exact hm.elim ha_mem hnodup.1
      rw [List.filter_cons_of_pos (by simpa using hPa), greedySeqAux_cons, greedySeqAux_cons,
        ite_eq_left_iff.mpr fun h ↦ absurd hfeasG h]
      have hfeasG' : IsFeasible (insert a G') :=
        hfeasG.subset (Finset.insert_subset_insert a hsub)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hfeasG' h]
      exact greedySeqAux_filter_subset_of_subset hnodup.2 hfeasG
        (Finset.insert_subset_insert a hsub) (by simpa [hfeasG] using hacc_tail)
    · rw [List.filter_cons_of_neg (by simpa using hPa), greedySeqAux_cons]
      split_ifs with hf
      · exact greedySeqAux_filter_subset_of_subset hnodup.2 hf
          (hsub.trans (Finset.subset_insert a G)) (by simpa [hf] using hacc_tail)
      · exact greedySeqAux_filter_subset_of_subset hnodup.2 hG hsub (by simpa [hf] using hacc_tail)

private lemma exists_sjf_tierLt_union_eq {S X : Finset Job} {p : ℝ}
    (hX : X ∈ tierIndep S p) :
    ∃ σ ∈ sjfSet (tierLt S p ∪ X), tierEq (greedySeq σ) p = X := by
  classical
  obtain ⟨hXsub, B, hB, hXB⟩ := mem_tierIndep_iff.mp hX
  obtain ⟨σ_B, hσ_B, rfl⟩ := mem_tierBases_iff.mp hB
  obtain ⟨hsched_B, hSJF_B⟩ := mem_sjfSet_iff.mp hσ_B
  let R := tierLt S p ∪ X
  have hRS : R ⊆ S := Finset.union_subset (tierLt_subset S p) (hXsub.trans (tierEq_subset S p))
  let σ := σ_B.filter (fun α ↦ α ∈ R)
  have hσ_sjf : σ ∈ sjfSet R := by
    rw [mem_sjfSet_iff, isSchedule_iff]
    refine ⟨⟨hsched_B.nodup.filter _, fun α ↦ ?_⟩, hSJF_B.sublist List.filter_sublist⟩
    rw [List.mem_filter, decide_eq_true_eq, hsched_B.mem_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hRS h, h⟩⟩
  refine ⟨σ, hσ_sjf, ?_⟩
  ext α
  simp only [mem_tierEq_iff]
  refine ⟨fun ⟨hαG, hαp⟩ ↦ ?_, fun hαX ↦ ⟨?_, (mem_tierEq_iff.mp (hXsub hαX)).2⟩⟩
  · have hαR : α ∈ R :=
      ((mem_sjfSet_iff.mp hσ_sjf).1.mem_iff α).mp (List.mem_toFinset.mp (greedySeq_subset σ hαG))
    rcases Finset.mem_union.mp hαR with hlt | hmemX
    · exact absurd hαp (mem_tierLt_iff.mp hlt).2.ne
    · exact hmemX
  · have hαp : α.p = p := (mem_tierEq_iff.mp (hXsub hαX)).2
    have hαB : α ∈ tierEq (greedySeq σ_B) p := hXB hαX
    have hασ_B : α ∈ σ_B := (hsched_B.mem_iff α).mpr (hRS (Finset.mem_union_right _ hαX))
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hασ_B
    have hnodup_split : (l₁ ++ α :: l₂).Nodup := hsplit ▸ hsched_B.nodup
    have hSJF_split : IsSJF (l₁ ++ α :: l₂) := hsplit ▸ hSJF_B
    have hl₁_split :=
      sjf_eq_filter_lt_append_ge p (hSJF_split.sublist (List.sublist_append_left l₁ _))
    set l₁_lt := l₁.filter (fun β ↦ β.p < p)
    set l₁_eq := l₁.filter (fun β ↦ p ≤ β.p)
    have hl₁_filt : l₁.filter (fun β ↦ β ∈ R) = l₁_lt ++ l₁_eq.filter (fun β ↦ β ∈ X) := by
      conv_lhs => rw [hl₁_split, List.filter_append]
      congr 1
      · rw [List.filter_eq_self]
        intro β hβ
        rw [List.mem_filter, decide_eq_true_eq] at hβ
        simp only [decide_eq_true_eq, R, Finset.mem_union, mem_tierLt_iff]
        exact Or.inl ⟨(hsched_B.mem_iff β).mp (by simp [hsplit, hβ.1]), hβ.2⟩
      · dsimp only [l₁_eq]
        rw [List.filter_filter, List.filter_filter]
        refine List.filter_congr fun β _ ↦ ?_
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, R, Finset.mem_union, mem_tierLt_iff]
        exact ⟨fun ⟨hR, hge⟩ ↦ ⟨hR.resolve_left fun h' ↦ not_le.mpr h'.2 hge, hge⟩,
          fun ⟨hXβ, hge⟩ ↦ ⟨Or.inr hXβ, hge⟩⟩
    have hl₁_nodup : (l₁_lt ++ l₁_eq).Nodup := hl₁_split ▸ (List.nodup_append.mp hnodup_split).1
    have hacc_eq : ∀ β ∈ l₁_eq, β ∈ X → β ∈ greedySeqAux (greedySeq l₁_lt) l₁_eq := by
      intro β hβ hβX
      have hβl₁ : β ∈ l₁ := (List.mem_filter.mp hβ).1
      have hβG : β ∈ greedySeq (l₁ ++ α :: l₂) := by
        rw [← hsplit]
        exact (mem_tierEq_iff.mp (hXB hβX)).1
      rw [greedySeq_append] at hβG
      rcases Finset.mem_union.mp (greedySeqAux_subset_union _ _ hβG) with h1 | h2
      · rwa [hl₁_split, greedySeq_append] at h1
      · exfalso
        exact (List.nodup_append.mp hnodup_split).2.2 β hβl₁ β (List.mem_toFinset.mp h2) rfl
    have hsub_l₁ : greedySeq (l₁.filter (fun β ↦ β ∈ R)) ⊆ greedySeq l₁ := by
      rw [hl₁_filt, hl₁_split, greedySeq_append, greedySeq_append]
      exact greedySeqAux_filter_subset_of_subset (List.nodup_append.mp hl₁_nodup).2.1
        (isFeasible_greedySeq l₁_lt) Finset.Subset.rfl hacc_eq
    have hfeas_ins : IsFeasible (insert α (greedySeq l₁)) := by
      refine (mem_greedySeq_iff_of_split hnodup_split).mp ?_
      rw [← hsplit]
      exact (mem_tierEq_iff.mp hαB).1
    have hσ_split : σ = l₁.filter (fun β ↦ β ∈ R) ++ α :: l₂.filter (fun β ↦ β ∈ R) := by
      simp only [σ, hsplit, List.filter_append, List.filter_cons, decide_eq_true_eq,
        Finset.mem_union, hαX, or_true, ↓reduceIte, R]
    rw [hσ_split]
    exact (mem_greedySeq_iff_of_split (hσ_split ▸ (mem_sjfSet_iff.mp hσ_sjf).1.nodup)).mpr
      (hfeas_ins.subset (Finset.insert_subset_insert α hsub_l₁))

private lemma sjf_append_of_disjoint_of_le {R₁ R₂ : Finset Job} {σ₁ σ₂ : List Job} {p : ℝ}
    (hdisj : Disjoint R₁ R₂) (hσ₁ : σ₁ ∈ sjfSet R₁) (hσ₂ : σ₂ ∈ sjfSet R₂)
    (hp₁ : ∀ α ∈ R₁, α.p ≤ p) (hp₂ : ∀ β ∈ R₂, p ≤ β.p) :
    σ₁ ++ σ₂ ∈ sjfSet (R₁ ∪ R₂) := by
  obtain ⟨hsched₁, hSJF₁⟩ := mem_sjfSet_iff.mp hσ₁
  obtain ⟨hsched₂, hSJF₂⟩ := mem_sjfSet_iff.mp hσ₂
  rw [mem_sjfSet_iff, isSchedule_iff, isSJF_iff, List.pairwise_append]
  refine ⟨⟨?_, fun α ↦ ?_⟩, isSJF_iff.mp hSJF₁, isSJF_iff.mp hSJF₂, fun α hα β hβ ↦ ?_⟩
  · rw [List.nodup_append]
    exact ⟨hsched₁.nodup, hsched₂.nodup, fun x hx y hy hxy ↦
      Finset.disjoint_left.mp hdisj ((hsched₁.mem_iff x).mp hx) (hxy ▸ (hsched₂.mem_iff y).mp hy)⟩
  · rw [List.mem_append, Finset.mem_union, hsched₁.mem_iff, hsched₂.mem_iff]
  · exact (hp₁ α ((hsched₁.mem_iff α).mp hα)).trans (hp₂ β ((hsched₂.mem_iff β).mp hβ))

private lemma tierIndep_exchange {S X Y : Finset Job} {p : ℝ} (hS : IsJobSet S)
    (hX : X ∈ tierIndep S p) (hY : Y ∈ tierIndep S p) (hcard : X.card < Y.card) :
    ∃ y ∈ Y \ X, insert y X ∈ tierIndep S p := by
  obtain ⟨hXsub, _, _, _⟩ := mem_tierIndep_iff.mp hX
  obtain ⟨hYsub, _, _, _⟩ := mem_tierIndep_iff.mp hY
  obtain ⟨σ₁, hσ₁, hG₁⟩ := exists_sjf_tierLt_union_eq hX
  obtain ⟨σ₂, hσ₂⟩ := sjfSet_nonempty (Y \ X)
  let R := tierLt S p ∪ (X ∪ Y)
  have hRS : R ⊆ S :=
    Finset.union_subset (tierLt_subset S p)
      (Finset.union_subset (hXsub.trans (tierEq_subset S p)) (hYsub.trans (tierEq_subset S p)))
  have hR_eq : (tierLt S p ∪ X) ∪ (Y \ X) = R := by
    ext α; simp only [R, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj₁ : Disjoint (tierLt S p ∪ X) (Y \ X) := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    obtain ⟨hαY, hαX⟩ := Finset.mem_sdiff.mp h2
    rcases Finset.mem_union.mp h1 with hlt | hmemX
    · exact (mem_tierLt_iff.mp hlt).2.ne (mem_tierEq_iff.mp (hYsub hαY)).2
    · exact hαX hmemX
  have hσ₁₂ : σ₁ ++ σ₂ ∈ sjfSet R := hR_eq ▸ sjf_append_of_disjoint_of_le hdisj₁ hσ₁ hσ₂
    (fun α hα ↦ by
      rcases Finset.mem_union.mp hα with h1 | h2
      · exact (mem_tierLt_iff.mp h1).2.le
      · exact (mem_tierEq_iff.mp (hXsub h2)).2.le)
    (fun β hβ ↦ (mem_tierEq_iff.mp (hYsub (Finset.mem_sdiff.mp hβ).1)).2.ge)
  obtain ⟨σ₃, hσ₃⟩ := sjfSet_nonempty (S \ R)
  have hσ_all : (σ₁ ++ σ₂) ++ σ₃ ∈ sjfSet S := by
    have hunion : R ∪ (S \ R) = S := Finset.union_sdiff_of_subset hRS
    exact hunion ▸ sjf_append_of_disjoint_of_le Finset.disjoint_sdiff hσ₁₂ hσ₃
      (fun α hα ↦ by
        rcases Finset.mem_union.mp hα with h1 | h2
        · exact (mem_tierLt_iff.mp h1).2.le
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact (mem_tierEq_iff.mp (hXsub h2a)).2.le
          · exact (mem_tierEq_iff.mp (hYsub h2b)).2.le)
      (fun β hβ ↦ by
        obtain ⟨hβS, hβR⟩ := Finset.mem_sdiff.mp hβ
        by_contra hlt
        exact hβR (Finset.mem_union_left _ (mem_tierLt_iff.mpr ⟨hβS, not_le.mp hlt⟩)))
  set Z := tierEq (greedySeq (σ₁ ++ σ₂)) p
  have hXZ : X ⊆ Z := by
    rw [← hG₁]
    intro α hα
    obtain ⟨hαG, hαp⟩ := mem_tierEq_iff.mp hα
    exact mem_tierEq_iff.mpr ⟨greedySeq_prefix_subset ⟨σ₂, rfl⟩ hαG, hαp⟩
  have hZ_sub_XY : Z ⊆ X ∪ Y := by
    intro α hα
    obtain ⟨hαG, hαp⟩ := mem_tierEq_iff.mp hα
    have hαR : α ∈ R :=
      ((mem_sjfSet_iff.mp hσ₁₂).1.mem_iff α).mp (List.mem_toFinset.mp (greedySeq_subset _ hαG))
    rcases Finset.mem_union.mp hαR with hlt | hXY
    · exact absurd hαp (mem_tierLt_iff.mp hlt).2.ne
    · exact hXY
  have hZ_indep : Z ∈ tierIndep S p := by
    refine mem_tierIndep_iff.mpr ⟨hZ_sub_XY.trans (Finset.union_subset hXsub hYsub),
      tierEq (greedySeq ((σ₁ ++ σ₂) ++ σ₃)) p, mem_tierBases_iff.mpr ⟨_, hσ_all, rfl⟩, ?_⟩
    intro α hα
    obtain ⟨hαG, hαp⟩ := mem_tierEq_iff.mp hα
    exact mem_tierEq_iff.mpr ⟨greedySeq_prefix_subset ⟨σ₃, rfl⟩ hαG, hαp⟩
  obtain ⟨τ₁, hτ₁, hG₂⟩ := exists_sjf_tierLt_union_eq hY
  obtain ⟨τ₂, hτ₂⟩ := sjfSet_nonempty (X \ Y)
  have hR_eq' : (tierLt S p ∪ Y) ∪ (X \ Y) = R := by
    ext α; simp only [R, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj₂ : Disjoint (tierLt S p ∪ Y) (X \ Y) := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    obtain ⟨hαX, hαY⟩ := Finset.mem_sdiff.mp h2
    rcases Finset.mem_union.mp h1 with hlt | hmemY
    · exact (mem_tierLt_iff.mp hlt).2.ne (mem_tierEq_iff.mp (hXsub hαX)).2
    · exact hαY hmemY
  have hτ₁₂ : τ₁ ++ τ₂ ∈ sjfSet R := hR_eq' ▸ sjf_append_of_disjoint_of_le hdisj₂ hτ₁ hτ₂
    (fun α hα ↦ by
      rcases Finset.mem_union.mp hα with h1 | h2
      · exact (mem_tierLt_iff.mp h1).2.le
      · exact (mem_tierEq_iff.mp (hYsub h2)).2.le)
    (fun β hβ ↦ (mem_tierEq_iff.mp (hXsub (Finset.mem_sdiff.mp hβ).1)).2.ge)
  have hY_sub_τ : Y ⊆ tierEq (greedySeq (τ₁ ++ τ₂)) p := by
    rw [← hG₂]
    intro α hα
    obtain ⟨hαG, hαp⟩ := mem_tierEq_iff.mp hα
    exact mem_tierEq_iff.mpr ⟨greedySeq_prefix_subset ⟨τ₂, rfl⟩ hαG, hαp⟩
  have hdist : SameProcDist (greedySeq (σ₁ ++ σ₂)) (greedySeq (τ₁ ++ τ₂)) := by
    refine sameProcDist_of_mem_greedyPrefixSets (hS.subset hRS) le_rfl ?_ ?_
    · rw [greedyPrefixSets_rank_eq_greedySets (hS.subset hRS)]
      exact mem_greedySets_iff.mpr ⟨_, hσ₁₂, rfl⟩
    · rw [greedyPrefixSets_rank_eq_greedySets (hS.subset hRS)]
      exact mem_greedySets_iff.mpr ⟨_, hτ₁₂, rfl⟩
  have hZ_card : Y.card ≤ Z.card :=
    (Finset.card_le_card hY_sub_τ).trans_eq (hdist.tierEq_card_eq p).symm
  have hZX_ne : (Z \ X).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have := Finset.card_le_card hempty
    omega
  obtain ⟨y, hy⟩ := hZX_ne
  obtain ⟨hyZ, hyX⟩ := Finset.mem_sdiff.mp hy
  have hyY : y ∈ Y := (Finset.mem_union.mp (hZ_sub_XY hyZ)).resolve_left hyX
  exact ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hyX⟩,
    tierIndep_subset hZ_indep (Finset.insert_subset hyZ hXZ)⟩

/-- **Tier Matroid (`\label{lem:tierMatroid}`, `main.tex:873–917`)**: for a job-set `S` and `p > 0`,
`(\mathrm{tierEq}\ S\ p, \mathcal{I}_{S,p})` is a finite matroid on `Job` (totalized via
`Matroid.loopyOn` outside `IsJobSet S ∧ 0 < p` so its ground set is always
`(tierEq S p : Set Job)`). -/
noncomputable def tierMatroid (S : Finset Job) (p : ℝ) : Matroid Job := by
  classical
  exact if h : IsJobSet S ∧ 0 < p then
    (IndepMatroid.ofFinitaryCardAugment (tierEq S p : Set Job)
      (fun I : Set Job ↦ ∃ X : Finset Job, (X : Set Job) = I ∧ X ∈ tierIndep S p)
      ⟨∅, Finset.coe_empty, tierIndep_empty S p⟩
      (by
        rintro I J ⟨Y, rfl, hY⟩ hIJ
        have hIfin : I.Finite := Y.finite_toSet.subset hIJ
        refine ⟨hIfin.toFinset, hIfin.coe_toFinset, tierIndep_subset hY ?_⟩
        intro x hx
        exact hIJ (hIfin.mem_toFinset.mp hx))
      (by
        rintro I J ⟨X, rfl, hX⟩ _ ⟨Y, rfl, hY⟩ _ hcard
        rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hcard
        obtain ⟨y, hy, hins⟩ := tierIndep_exchange h.1 hX hY hcard
        obtain ⟨hyY, hyX⟩ := Finset.mem_sdiff.mp hy
        exact ⟨y, hyY, hyX, insert y X, Finset.coe_insert y X, hins⟩)
      (by
        intro I hfin
        have hIfin : I.Finite := by
          by_contra hinf
          obtain ⟨J, hJI, hJcard⟩ :=
            Set.Infinite.exists_subset_card_eq hinf ((tierEq S p).card + 1)
          obtain ⟨X, hXI, hXind⟩ := hfin J hJI J.finite_toSet
          have hXsub : X ⊆ tierEq S p := (mem_tierIndep_iff.mp hXind).1
          have hle := Finset.card_le_card hXsub
          have hXcard : X.card = J.card := by
            rw [← Set.ncard_coe_finset, hXI, Set.ncard_coe_finset]
          omega
        refine ⟨hIfin.toFinset, hIfin.coe_toFinset, ?_⟩
        obtain ⟨X, hXI, hXind⟩ := hfin I Set.Subset.rfl hIfin
        have heq : hIfin.toFinset = X := Finset.coe_inj.mp (hIfin.coe_toFinset.trans hXI.symm)
        rwa [heq])
      (by
        rintro I ⟨X, rfl, hX⟩
        exact Finset.coe_subset.mpr (mem_tierIndep_iff.mp hX).1)).matroid
  else
    Matroid.loopyOn (tierEq S p : Set Job)

@[simp] theorem tierMatroid_ground (S : Finset Job) (p : ℝ) :
    (tierMatroid S p).E = (tierEq S p : Set Job) := by
  unfold tierMatroid
  split_ifs <;> rfl

theorem tierMatroid_indep_coe_finset_iff {S X : Finset Job} (hS : IsJobSet S) {p : ℝ}
    (hp : 0 < p) :
    (tierMatroid S p).Indep (X : Set Job) ↔ X ∈ tierIndep S p := by
  simp only [tierMatroid, hS, hp, and_self, ↓reduceDIte, IndepMatroid.matroid_indep_iff]
  dsimp only [IndepMatroid.ofFinitaryCardAugment]
  exact ⟨fun ⟨Y, hYX, hY⟩ ↦ Finset.coe_inj.mp hYX ▸ hY, fun hX ↦ ⟨X, rfl, hX⟩⟩

theorem tierMatroid_isBase_coe_finset_iff {S B : Finset Job} (hS : IsJobSet S) {p : ℝ}
    (hp : 0 < p) :
    (tierMatroid S p).IsBase (B : Set Job) ↔ B ∈ tierBases S p := by
  rw [Matroid.isBase_iff_maximal_indep]
  constructor
  · rintro ⟨hBind, hmax⟩
    rw [tierMatroid_indep_coe_finset_iff hS hp] at hBind
    obtain ⟨_, Y, hY, hBY⟩ := mem_tierIndep_iff.mp hBind
    have hYind : (tierMatroid S p).Indep (Y : Set Job) :=
      (tierMatroid_indep_coe_finset_iff hS hp).mpr (tierBases_subset_tierIndep hY)
    have hYB : Y ⊆ B := Finset.coe_subset.mp (hmax hYind (Finset.coe_subset.mpr hBY))
    rwa [Finset.Subset.antisymm hBY hYB]
  · intro hB
    refine ⟨(tierMatroid_indep_coe_finset_iff hS hp).mpr (tierBases_subset_tierIndep hB),
      fun J hJind hBJ ↦ ?_⟩
    have hJfin : J.Finite :=
      (tierEq S p).finite_toSet.subset (tierMatroid_ground S p ▸ hJind.subset_ground)
    set Y := hJfin.toFinset
    have hYJ : (Y : Set Job) = J := hJfin.coe_toFinset
    have hBY : B ⊆ Y := Finset.coe_subset.mp (hYJ.symm ▸ hBJ)
    have hYind : Y ∈ tierIndep S p :=
      (tierMatroid_indep_coe_finset_iff hS hp).mp (hYJ.symm ▸ hJind)
    obtain ⟨_, B', hB', hYB'⟩ := mem_tierIndep_iff.mp hYind
    obtain ⟨σ₁, hσ₁, rfl⟩ := mem_tierBases_iff.mp hB
    obtain ⟨σ₂, hσ₂, rfl⟩ := mem_tierBases_iff.mp hB'
    have hdist : SameProcDist (greedySeq σ₁) (greedySeq σ₂) := by
      refine sameProcDist_of_mem_greedyPrefixSets hS le_rfl ?_ ?_
      · rw [greedyPrefixSets_rank_eq_greedySets hS]
        exact mem_greedySets_iff.mpr ⟨σ₁, hσ₁, rfl⟩
      · rw [greedyPrefixSets_rank_eq_greedySets hS]
        exact mem_greedySets_iff.mpr ⟨σ₂, hσ₂, rfl⟩
    have hcard_eq : (tierEq (greedySeq σ₁) p).card = (tierEq (greedySeq σ₂) p).card :=
      hdist.tierEq_card_eq p
    have hY_eq : tierEq (greedySeq σ₁) p = Y :=
      Finset.eq_of_subset_of_card_le hBY ((Finset.card_le_card hYB').trans_eq hcard_eq.symm)
    rw [← hYJ, ← hY_eq]

instance instFiniteTierMatroid (S : Finset Job) (p : ℝ) : (tierMatroid S p).Finite :=
  ⟨by rw [tierMatroid_ground]; exact (tierEq S p).finite_toSet⟩

/-! ### 2. Overall Direct-Sum Matroid -/

/-- Independent sets `\mathcal{I}_S = \{X \subseteq S \mid \forall p > 0,
X^{=p} \in \mathcal{I}_{S,p}\}` of the overall matroid (`main.tex:919–922`). -/
@[expose] noncomputable def overallIndep (S : Finset Job) : Set (Finset Job) :=
  {X | X ⊆ S ∧ ∀ p : ℝ, 0 < p → tierEq X p ∈ tierIndep S p}

/-- Definitional formula for `overallIndep`. -/
theorem overallIndep_def (S : Finset Job) :
    overallIndep S = {X | X ⊆ S ∧ ∀ p : ℝ, 0 < p → tierEq X p ∈ tierIndep S p} := rfl

@[simp, grind =] theorem mem_overallIndep_iff {S X : Finset Job} :
    X ∈ overallIndep S ↔ X ⊆ S ∧ ∀ p : ℝ, 0 < p → tierEq X p ∈ tierIndep S p := Iff.rfl

/-- **Lemma 5.2 (`\label{lem:matroidOverall}`, part 1)**: `overallIndep S ⊆ feasibleSubsets S`. -/
theorem overallIndep_subset_feasibleSubsets {S : Finset Job} (hS : IsJobSet S) :
    overallIndep S ⊆ feasibleSubsets S := by
  classical
  intro X hX
  obtain ⟨hXS, hXind⟩ := mem_overallIndep_iff.mp hX
  let BOf : ℝ → Finset Job := fun p ↦
    if hp : 0 < p then Classical.choose (mem_tierIndep_iff.mp (hXind p hp)).2 else ∅
  have hBOf_spec : ∀ p : ℝ, 0 < p → BOf p ∈ tierBases S p ∧ tierEq X p ⊆ BOf p := by
    intro p hp
    simp only [BOf, hp, ↓reduceDIte]
    exact Classical.choose_spec (mem_tierIndep_iff.mp (hXind p hp)).2
  let P := S.image Job.p
  let B := P.biUnion BOf
  have hB_sub_S : B ⊆ S := by
    intro α hα
    obtain ⟨p, hpP, hαB⟩ := Finset.mem_biUnion.mp hα
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hpP
    obtain ⟨σ, hσ, heq⟩ := mem_tierBases_iff.mp (hBOf_spec γ.p γ.hp).1
    rw [heq] at hαB
    exact (tierEq_subset S γ.p) (mem_tierEq_iff.mpr
      ⟨subset_of_mem_greedySets (mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩) (mem_tierEq_iff.mp hαB).1,
        (mem_tierEq_iff.mp hαB).2⟩)
  have hB_greedy : B ∈ greedySets S := by
    rw [tierOrthog hS]
    refine ⟨hB_sub_S, fun p hp ↦ ?_⟩
    by_cases hpP : p ∈ P
    · have htier_eq : tierEq B p = BOf p := by
        ext α
        simp only [mem_tierEq_iff, B, Finset.mem_biUnion]
        refine ⟨?_, fun hα ↦ ⟨⟨p, hpP, hα⟩, ?_⟩⟩
        · rintro ⟨⟨q, hqP, hαq⟩, rfl⟩
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hqP
          obtain ⟨σ, hσ, heq⟩ := mem_tierBases_iff.mp (hBOf_spec γ.p γ.hp).1
          rw [heq] at hαq
          have hqp : α.p = γ.p := (mem_tierEq_iff.mp hαq).2
          rw [hqp, heq]
          exact hαq
        · obtain ⟨σ, hσ, heq⟩ := mem_tierBases_iff.mp (hBOf_spec p hp).1
          rw [heq] at hα
          exact (mem_tierEq_iff.mp hα).2
      rw [htier_eq]
      exact (hBOf_spec p hp).1
    · have hB_empty : tierEq B p = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro α hα
        obtain ⟨hαB, hαp⟩ := mem_tierEq_iff.mp hα
        exact hpP (hαp ▸ Finset.mem_image_of_mem _ (hB_sub_S hαB))
      obtain ⟨σ, hσ⟩ := sjfSet_nonempty S
      have hG_empty : tierEq (greedySeq σ) p = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro α hα
        obtain ⟨hαG, hαp⟩ := mem_tierEq_iff.mp hα
        have hαS := subset_of_mem_greedySets (mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩) hαG
        exact hpP (hαp ▸ Finset.mem_image_of_mem _ hαS)
      rw [hB_empty]
      exact mem_tierBases_iff.mpr ⟨σ, hσ, hG_empty.symm⟩
  have hXB : X ⊆ B := by
    intro α hαX
    refine Finset.mem_biUnion.mpr ⟨α.p, Finset.mem_image_of_mem _ (hXS hαX), ?_⟩
    exact (hBOf_spec α.p α.hp).2 (mem_tierEq_iff.mpr ⟨hαX, rfl⟩)
  exact mem_feasibleSubsets_iff.mpr
    ⟨hXS, (isFeasible_of_mem_greedySets hB_greedy).subset hXB⟩

private lemma pairwise_disjoint_tierMatroid_ground (S : Finset Job) :
    Pairwise (Disjoint on fun p : {p : ℝ // 0 < p} ↦ (tierMatroid S p.1).E) := by
  intro p₁ p₂ hne
  rw [Function.onFun, tierMatroid_ground, tierMatroid_ground, Finset.disjoint_coe,
    Finset.disjoint_left]
  intro α hα₁ hα₂
  exact hne (Subtype.ext ((mem_tierEq_iff.mp hα₁).2.symm.trans (mem_tierEq_iff.mp hα₂).2))

private lemma iUnion_tierMatroid_ground (S : Finset Job) :
    (⋃ p : {p : ℝ // 0 < p}, (tierMatroid S p.1).E) = (S : Set Job) := by
  ext α
  simp only [Set.mem_iUnion, tierMatroid_ground, Finset.mem_coe, mem_tierEq_iff]
  exact ⟨fun ⟨_, hαS, _⟩ ↦ hαS, fun hαS ↦ ⟨⟨α.p, α.hp⟩, hαS, rfl⟩⟩

private lemma coe_inter_tierEq_of_subset {S X : Finset Job} (hXS : X ⊆ S) (p : ℝ) :
    ((X : Set Job) ∩ (tierEq S p : Set Job)) = ((tierEq X p : Finset Job) : Set Job) := by
  ext α
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_tierEq_iff]
  exact ⟨fun ⟨hαX, _, hαp⟩ ↦ ⟨hαX, hαp⟩, fun ⟨hαX, hαp⟩ ↦ ⟨hαX, hXS hαX, hαp⟩⟩

/-- **Overall Direct-Sum Matroid (`\label{lem:matroidOverall}`,
`main.tex:924–964`)**: direct sum `\mathcal{M}_S = \bigoplus_{p > 0} \mathcal{M}_{S,p}` on `S`. -/
noncomputable def overallMatroid (S : Finset Job) : Matroid Job :=
  Matroid.disjointSigma (fun p : {p : ℝ // 0 < p} ↦ tierMatroid S p.1)
    (pairwise_disjoint_tierMatroid_ground S)

@[simp] theorem overallMatroid_ground (S : Finset Job) :
    (overallMatroid S).E = (S : Set Job) := by
  rw [overallMatroid, Matroid.disjointSigma_ground_eq, iUnion_tierMatroid_ground]

/-- **Lemma 5.2 (`\label{lem:matroidOverall}`, part 2)**: finite-subset independence of
`overallMatroid S` coincides with `overallIndep S`. -/
theorem overallMatroid_indep_coe_finset_iff {S X : Finset Job} (hS : IsJobSet S) :
    (overallMatroid S).Indep (X : Set Job) ↔ X ∈ overallIndep S := by
  rw [overallMatroid, Matroid.disjointSigma_indep_iff, iUnion_tierMatroid_ground,
    Finset.coe_subset, mem_overallIndep_iff, and_comm]
  refine and_congr_right fun hXS ↦ ?_
  simp only [tierMatroid_ground, coe_inter_tierEq_of_subset hXS, Subtype.forall]
  exact forall₂_congr fun p hp ↦ tierMatroid_indep_coe_finset_iff hS hp

/-- **Lemma 5.3 (`\label{lem:basesGreedy}`, `main.tex:956–964`)**: the bases of `overallMatroid S`
are precisely `greedySets S`. -/
theorem basesGreedy {S B : Finset Job} (hS : IsJobSet S) :
    (overallMatroid S).IsBase (B : Set Job) ↔ B ∈ greedySets S := by
  rw [overallMatroid, Matroid.disjointSigma_isBase_iff, iUnion_tierMatroid_ground,
    Finset.coe_subset, tierOrthog hS, and_comm]
  refine and_congr_right fun hBS ↦ ?_
  simp only [tierMatroid_ground, coe_inter_tierEq_of_subset hBS, Subtype.forall]
  exact forall₂_congr fun p hp ↦ tierMatroid_isBase_coe_finset_iff hS hp

instance instFiniteOverallMatroid (S : Finset Job) : (overallMatroid S).Finite :=
  ⟨by rw [overallMatroid_ground]; exact S.finite_toSet⟩

/-! ### 3. Section 5.1: Level Function and Lemmas 5.4–5.6 -/

/-- Level `\mathrm{level}(X, \alpha) = \lfloor \mathrm{slack}(X, \alpha.d) / \alpha.p \rfloor`
of job `\alpha` relative to job-set `X` (`main.tex:970–972`). -/
@[expose] noncomputable def level (X : Finset Job) (α : Job) : ℤ :=
  ⌊slackAt X α.d / α.p⌋

/-- Definitional formula for `level`. -/
theorem level_def (X : Finset Job) (α : Job) :
    level X α = ⌊slackAt X α.d / α.p⌋ := rfl

theorem level_le_of_d_le (X : Finset Job) {α β : Job} (hd : α.d ≤ β.d) (hp : α.p = β.p) :
    level X α ≤ level X β := by
  rw [level_def, level_def, hp]
  exact Int.floor_mono (div_le_div_of_nonneg_right (slackAt_mono X hd) β.hp.le)

/-- **Lemma 5.4 (`\label{lem:addLevel}`, `main.tex:974–982`)**: for feasible `X` and
`α.id ∉ ids X`, `insert α X` is feasible if and only if `1 ≤ level X α`. -/
theorem addLevel {X : Finset Job} (hFeas : IsFeasible X) {α : Job} (hid : α.id ∉ ids X) :
    IsFeasible (insert α X) ↔ 1 ≤ level X α := by
  rw [feasibleToAdd hFeas hid, level_def, ← one_le_div α.hp]
  exact ⟨fun h ↦ Int.le_floor.mpr (by exact_mod_cast h),
    fun h ↦ by exact_mod_cast Int.le_floor.mp h⟩

/-- **Lemma 5.5 (`\label{lem:addLevelTwo}`, `main.tex:984–1014`)**: adjoining `α` with
`α.d ≤ β.d`, `α.p = β.p`, and `1 ≤ level X α` preserves feasibility and drops `level · β` by `1`. -/
theorem addLevelTwo {X : Finset Job} (hFeas : IsFeasible X) {α β : Job}
    (hab : α.id ≠ β.id) (ha : α.id ∉ ids X) (hb : β.id ∉ ids X)
    (hd : α.d ≤ β.d) (hp : α.p = β.p) (hlev : 1 ≤ level X α) :
    IsFeasible (insert α X) ∧ level (insert α X) β = level X β - 1 := by
  have _ := And.intro hab hb
  refine ⟨(addLevel hFeas ha).mpr hlev, ?_⟩
  have hαX : α ∉ X := notMem_of_id_notMem_ids ha
  rw [level_def, level_def, slackAt_insert_of_le hαX hd, hp,
    sub_div, div_self β.hp.ne', Int.floor_sub_one]

private lemma addLevelThree_aux {X : Finset Job} (hFeas : IsFeasible X) {k : ℕ}
    {α : Fin k → Job} (hinj : Function.Injective (fun j ↦ (α j).id))
    (hdisj : ∀ j, (α j).id ∉ ids X) (hd : Monotone (fun j ↦ (α j).d))
    (hp : ∀ i j, (α i).p = (α j).p) :
    ∀ {m : ℕ} (_ : m ≤ k),
      let Y := (Finset.univ.filter (fun j : Fin k ↦ j.val < m)).image α
      (IsFeasible (X ∪ Y) ↔ ∀ j : Fin k, j.val < m → ((j.val + 1 : ℕ) : ℤ) ≤ level X (α j)) ∧
      (IsFeasible (X ∪ Y) → ∀ j : Fin k, m ≤ j.val →
        level (X ∪ Y) (α j) = level X (α j) - (m : ℤ))
  | 0, _ => by
    have hY0 : (Finset.univ.filter (fun j : Fin k ↦ j.val < 0)).image α = ∅ := by ext; simp
    simp [hFeas]
  | m + 1, hm1 => by
    obtain ⟨ih_iff, ih_lev⟩ := addLevelThree_aux hFeas hinj hdisj hd hp (Nat.le_of_succ_le hm1)
    let i₀ : Fin k := ⟨m, hm1⟩
    set Y_m := (Finset.univ.filter (fun j : Fin k ↦ j.val < m)).image α
    set Y_m1 := (Finset.univ.filter (fun j : Fin k ↦ j.val < m + 1)).image α
    have hY_eq : Y_m1 = insert (α i₀) Y_m := by
      ext x
      simp only [Y_m1, Y_m, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr ⟨j, hlt, rfl⟩
        · exact Or.inl (congrArg α (Fin.ext heq))
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨i₀, Nat.lt_succ_self m, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    have hunion_eq : X ∪ Y_m1 = insert (α i₀) (X ∪ Y_m) := by
      rw [hY_eq, Finset.union_insert]
    have hid_i₀ : (α i₀).id ∉ ids (X ∪ Y_m) := by
      rw [ids_union, Finset.mem_union, not_or]
      refine ⟨hdisj i₀, ?_⟩
      rw [mem_ids_iff]
      rintro ⟨x, hx, hid_eq⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj_lt : j.val < m := (Finset.mem_filter.mp hj).2
      have hji : j = i₀ := hinj hid_eq
      rw [hji] at hj_lt
      exact Nat.lt_irrefl m hj_lt
    have hiff_m1 :
        IsFeasible (X ∪ Y_m1) ↔
          ∀ j : Fin k, j.val < m + 1 → ((j.val + 1 : ℕ) : ℤ) ≤ level X (α j) := by
      rw [hunion_eq]
      constructor
      · intro hFeas1
        have hFeas0 : IsFeasible (X ∪ Y_m) := hFeas1.subset (Finset.subset_insert _ _)
        have hlev0 : 1 ≤ level (X ∪ Y_m) (α i₀) := (addLevel hFeas0 hid_i₀).mp hFeas1
        rw [ih_lev hFeas0 i₀ le_rfl] at hlev0
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact ih_iff.mp hFeas0 j hlt
        · obtain rfl : j = i₀ := Fin.ext heq
          change ((m + 1 : ℕ) : ℤ) ≤ level X (α i₀)
          push_cast
          linarith
      · intro hall
        have hFeas0 : IsFeasible (X ∪ Y_m) :=
          ih_iff.mpr fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
        have hlev_i₀ : ((m + 1 : ℕ) : ℤ) ≤ level X (α i₀) := hall i₀ (Nat.lt_succ_self m)
        rw [addLevel hFeas0 hid_i₀, ih_lev hFeas0 i₀ le_rfl]
        push_cast at hlev_i₀
        linarith
    refine ⟨hiff_m1, fun hFeas1 j hj ↦ ?_⟩
    have hFeas0 : IsFeasible (X ∪ Y_m) :=
      (hunion_eq ▸ hFeas1).subset (Finset.subset_insert _ _)
    have hlt_ij : i₀ < j := Fin.lt_def.mpr (Nat.lt_of_succ_le hj)
    have hlev_i₀ : 1 ≤ level (X ∪ Y_m) (α i₀) :=
      (addLevel hFeas0 hid_i₀).mp (hunion_eq ▸ hFeas1)
    rw [hunion_eq,
      (addLevelTwo hFeas0 (fun h ↦ hlt_ij.ne (hinj h)) hid_i₀
        (fun hid_j ↦ by
          rw [ids_union, Finset.mem_union] at hid_j
          rcases hid_j with hX | hY
          · exact hdisj j hX
          · obtain ⟨x, hx, heq⟩ := mem_ids_iff.mp hY
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
            have hr_lt : r.val < m := (Finset.mem_filter.mp hr).2
            rw [hinj heq] at hr_lt
            omega)
        (hd hlt_ij.le) (hp i₀ j) hlev_i₀).2,
      ih_lev hFeas0 j (Nat.le_of_succ_le hj)]
    push_cast
    ring

/-- **Lemma 5.6 (`\label{lem:addLevelThree}`, `main.tex:1016–1037`)**: adjoining a sequence
`\alpha_1, \dots, \alpha_k` of equal-processing-time jobs in nondecreasing deadline order preserves
feasibility if and only if `\mathrm{level}(X, \alpha_j) \ge j` (`1`-indexed) for every `j`. -/
theorem addLevelThree {X : Finset Job} (hFeas : IsFeasible X) {k : ℕ}
    {α : Fin k → Job} (hinj : Function.Injective (fun j ↦ (α j).id))
    (hdisj : ∀ j, (α j).id ∉ ids X) (hd : Monotone (fun j ↦ (α j).d))
    (hp : ∀ i j, (α i).p = (α j).p) :
    IsFeasible (X ∪ Finset.univ.image α) ↔
      ∀ j : Fin k, ((j.val + 1 : ℕ) : ℤ) ≤ level X (α j) := by
  have huniv :
      (Finset.univ.filter (fun j : Fin k ↦ j.val < k)).image α = Finset.univ.image α := by
    congr 1
    ext j
    simp
  rw [← huniv]
  refine (addLevelThree_aux hFeas hinj hdisj hd hp le_rfl).1.trans ?_
  exact ⟨fun h j ↦ h j j.isLt, fun h j _ ↦ h j⟩

/-! ### 4. Theorem 1: Nestedness of Tier Matroids -/

private lemma tierEq_greedySeqAux_of_all_gt {X : Finset Job} {σ : List Job} {p : ℝ}
    (hgt : ∀ β ∈ σ, p < β.p) :
    tierEq (greedySeqAux X σ) p = tierEq X p := by
  ext α
  simp only [mem_tierEq_iff]
  constructor
  · rintro ⟨hα, rfl⟩
    rcases Finset.mem_union.mp (greedySeqAux_subset_union X σ hα) with hX | hσ
    · exact ⟨hX, rfl⟩
    · exact absurd (hgt α (List.mem_toFinset.mp hσ)) (lt_irrefl _)
  · rintro ⟨hX, rfl⟩
    exact ⟨subset_greedySeqAux X σ hX, rfl⟩

private lemma greedySeqAux_eq_union_of_isFeasible :
    ∀ {W : Finset Job} {l : List Job},
      IsFeasible (W ∪ l.toFinset) → greedySeqAux W l = W ∪ l.toFinset
  | W, [], _ => by simp
  | W, a :: as, hfeas => by
    have hins_sub : insert a W ⊆ W ∪ (a :: as).toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxW
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      · exact Finset.mem_union_left _ hxW
    have hins_feas : IsFeasible (insert a W) := hfeas.subset hins_sub
    have hunion_eq : insert a W ∪ as.toFinset = W ∪ (a :: as).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    rw [greedySeqAux_cons, ite_eq_left_iff.mpr fun h ↦ absurd hins_feas h,
      greedySeqAux_eq_union_of_isFeasible (hunion_eq ▸ hfeas), hunion_eq]

private lemma tierIndep_iff_isFeasible_union {S X Y : Finset Job} (hS : IsJobSet S) {p : ℝ}
    (hX : X ∈ greedySets (tierLt S p)) (hYA : Y ⊆ tierEq S p) :
    Y ∈ tierIndep S p ↔ IsFeasible (X ∪ Y) := by
  obtain ⟨σ_lt, hσ_lt, rfl⟩ := mem_greedySets_iff.mp hX
  obtain ⟨hsched_lt, hSJF_lt⟩ := mem_sjfSet_iff.mp hσ_lt
  constructor
  · intro hY
    obtain ⟨_, B, hB, hYB⟩ := mem_tierIndep_iff.mp hY
    obtain ⟨σ_B, hσ_B, rfl⟩ := mem_tierBases_iff.mp hB
    obtain ⟨hsched_B, hSJF_B⟩ := mem_sjfSet_iff.mp hσ_B
    let σ_ge := σ_B.filter (fun α ↦ p ≤ α.p)
    have hdisj : Disjoint (tierLt S p) (S.filter (fun α ↦ p ≤ α.p)) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      exact not_le.mpr (mem_tierLt_iff.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : tierLt S p ∪ S.filter (fun α ↦ p ≤ α.p) = S := by
      ext α
      simp only [Finset.mem_union, mem_tierLt_iff, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1),
        fun h ↦ (lt_or_ge α.p p).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩) (fun hge ↦ Or.inr ⟨h, hge⟩)⟩
    have hσ_ge_sjf : σ_ge ∈ sjfSet (S.filter (fun α ↦ p ≤ α.p)) := by
      rw [mem_sjfSet_iff, isSchedule_iff]
      refine ⟨⟨hsched_B.nodup.filter _, fun α ↦ ?_⟩, hSJF_B.sublist List.filter_sublist⟩
      rw [List.mem_filter, decide_eq_true_eq, hsched_B.mem_iff, Finset.mem_filter]
    have hσ_sjf : σ_lt ++ σ_ge ∈ sjfSet S := hunion ▸ sjf_append_of_disjoint_of_le hdisj hσ_lt
      hσ_ge_sjf (fun α hα ↦ (mem_tierLt_iff.mp hα).2.le) (fun β hβ ↦ (Finset.mem_filter.mp hβ).2)
    set G := greedySeq (σ_lt ++ σ_ge)
    have hG_greedy : G ∈ greedySets S := mem_greedySets_iff.mpr ⟨_, hσ_sjf, rfl⟩
    let Z := (G \ tierEq G p) ∪ tierEq (greedySeq σ_B) p
    have hZS : Z ⊆ S := Finset.union_subset
      (Finset.sdiff_subset.trans (subset_of_mem_greedySets hG_greedy))
      ((tierEq_subset _ p).trans
        (subset_of_mem_greedySets (mem_greedySets_iff.mpr ⟨σ_B, hσ_B, rfl⟩)))
    have hZ_greedy : Z ∈ greedySets S := by
      rw [tierOrthog hS]
      refine ⟨hZS, fun q hq ↦ ?_⟩
      by_cases hqp : q = p
      · subst hqp
        have htierZ : tierEq Z q = tierEq (greedySeq σ_B) q := by
          ext α
          simp only [Z, mem_tierEq_iff, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨?_, fun hα ↦ ⟨Or.inr hα, hα.2⟩⟩
          rintro ⟨⟨hαG, hnot⟩ | hB', hαq⟩
          · exact absurd ⟨hαG, hαq⟩ hnot
          · exact hB'
        rw [htierZ]
        exact mem_tierBases_iff.mpr ⟨σ_B, hσ_B, rfl⟩
      · have htierZ : tierEq Z q = tierEq G q := by
          ext α
          simp only [Z, mem_tierEq_iff, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨?_, fun ⟨hαG, hαq⟩ ↦ ⟨Or.inl ⟨hαG, fun hαp ↦ hqp
            (hαq.symm.trans hαp.2)⟩, hαq⟩⟩
          rintro ⟨⟨hαG, _⟩ | hB', hαq⟩
          · exact ⟨hαG, hαq⟩
          · exact absurd (hαq.symm.trans hB'.2) hqp
        rw [htierZ]
        rw [tierOrthog hS] at hG_greedy
        exact hG_greedy.2 q hq
    have hXY_sub_Z : greedySeq σ_lt ∪ Y ⊆ Z := by
      refine Finset.union_subset (fun α hα ↦ Finset.mem_union_left _ ?_)
        (hYB.trans Finset.subset_union_right)
      have hαlt := subset_of_mem_greedySets (mem_greedySets_iff.mpr ⟨σ_lt, hσ_lt, rfl⟩) hα
      exact Finset.mem_sdiff.mpr ⟨greedySeq_prefix_subset ⟨σ_ge, rfl⟩ hα,
        fun hαp ↦ (mem_tierLt_iff.mp hαlt).2.ne (mem_tierEq_iff.mp hαp).2⟩
    exact (isFeasible_of_mem_greedySets hZ_greedy).subset hXY_sub_Z
  · intro hfeas
    obtain ⟨σ_Y, hσ_Y⟩ := sjfSet_nonempty Y
    obtain ⟨hsched_Y, hSJF_Y⟩ := mem_sjfSet_iff.mp hσ_Y
    have hdisj₁ : Disjoint (tierLt S p) Y := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      exact (mem_tierLt_iff.mp h1).2.ne (mem_tierEq_iff.mp (hYA h2)).2
    have hσ₁₂ : σ_lt ++ σ_Y ∈ sjfSet (tierLt S p ∪ Y) :=
      sjf_append_of_disjoint_of_le hdisj₁ hσ_lt hσ_Y
        (fun α hα ↦ (mem_tierLt_iff.mp hα).2.le)
        (fun β hβ ↦ (mem_tierEq_iff.mp (hYA hβ)).2.ge)
    let R := tierLt S p ∪ Y
    have hRS : R ⊆ S := Finset.union_subset (tierLt_subset S p) (hYA.trans (tierEq_subset S p))
    obtain ⟨σ_rest, hσ_rest⟩ := sjfSet_nonempty (S \ R)
    have hunion : R ∪ (S \ R) = S := Finset.union_sdiff_of_subset hRS
    have hσ_all : (σ_lt ++ σ_Y) ++ σ_rest ∈ sjfSet S :=
      hunion ▸ sjf_append_of_disjoint_of_le Finset.disjoint_sdiff hσ₁₂ hσ_rest
        (fun α hα ↦ by
          rcases Finset.mem_union.mp hα with h1 | h2
          · exact (mem_tierLt_iff.mp h1).2.le
          · exact (mem_tierEq_iff.mp (hYA h2)).2.le)
        (fun β hβ ↦ by
          obtain ⟨hβS, hβR⟩ := Finset.mem_sdiff.mp hβ
          by_contra hlt
          exact hβR (Finset.mem_union_left _ (mem_tierLt_iff.mpr ⟨hβS, not_le.mp hlt⟩)))
    have hgreedy_mid : greedySeq (σ_lt ++ σ_Y) = greedySeq σ_lt ∪ Y := by
      rw [greedySeq_append, ← hsched_Y.toFinset_eq]
      exact greedySeqAux_eq_union_of_isFeasible (hsched_Y.toFinset_eq.symm ▸ hfeas)
    refine mem_tierIndep_iff.mpr ⟨hYA, tierEq (greedySeq ((σ_lt ++ σ_Y) ++ σ_rest)) p,
      mem_tierBases_iff.mpr ⟨_, hσ_all, rfl⟩, fun α hαY ↦ ?_⟩
    refine mem_tierEq_iff.mpr ⟨greedySeq_prefix_subset ⟨σ_rest, rfl⟩ ?_,
      (mem_tierEq_iff.mp (hYA hαY)).2⟩
    rw [hgreedy_mid]
    exact Finset.mem_union_right _ hαY

/-- **Theorem 1 (`\label{thm:level}`, explicit nested representation, `main.tex:1045–1082`)**:
for any job-set `S`, positive real `p`, and `X ∈ greedySets (tierLt S p)`, `tierMatroid S p` equals
`Matroid.nestedMatroid (tierEq S p : Set Job) L hL (fun i ↦ i.val)` with
`L i = {α ∈ (tierEq S p : Set Job) | level X α ≤ (i.val : ℤ)}`. -/
theorem tierMatroid_eq_nestedMatroid {S X : Finset Job} (hS : IsJobSet S) {p : ℝ} (hp : 0 < p)
    (hX : X ∈ greedySets (tierLt S p))
    (hL : Monotone (fun i : Fin ((tierEq S p).card + 1) ↦
      {α ∈ (tierEq S p : Set Job) | level X α ≤ (i.val : ℤ)})) :
    tierMatroid S p =
      Matroid.nestedMatroid (tierEq S p : Set Job)
        (fun i : Fin ((tierEq S p).card + 1) ↦
          {α ∈ (tierEq S p : Set Job) | level X α ≤ (i.val : ℤ)})
        hL (fun i : Fin ((tierEq S p).card + 1) ↦ i.val) := by
  classical
  set A := tierEq S p
  let L : Fin (A.card + 1) → Set Job :=
    fun i ↦ {α ∈ (A : Set Job) | level X α ≤ (i.val : ℤ)}
  refine Matroid.ext_indep ?_ fun I hIA ↦ ?_
  · change (tierMatroid S p).E = (A : Set Job)
    rw [tierMatroid_ground]
  rw [tierMatroid_ground] at hIA
  have hIfin : I.Finite := A.finite_toSet.subset hIA
  set Y := hIfin.toFinset
  have hYI : (Y : Set Job) = I := hIfin.coe_toFinset
  have hYA : Y ⊆ A := Finset.coe_subset.mp (hYI.symm ▸ hIA)
  rw [← hYI, tierMatroid_indep_coe_finset_iff hS hp,
    Matroid.nestedMatroid_indep_coe_finset_iff_filter (A : Set Job) L hL]
  rw [and_iff_right (hYI.symm ▸ hIA), tierIndep_iff_isFeasible_union hS hX hYA]
  let l := Scheduling.eddSort Job.d Y.toList
  have hl_perm : l.Perm Y.toList := Scheduling.eddSort_perm Job.d Y.toList
  have hl_nodup : l.Nodup := (Finset.nodup_toList Y).perm hl_perm.symm
  have hl_len : l.length = Y.card := hl_perm.length_eq.trans (Finset.length_toList Y)
  have hl_edd : l.Pairwise (fun u v ↦ u.d ≤ v.d) :=
    Scheduling.isEDD_iff.mp (Scheduling.isEDD_eddSort Job.d Y.toList)
  let α : Fin Y.card → Job := fun j ↦ l[j.val]'(hl_len.symm ▸ j.isLt)
  have hα_inj : Function.Injective α := fun i j hij ↦
    Fin.ext ((hl_nodup.getElem_inj_iff).mp hij)
  have hα_mem : ∀ j : Fin Y.card, α j ∈ Y := fun j ↦
    Finset.mem_toList.mp (hl_perm.mem_iff.mp (List.getElem_mem _))
  have hα_img : Finset.univ.image α = Y := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ hα_mem j, fun hxY ↦ ?_⟩
    obtain ⟨idx, hidx, hidx_eq⟩ :=
      List.mem_iff_getElem.mp (hl_perm.mem_iff.mpr (Finset.mem_toList.mpr hxY))
    exact ⟨⟨idx, hl_len ▸ hidx⟩, hidx_eq⟩
  have hα_id_inj : Function.Injective (fun j ↦ (α j).id) := by
    intro i j hij
    exact hα_inj (isJobSet_iff.mp hS _ (tierEq_subset S p (hYA (hα_mem i))) _
      (tierEq_subset S p (hYA (hα_mem j))) hij)
  have hα_disj : ∀ j : Fin Y.card, (α j).id ∉ ids X := by
    intro j hid
    obtain ⟨β, hβX, heq⟩ := mem_ids_iff.mp hid
    have hβlt := subset_of_mem_greedySets hX hβX
    have heq_job := isJobSet_iff.mp hS (α j) (tierEq_subset S p (hYA (hα_mem j))) β
      (tierLt_subset S p hβlt) heq.symm
    exact (mem_tierLt_iff.mp hβlt).2.ne
      (heq_job ▸ (mem_tierEq_iff.mp (hYA (hα_mem j))).2)
  have hα_mono_d : Monotone (fun j ↦ (α j).d) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hl_edd i.val j.val
        (hl_len.symm ▸ i.isLt) (hl_len.symm ▸ j.isLt) (Fin.lt_def.mp hlt)
  have hα_eq_p : ∀ i j : Fin Y.card, (α i).p = (α j).p := fun i j ↦
    (mem_tierEq_iff.mp (hYA (hα_mem i))).2.trans (mem_tierEq_iff.mp (hYA (hα_mem j))).2.symm
  have hα_mono_lev : Monotone (fun j ↦ level X (α j)) := fun i j hij ↦
    level_le_of_d_le X (hα_mono_d hij) (hα_eq_p i j)
  rw [← hα_img,
    addLevelThree (isFeasible_of_mem_greedySets hX) hα_id_inj hα_disj hα_mono_d hα_eq_p,
    hα_img]
  constructor
  · intro hlev i
    by_contra hnot
    rw [not_le] at hnot
    have hi_lt_Y : i.val < Y.card :=
      lt_of_lt_of_le hnot (Finset.card_filter_le _ _)
    let j₀ : Fin Y.card := ⟨i.val, hi_lt_Y⟩
    have hj₀_lev : ((i.val + 1 : ℕ) : ℤ) ≤ level X (α j₀) := hlev j₀
    have hfilt_sub :
        Y.filter (fun β ↦ β ∈ L i) ⊆
          (Finset.univ.filter (fun j : Fin Y.card ↦ j.val < i.val)).image α := by
      intro β hβ
      obtain ⟨hβY, hβL⟩ := Finset.mem_filter.mp hβ
      have hβ_lev : level X β ≤ (i.val : ℤ) := hβL.2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hα_img.symm ▸ hβY)
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_contra hge
      have hle_lev := hj₀_lev.trans (hα_mono_lev (Fin.le_iff_val_le_val.mpr (not_lt.mp hge)))
      push_cast at hle_lev
      linarith
    have hcard_idx :
        (Finset.univ.filter (fun j : Fin Y.card ↦ j.val < i.val)).card ≤ i.val := by
      let emb : Fin i.val ↪ Fin Y.card :=
        ⟨fun r ↦ ⟨r.val, lt_trans r.isLt hi_lt_Y⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hbij :
          Finset.univ.filter (fun j : Fin Y.card ↦ j.val < i.val) =
            (Finset.univ : Finset (Fin i.val)).map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hle_final := (Finset.card_le_card hfilt_sub).trans
      ((Finset.card_image_le).trans hcard_idx)
    omega
  · intro hcap j
    by_contra hnot
    rw [not_le] at hnot
    have hj_lt_A : j.val < A.card := lt_of_lt_of_le j.isLt (Finset.card_le_card hYA)
    let i₀ : Fin (A.card + 1) := ⟨j.val, Nat.lt_succ_of_lt hj_lt_A⟩
    let idxSet : Finset (Fin Y.card) := Finset.univ.filter (fun r : Fin Y.card ↦ r.val ≤ j.val)
    have himg_sub : idxSet.image α ⊆ Y.filter (fun β ↦ β ∈ L i₀) := by
      intro β hβ
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hβ
      have hrj : r ≤ j := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨hα_mem r, hYA (hα_mem r), ?_⟩
      exact (hα_mono_lev hrj).trans
        (by change level X (α j) ≤ (j.val : ℤ); push_cast at hnot; linarith)
    have hidx_card : idxSet.card = j.val + 1 := by
      let emb : Fin (j.val + 1) ↪ Fin Y.card :=
        ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt j.isLt)⟩,
          fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hbij : idxSet = (Finset.univ : Finset (Fin (j.val + 1))).map emb := by
        ext r
        simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hr ↦ ⟨⟨r.val, Nat.lt_succ_of_le hr⟩, Fin.ext rfl⟩,
          fun ⟨s, hs⟩ ↦ hs ▸ Nat.lt_succ_iff.mp s.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hle_cap := (Finset.card_le_card himg_sub).trans (hcap i₀)
    rw [Finset.card_image_of_injective _ hα_inj, hidx_card] at hle_cap
    change j.val + 1 ≤ j.val at hle_cap
    omega

/-- **Theorem 1 (`\label{thm:level}`, `main.tex:1045–1049`)**: for any job-set `S` and any
positive real `p`, `tierMatroid S p` is a nested matroid. -/
theorem tierMatroid_isNested {S : Finset Job} (hS : IsJobSet S) {p : ℝ} (hp : 0 < p) :
    (tierMatroid S p).IsNested := by
  obtain ⟨X, hX⟩ := greedySets_nonempty (tierLt S p)
  set A := tierEq S p
  let L : Fin (A.card + 1) → Set Job :=
    fun i ↦ {α ∈ (A : Set Job) | level X α ≤ (i.val : ℤ)}
  have hL : Monotone L := fun i j hij α ⟨hαA, hαlev⟩ ↦
    ⟨hαA, hαlev.trans (Int.ofNat_le.mpr (Fin.le_iff_val_le_val.mp hij))⟩
  rw [tierMatroid_eq_nestedMatroid hS hp hX hL]
  exact Matroid.isNested_nestedMatroid (A : Set Job) L hL (fun i ↦ i.val)

/-! ### 5. Secondary-Weight Greedy Optimality (`main.tex:1085–1090`) -/

private lemma sjf_eq_filter_lt_append_eq_append_gt (p : ℝ) :
    ∀ {σ : List Job}, IsSJF σ →
      σ = σ.filter (fun α ↦ α.p < p) ++
            (σ.filter (fun α ↦ α.p = p) ++ σ.filter (fun α ↦ p < α.p))
  | [], _ => rfl
  | a :: as, hSJF => by
    rw [isSJF_iff, List.pairwise_cons] at hSJF
    rcases lt_trichotomy a.p p with hlt | heq | hgt
    · rw [List.filter_cons_of_pos (by simpa using hlt),
        List.filter_cons_of_neg (by simpa using hlt.ne),
        List.filter_cons_of_neg (by simpa using not_lt.mpr hlt.le), List.cons_append]
      congr 1
      exact sjf_eq_filter_lt_append_eq_append_gt p (isSJF_iff.mpr hSJF.2)
    · have hnone_lt : as.filter (fun b ↦ b.p < p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact not_lt.mpr (heq ▸ hSJF.1 b hb) (of_decide_eq_true hbp)
      rw [List.filter_cons_of_neg (by simp [heq]), hnone_lt,
        List.filter_cons_of_pos (by simp [heq]),
        List.filter_cons_of_neg (by simp [heq]), List.nil_append, List.cons_append]
      congr 1
      have ih := sjf_eq_filter_lt_append_eq_append_gt p (isSJF_iff.mpr hSJF.2)
      rw [hnone_lt, List.nil_append] at ih
      exact ih
    · have hnone_lt : as.filter (fun b ↦ b.p < p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact not_lt.mpr (hgt.le.trans (hSJF.1 b hb)) (of_decide_eq_true hbp)
      have hnone_eq : as.filter (fun b ↦ b.p = p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hbp
        exact (hgt.trans_le (hSJF.1 b hb)).ne' (of_decide_eq_true hbp)
      have hall_gt : as.filter (fun b ↦ p < b.p) = as := by
        rw [List.filter_eq_self]
        intro b hb
        simp only [decide_eq_true_eq]
        exact hgt.trans_le (hSJF.1 b hb)
      rw [List.filter_cons_of_neg (by simpa using not_lt.mpr hgt.le), hnone_lt,
        List.filter_cons_of_neg (by simpa using hgt.ne'), hnone_eq,
        List.filter_cons_of_pos (by simpa using hgt), hall_gt, List.nil_append, List.nil_append]

private lemma greedySeqAux_eq_union_greedyChain {S A : Finset Job} {p : ℝ} (hS : IsJobSet S)
    (hA : A = tierEq S p) (hp : 0 < p) {X₀ : Finset Job} (hX₀ : X₀ ∈ greedySets (tierLt S p))
    {l : List Job} (hl_nodup : l.Nodup) (hl_mem : ∀ α, α ∈ l ↔ α ∈ A)
    (τ : Fin A.card ≃ ↥A) (hτ : ∀ (i : Fin A.card) (hi : i.val < l.length), (τ i).1 = l[i.val]'hi) :
    ∀ {m : ℕ} (hm : m ≤ A.card),
      greedySeqAux X₀ (l.take m) =
        X₀ ∪ (greedyChain
          {U : Finset ↥A | ((tierMatroid S p).restrictSubtype (A : Set Job)).Indep (U : Set ↥A)}
          τ ⟨m, Nat.lt_succ_of_le hm⟩).map (Function.Embedding.subtype _)
  | 0, _ => by simp
  | m + 1, hm1 => by
    classical
    let ℐ : Set (Finset ↥A) :=
      {U | ((tierMatroid S p).restrictSubtype (A : Set Job)).Indep (U : Set ↥A)}
    have hl_toFinset : l.toFinset = A := by
      ext α; rw [List.mem_toFinset, hl_mem]
    have hl_len : l.length = A.card := by
      rw [← List.toFinset_card_of_nodup hl_nodup, hl_toFinset]
    have hm_lt_l : m < l.length := hl_len.symm ▸ hm1
    have ih :=
      greedySeqAux_eq_union_greedyChain hS hA hp hX₀ hl_nodup hl_mem τ hτ (Nat.le_of_succ_le hm1)
    let i : Fin A.card := ⟨m, hm1⟩
    set I_m := greedyChain ℐ τ i.castSucc
    set Y_m := I_m.map (Function.Embedding.subtype _)
    have hYm_sub : Y_m ⊆ A := fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact u.prop
    have hτi_val : (τ i).1 = l[m]'hm_lt_l := hτ i hm_lt_l
    have htake_eq : l.take (m + 1) = l.take m ++ [l[m]'hm_lt_l] :=
      List.take_succ_eq_append_getElem hm_lt_l
    rw [htake_eq, greedySeqAux_append, ih, greedySeqAux_cons, greedySeqAux_nil]
    have hsucc_idx :
        (⟨m + 1, Nat.lt_succ_of_le hm1⟩ : Fin (A.card + 1)) = i.succ := rfl
    rw [hsucc_idx, greedyChain_succ ℐ τ i]
    have hcond_iff :
        IsFeasible (insert (l[m]'hm_lt_l) (X₀ ∪ Y_m)) ↔
          insert (τ i) I_m ∈ ℐ := by
      have hunion_ins : insert (l[m]'hm_lt_l) (X₀ ∪ Y_m) = X₀ ∪ insert (l[m]'hm_lt_l) Y_m := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      have hmap_ins :
          (insert (τ i) I_m).map (Function.Embedding.subtype (· ∈ (A : Set Job))) =
            insert (l[m]'hm_lt_l) Y_m := by
        ext x; simp [Y_m, hτi_val]
      have hins_sub_A : insert (l[m]'hm_lt_l) Y_m ⊆ tierEq S p :=
        hA ▸ Finset.insert_subset ((hl_mem _).mp (List.getElem_mem hm_lt_l)) hYm_sub
      rw [hunion_ins, ← tierIndep_iff_isFeasible_union hS hX₀ hins_sub_A]
      simp only [ℐ, Set.mem_ofPred_eq, Matroid.restrictSubtype_indep_iff,
        ← Function.Embedding.coe_subtype, ← Finset.coe_map,
        tierMatroid_indep_coe_finset_iff hS hp]
      rw [hmap_ins]
    change
      (if IsFeasible (insert (l[m]'hm_lt_l) (X₀ ∪ Y_m)) then
        insert (l[m]'hm_lt_l) (X₀ ∪ Y_m)
      else X₀ ∪ Y_m) =
        X₀ ∪ (if insert (τ i) I_m ∈ ℐ then insert (τ i) I_m else I_m).map
          (Function.Embedding.subtype _)
    by_cases h1 : IsFeasible (insert (l[m]'hm_lt_l) (X₀ ∪ Y_m))
    · have h2 : insert (τ i) I_m ∈ ℐ := hcond_iff.mp h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        Finset.map_insert, Function.Embedding.coe_subtype, hτi_val]
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · have h2 : insert (τ i) I_m ∉ ℐ := fun h ↦ h1 (hcond_iff.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- **Secondary-weight greedy optimality (`main.tex:1085–1090`)**: if `σ ∈ sjfSet S` breaks
processing-time ties by nondecreasing secondary weight `w : Job → ℝ`, then `greedySeq σ` minimizes
total secondary weight among all members of `greedySets S`. -/
theorem greedySeq_min_secondary_weight {S : Finset Job} (hS : IsJobSet S) (w : Job → ℝ)
    {σ : List Job} (hσ : σ ∈ sjfSet S)
    (hw : σ.Pairwise (fun α β ↦ α.p = β.p → w α ≤ w β))
    {B : Finset Job} (hB : B ∈ greedySets S) :
    ∑ α ∈ greedySeq σ, w α ≤ ∑ α ∈ B, w α := by
  classical
  obtain ⟨hsched, hSJF⟩ := mem_sjfSet_iff.mp hσ
  have hG_greedy : greedySeq σ ∈ greedySets S := mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩
  have hGS : greedySeq σ ⊆ S := subset_of_mem_greedySets hG_greedy
  have hBS : B ⊆ S := subset_of_mem_greedySets hB
  let P := S.image Job.p
  have hsum_G : ∑ α ∈ greedySeq σ, w α = ∑ p ∈ P, ∑ α ∈ tierEq (greedySeq σ) p, w α := by
    have hbi : P.biUnion (tierEq (greedySeq σ)) = greedySeq σ := by
      ext α
      simp only [Finset.mem_biUnion, mem_tierEq_iff, P, Finset.mem_image]
      exact ⟨fun ⟨_, _, hα, _⟩ ↦ hα, fun hα ↦ ⟨α.p, ⟨α, hGS hα, rfl⟩, hα, rfl⟩⟩
    conv_lhs => rw [← hbi]
    refine Finset.sum_biUnion fun p₁ _ p₂ _ hpq ↦ Finset.disjoint_left.mpr fun α h1 h2 ↦ ?_
    exact hpq ((mem_tierEq_iff.mp h1).2.symm.trans (mem_tierEq_iff.mp h2).2)
  have hsum_B : ∑ α ∈ B, w α = ∑ p ∈ P, ∑ α ∈ tierEq B p, w α := by
    have hbi : P.biUnion (tierEq B) = B := by
      ext α
      simp only [Finset.mem_biUnion, mem_tierEq_iff, P, Finset.mem_image]
      exact ⟨fun ⟨_, _, hα, _⟩ ↦ hα, fun hα ↦ ⟨α.p, ⟨α, hBS hα, rfl⟩, hα, rfl⟩⟩
    conv_lhs => rw [← hbi]
    refine Finset.sum_biUnion fun p₁ _ p₂ _ hpq ↦ Finset.disjoint_left.mpr fun α h1 h2 ↦ ?_
    exact hpq ((mem_tierEq_iff.mp h1).2.symm.trans (mem_tierEq_iff.mp h2).2)
  rw [hsum_G, hsum_B]
  refine Finset.sum_le_sum fun p hpP ↦ ?_
  obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hpP
  set p := γ.p
  have hp : 0 < p := γ.hp
  set A := tierEq S p
  set M := tierMatroid S p
  let l := σ.filter (fun α ↦ α.p = p)
  have hl_nodup : l.Nodup := hsched.nodup.filter _
  have hl_mem : ∀ α, α ∈ l ↔ α ∈ A := by
    intro α
    simp only [l, List.mem_filter, decide_eq_true_eq, hsched.mem_iff, A, mem_tierEq_iff]
  have hl_toFinset : l.toFinset = A := by
    ext α; rw [List.mem_toFinset, hl_mem]
  have hl_len : l.length = A.card := by
    rw [← List.toFinset_card_of_nodup hl_nodup, hl_toFinset]
  let f : Fin A.card → ↥A := fun i ↦
    ⟨l[i.val]'(hl_len.symm ▸ i.isLt), (hl_mem _).mp (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext ((hl_nodup.getElem_inj_iff).mp (congrArg Subtype.val hij))
  have hcard_eq : Fintype.card (Fin A.card) = Fintype.card ↥A := by
    simp
  let τ : Fin A.card ≃ ↥A :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
  have hτ_mono : Monotone (fun i : Fin A.card ↦ w (τ i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpw_l : l.Pairwise (fun α β ↦ w α ≤ w β) :=
        (hw.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab ↦
          hab ((mem_tierEq_iff.mp ((hl_mem a).mp ha)).2.trans
            (mem_tierEq_iff.mp ((hl_mem b).mp hb)).2.symm)
      exact List.pairwise_iff_getElem.mp hpw_l i.val j.val
        (hl_len.symm ▸ i.isLt) (hl_len.symm ▸ j.isLt) (Fin.lt_def.mp hlt)
  let σ_lt := σ.filter (fun α ↦ α.p < p)
  let σ_gt := σ.filter (fun α ↦ p < α.p)
  have hσ_split : σ = (σ_lt ++ l) ++ σ_gt := by
    have hs := sjf_eq_filter_lt_append_eq_append_gt p hSJF
    simpa [σ_lt, l, σ_gt, List.append_assoc] using hs
  have hσ_lt_sjf : σ_lt ∈ sjfSet (tierLt S p) := by
    rw [mem_sjfSet_iff, isSchedule_iff]
    refine ⟨⟨hsched.nodup.filter _, fun α ↦ ?_⟩, hSJF.sublist List.filter_sublist⟩
    simp only [σ_lt, List.mem_filter, decide_eq_true_eq, hsched.mem_iff, mem_tierLt_iff]
  have hX₀_greedy : greedySeq σ_lt ∈ greedySets (tierLt S p) :=
    mem_greedySets_iff.mpr ⟨σ_lt, hσ_lt_sjf, rfl⟩
  have hG_step := greedySeqAux_eq_union_greedyChain hS rfl hp hX₀_greedy hl_nodup hl_mem τ
    (fun i hi ↦ rfl) le_rfl
  rw [List.take_of_length_le hl_len.le, ← greedySeq_append] at hG_step
  have htierG_eq : tierEq (greedySeq σ) p = M.greedyFinsetOn A τ := by
    have hgt_prop : ∀ β ∈ σ_gt, p < β.p := fun β hβ ↦
      (List.mem_filter.mp hβ).2 |> of_decide_eq_true
    rw [hσ_split, greedySeq_append, tierEq_greedySeqAux_of_all_gt hgt_prop, hG_step]
    ext α
    simp only [mem_tierEq_iff, Finset.mem_union, M, Matroid.greedyFinsetOn_def]
    constructor
    · rintro ⟨h1 | h2, hαp⟩
      · exact absurd hαp (mem_tierLt_iff.mp (subset_of_mem_greedySets hX₀_greedy h1)).2.ne
      · exact h2
    · intro h2
      refine ⟨Or.inr h2, ?_⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h2
      exact (mem_tierEq_iff.mp u.prop).2
  have hB_base : M.IsBase ((tierEq B p : Finset Job) : Set Job) := by
    rw [tierMatroid_isBase_coe_finset_iff hS hp]
    rw [tierOrthog hS] at hB
    exact hB.2 p hp
  rw [htierG_eq]
  exact M.sum_greedyFinsetOn_le_sum_of_isBase (by rw [tierMatroid_ground]) hτ_mono hB_base

end Papers.arxiv_2607_16347
