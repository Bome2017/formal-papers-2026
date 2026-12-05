module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Bounds.Basic

import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.Compact

/-!
# Borel-Measurable Lexicographic Optimization Selectors

Constructs canonical Borel-measurable lexicographic minimizers (`lexArgmin`) and maximizers
(`lexArgmax`) over a nonempty compact subset `K₀ ⊆ EuclideanSpace ℝ (Fin d)` for parameter-indexed
families `φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ` that are measurable in `ω` on `K₀` and continuous
on `K₀` for each `ω`. Used in `OnlineZOEG` to select measurable best responses `\bar{z}_k` for the
online duality-gap theorems (`\label{eq:eqon1}`, `\label{eq:eqon2}` in `\label{th:on}`,
`arXiv:2601.21243v5`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2601_21243

private def lexMinSlice {d : ℕ} {Ω : Type*} (K₀ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))
  | 0, ω => {x ∈ K₀ | IsMinOn (φ ω) K₀ x}
  | k + 1, ω =>
      if hk : k < d then
        {x ∈ lexMinSlice K₀ φ k ω | IsMinOn (fun x ↦ x ⟨k, hk⟩) (lexMinSlice K₀ φ k ω) x}
      else lexMinSlice K₀ φ k ω

private lemma isCompact_nonempty_isMinOn_subset {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCne : C.Nonempty) (hCcomp : IsCompact C) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContinuousOn h C) :
    ({x ∈ C | IsMinOn h C x}).Nonempty ∧ IsCompact {x ∈ C | IsMinOn h C x} := by
  obtain ⟨x₀, hx₀, hmin⟩ := hCcomp.exists_isMinOn hCne hh
  have heq : {x ∈ C | IsMinOn h C x} = Subtype.val '' ((C.domRestrict h) ⁻¹' Iic (h x₀)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Set.mem_Iic,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hxC, hmx⟩ ↦ ⟨hxC, hmx hx₀⟩,
      fun ⟨hxC, hle⟩ ↦ ⟨hxC, fun y hy ↦ hle.trans (hmin hy)⟩⟩
  have hcl : IsClosed {x ∈ C | IsMinOn h C x} := by
    rw [heq]
    exact (hCcomp.isClosed.isClosedEmbedding_subtypeVal).isClosed_iff_image_isClosed.mp
      (isClosed_Iic.preimage hh.domRestrict)
  exact ⟨⟨x₀, hx₀, hmin⟩, hCcomp.of_isClosed_subset hcl fun _ hx ↦ hx.1⟩

private lemma lexMinSlice_subset_of_le {d : ℕ} {Ω : Type*}
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} {φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (ω : Ω) :
    ∀ {j k : ℕ}, j ≤ k → lexMinSlice K₀ φ k ω ⊆ lexMinSlice K₀ φ j ω := by
  intro j k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih =>
    refine Set.Subset.trans (fun x hx ↦ ?_) ih
    rw [lexMinSlice] at hx
    split_ifs at hx
    · exact hx.1
    · exact hx

private lemma lexMinSlice_nonempty_compact_sub {d : ℕ} {Ω : Type*}
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    {φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ ω, ContinuousOn (φ ω) K₀)
    (k : ℕ) (ω : Ω) :
    (lexMinSlice K₀ φ k ω).Nonempty ∧ IsCompact (lexMinSlice K₀ φ k ω) ∧
      lexMinSlice K₀ φ k ω ⊆ K₀ := by
  induction k with
  | zero =>
    obtain ⟨hne, hc⟩ := isCompact_nonempty_isMinOn_subset hKne hKcomp (hφ ω)
    exact ⟨hne, hc, fun _ hx ↦ hx.1⟩
  | succ k ih =>
    rcases ih with ⟨hne, hc, hsub⟩
    rw [lexMinSlice]
    split_ifs with hk
    · obtain ⟨hne', hc'⟩ := isCompact_nonempty_isMinOn_subset hne hc
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨k, hk⟩).continuousOn
      exact ⟨hne', hc', fun _ hx ↦ hsub hx.1⟩
    · exact ⟨hne, hc, hsub⟩

private lemma lexMinSlice_unique_at_dim {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ lexMinSlice K₀ φ d ω) (hx₂ : x₂ ∈ lexMinSlice K₀ φ d ω) : x₁ = x₂ := by
  ext i
  have hi_le : i.val + 1 ≤ d := i.isLt
  have h1 := lexMinSlice_subset_of_le ω hi_le hx₁
  have h2 := lexMinSlice_subset_of_le ω hi_le hx₂
  rw [lexMinSlice, dite_eq_left i.isLt] at h1 h2
  exact le_antisymm (h1.2 h2.1) (h2.2 h1.1)

private lemma exists_countable_dense_seq_of_compact_nonempty {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hCne : C.Nonempty) (hCcomp : IsCompact C) :
    ∃ seq : ℕ → EuclideanSpace ℝ (Fin d), (∀ n, seq n ∈ C) ∧ C ⊆ closure (Set.range seq) := by
  obtain ⟨t, ht_sub, ht_cnt, ht_dense⟩ := hCcomp.exists_countable_dense_subset
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, closure_empty, Set.subset_empty_iff] at ht_dense
    exact hCne.ne_empty ht_dense
  obtain ⟨seq, hseq⟩ := ht_cnt.exists_eq_range ht_ne
  refine ⟨seq, fun n ↦ ht_sub (hseq ▸ Set.mem_range_self n), hseq ▸ ht_dense⟩

private lemma lt_isMinOn_iff_exists_rat_seq {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (seq : ℕ → EuclideanSpace ℝ (Fin d)) (hseq_mem : ∀ n, seq n ∈ C)
    (hseq_dense : C ⊆ closure (Set.range seq))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContinuousOn h C) {q : ℚ} :
    (∃ x ∈ C, h x < (q : ℝ)) ↔ ∃ n : ℕ, h (seq n) < (q : ℝ) := by
  refine ⟨fun ⟨x, hxC, hxq⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨seq n, hseq_mem n, hn⟩⟩
  obtain ⟨U, hU_open, hxU, hU_sub⟩ :=
    mem_nhdsWithin.mp ((hh x hxC).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hxq))
  obtain ⟨_, hU_mem, n, rfl⟩ := mem_closure_iff.mp (hseq_dense hxC) U hU_open hxU
  exact ⟨n, hU_sub ⟨hU_mem, hseq_mem n⟩⟩

private lemma measurableSet_lexMinSlice_inter_base {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    {φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : ∀ x ∈ K₀, Measurable (fun ω ↦ φ ω x))
    (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hFcomp : IsCompact F) (hFsub : F ⊆ K₀) :
    MeasurableSet {ω | (lexMinSlice K₀ φ 0 ω ∩ F).Nonempty} := by
  by_cases hFne : F.Nonempty
  · obtain ⟨dK, hdK_mem, hdK_dense⟩ := exists_countable_dense_seq_of_compact_nonempty hKne hKcomp
    obtain ⟨dF, hdF_mem, hdF_dense⟩ := exists_countable_dense_seq_of_compact_nonempty hFne hFcomp
    have hiff : ∀ ω : Ω, (lexMinSlice K₀ φ 0 ω ∩ F).Nonempty ↔
        ∀ q : ℚ, (∃ m : ℕ, φ ω (dK m) < (q : ℝ)) → ∃ n : ℕ, φ ω (dF n) < (q : ℝ) := by
      intro ω
      have hFK : ContinuousOn (φ ω) F := (hφ_cont ω).mono hFsub
      obtain ⟨xK, hxK_mem, hxK_min⟩ := hKcomp.exists_isMinOn hKne (hφ_cont ω)
      obtain ⟨xF, hxF_mem, hxF_min⟩ := hFcomp.exists_isMinOn hFne hFK
      constructor
      · rintro ⟨x, ⟨_, hxmin⟩, hxF⟩ q ⟨m, hm⟩
        have hlt : φ ω xF < (q : ℝ) := (hxF_min hxF).trans_lt ((hxmin (hdK_mem m)).trans_lt hm)
        exact (lt_isMinOn_iff_exists_rat_seq dF hdF_mem hdF_dense hFK).mp ⟨xF, hxF_mem, hlt⟩
      · intro hcut
        have hle : φ ω xF ≤ φ ω xK := by
          by_contra hgt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_of_not_ge hgt)
          obtain ⟨m, hm⟩ := (lt_isMinOn_iff_exists_rat_seq dK hdK_mem hdK_dense
            (hφ_cont ω)).mp ⟨xK, hxK_mem, hq1⟩
          obtain ⟨n, hn⟩ := hcut q ⟨m, hm⟩
          exact (hq2.trans_le (hxF_min (hdF_mem n))).not_gt hn
        exact ⟨xF, ⟨hFsub hxF_mem, fun y hy ↦ hle.trans (hxK_min hy)⟩, hxF_mem⟩
    rw [show {ω | (lexMinSlice K₀ φ 0 ω ∩ F).Nonempty} =
        ⋂ q : ℚ, (⋃ m : ℕ, {ω | φ ω (dK m) < (q : ℝ)})ᶜ ∪
          (⋃ n : ℕ, {ω | φ ω (dF n) < (q : ℝ)}) by
      ext ω; simp only [Set.mem_ofPred_eq, hiff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, imp_iff_not_or, not_exists]]
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.union (MeasurableSet.compl ?_) ?_
    · exact MeasurableSet.iUnion fun m ↦ measurableSet_lt (hφ_meas (dK m) (hdK_mem m))
        measurable_const
    · exact MeasurableSet.iUnion fun n ↦ measurableSet_lt (hφ_meas (dF n) (hFsub (hdF_mem n)))
        measurable_const
  · rw [Set.not_nonempty_iff_eq_empty.mp hFne]
    simp

private lemma measurableSet_lexMinSlice_inter {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    {φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : ∀ x ∈ K₀, Measurable (fun ω ↦ φ ω x))
    (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) (k : ℕ) :
    ∀ F : Set (EuclideanSpace ℝ (Fin d)), IsCompact F → F ⊆ K₀ →
      MeasurableSet {ω | (lexMinSlice K₀ φ k ω ∩ F).Nonempty} := by
  induction k with
  | zero => exact fun F hFcomp hFsub ↦
      measurableSet_lexMinSlice_inter_base hKne hKcomp hφ_meas hφ_cont hFcomp hFsub
  | succ k ih =>
    intro F hFcomp hFsub
    by_cases hk : k < d
    · let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x ⟨k, hk⟩
      have hh_cont : Continuous h := PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨k, hk⟩
      let Kcut : ℚ → Set (EuclideanSpace ℝ (Fin d)) := fun q ↦ K₀ ∩ h ⁻¹' Set.Iic (q : ℝ)
      let Fcut : ℚ → Set (EuclideanSpace ℝ (Fin d)) := fun q ↦ F ∩ h ⁻¹' Set.Iic (q : ℝ)
      have hKcut_comp (q : ℚ) : IsCompact (Kcut q) :=
        hKcomp.inter_right (isClosed_Iic.preimage hh_cont)
      have hFcut_comp (q : ℚ) : IsCompact (Fcut q) :=
        hFcomp.inter_right (isClosed_Iic.preimage hh_cont)
      have hiff : ∀ ω : Ω, (lexMinSlice K₀ φ (k + 1) ω ∩ F).Nonempty ↔
          (lexMinSlice K₀ φ k ω ∩ F).Nonempty ∧
            ∀ q : ℚ, (lexMinSlice K₀ φ k ω ∩ Kcut q).Nonempty →
              (lexMinSlice K₀ φ k ω ∩ Fcut q).Nonempty := by
        intro ω
        rw [lexMinSlice, dite_eq_left hk]
        obtain ⟨_, hScomp, hSsub⟩ := lexMinSlice_nonempty_compact_sub hKne hKcomp hφ_cont k ω
        constructor
        · rintro ⟨x, ⟨hxS, hxmin⟩, hxF⟩
          exact ⟨⟨x, hxS, hxF⟩, fun q ⟨y, hyS, _, hyq⟩ ↦ ⟨x, hxS, hxF, (hxmin hyS).trans hyq⟩⟩
        · rintro ⟨hSFne, hcut⟩
          have hSFcomp : IsCompact (lexMinSlice K₀ φ k ω ∩ F) := hScomp.inter_right hFcomp.isClosed
          obtain ⟨xF, ⟨hxFS, hxFF⟩, hxF_min⟩ :=
            hSFcomp.exists_isMinOn hSFne hh_cont.continuousOn
          refine ⟨xF, ⟨hxFS, fun y hyS ↦ ?_⟩, hxFF⟩
          by_contra hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_of_not_ge hlt)
          obtain ⟨z, hzS, hzF, hzq⟩ := hcut q ⟨y, hyS, hSsub hyS, hq1.le⟩
          exact (hq2.trans_le (hxF_min ⟨hzS, hzF⟩)).not_ge hzq
      rw [show {ω | (lexMinSlice K₀ φ (k + 1) ω ∩ F).Nonempty} =
          {ω | (lexMinSlice K₀ φ k ω ∩ F).Nonempty} ∩
            ⋂ q : ℚ, {ω | (lexMinSlice K₀ φ k ω ∩ Kcut q).Nonempty}ᶜ ∪
              {ω | (lexMinSlice K₀ φ k ω ∩ Fcut q).Nonempty} by
        ext ω; simp only [Set.mem_ofPred_eq, hiff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_union, Set.mem_compl_iff, ← imp_iff_not_or]]
      exact (ih F hFcomp hFsub).inter (MeasurableSet.iInter fun q ↦
        (ih (Kcut q) (hKcut_comp q) Set.inter_subset_left).compl.union
          (ih (Fcut q) (hFcut_comp q) (Set.inter_subset_left.trans hFsub)))
    · simp only [lexMinSlice, dite_eq_right hk]
      exact ih F hFcomp hFsub

/-- Canonical Borel-measurable lexicographic minimizer of `φ ω` over a nonempty compact set
`K₀ ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lexArgmin {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  Classical.choose (lexMinSlice_nonempty_compact_sub hKne hKcomp hφ_cont d ω).1

private lemma lexArgmin_mem_slice {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) (ω : Ω) :
    lexArgmin K₀ hKne hKcomp φ hφ_cont ω ∈ lexMinSlice K₀ φ d ω :=
  Classical.choose_spec (lexMinSlice_nonempty_compact_sub hKne hKcomp hφ_cont d ω).1

/-- `lexArgmin K₀ hKne hKcomp φ hφ_cont ω` belongs to `K₀`. -/
theorem lexArgmin_mem {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) (ω : Ω) :
    lexArgmin K₀ hKne hKcomp φ hφ_cont ω ∈ K₀ :=
  (lexMinSlice_nonempty_compact_sub hKne hKcomp hφ_cont d ω).2.2
    (lexArgmin_mem_slice K₀ hKne hKcomp φ hφ_cont ω)

/-- `lexArgmin K₀ hKne hKcomp φ hφ_cont ω` minimizes `φ ω` over `K₀`. -/
theorem lexArgmin_isMinOn {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) (ω : Ω) :
    IsMinOn (φ ω) K₀ (lexArgmin K₀ hKne hKcomp φ hφ_cont ω) :=
  (lexMinSlice_subset_of_le ω (Nat.zero_le d)
    (lexArgmin_mem_slice K₀ hKne hKcomp φ hφ_cont ω)).2

/-- Borel measurability of `lexArgmin K₀ hKne hKcomp φ hφ_cont` when `ω ↦ φ ω x` is measurable
for every `x ∈ K₀`. -/
theorem measurable_lexArgmin {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_meas : ∀ x ∈ K₀, Measurable (fun ω ↦ φ ω x))
    (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) :
    Measurable (lexArgmin K₀ hKne hKcomp φ hφ_cont) := by
  have hm_coord (i : Fin d) :
      Measurable (fun ω ↦ (lexArgmin K₀ hKne hKcomp φ hφ_cont ω).ofLp i) := by
    refine measurable_of_Iic fun r ↦ ?_
    let F : Set (EuclideanSpace ℝ (Fin d)) :=
      K₀ ∩ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Iic r
    have hFcomp : IsCompact F :=
      hKcomp.inter_right (isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))
    have hpre : (fun ω ↦ (lexArgmin K₀ hKne hKcomp φ hφ_cont ω).ofLp i) ⁻¹' Set.Iic r =
        {ω | (lexMinSlice K₀ φ d ω ∩ F).Nonempty} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      constructor
      · intro hr
        exact ⟨lexArgmin K₀ hKne hKcomp φ hφ_cont ω,
          lexArgmin_mem_slice K₀ hKne hKcomp φ hφ_cont ω,
          lexArgmin_mem K₀ hKne hKcomp φ hφ_cont ω, hr⟩
      · rintro ⟨x, hxS, _, hxr⟩
        rwa [lexMinSlice_unique_at_dim K₀ φ ω
          (lexArgmin_mem_slice K₀ hKne hKcomp φ hφ_cont ω) hxS]
    rw [hpre]
    exact measurableSet_lexMinSlice_inter hKne hKcomp hφ_meas hφ_cont d F hFcomp
      Set.inter_subset_left
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hm_coord)

/-- Canonical Borel-measurable lexicographic maximizer of `φ ω` over a nonempty compact set
`K₀ ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lexArgmax {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  lexArgmin K₀ hKne hKcomp (fun ω x ↦ -φ ω x) (fun ω ↦ (hφ_cont ω).neg) ω

/-- `lexArgmax K₀ hKne hKcomp φ hφ_cont ω` belongs to `K₀`. -/
theorem lexArgmax_mem {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) (ω : Ω) :
    lexArgmax K₀ hKne hKcomp φ hφ_cont ω ∈ K₀ :=
  lexArgmin_mem K₀ hKne hKcomp (fun ω x ↦ -φ ω x) (fun ω ↦ (hφ_cont ω).neg) ω

/-- `lexArgmax K₀ hKne hKcomp φ hφ_cont ω` maximizes `φ ω` over `K₀`. -/
theorem lexArgmax_isMaxOn {d : ℕ} {Ω : Type*}
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) (ω : Ω) :
    IsMaxOn (φ ω) K₀ (lexArgmax K₀ hKne hKcomp φ hφ_cont ω) := by
  intro x hx
  exact neg_le_neg_iff.mp
    (lexArgmin_isMinOn K₀ hKne hKcomp (fun ω x ↦ -φ ω x) (fun ω ↦ (hφ_cont ω).neg) ω hx)

/-- Borel measurability of `lexArgmax K₀ hKne hKcomp φ hφ_cont` when `ω ↦ φ ω x` is measurable
for every `x ∈ K₀`. -/
theorem measurable_lexArgmax {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (K₀ : Set (EuclideanSpace ℝ (Fin d))) (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    (φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_meas : ∀ x ∈ K₀, Measurable (fun ω ↦ φ ω x))
    (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀) :
    Measurable (lexArgmax K₀ hKne hKcomp φ hφ_cont) :=
  measurable_lexArgmin K₀ hKne hKcomp (fun ω x ↦ -φ ω x)
    (fun x hx ↦ (hφ_meas x hx).neg) (fun ω ↦ (hφ_cont ω).neg)

private lemma lexMinSlice_eq_of_eqOn {d : ℕ} {Ω₁ Ω₂ : Type*}
    {K₀ : Set (EuclideanSpace ℝ (Fin d))}
    {φ₁ : Ω₁ → EuclideanSpace ℝ (Fin d) → ℝ} {φ₂ : Ω₂ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ω₁ : Ω₁} {ω₂ : Ω₂} (heq : ∀ x ∈ K₀, φ₁ ω₁ x = φ₂ ω₂ x) (k : ℕ) :
    lexMinSlice K₀ φ₁ k ω₁ = lexMinSlice K₀ φ₂ k ω₂ := by
  induction k with
  | zero =>
    ext x
    simp only [lexMinSlice, Set.mem_ofPred_eq, IsMinOn, IsMinFilter, Filter.eventually_principal]
    exact and_congr_right fun hx ↦
      ⟨fun h y hy ↦ by rw [← heq x hx, ← heq y hy]; exact h y hy,
       fun h y hy ↦ by rw [heq x hx, heq y hy]; exact h y hy⟩
  | succ k ih =>
    rw [lexMinSlice, lexMinSlice]
    split_ifs <;> simp only [ih]

/-- `lexArgmin` depends only on the values of `φ ω` on `K₀`. -/
theorem lexArgmin_congr {d : ℕ} {Ω₁ Ω₂ : Type*}
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    {φ₁ : Ω₁ → EuclideanSpace ℝ (Fin d) → ℝ} (h₁ : ∀ ω, ContinuousOn (φ₁ ω) K₀)
    {φ₂ : Ω₂ → EuclideanSpace ℝ (Fin d) → ℝ} (h₂ : ∀ ω, ContinuousOn (φ₂ ω) K₀)
    {ω₁ : Ω₁} {ω₂ : Ω₂} (heq : ∀ x ∈ K₀, φ₁ ω₁ x = φ₂ ω₂ x) :
    lexArgmin K₀ hKne hKcomp φ₁ h₁ ω₁ = lexArgmin K₀ hKne hKcomp φ₂ h₂ ω₂ :=
  lexMinSlice_unique_at_dim K₀ φ₁ ω₁
    (lexArgmin_mem_slice K₀ hKne hKcomp φ₁ h₁ ω₁)
    ((lexMinSlice_eq_of_eqOn heq d).symm ▸ lexArgmin_mem_slice K₀ hKne hKcomp φ₂ h₂ ω₂)

/-- `lexArgmax` depends only on the values of `φ ω` on `K₀`. -/
theorem lexArgmax_congr {d : ℕ} {Ω₁ Ω₂ : Type*}
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    {φ₁ : Ω₁ → EuclideanSpace ℝ (Fin d) → ℝ} (h₁ : ∀ ω, ContinuousOn (φ₁ ω) K₀)
    {φ₂ : Ω₂ → EuclideanSpace ℝ (Fin d) → ℝ} (h₂ : ∀ ω, ContinuousOn (φ₂ ω) K₀)
    {ω₁ : Ω₁} {ω₂ : Ω₂} (heq : ∀ x ∈ K₀, φ₁ ω₁ x = φ₂ ω₂ x) :
    lexArgmax K₀ hKne hKcomp φ₁ h₁ ω₁ = lexArgmax K₀ hKne hKcomp φ₂ h₂ ω₂ :=
  lexArgmin_congr hKne hKcomp (fun ω ↦ (h₁ ω).neg) (fun ω ↦ (h₂ ω).neg)
    fun x hx ↦ congrArg Neg.neg (heq x hx)

/-- If `0 ∈ K₀`, `0` minimizes `φ ω` on `K₀`, and all elements of `K₀` have nonnegative
coordinates, then `lexArgmin K₀ hKne hKcomp φ hφ_cont ω = 0`. -/
theorem lexArgmin_eq_zero_of_isMinOn {d : ℕ} {Ω : Type*}
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    {φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀)
    {ω : Ω} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K₀)
    (hmin : IsMinOn (φ ω) K₀ 0) (hnn : ∀ x ∈ K₀, ∀ i : Fin d, 0 ≤ x i) :
    lexArgmin K₀ hKne hKcomp φ hφ_cont ω = 0 := by
  have hmem : ∀ k : ℕ, (0 : EuclideanSpace ℝ (Fin d)) ∈ lexMinSlice K₀ φ k ω := by
    intro k; induction k with
    | zero => exact ⟨h0, hmin⟩
    | succ k ih =>
      rw [lexMinSlice]; split_ifs with hk
      · refine ⟨ih, fun x hx ↦ ?_⟩
        simpa using hnn x (lexMinSlice_subset_of_le ω (Nat.zero_le k) hx).1 ⟨k, hk⟩
      · exact ih
  exact lexMinSlice_unique_at_dim K₀ φ ω
    (lexArgmin_mem_slice K₀ hKne hKcomp φ hφ_cont ω) (hmem d)

/-- If `0 ∈ K₀`, `0` maximizes `φ ω` on `K₀`, and all elements of `K₀` have nonnegative
coordinates, then `lexArgmax K₀ hKne hKcomp φ hφ_cont ω = 0`. -/
theorem lexArgmax_eq_zero_of_isMaxOn {d : ℕ} {Ω : Type*}
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hKne : K₀.Nonempty) (hKcomp : IsCompact K₀)
    {φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ∀ ω, ContinuousOn (φ ω) K₀)
    {ω : Ω} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K₀)
    (hmax : IsMaxOn (φ ω) K₀ 0) (hnn : ∀ x ∈ K₀, ∀ i : Fin d, 0 ≤ x i) :
    lexArgmax K₀ hKne hKcomp φ hφ_cont ω = 0 :=
  lexArgmin_eq_zero_of_isMinOn hKne hKcomp (fun ω ↦ (hφ_cont ω).neg) h0
    (fun _ hx ↦ neg_le_neg (hmax hx)) hnn

end Papers.arxiv_2601_21243
