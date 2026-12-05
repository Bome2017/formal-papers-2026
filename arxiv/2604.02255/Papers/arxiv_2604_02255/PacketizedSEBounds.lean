module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.PacketizedSECoupling

/-!
# Packetized Successive Elimination: Adaptive Predictable Concentration

This module proves the phase-level empirical-mean concentration bound (`Appendix C`, Step 2) for
Packetized Successive Elimination from Merve Karakas, Osama Hanna, Lin F. Yang, and
Christina Fragouli, *"Best-Arm Identification with Noisy Actuation"* (`arXiv:2604.02255v1`):

- `pseCleanSchedArm`, `pseCleanScheduleState_dependsOnlyOnPrefix`, and
  `pseCleanSchedArm_dependsOnlyOnPrefix`: prefix measurability of the adaptive phase schedule and
  scheduled arm sequence.
- `pseCleanScheduleState_active_count_and_sum`: exact sample count `pseCumSamples r` and reward
  sum accounting for every active arm `a ∈ S_r`.
- `predictable_subgaussian_mgf_le`: supermartingale exponential MGF bound for predictable
  indicator processes under `cleanMeasure B`.
- `pseScheduleGoodEvent`, `measurableSet_pseScheduleGoodEvent`, and `prob_pseScheduleGoodEvent_ge`:
  the phase-level confidence event holds with probability at least `1 - δ` under `cleanMeasure B`.
-/

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_02255

/-! ### 1. Adaptive Predictable Concentration (`Appendix C`, Step 2) -/

section AdaptiveConcentration

/-- Scheduled arm pulled at counted step `s : ℕ` in the unbounded clean phased-SE schedule
`pseCleanScheduleState`. -/
noncomputable def pseCleanSchedArm {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (s : ℕ) : Fin K := by
  classical
  have hex : ∃ r : ℕ, s < (pseCleanScheduleState hK δ ωCln (r + 1)).1 :=
    ⟨s, Nat.lt_of_lt_of_le (Nat.lt_succ_self s)
      (le_pseCleanScheduleState_counted hK δ ωCln (s + 1))⟩
  let r := Nat.find hex
  let st := pseCleanScheduleState hK δ ωCln r
  exact psePlanArm hK st.2.1 (s - st.1)

private lemma pseCleanScheduleState_counted_mono {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) {a' b' : ℕ} (hab : a' ≤ b') :
    (pseCleanScheduleState hK δ ωCln a').1 ≤ (pseCleanScheduleState hK δ ωCln b').1 := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m' _
    have hne_m' := pseCleanScheduleState_nonempty hK δ ωCln m'
    rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_m']
    dsimp only
    omega

/-- At offset `j < pseExecLen S_k k` inside phase `k`, `pseCleanSchedArm` equals
`psePlanArm hK S_k j`. -/
private lemma pseCleanSchedArm_offset {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (k j : ℕ)
    (hj : j < pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k) :
    pseCleanSchedArm hK δ ωCln ((pseCleanScheduleState hK δ ωCln k).1 + j) =
      psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j := by
  let s := (pseCleanScheduleState hK δ ωCln k).1 + j
  have hne_k := pseCleanScheduleState_nonempty hK δ ωCln k
  have hcnt_k : (pseCleanScheduleState hK δ ωCln (k + 1)).1 =
      (pseCleanScheduleState hK δ ωCln k).1 +
        pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k := by
    rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_k]
  have hs_lt : s < (pseCleanScheduleState hK δ ωCln (k + 1)).1 := by
    dsimp only [s]; rw [hcnt_k]; omega
  have hex : ∃ r' : ℕ, s < (pseCleanScheduleState hK δ ωCln (r' + 1)).1 := ⟨k, hs_lt⟩
  have hfind_eq : Nat.find hex = k := by
    apply le_antisymm
    · exact Nat.find_le hs_lt
    · by_contra hlt
      push Not at hlt
      have hspec : s < (pseCleanScheduleState hK δ ωCln (Nat.find hex + 1)).1 :=
        Nat.find_spec hex
      have hle : (pseCleanScheduleState hK δ ωCln (Nat.find hex + 1)).1 ≤
          (pseCleanScheduleState hK δ ωCln k).1 :=
        pseCleanScheduleState_counted_mono hK δ ωCln (Nat.succ_le_of_lt hlt)
      dsimp only [s] at hspec
      omega
  dsimp only [pseCleanSchedArm]
  change psePlanArm hK (pseCleanScheduleState hK δ ωCln (Nat.find hex)).2.1
    (s - (pseCleanScheduleState hK δ ωCln (Nat.find hex)).1) =
    psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j
  rw [hfind_eq]
  dsimp only [s]
  congr 1; omega

/-- `pseCleanScheduleState hK δ ωCln r = (c, S, cumSum)` depends only on the first `c` counted
steps of `ωCln`. -/
lemma pseCleanScheduleState_dependsOnlyOnPrefix {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (r c : ℕ) (S : Finset (Fin K)) :
    DependsOnlyOnPrefix c (fun ωCln : CleanOmega K ↦
      (pseCleanScheduleState hK δ ωCln r).1 = c ∧
      (pseCleanScheduleState hK δ ωCln r).2.1 = S) := by
  classical
  let toExt : (Fin c → Fin K → ℝ) → CleanOmega K := fun ωPref s ↦
    if hs : s < c then ωPref ⟨s, hs⟩ else fun _ ↦ 0
  have htoExt_eval : ∀ s : ℕ, Measurable (fun ωPref : Fin c → Fin K → ℝ ↦ toExt ωPref s) := by
    intro s
    dsimp only [toExt]
    split_ifs with hs
    · exact measurable_pi_apply (⟨s, hs⟩ : Fin c)
    · exact measurable_const
  let mDisc : MeasurableSpace (ℕ × Finset (Fin K)) :=
    MeasurableSpace.generateFrom (Set.range Set.singleton)
  have hsingDisc : ∀ x : ℕ × Finset (Fin K), @MeasurableSet (ℕ × Finset (Fin K)) mDisc {x} :=
    fun x ↦ MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩
  have : @MeasurableSingletonClass (ℕ × Finset (Fin K)) mDisc :=
    { measurableSet_singleton := hsingDisc }
  have hcomp_set : ∀ (f : (Fin c → Fin K → ℝ) → ℕ × Finset (Fin K))
      (P : ℕ × Finset (Fin K) → (Fin c → Fin K → ℝ) → Prop),
      @Measurable (Fin c → Fin K → ℝ) (ℕ × Finset (Fin K)) _ mDisc f →
      (∀ d : ℕ × Finset (Fin K), MeasurableSet {ωPref | P d ωPref}) →
      MeasurableSet {ωPref | P (f ωPref) ωPref} := by
    intro f P hf hP
    have heq : {ωPref | P (f ωPref) ωPref} =
        ⋃ d : ℕ × Finset (Fin K), (f ⁻¹' {d}) ∩ {ωPref | P d ωPref} := by
      ext ωPref; simp
    rw [heq]
    exact MeasurableSet.iUnion fun d ↦ (hf (hsingDisc d)).inter (hP d)
  have hrec : ∀ k : ℕ,
      @Measurable (Fin c → Fin K → ℝ) (ℕ × Finset (Fin K)) _ mDisc
        (fun ωPref ↦
          ((pseCleanScheduleState hK δ (toExt ωPref) k).1,
           (pseCleanScheduleState hK δ (toExt ωPref) k).2.1)) ∧
      ∀ a : Fin K, Measurable (fun ωPref : Fin c → Fin K → ℝ ↦
        (pseCleanScheduleState hK δ (toExt ωPref) k).2.2 a) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, fun _ ↦ measurable_const⟩
      exact @measurable_const (ℕ × Finset (Fin K)) (Fin c → Fin K → ℝ) mDisc _
        ((0, Finset.univ) : ℕ × Finset (Fin K))
    | succ k ihk =>
      obtain ⟨ih_disc, ih_sum⟩ := ihk
      refine ⟨?_, fun a ↦ ?_⟩
      · refine @measurable_of_countable_fibers (Fin c → Fin K → ℝ) (ℕ × Finset (Fin K)) _ mDisc
          _ _ fun y ↦ ?_
        rcases y with ⟨y1, y2⟩
        have hstep_eq : (fun ωPref : Fin c → Fin K → ℝ ↦
              ((pseCleanScheduleState hK δ (toExt ωPref) (k + 1)).1,
               (pseCleanScheduleState hK δ (toExt ωPref) (k + 1)).2.1)) =
            fun ωPref ↦
              let d : ℕ × Finset (Fin K) :=
                ((pseCleanScheduleState hK δ (toExt ωPref) k).1,
                 (pseCleanScheduleState hK δ (toExt ωPref) k).2.1)
              let L := pseExecLen d.2 k
              let newCumSum : Fin K → ℝ := fun a ↦
                (pseCleanScheduleState hK δ (toExt ωPref) k).2.2 a +
                  ∑ j ∈ Finset.range L,
                    if psePlanArm hK d.2 j = a then toExt ωPref (d.1 + j) a else 0
              let tEnd := pseCumSamples k
              let newMean : Fin K → ℝ := fun a ↦
                if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
              (d.1 + L,
               if hne : d.2.Nonempty then pseEliminate K δ k d.2 hne newMean
               else Finset.univ) := by
          funext ωPref
          have hne := pseCleanScheduleState_nonempty hK δ (toExt ωPref) k
          rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def]
          simp only [hne, ↓reduceDIte]
        let f_k : (Fin c → Fin K → ℝ) → ℕ × Finset (Fin K) := fun ωPref ↦
          ((pseCleanScheduleState hK δ (toExt ωPref) k).1,
           (pseCleanScheduleState hK δ (toExt ωPref) k).2.1)
        let P_k : ℕ × Finset (Fin K) → (Fin c → Fin K → ℝ) → Prop := fun d ωPref ↦
          (d.1 + pseExecLen d.2 k,
            if hne : d.2.Nonempty then
              pseEliminate K δ k d.2 hne (fun a ↦
                if pseCumSamples k = 0 then 0 else
                  ((pseCleanScheduleState hK δ (toExt ωPref) k).2.2 a +
                    ∑ j ∈ Finset.range (pseExecLen d.2 k),
                      if psePlanArm hK d.2 j = a then toExt ωPref (d.1 + j) a else 0) /
                    (pseCumSamples k : ℝ))
            else Finset.univ) = (y1, y2)
        have hpre_eq : (fun ωPref ↦
              ((pseCleanScheduleState hK δ (toExt ωPref) (k + 1)).1,
               (pseCleanScheduleState hK δ (toExt ωPref) (k + 1)).2.1)) ⁻¹' {(y1, y2)} =
            {ωPref | P_k (f_k ωPref) ωPref} := by
          rw [hstep_eq]
          ext ωPref
          simp [f_k, P_k]
        rw [hpre_eq]
        refine hcomp_set f_k P_k ih_disc fun d ↦ ?_
        by_cases hne : d.2.Nonempty
        · have hmeas_mean : Measurable (fun ωPref : Fin c → Fin K → ℝ ↦
              (fun a : Fin K ↦
                if pseCumSamples k = 0 then 0 else
                  ((pseCleanScheduleState hK δ (toExt ωPref) k).2.2 a +
                    ∑ j ∈ Finset.range (pseExecLen d.2 k),
                      if psePlanArm hK d.2 j = a then toExt ωPref (d.1 + j) a else 0) /
                    (pseCumSamples k : ℝ))) := by
            refine Measurable.of_eval fun a ↦ ?_
            split_ifs
            · exact measurable_const
            · refine ((ih_sum a).add (Finset.measurable_sum _ fun j _ ↦ ?_)).div_const _
              split_ifs
              · exact (measurable_pi_apply a).comp (htoExt_eval _)
              · exact measurable_const
          by_cases hy1 : d.1 + pseExecLen d.2 k = y1
          · subst hy1
            have hset_eq : {ωPref : Fin c → Fin K → ℝ | P_k d ωPref} =
                (fun ωPref ↦ pseEliminate K δ k d.2 hne (fun a ↦
                  if pseCumSamples k = 0 then 0 else
                    ((pseCleanScheduleState hK δ (toExt ωPref) k).2.2 a +
                      ∑ j ∈ Finset.range (pseExecLen d.2 k),
                        if psePlanArm hK d.2 j = a then toExt ωPref (d.1 + j) a else 0) /
                      (pseCumSamples k : ℝ))) ⁻¹' {y2} := by
              ext ωPref; simp [P_k, hne]
            rw [hset_eq]
            exact (measurable_pseEliminate K δ k d.2 hne).comp hmeas_mean
              (MeasurableSpace.measurableSet_generateFrom ⟨y2, rfl⟩)
          · have hemp : {ωPref : Fin c → Fin K → ℝ | P_k d ωPref} = ∅ := by
              ext ωPref; simp [P_k, hy1]
            rw [hemp]
            exact MeasurableSet.empty
        · by_cases heq_pair : (d.1 + pseExecLen d.2 k, Finset.univ) = (y1, y2)
          · have huniv : {ωPref : Fin c → Fin K → ℝ | P_k d ωPref} = Set.univ := by
              ext ωPref
              simp only [Set.mem_ofPred_eq, P_k, hne, ↓reduceDIte, Set.mem_univ, iff_true]
              exact heq_pair
            rw [huniv]
            exact MeasurableSet.univ
          · have hemp : {ωPref : Fin c → Fin K → ℝ | P_k d ωPref} = ∅ := by
              ext ωPref
              simp only [Set.mem_ofPred_eq, P_k, hne, ↓reduceDIte, Set.mem_empty_iff_false,
                iff_false]
              exact heq_pair
            rw [hemp]
            exact MeasurableSet.empty
      · have heq_fn : (fun ωPref : Fin c → Fin K → ℝ ↦
            (pseCleanScheduleState hK δ (toExt ωPref) (k + 1)).2.2 a) =
            fun ωPref ↦
              (pseCleanScheduleState hK δ (toExt ωPref) k).2.2 a +
                ∑ j ∈ Finset.range (pseExecLen
                    (pseCleanScheduleState hK δ (toExt ωPref) k).2.1 k),
                  if psePlanArm hK
                      (pseCleanScheduleState hK δ (toExt ωPref) k).2.1 j = a then
                    toExt ωPref ((pseCleanScheduleState hK δ (toExt ωPref) k).1 + j) a
                  else 0 := by
          funext ωPref
          have hne := pseCleanScheduleState_nonempty hK δ (toExt ωPref) k
          rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def]
          simp only [hne, ↓reduceDIte]
        rw [heq_fn]
        refine (ih_sum a).add (measurable_of_Iic fun r0 ↦ ?_)
        let f : (Fin c → Fin K → ℝ) → ℕ × Finset (Fin K) := fun ωPref ↦
          ((pseCleanScheduleState hK δ (toExt ωPref) k).1,
           (pseCleanScheduleState hK δ (toExt ωPref) k).2.1)
        let g : ℕ × Finset (Fin K) → (Fin c → Fin K → ℝ) → ℝ := fun d ωPref ↦
          ∑ j ∈ Finset.range (pseExecLen d.2 k),
            if psePlanArm hK d.2 j = a then toExt ωPref (d.1 + j) a else 0
        have hg_d : ∀ d : ℕ × Finset (Fin K), Measurable (g d) := by
          intro d
          refine Finset.measurable_sum _ fun j _ ↦ ?_
          split_ifs
          · exact (measurable_pi_apply a).comp (htoExt_eval _)
          · exact measurable_const
        exact hcomp_set f (fun d ωPref ↦ g d ωPref ≤ r0) ih_disc fun d ↦
          hg_d d measurableSet_Iic
  have hagree : ∀ (k : ℕ) (ωCln : CleanOmega K),
      (pseCleanScheduleState hK δ ωCln k).1 ≤ c →
      pseCleanScheduleState hK δ (toExt (prefixProj c ωCln)) k =
        pseCleanScheduleState hK δ ωCln k := by
    intro k ωCln
    induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro hle
      have hne_k := pseCleanScheduleState_nonempty hK δ ωCln k
      have hle_succ : (pseCleanScheduleState hK δ ωCln k).1 +
          pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k ≤ c := by
        rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def] at hle
        simp only [hne_k, ↓reduceDIte] at hle
        exact hle
      have hle_k : (pseCleanScheduleState hK δ ωCln k).1 ≤ c := by omega
      have ih_eq := ihk hle_k
      rw [pseCleanScheduleState_succ, pseCleanScheduleState_succ, ih_eq,
        pseCleanPhaseStep_def, pseCleanPhaseStep_def]
      simp only [hne_k, ↓reduceDIte]
      have hsum_eq : ∀ b : Fin K,
          (∑ j ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k),
            if psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j = b then
              toExt (prefixProj c ωCln) ((pseCleanScheduleState hK δ ωCln k).1 + j) b
            else 0) =
          (∑ j ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k),
            if psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j = b then
              ωCln ((pseCleanScheduleState hK δ ωCln k).1 + j) b
            else 0) := by
        intro b
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt := Finset.mem_range.mp hj
        have hslot_lt : (pseCleanScheduleState hK δ ωCln k).1 + j < c := by omega
        dsimp only [toExt, prefixProj]
        simp only [hslot_lt, ↓reduceDIte]
      have hcum_fun :
          (fun b ↦ (pseCleanScheduleState hK δ ωCln k).2.2 b +
            ∑ j ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k),
              if psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j = b then
                toExt (prefixProj c ωCln) ((pseCleanScheduleState hK δ ωCln k).1 + j) b
              else 0) =
          (fun b ↦ (pseCleanScheduleState hK δ ωCln k).2.2 b +
            ∑ j ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k),
              if psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j = b then
                ωCln ((pseCleanScheduleState hK δ ωCln k).1 + j) b
              else 0) := by
        funext b; rw [hsum_eq b]
      have hmean_fun :
          (fun a ↦ if pseCumSamples k = 0 then 0 else
            ((pseCleanScheduleState hK δ ωCln k).2.2 a +
              ∑ j ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k),
                if psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j = a then
                  toExt (prefixProj c ωCln) ((pseCleanScheduleState hK δ ωCln k).1 + j) a
                else 0) / (pseCumSamples k : ℝ)) =
          (fun a ↦ if pseCumSamples k = 0 then 0 else
            ((pseCleanScheduleState hK δ ωCln k).2.2 a +
              ∑ j ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k),
                if psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j = a then
                  ωCln ((pseCleanScheduleState hK δ ωCln k).1 + j) a
                else 0) / (pseCumSamples k : ℝ)) := by
        funext a; rw [hsum_eq a]
      simp only [hcum_fun, hmean_fun]
  have hle_back : ∀ (k : ℕ) (ωCln : CleanOmega K),
      (pseCleanScheduleState hK δ (toExt (prefixProj c ωCln)) k).1 ≤ c →
      (pseCleanScheduleState hK δ ωCln k).1 ≤ c := by
    intro k ωCln
    induction k with
    | zero => intro h; exact h
    | succ k ihk =>
      intro hle
      have hne_ext := pseCleanScheduleState_nonempty hK δ (toExt (prefixProj c ωCln)) k
      have hle_k : (pseCleanScheduleState hK δ (toExt (prefixProj c ωCln)) k).1 ≤ c := by
        rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def] at hle
        simp only [hne_ext, ↓reduceDIte] at hle
        omega
      have hag_k := hagree k ωCln (ihk hle_k)
      have hne_k := pseCleanScheduleState_nonempty hK δ ωCln k
      rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def] at hle ⊢
      simp only [hne_ext, hne_k, ↓reduceDIte] at hle ⊢
      have h1_eq : (pseCleanScheduleState hK δ (toExt (prefixProj c ωCln)) k).1 =
          (pseCleanScheduleState hK δ ωCln k).1 := congrArg Prod.fst hag_k
      have h2_eq : (pseCleanScheduleState hK δ (toExt (prefixProj c ωCln)) k).2.1 =
          (pseCleanScheduleState hK δ ωCln k).2.1 := congrArg (fun x ↦ x.2.1) hag_k
      rw [h1_eq, h2_eq] at hle
      exact hle
  let fDisc : (Fin c → Fin K → ℝ) → ℕ × Finset (Fin K) := fun ωPref ↦
    ((pseCleanScheduleState hK δ (toExt ωPref) r).1,
     (pseCleanScheduleState hK δ (toExt ωPref) r).2.1)
  refine ⟨fDisc ⁻¹' {(c, S)}, (hrec r).1 (hsingDisc (c, S)), ?_⟩
  ext ωCln
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, fDisc, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hag := hagree r ωCln (by omega)
    rw [hag]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hag := hagree r ωCln (hle_back r ωCln (by omega))
    rw [← hag]
    exact ⟨h1, h2⟩

/-- `pseCleanSchedArm hK δ ωCln s = a` depends only on the first `s` counted steps of `ωCln`. -/
lemma pseCleanSchedArm_dependsOnlyOnPrefix {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (s : ℕ) (a : Fin K) :
    DependsOnlyOnPrefix s (fun ωCln : CleanOmega K ↦ pseCleanSchedArm hK δ ωCln s = a) := by
  classical
  let candSet : Finset (ℕ × ℕ × Finset (Fin K)) :=
    ((Finset.range (s + 1)) ×ˢ (Finset.range (s + 1)) ×ˢ Finset.univ).filter
      (fun x ↦ x.2.1 ≤ s ∧ s < x.2.1 + pseExecLen x.2.2 x.1 ∧
        psePlanArm hK x.2.2 (s - x.2.1) = a)
  have hdecomp : (fun ωCln : CleanOmega K ↦ pseCleanSchedArm hK δ ωCln s = a) =
      fun ωCln ↦ ∃ x ∈ candSet,
        (pseCleanScheduleState hK δ ωCln x.1).1 = x.2.1 ∧
        (pseCleanScheduleState hK δ ωCln x.1).2.1 = x.2.2 := by
    ext ωCln
    simp only [candSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    have hex : ∃ r : ℕ, s < (pseCleanScheduleState hK δ ωCln (r + 1)).1 :=
      ⟨s, Nat.lt_of_lt_of_le (Nat.lt_succ_self s)
        (le_pseCleanScheduleState_counted hK δ ωCln (s + 1))⟩
    constructor
    · intro ha
      set r := Nat.find hex
      have hr_lt : r < s + 1 := Nat.lt_succ_of_le (Nat.find_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self s)
          (le_pseCleanScheduleState_counted hK δ ωCln (s + 1))))
      have hr_spec : s < (pseCleanScheduleState hK δ ωCln (r + 1)).1 := Nat.find_spec hex
      have hr_lower : (pseCleanScheduleState hK δ ωCln r).1 ≤ s := by
        by_cases hr0 : r = 0
        · rw [hr0]; exact Nat.zero_le s
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have hlt : k < r := by omega
          have hnot : ¬ s < (pseCleanScheduleState hK δ ωCln (k + 1)).1 := Nat.find_min hex hlt
          have hk1 : k + 1 = r := hk.symm
          rw [hk1] at hnot
          omega
      have hne_r := pseCleanScheduleState_nonempty hK δ ωCln r
      have hcnt_r : (pseCleanScheduleState hK δ ωCln (r + 1)).1 =
          (pseCleanScheduleState hK δ ωCln r).1 +
            pseExecLen (pseCleanScheduleState hK δ ωCln r).2.1 r := by
        rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_r]
      rw [hcnt_r] at hr_spec
      set st := pseCleanScheduleState hK δ ωCln r
      dsimp only [pseCleanSchedArm] at ha
      change psePlanArm hK st.2.1 (s - st.1) = a at ha
      exact ⟨(r, st.1, st.2.1), ⟨⟨hr_lt, Nat.lt_succ_of_le hr_lower⟩, hr_lower, hr_spec, ha⟩,
        rfl, rfl⟩
    · rintro ⟨⟨r, c, S⟩, ⟨⟨hr_lt, hc_lt⟩, hc_le, hs_lt, harm⟩, h1, h2⟩
      dsimp only at h1 h2 hc_le hs_lt harm
      have hne_r := pseCleanScheduleState_nonempty hK δ ωCln r
      have hfind_eq : Nat.find hex = r := by
        apply le_antisymm
        · refine Nat.find_le ?_
          rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_r]
          dsimp only
          rw [h1, h2]
          exact hs_lt
        · by_contra hlt_r
          push Not at hlt_r
          have hspec : s < (pseCleanScheduleState hK δ ωCln (Nat.find hex + 1)).1 :=
            Nat.find_spec hex
          have hle_c : (pseCleanScheduleState hK δ ωCln (Nat.find hex + 1)).1 ≤
              (pseCleanScheduleState hK δ ωCln r).1 :=
            pseCleanScheduleState_counted_mono hK δ ωCln (Nat.succ_le_of_lt hlt_r)
          omega
      dsimp only [pseCleanSchedArm]
      change psePlanArm hK (pseCleanScheduleState hK δ ωCln (Nat.find hex)).2.1
        (s - (pseCleanScheduleState hK δ ωCln (Nat.find hex)).1) = a
      rw [hfind_eq, h1, h2]
      exact harm
  rw [hdecomp]
  refine dependsOnlyOnPrefix_finset_exists candSet fun x hx ↦ ?_
  obtain ⟨_, hc_le, _, _⟩ := Finset.mem_filter.mp hx
  exact (pseCleanScheduleState_dependsOnlyOnPrefix hK δ x.1 x.2.1 x.2.2).mono hc_le

/-- `s < (pseCleanScheduleState hK δ ωCln (r + 1)).1` depends only on the first `s` counted steps
of `ωCln`. -/
private lemma pseCleanScheduleState_lt_dependsOnlyOnPrefix {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (r s : ℕ) :
    DependsOnlyOnPrefix s (fun ωCln : CleanOmega K ↦
      s < (pseCleanScheduleState hK δ ωCln (r + 1)).1) := by
  classical
  let candSet : Finset (ℕ × ℕ × Finset (Fin K)) :=
    ((Finset.range (r + 1)) ×ˢ (Finset.range (s + 1)) ×ˢ Finset.univ).filter
      (fun x ↦ x.2.1 ≤ s ∧ s < x.2.1 + pseExecLen x.2.2 x.1)
  have hdecomp : (fun ωCln : CleanOmega K ↦ s < (pseCleanScheduleState hK δ ωCln (r + 1)).1) =
      fun ωCln ↦ ∃ x ∈ candSet,
        (pseCleanScheduleState hK δ ωCln x.1).1 = x.2.1 ∧
        (pseCleanScheduleState hK δ ωCln x.1).2.1 = x.2.2 := by
    ext ωCln
    simp only [candSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    constructor
    · intro hs_lt
      have hex : ∃ k : ℕ, s < (pseCleanScheduleState hK δ ωCln (k + 1)).1 := ⟨r, hs_lt⟩
      set k := Nat.find hex
      have hk_le : k ≤ r := Nat.find_le hs_lt
      have hk_spec : s < (pseCleanScheduleState hK δ ωCln (k + 1)).1 := Nat.find_spec hex
      have hk_lower : (pseCleanScheduleState hK δ ωCln k).1 ≤ s := by
        by_cases hk0 : k = 0
        · rw [hk0]; exact Nat.zero_le s
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hlt : m < k := by omega
          have hnot : ¬ s < (pseCleanScheduleState hK δ ωCln (m + 1)).1 := Nat.find_min hex hlt
          have hm1 : m + 1 = k := hm.symm
          rw [hm1] at hnot
          omega
      have hne_k := pseCleanScheduleState_nonempty hK δ ωCln k
      have hcnt_k : (pseCleanScheduleState hK δ ωCln (k + 1)).1 =
          (pseCleanScheduleState hK δ ωCln k).1 +
            pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k := by
        rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_k]
      rw [hcnt_k] at hk_spec
      set st := pseCleanScheduleState hK δ ωCln k
      exact ⟨(k, st.1, st.2.1), ⟨⟨Nat.lt_succ_of_le hk_le, Nat.lt_succ_of_le hk_lower⟩,
        hk_lower, hk_spec⟩, rfl, rfl⟩
    · rintro ⟨⟨k, c, S⟩, ⟨⟨hk_lt, _⟩, _, hs_lt⟩, h1, h2⟩
      dsimp only at h1 h2 hs_lt
      have hne_k := pseCleanScheduleState_nonempty hK δ ωCln k
      have hcnt_k : (pseCleanScheduleState hK δ ωCln (k + 1)).1 =
          c + pseExecLen S k := by
        rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_k]
        dsimp only
        rw [h1, h2]
      exact (hcnt_k ▸ hs_lt).trans_le (pseCleanScheduleState_counted_mono hK δ ωCln (by omega))
  rw [hdecomp]
  refine dependsOnlyOnPrefix_finset_exists candSet fun x hx ↦ ?_
  obtain ⟨_, hc_le, _⟩ := Finset.mem_filter.mp hx
  exact (pseCleanScheduleState_dependsOnlyOnPrefix hK δ x.1 x.2.1 x.2.2).mono hc_le

/-- At the end of every phase `k`, the accumulated reward sum
`(pseCleanScheduleState hK δ ωCln k).2.2 a` equals the sum over all counted steps
`s < (pseCleanScheduleState hK δ ωCln k).1` where `a` was scheduled. -/
private lemma pseCleanScheduleState_cumSum_eq {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (k : ℕ) (a : Fin K) :
    (pseCleanScheduleState hK δ ωCln k).2.2 a =
      ∑ s ∈ Finset.range (pseCleanScheduleState hK δ ωCln k).1,
        if pseCleanSchedArm hK δ ωCln s = a then ωCln s a else 0 := by
  induction k with
  | zero => simp [pseCleanScheduleState_zero]
  | succ k ihk =>
    have hne_k := pseCleanScheduleState_nonempty hK δ ωCln k
    have hc2 : (pseCleanScheduleState hK δ ωCln (k + 1)).1 =
        (pseCleanScheduleState hK δ ωCln k).1 +
          pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k := by
      rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_k]
    have hsum2 : (pseCleanScheduleState hK δ ωCln (k + 1)).2.2 a =
        (pseCleanScheduleState hK δ ωCln k).2.2 a +
          ∑ j ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln k).2.1 k),
            if psePlanArm hK (pseCleanScheduleState hK δ ωCln k).2.1 j = a then
              ωCln ((pseCleanScheduleState hK δ ωCln k).1 + j) a
            else 0 := by
      rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_k]
    rw [hc2, hsum2, ihk, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [pseCleanSchedArm_offset hK δ ωCln k j (Finset.mem_range.mp hj)]

/-- Across phases `0..r`, any arm `a ∈ S_r` is scheduled at `pseCumSamples r` counted steps in
`Finset.range (pseCleanScheduleState hK δ ωCln (r + 1)).1`, and its accumulated reward sum at
the end of phase `r` equals the sum over those scheduled steps. -/
lemma pseCleanScheduleState_active_count_and_sum {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (r : ℕ) {a : Fin K}
    (ha : a ∈ (pseCleanScheduleState hK δ ωCln r).2.1) :
    ((Finset.range (pseCleanScheduleState hK δ ωCln (r + 1)).1).filter
      (fun s ↦ pseCleanSchedArm hK δ ωCln s = a)).card = pseCumSamples r ∧
    (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a =
      ∑ s ∈ Finset.range (pseCleanScheduleState hK δ ωCln (r + 1)).1,
        if pseCleanSchedArm hK δ ωCln s = a then ωCln s a else 0 := by
  classical
  refine ⟨?_, pseCleanScheduleState_cumSum_eq hK δ ωCln (r + 1) a⟩
  induction r with
  | zero =>
    have hne0 := pseCleanScheduleState_nonempty hK δ ωCln 0
    have hcnt1 : (pseCleanScheduleState hK δ ωCln 1).1 =
        0 + pseExecLen (pseCleanScheduleState hK δ ωCln 0).2.1 0 := by
      rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne0]
      rfl
    rw [hcnt1, zero_add]
    have hcongr_filt :
        (Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln 0).2.1 0)).filter
          (fun s ↦ pseCleanSchedArm hK δ ωCln s = a) =
        (Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln 0).2.1 0)).filter
          (fun j ↦ psePlanArm hK (pseCleanScheduleState hK δ ωCln 0).2.1 j = a) := by
      refine Finset.filter_congr fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      have := pseCleanSchedArm_offset hK δ ωCln 0 j hj_lt
      change pseCleanSchedArm hK δ ωCln (0 + j) = _ at this
      rw [zero_add] at this
      rw [this]
    rw [hcongr_filt, count_psePlanArm_eq hK ha 0, pseCumSamples_def, psePhaseBudget_def]
    simp
  | succ r ih =>
    have ha_prev : a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 :=
      pseCleanScheduleState_subset_succ hK δ ωCln r ha
    have ih_card := ih ha_prev
    have hne_r1 := pseCleanScheduleState_nonempty hK δ ωCln (r + 1)
    have hc2 : (pseCleanScheduleState hK δ ωCln (r + 2)).1 =
        (pseCleanScheduleState hK δ ωCln (r + 1)).1 +
          pseExecLen (pseCleanScheduleState hK δ ωCln (r + 1)).2.1 (r + 1) := by
      rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def, dite_eq_left hne_r1]
    rw [hc2, Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter, ih_card]
    have hcongr_r1 :
        (∑ x ∈ Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln (r + 1)).2.1 (r + 1)),
          if pseCleanSchedArm hK δ ωCln ((pseCleanScheduleState hK δ ωCln (r + 1)).1 + x) = a
          then 1 else 0) =
        ((Finset.range (pseExecLen (pseCleanScheduleState hK δ ωCln (r + 1)).2.1 (r + 1))).filter
          (fun j ↦ psePlanArm hK (pseCleanScheduleState hK δ ωCln (r + 1)).2.1 j = a)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [pseCleanSchedArm_offset hK δ ωCln (r + 1) j (Finset.mem_range.mp hj)]
    rw [hcongr_r1, count_psePlanArm_eq hK ha (r + 1), pseCumSamples_succ]

/-- Predictable sub-Gaussian supermartingale MGF bound (`Appendix C`, Step 2):
for any predictable indicator sequence `(I_s)` (`DependsOnlyOnPrefix s (I s)`), any arm `a`,
horizon `N`, and multiplier `c : ℝ`,
$\mathbb E[\exp(c \sum_{s < N} \mathbf{1}_{I_s} (X_{s,a} - \mu_a)
  - \frac{c^2}{2}\sum_{s < N}\mathbf{1}_{I_s})] \le 1$. -/
private lemma predictable_subgaussian_mgf_le {K : ℕ} {B : BanditInstance K} (hB : IsProbBandit B)
    (hSub : IsSubgaussianBandit B 1) (a : Fin K) (I : ℕ → CleanOmega K → Prop)
    [∀ s, DecidablePred (I s)]
    (hI : ∀ s : ℕ, DependsOnlyOnPrefix s (I s)) (c : ℝ) (N : ℕ) :
    ∫⁻ ωCln : CleanOmega K, ENNReal.ofReal (Real.exp
      (c * (∑ s ∈ Finset.range N, if I s ωCln then (ωCln s a - armMean B a) else 0) -
       (c ^ 2 / 2) * (∑ s ∈ Finset.range N, if I s ωCln then (1 : ℝ) else 0)))
      ∂(cleanMeasure B) ≤ 1 := by
  classical
  have : ∀ b : Fin K, IsProbabilityMeasure (B.rewardMeasure b) := hB
  have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
  have hstep_mgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (c * (x - armMean B a) - c ^ 2 / 2))
      ∂(B.rewardMeasure a) ≤ 1 := by
    have hsub_a := hSub a
    have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (c * (x - armMean B a) - c ^ 2 / 2))
        (B.rewardMeasure a) := by
      have h1 : (fun x : ℝ ↦ Real.exp (c * (x - armMean B a) - c ^ 2 / 2)) =
          fun x ↦ Real.exp (c * (x - armMean B a)) * Real.exp (-c ^ 2 / 2) := by
        funext x; rw [← Real.exp_add]; ring_nf
      rw [h1]
      exact (hsub_a.integrable_exp_mul c).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
    have hboch :
        ∫ x : ℝ, Real.exp (c * (x - armMean B a) - c ^ 2 / 2) ∂(B.rewardMeasure a) ≤ 1 := by
      have h1 : (fun x : ℝ ↦ Real.exp (c * (x - armMean B a) - c ^ 2 / 2)) =
          fun x ↦ Real.exp (c * (x - armMean B a)) * Real.exp (-c ^ 2 / 2) := by
        funext x; rw [← Real.exp_add]; ring_nf
      rw [h1, integral_mul_const]
      calc (∫ x : ℝ, Real.exp (c * (x - armMean B a)) ∂(B.rewardMeasure a)) *
            Real.exp (-c ^ 2 / 2)
          ≤ Real.exp (1 * c ^ 2 / 2) * Real.exp (-c ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (hsub_a.mgf_le c) (Real.exp_pos _).le
        _ = Real.exp (1 * c ^ 2 / 2 + -c ^ 2 / 2) := (Real.exp_add _ _).symm
        _ = 1 := by
            have hzero : 1 * c ^ 2 / 2 + -c ^ 2 / 2 = 0 := by ring
            rw [hzero, Real.exp_zero]
    exact (ENNReal.ofReal_le_ofReal hboch).trans_eq ENNReal.ofReal_one
  have hex_pref_pred : ∀ (m : ℕ) (P : CleanOmega K → Prop), DependsOnlyOnPrefix m P →
      ∃ P0 : (Fin m → Fin K → ℝ) → Prop,
        MeasurableSet {v : Fin m → Fin K → ℝ | P0 v} ∧
        ∀ ωCln : CleanOmega K, P ωCln ↔ P0 (prefixProj m ωCln) := by
    intro m P hP
    obtain ⟨S0, hS0, heq0⟩ := hP
    refine ⟨fun v ↦ v ∈ S0, hS0, fun ωCln ↦ ?_⟩
    have := Set.ext_iff.mp heq0 ωCln
    simpa [Set.mem_preimage] using this
  have hbuild : ∀ n : ℕ, ∃ G : (Fin n → Fin K → ℝ) → ℝ≥0∞,
      Measurable G ∧
      (∀ ωCln : CleanOmega K,
        G (prefixProj n ωCln) = ENNReal.ofReal (Real.exp
          (c * (∑ s ∈ Finset.range n, if I s ωCln then (ωCln s a - armMean B a) else 0) -
           (c ^ 2 / 2) * (∑ s ∈ Finset.range n, if I s ωCln then (1 : ℝ) else 0)))) ∧
      (∫⁻ v : Fin n → Fin K → ℝ, G v
        ∂(Measure.pi (fun _ : Fin n ↦ Measure.pi B.rewardMeasure))) ≤ 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ 1, measurable_const, fun ωCln ↦ ?_, ?_⟩
      · simp
      · have : IsProbabilityMeasure
            (Measure.pi (fun _ : Fin 0 ↦ Measure.pi B.rewardMeasure)) :=
          Measure.pi.instIsProbabilityMeasure _
        simp
    | succ n ihn =>
      obtain ⟨Gn, hGn_meas, hGn_eq, hGn_int⟩ := ihn
      obtain ⟨In0, hIn0_meas, hIn0_iff⟩ := hex_pref_pred n (I n) (hI n)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin K → ℝ) (Fin.last n)
      let stepFn : (Fin K → ℝ) × (Fin n → Fin K → ℝ) → ℝ≥0∞ := fun p ↦
        Gn p.2 * if In0 p.2 then
          ENNReal.ofReal (Real.exp (c * (p.1 a - armMean B a) - c ^ 2 / 2)) else 1
      have hstepFn_meas : Measurable stepFn := by
        refine (hGn_meas.comp measurable_snd).mul ?_
        refine Measurable.ite (hIn0_meas.preimage measurable_snd) ?_ measurable_const
        exact ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp
            (((measurable_const.mul
              (((measurable_pi_apply a).comp measurable_fst).sub measurable_const))).sub
              measurable_const))
      refine ⟨fun v ↦ stepFn (e v), hstepFn_meas.comp e.measurable, fun ωCln ↦ ?_, ?_⟩
      · have he1 : (e (prefixProj (n + 1) ωCln)).1 = ωCln n := rfl
        have he2 : (e (prefixProj (n + 1) ωCln)).2 = prefixProj n ωCln := by
          ext s b
          simp [e, MeasurableEquiv.piFinSuccAbove, prefixProj, Fin.init_def]
        dsimp only [stepFn]
        rw [he1, he2, hGn_eq ωCln, Finset.sum_range_succ, Finset.sum_range_succ]
        by_cases hIn : I n ωCln
        · have hIn0 : In0 (prefixProj n ωCln) := (hIn0_iff ωCln).mp hIn
          simp only [hIn, hIn0, ↓reduceIte, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add]
          congr 2; ring
        · have hIn0 : ¬ In0 (prefixProj n ωCln) := fun h ↦ hIn ((hIn0_iff ωCln).mpr h)
          simp only [hIn, hIn0, ↓reduceIte, mul_one]
          congr 2; ring
      · have hmp_e : MeasurePreserving e
            (Measure.pi (fun _ : Fin (n + 1) ↦ Measure.pi B.rewardMeasure))
            ((Measure.pi B.rewardMeasure).prod
              (Measure.pi (fun _ : Fin n ↦ Measure.pi B.rewardMeasure))) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Measure.pi B.rewardMeasure)
            (Fin.last n)
        dsimp only
        rw [hmp_e.lintegral_comp_emb e.measurableEmbedding stepFn,
          lintegral_prod_symm stepFn hstepFn_meas.aemeasurable]
        have hinner : ∀ u : Fin n → Fin K → ℝ,
            (∫⁻ x : Fin K → ℝ, stepFn (x, u) ∂(Measure.pi B.rewardMeasure)) ≤ Gn u := by
          intro u
          dsimp only [stepFn]
          by_cases hu : In0 u
          · have hmeas_f : Measurable (fun y : ℝ ↦
                ENNReal.ofReal (Real.exp (c * (y - armMean B a) - c ^ 2 / 2))) :=
              ENNReal.measurable_ofReal.comp
                (Real.measurable_exp.comp
                  (((measurable_const.mul (measurable_id.sub measurable_const))).sub
                    measurable_const))
            have hmeas_fa : Measurable (fun x : Fin K → ℝ ↦
                ENNReal.ofReal (Real.exp (c * (x a - armMean B a) - c ^ 2 / 2))) :=
              hmeas_f.comp (measurable_pi_apply a)
            simp only [hu, ↓reduceIte, lintegral_const_mul (Gn u) hmeas_fa]
            have hmap_a : (Measure.pi B.rewardMeasure).map (fun x : Fin K → ℝ ↦ x a) =
                B.rewardMeasure a :=
              (measurePreserving_eval B.rewardMeasure a).map_eq
            have hlint_a : (∫⁻ x : Fin K → ℝ,
                ENNReal.ofReal (Real.exp (c * (x a - armMean B a) - c ^ 2 / 2))
                  ∂(Measure.pi B.rewardMeasure)) =
                ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - armMean B a) - c ^ 2 / 2))
                  ∂(B.rewardMeasure a) := by
              rw [← hmap_a, lintegral_map hmeas_f (measurable_pi_apply a)]
            rw [hlint_a]
            calc Gn u * ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (c * (y - armMean B a) - c ^ 2 / 2))
                  ∂(B.rewardMeasure a)
                ≤ Gn u * 1 := by gcongr
              _ = Gn u := mul_one _
          · simp only [hu, ↓reduceIte, mul_one, lintegral_const]
            have : IsProbabilityMeasure (Measure.pi B.rewardMeasure) :=
              Measure.pi.instIsProbabilityMeasure _
            simp
        calc ∫⁻ u : Fin n → Fin K → ℝ,
              (∫⁻ x : Fin K → ℝ, stepFn (x, u) ∂(Measure.pi B.rewardMeasure))
              ∂(Measure.pi (fun _ : Fin n ↦ Measure.pi B.rewardMeasure))
            ≤ ∫⁻ u : Fin n → Fin K → ℝ, Gn u
                ∂(Measure.pi (fun _ : Fin n ↦ Measure.pi B.rewardMeasure)) :=
              lintegral_mono hinner
          _ ≤ 1 := hGn_int
  obtain ⟨GN, hGN_meas, hGN_eq, hGN_int⟩ := hbuild N
  have hproj_map : (cleanMeasure B).map (prefixProj N) =
      Measure.pi (fun _ : Fin N ↦ Measure.pi B.rewardMeasure) := by
    let I0 : Finset ℕ := Finset.range N
    let eI : I0 ≃ Fin N :=
      { toFun := fun j ↦ ⟨j.val, Finset.mem_range.mp j.2⟩
        invFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
        left_inv := fun j ↦ by ext; rfl
        right_inv := fun i ↦ by ext; rfl }
    have hcomp_proj : (prefixProj N : CleanOmega K → Fin N → Fin K → ℝ) =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ Fin K → ℝ) eI) ∘ I0.restrict := by
      ext ω i b
      simp [prefixProj, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eI]
    rw [cleanMeasure_def, hcomp_proj, ← Measure.map_map
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ Fin K → ℝ) eI).measurable
      (Finset.measurable_restrict I0), Measure.infinitePi_map_restrict]
    exact Measure.pi_map_piCongrLeft eI (fun _ : Fin N ↦ Measure.pi B.rewardMeasure)
  have hrew_lint : (∫⁻ ωCln : CleanOmega K, ENNReal.ofReal (Real.exp
        (c * (∑ s ∈ Finset.range N, if I s ωCln then (ωCln s a - armMean B a) else 0) -
         (c ^ 2 / 2) * (∑ s ∈ Finset.range N, if I s ωCln then (1 : ℝ) else 0)))
        ∂(cleanMeasure B)) =
      ∫⁻ v : Fin N → Fin K → ℝ, GN v
        ∂(Measure.pi (fun _ : Fin N ↦ Measure.pi B.rewardMeasure)) := by
    simp_rw [← hGN_eq]
    rw [← hproj_map, lintegral_map hGN_meas (measurable_prefixProj N)]
  rw [hrew_lint]
  exact hGN_int

/-- Good event for `pseCleanScheduleState` (`Appendix C`, Step 2): at every phase `r`, every
active arm `a ∈ S_r` has its empirical mean within `pseConfRadius K δ (pseCumSamples r)` of
`armMean B a`. -/
def pseScheduleGoodEvent {K : ℕ} (hK : 0 < K) (δ : ℝ) (B : BanditInstance K) :
    Set (CleanOmega K) :=
  {ωCln : CleanOmega K | ∀ (r : ℕ) (a : Fin K),
    a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 →
      let tEnd := pseCumSamples r
      let empMean := if tEnd = 0 then 0 else
        (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a / (tEnd : ℝ)
      |empMean - armMean B a| ≤ pseConfRadius K δ tEnd}

/-- `pseScheduleGoodEvent hK δ B` is measurable on `CleanOmega K`. -/
lemma measurableSet_pseScheduleGoodEvent {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (B : BanditInstance K) :
    MeasurableSet (pseScheduleGoodEvent hK δ B) := by
  classical
  have heq : pseScheduleGoodEvent hK δ B =
      ⋂ (r : ℕ) (a : Fin K),
        ({ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1}ᶜ ∪
         {ωCln : CleanOmega K |
           |(if pseCumSamples r = 0 then 0 else
               (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a / (pseCumSamples r : ℝ)) -
             armMean B a| ≤ pseConfRadius K δ (pseCumSamples r)}) := by
    ext ωCln
    simp only [pseScheduleGoodEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, imp_iff_not_or]
  rw [heq]
  refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun a ↦ ?_
  have hmeas_act : MeasurableSet
      {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1} := by
    let cand : Finset (ℕ × Finset (Fin K)) :=
      (Finset.range (K * pseCumSamples r + 1)) ×ˢ (Finset.univ.filter fun S ↦ a ∈ S)
    have heq_act : {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1} =
        ⋃ x ∈ cand, {ωCln : CleanOmega K |
          (pseCleanScheduleState hK δ ωCln r).1 = x.1 ∧
          (pseCleanScheduleState hK δ ωCln r).2.1 = x.2} := by
      ext ωCln
      simp only [cand, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_product,
        Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha
        have hcnt_le : (pseCleanScheduleState hK δ ωCln r).1 < K * pseCumSamples r + 1 := by
          rcases r with _ | r'
          · simp [pseCleanScheduleState_zero]
          · have h1 := pseCleanScheduleState_counted_succ_le hK δ ωCln r'
            have h2 : pseCumSamples r' ≤ pseCumSamples (r' + 1) := by
              rw [pseCumSamples_succ]; omega
            have h3 : K * pseCumSamples r' ≤ K * pseCumSamples (r' + 1) :=
              Nat.mul_le_mul_left K h2
            omega
        exact ⟨((pseCleanScheduleState hK δ ωCln r).1,
          (pseCleanScheduleState hK δ ωCln r).2.1), ⟨hcnt_le, ha⟩, rfl, rfl⟩
      · rintro ⟨⟨c, S⟩, ⟨_, haS⟩, _, h2⟩
        rw [h2]; exact haS
    rw [heq_act]
    refine Finset.measurableSet_biUnion cand fun x _ ↦ ?_
    obtain ⟨S0, hS0, heq0⟩ := pseCleanScheduleState_dependsOnlyOnPrefix hK δ r x.1 x.2
    rw [heq0]
    exact hS0.preimage (measurable_prefixProj x.1)
  have hmeas_val : Measurable (fun ωCln : CleanOmega K ↦
      |(if pseCumSamples r = 0 then 0 else
          (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a / (pseCumSamples r : ℝ)) -
        armMean B a|) := by
    set N := K * pseCumSamples r
    let Ir : ℕ → CleanOmega K → Prop := fun s ωCln ↦
      s < (pseCleanScheduleState hK δ ωCln (r + 1)).1 ∧ pseCleanSchedArm hK δ ωCln s = a
    have hIr_meas : ∀ s : ℕ, MeasurableSet {ωCln : CleanOmega K | Ir s ωCln} := fun s ↦
      ((pseCleanScheduleState_lt_dependsOnlyOnPrefix hK δ r s).and
        (pseCleanSchedArm_dependsOnlyOnPrefix hK δ s a)).measurableSet
    have hsum_pt : ∀ ωCln : CleanOmega K,
        (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a =
        ∑ s ∈ Finset.range N, if Ir s ωCln then ωCln s a else 0 := by
      intro ωCln
      have hcnt_le : (pseCleanScheduleState hK δ ωCln (r + 1)).1 ≤ N :=
        pseCleanScheduleState_counted_succ_le hK δ ωCln r
      rw [pseCleanScheduleState_cumSum_eq hK δ ωCln (r + 1) a,
        ← Finset.sum_subset (Finset.range_mono hcnt_le) (fun s _ hs_not ↦ ?_)]
      · refine Finset.sum_congr rfl fun s hs_in ↦ ?_
        have hs_lt := Finset.mem_range.mp hs_in
        simp only [Ir, hs_lt, true_and]
      · simp only [Finset.mem_range, not_lt] at hs_not
        simp only [Ir, not_lt.mpr hs_not, false_and, ↓reduceIte]
    simp_rw [hsum_pt]
    refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
    split_ifs
    · exact measurable_const
    · refine (Finset.measurable_sum _ fun s _ ↦ ?_).div_const _
      exact Measurable.ite (hIr_meas s)
        ((measurable_pi_apply a).comp (measurable_pi_apply s)) measurable_const
  exact hmeas_act.compl.union (hmeas_val measurableSet_Iic)

private lemma sum_inv_sq_lt_two (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 : ℝ) / ((t + 1 : ℝ) ^ 2) < 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ M =>
      have hbound : ∑ t ∈ Finset.range (M + 2), (1 : ℝ) / ((t + 1 : ℝ) ^ 2) ≤
          2 - 1 / ((M + 2 : ℝ)) := by
        clear ih
        induction M with
        | zero =>
          simp [Finset.sum_range_succ]
          norm_num
        | succ k ihk =>
          rw [Finset.sum_range_succ]
          have hstep : (1 : ℝ) / (((k + 2 : ℕ) + 1 : ℝ) ^ 2) ≤
              1 / ((k + 2 : ℝ)) - 1 / ((k + 3 : ℝ)) := by
            have hk0 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
            have hk1 : (0 : ℝ) < (k + 3 : ℝ) := by positivity
            rw [div_sub_div _ _ hk0.ne' hk1.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast
            nlinarith
          have hk_cast : ((k + 1 : ℕ) : ℝ) + 2 = (k + 3 : ℝ) := by push_cast; ring
          rw [hk_cast]
          linarith [ihk, hstep]
      have hpos : (0 : ℝ) < 1 / ((M + 2 : ℝ)) := by positivity
      linarith

private lemma sum_inv_pseCumSamples_sq_lt_two (N : ℕ) :
    ∑ r ∈ Finset.range N, (1 : ℝ) / ((pseCumSamples r : ℝ) ^ 2) < 2 := by
  have hle : ∑ r ∈ Finset.range N, (1 : ℝ) / ((pseCumSamples r : ℝ) ^ 2) ≤
      ∑ r ∈ Finset.range N, (1 : ℝ) / ((r + 1 : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hr1 : (1 : ℝ) ≤ (r + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have ht_ge : (r + 1 : ℝ) ≤ (pseCumSamples r : ℝ) := by
      exact_mod_cast succ_le_pseCumSamples r
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) ht_ge 2)
  exact hle.trans_lt (sum_inv_sq_lt_two N)

/-- High-probability concentration for `pseCleanScheduleState` (`Appendix C`, Step 2):
for any `1`-sub-Gaussian bandit `B` and `δ ∈ (0, 1)`,
`1 - δ ≤ (cleanMeasure B).real (pseScheduleGoodEvent hK δ B)`. -/
theorem prob_pseScheduleGoodEvent_ge {K : ℕ} (hK : 0 < K) {B : BanditInstance K}
    (hB : IsProbBandit B) (hSub : IsSubgaussianBandit B 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ (cleanMeasure B).real (pseScheduleGoodEvent hK δ B) := by
  classical
  have : ∀ b : Fin K, IsProbabilityMeasure (B.rewardMeasure b) := hB
  have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let badPhaseArm : Fin K → ℕ → Set (CleanOmega K) := fun a r ↦
    {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
      pseConfRadius K δ (pseCumSamples r) <
        |(if pseCumSamples r = 0 then 0 else
            (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a / (pseCumSamples r : ℝ)) -
          armMean B a|}
  have hbad_single : ∀ (a : Fin K) (r : ℕ),
      (cleanMeasure B).real (badPhaseArm a r) ≤ δ / (4 * (K : ℝ) * (pseCumSamples r : ℝ) ^ 2) := by
    intro a r
    set t := pseCumSamples r
    have ht1 : 1 ≤ t := one_le_pseCumSamples r
    have ht0 : t ≠ 0 := by omega
    have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    set β := pseConfRadius K δ t
    have hβ_nonneg : 0 ≤ β := pseConfRadius_nonneg K δ t
    set N := K * t
    let I : ℕ → CleanOmega K → Prop := fun s ωCln ↦
      s < (pseCleanScheduleState hK δ ωCln (r + 1)).1 ∧ pseCleanSchedArm hK δ ωCln s = a
    have hI : ∀ s : ℕ, DependsOnlyOnPrefix s (I s) := fun s ↦
      (pseCleanScheduleState_lt_dependsOnlyOnPrefix hK δ r s).and
        (pseCleanSchedArm_dependsOnlyOnPrefix hK δ s a)
    have hI_meas : ∀ s : ℕ, MeasurableSet {ωCln : CleanOmega K | I s ωCln} :=
      fun s ↦ (hI s).measurableSet
    have hexp_val : ENNReal.ofReal (Real.exp (-(t : ℝ) * β ^ 2 / 2)) =
        ENNReal.ofReal (δ / (8 * (K : ℝ) * (t : ℝ) ^ 2)) := by
      congr 1
      have hsq : -(t : ℝ) * β ^ 2 / 2 = -((t : ℝ) * β ^ 2) / 2 := by ring
      rw [hsq, mul_sq_pseConfRadius_eq hK hδ₀ hδ₁ ht1]
      have hdiv : -(2 * Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ)) / 2 =
          -Real.log (8 * (K : ℝ) * (t : ℝ) ^ 2 / δ) := by ring
      rw [hdiv, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have htail_signed : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (cleanMeasure B).real
          {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
            (t : ℝ) * β ≤ sgn *
              ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)} ≤
          δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) := by
      intro sgn hsgn
      have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      let c := sgn * β
      let E := {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
        (t : ℝ) * β ≤ sgn *
          ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)}
      let f : CleanOmega K → ℝ≥0∞ := fun ωCln ↦ ENNReal.ofReal (Real.exp
        (c * (∑ s ∈ Finset.range N, if I s ωCln then (ωCln s a - armMean B a) else 0) -
         (c ^ 2 / 2) * (∑ s ∈ Finset.range N, if I s ωCln then (1 : ℝ) else 0)))
      have hmarkov_set :
          E ⊆ {ωCln : CleanOmega K | ENNReal.ofReal (Real.exp ((t : ℝ) * β ^ 2 / 2)) ≤ f ωCln} := by
        intro ωCln ⟨ha_act, hdev⟩
        simp only [Set.mem_ofPred_eq, f]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        obtain ⟨hcard_eq, hsum_eq⟩ := pseCleanScheduleState_active_count_and_sum hK δ ωCln r ha_act
        have hcnt_le_N : (pseCleanScheduleState hK δ ωCln (r + 1)).1 ≤ N :=
          pseCleanScheduleState_counted_succ_le hK δ ωCln r
        have hcount_I : (∑ s ∈ Finset.range N, if I s ωCln then (1 : ℝ) else 0) = (t : ℝ) := by
          have h1 : (∑ s ∈ Finset.range N, if I s ωCln then (1 : ℝ) else 0) =
              (((Finset.range N).filter (fun s ↦ I s ωCln)).card : ℝ) := by
            simp [Finset.sum_boole]
          have hfilt_eq : (Finset.range N).filter (fun s ↦ I s ωCln) =
              (Finset.range (pseCleanScheduleState hK δ ωCln (r + 1)).1).filter
                (fun s ↦ pseCleanSchedArm hK δ ωCln s = a) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_range, I]
            constructor
            · rintro ⟨_, hs_lt, hs_arm⟩; exact ⟨hs_lt, hs_arm⟩
            · rintro ⟨hs_lt, hs_arm⟩; exact ⟨hs_lt.trans_le hcnt_le_N, hs_lt, hs_arm⟩
          rw [h1, hfilt_eq, hcard_eq]
        have hsum_I :
            (∑ s ∈ Finset.range N, if I s ωCln then (ωCln s a - armMean B a) else 0) =
            (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a := by
          have hsub_sum :
              (∑ s ∈ Finset.range N, if I s ωCln then (ωCln s a - armMean B a) else 0) =
              (∑ s ∈ Finset.range N, if I s ωCln then ωCln s a else 0) -
              (∑ s ∈ Finset.range N, if I s ωCln then (1 : ℝ) else 0) * armMean B a := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            split_ifs <;> ring
          have hrew_r1 :
              (∑ s ∈ Finset.range N, if I s ωCln then ωCln s a else 0) =
              ∑ s ∈ Finset.range (pseCleanScheduleState hK δ ωCln (r + 1)).1,
                if pseCleanSchedArm hK δ ωCln s = a then ωCln s a else 0 := by
            rw [← Finset.sum_subset (Finset.range_mono hcnt_le_N) (fun s _ hs_not ↦ ?_)]
            · refine Finset.sum_congr rfl fun s hs_in ↦ ?_
              have hs_lt := Finset.mem_range.mp hs_in
              simp only [I, hs_lt, true_and]
            · simp only [Finset.mem_range, not_lt] at hs_not
              simp only [I, not_lt.mpr hs_not, false_and, ↓reduceIte]
          rw [hsub_sum, hrew_r1, ← hsum_eq, hcount_I]
        rw [hcount_I, hsum_I]
        have hc_sq : c ^ 2 = β ^ 2 := by
          dsimp only [c]; rw [mul_pow, hsgn_sq, one_mul]
        rw [hc_sq]
        have hmul : (t : ℝ) * β ^ 2 ≤
            c * ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a) := by
          calc (t : ℝ) * β ^ 2
              = β * ((t : ℝ) * β) := by ring
            _ ≤ β * (sgn * ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a -
                  (t : ℝ) * armMean B a)) :=
                mul_le_mul_of_nonneg_left hdev hβ_nonneg
            _ = c * ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a -
                  (t : ℝ) * armMean B a) := by
                dsimp only [c]; ring
        linarith
      have hterm_dev : ∀ s : ℕ, Measurable (fun ωCln : CleanOmega K ↦
          if I s ωCln then ωCln s a - armMean B a else 0) := by
        intro s
        have heval_sa : Measurable (fun ωCln : CleanOmega K ↦ ωCln s a) :=
          (measurable_pi_apply a).comp (measurable_pi_apply s)
        exact Measurable.ite (hI_meas s) (heval_sa.sub measurable_const) measurable_const
      have hterm_ind : ∀ s : ℕ, Measurable (fun ωCln : CleanOmega K ↦
          if I s ωCln then (1 : ℝ) else 0) := fun s ↦
        Measurable.ite (hI_meas s) measurable_const measurable_const
      have hf_meas : Measurable f :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hterm_dev s)).sub
            (measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hterm_ind s))))
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := cleanMeasure B) hf_meas.aemeasurable
        (ENNReal.ofReal (Real.exp ((t : ℝ) * β ^ 2 / 2)))
      have hmgf : ∫⁻ ωCln : CleanOmega K, f ωCln ∂(cleanMeasure B) ≤ 1 := by
        dsimp only [f]
        exact predictable_subgaussian_mgf_le hB hSub a I hI c N
      have hle_mgf := hmarkov.trans hmgf
      have hpos : ENNReal.ofReal (Real.exp ((t : ℝ) * β ^ 2 / 2)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hmeas_le : (cleanMeasure B) E ≤ ENNReal.ofReal (δ / (8 * (K : ℝ) * (t : ℝ) ^ 2)) := by
        calc (cleanMeasure B) E
            ≤ (cleanMeasure B)
                {ωCln | ENNReal.ofReal (Real.exp ((t : ℝ) * β ^ 2 / 2)) ≤ f ωCln} :=
              measure_mono hmarkov_set
          _ ≤ 1 / ENNReal.ofReal (Real.exp ((t : ℝ) * β ^ 2 / 2)) :=
              ((ENNReal.mul_le_iff_le_inv hpos ENNReal.ofReal_ne_top).mp hle_mgf).trans_eq
                (by rw [mul_one, one_div])
          _ = ENNReal.ofReal (Real.exp (-((t : ℝ) * β ^ 2 / 2))) := by
              rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
          _ = ENNReal.ofReal (δ / (8 * (K : ℝ) * (t : ℝ) ^ 2)) := by
              have hneg : -((t : ℝ) * β ^ 2 / 2) = -(t : ℝ) * β ^ 2 / 2 := by ring
              rw [hneg, hexp_val]
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hsub_union : badPhaseArm a r ⊆
        {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
          (t : ℝ) * β ≤ (1 : ℝ) *
            ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)} ∪
        {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
          (t : ℝ) * β ≤ (-1 : ℝ) *
            ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)} := by
      intro ωCln ⟨ha_act, hgt⟩
      dsimp only [Set.mem_ofPred_eq, t] at ht0 hgt ⊢
      simp only [ht0, ↓reduceIte] at hgt
      have hgt_mul : (t : ℝ) * β <
          |(pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a| := by
        have hdiff : ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a) /
            (t : ℝ) =
            (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a / (t : ℝ) - armMean B a := by
          field_simp [ht_real.ne']
        rw [← hdiff, abs_div, abs_of_pos ht_real, lt_div_iff₀ ht_real] at hgt
        linarith
      rcases le_total 0 ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)
        with hnonneg | hneg
      · left
        refine ⟨ha_act, ?_⟩
        rw [abs_of_nonneg hnonneg] at hgt_mul
        linarith
      · right
        refine ⟨ha_act, ?_⟩
        rw [abs_of_nonpos hneg] at hgt_mul
        linarith
    calc (cleanMeasure B).real (badPhaseArm a r)
        ≤ (cleanMeasure B).real
            ({ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
              (t : ℝ) * β ≤ (1 : ℝ) *
                ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)} ∪
             {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
              (t : ℝ) * β ≤ (-1 : ℝ) *
                ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)}) :=
          measureReal_mono hsub_union
      _ ≤ (cleanMeasure B).real
            {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
              (t : ℝ) * β ≤ (1 : ℝ) *
                ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)} +
          (cleanMeasure B).real
            {ωCln : CleanOmega K | a ∈ (pseCleanScheduleState hK δ ωCln r).2.1 ∧
              (t : ℝ) * β ≤ (-1 : ℝ) *
                ((pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a - (t : ℝ) * armMean B a)} :=
          measureReal_union_le _ _
      _ ≤ δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) + δ / (8 * (K : ℝ) * (t : ℝ) ^ 2) :=
          add_le_add (htail_signed 1 (Or.inl rfl)) (htail_signed (-1) (Or.inr rfl))
      _ = δ / (4 * (K : ℝ) * (t : ℝ) ^ 2) := by ring
  let badArm : Fin K → Set (CleanOmega K) := fun a ↦ ⋃ r : ℕ, badPhaseArm a r
  have hbadArm_le : ∀ a : Fin K, (cleanMeasure B).real (badArm a) ≤ δ / (2 * (K : ℝ)) := by
    intro a
    have hsumm : Summable (fun r : ℕ ↦ δ / (4 * (K : ℝ) * ((pseCumSamples r : ℝ) ^ 2))) := by
      have hrpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) := by
        refine hrpow.congr fun n ↦ ?_
        rw [one_div]; norm_cast
      have h1 : Summable (fun r : ℕ ↦ (1 : ℝ) / ((r + 1 : ℝ) ^ 2)) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
        (h1.mul_left (δ / (4 * (K : ℝ))))
      have hr1 : (1 : ℝ) ≤ (r + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
      have ht_ge : (r + 1 : ℝ) ≤ (pseCumSamples r : ℝ) := by
        exact_mod_cast succ_le_pseCumSamples r
      have hdiv_le : (1 : ℝ) / ((pseCumSamples r : ℝ) ^ 2) ≤ (1 : ℝ) / ((r + 1 : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht_ge 2)
      calc δ / (4 * (K : ℝ) * ((pseCumSamples r : ℝ) ^ 2))
          = (δ / (4 * (K : ℝ))) * ((1 : ℝ) / ((pseCumSamples r : ℝ) ^ 2)) := by
            field_simp [hK_real.ne']
        _ ≤ (δ / (4 * (K : ℝ))) * ((1 : ℝ) / ((r + 1 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have htsum_le :
        ∑' r : ℕ, δ / (4 * (K : ℝ) * ((pseCumSamples r : ℝ) ^ 2)) ≤ δ / (2 * (K : ℝ)) := by
      refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
      calc ∑ r ∈ s, δ / (4 * (K : ℝ) * ((pseCumSamples r : ℝ) ^ 2))
          ≤ ∑ r ∈ Finset.range N, δ / (4 * (K : ℝ) * ((pseCumSamples r : ℝ) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity
        _ = (δ / (4 * (K : ℝ))) * ∑ r ∈ Finset.range N, (1 : ℝ) / ((pseCumSamples r : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            field_simp [hK_real.ne']
        _ ≤ (δ / (4 * (K : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_pseCumSamples_sq_lt_two N).le (by positivity)
        _ = δ / (2 * (K : ℝ)) := by
            field_simp [hK_real.ne']; norm_num
    have hsub_summ : Summable (fun r : ℕ ↦ (cleanMeasure B).real (badPhaseArm a r)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun r ↦ hbad_single a r) hsumm
    have hne_top : ∑' r : ℕ, (cleanMeasure B) (badPhaseArm a r) ≠ ⊤ := by
      have hlhs : ∀ r : ℕ, (cleanMeasure B) (badPhaseArm a r) =
          ENNReal.ofReal ((cleanMeasure B).real (badPhaseArm a r)) := by
        intro r; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hlhs]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsub_summ]
      exact ENNReal.ofReal_ne_top
    have hle_union : (cleanMeasure B).real (badArm a) ≤
        ∑' r : ℕ, (cleanMeasure B).real (badPhaseArm a r) := by
      have hle_enn : (cleanMeasure B) (badArm a) ≤ ∑' r : ℕ, (cleanMeasure B) (badPhaseArm a r) :=
        measure_iUnion_le _
      simp only [measureReal_def]
      rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
      exact ENNReal.toReal_mono hne_top hle_enn
    calc (cleanMeasure B).real (badArm a)
        ≤ ∑' r : ℕ, (cleanMeasure B).real (badPhaseArm a r) := hle_union
      _ ≤ ∑' r : ℕ, δ / (4 * (K : ℝ) * ((pseCumSamples r : ℝ) ^ 2)) :=
          Summable.tsum_le_tsum (fun r ↦ hbad_single a r) hsub_summ hsumm
      _ ≤ δ / (2 * (K : ℝ)) := htsum_le
  have hcompl_sub : (pseScheduleGoodEvent hK δ B)ᶜ ⊆ ⋃ a : Fin K, badArm a := by
    intro ωCln hω
    simp only [Set.mem_compl_iff, pseScheduleGoodEvent, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨r, a, ha, hlt⟩ := hω
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨r, ha, hlt⟩⟩
  have hbad_total : (cleanMeasure B).real (pseScheduleGoodEvent hK δ B)ᶜ ≤ δ := by
    calc (cleanMeasure B).real (pseScheduleGoodEvent hK δ B)ᶜ
        ≤ (cleanMeasure B).real (⋃ a : Fin K, badArm a) := measureReal_mono hcompl_sub
      _ ≤ ∑ a : Fin K, (cleanMeasure B).real (badArm a) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _a : Fin K, δ / (2 * (K : ℝ)) := Finset.sum_le_sum fun a _ ↦ hbadArm_le a
      _ = (K : ℝ) * (δ / (2 * (K : ℝ))) := by simp
      _ = δ / 2 := by field_simp [hK_real.ne']
      _ ≤ δ := by linarith
  have hcompl_eq : (cleanMeasure B).real (pseScheduleGoodEvent hK δ B)ᶜ =
      1 - (cleanMeasure B).real (pseScheduleGoodEvent hK δ B) := by
    simp only [measureReal_def]
    rw [measure_compl (measurableSet_pseScheduleGoodEvent hK δ B) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

end AdaptiveConcentration

end Papers.arxiv_2604_02255
