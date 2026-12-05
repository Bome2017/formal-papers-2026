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

public import Papers.arxiv_2604_02255.PacketizedSE

/-!
# Packetized Successive Elimination: Coupling, Sample Complexity, and Typewriter Bounds

This module completes the formalization of Section 5 and Appendix C of
Merve Karakas, Osama Hanna, Lin F. Yang, and Christina Fragouli,
*"Best-Arm Identification with Noisy Actuation"* (`arXiv:2604.02255v1`),
proving:

- **Counted-Sample Coupling (`Lemma \ref{lem:counted-coupling}`)**: under `actuationMeasure W B`,
  the sequence of rewards observed during execution slots (`pseRawCleanOmega`) has the exact law
  `cleanMeasure B`.
- **Pathwise Replay Coupling (`Appendix C`, Steps 1–3)**: whenever every phase code `code r` is
  zero-error over `W`, on `InOutputSupportOmega W` the protocol `pseProtocol` simulates the clean
  phased Successive Elimination schedule (`pseCleanScheduleState`), returning the exact same
  arm estimate with physical stopping time `N_clean + ∑_{r < R} n r`.
- **Main Performance Theorem (`Theorem \ref{thm:PSE}`)**: for any `1`-sub-Gaussian bandit `B`
  with unique best arm `aStar` and minimum gap `Δ_min > 0`, `pseProtocol` is `δ`-correct and, with
  probability at least `1 - δ`, terminates within `N_clean + ∑_{r < R} n r` physical rounds where
  `R ≤ rStar + 1` for the first phase `rStar` satisfying `4 * β(t_{rStar}) < Δ_min`.
- **Typewriter Cycle Corollaries (`Corollary \ref{cor:PSE-C5C6}`)**: instantiating `pseProtocol`
  with `cycleFivePlanPacketCode` (`n_r = 6`) on $C_5$ and `cycleSixPlanPacketCode` (`n_r = 4`) on
  $C_6$ yields additive installation overheads `6 * R` and `4 * R`, respectively.
-/

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2604_02255

/-! ### 1. Counted-Sample Coupling (`Lemma \ref{lem:counted-coupling}`) -/

section CountedCouplingLaw

/-- Physical slot of the `s`-th counted sample (`0`-indexed) in `pseProtocol` (skipping the `n r`
installation rounds at the beginning of each phase `r`). -/
noncomputable def pseCountedSlot {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (s : ℕ) : ℕ := by
  classical
  have hex : ∃ r : ℕ, s < (pseScheduleState hK δ n code ω (r + 1)).2.1 :=
    ⟨s, Nat.lt_of_lt_of_le (Nat.lt_succ_self s)
      (le_pseScheduleState_counted hK δ n code ω (s + 1))⟩
  let r := Nat.find hex
  let st := pseScheduleState hK δ n code ω r
  exact st.1 + n r + (s - st.2.1)

/-- `pseCountedSlot` is strictly increasing in `s` (`Appendix C` Step 2). -/
lemma pseCountedSlot_strictMono {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) :
    StrictMono (pseCountedSlot hK δ n code ω) := by
  classical
  refine strictMono_nat_of_lt_succ fun s ↦ ?_
  have hex_s : ∃ r : ℕ, s < (pseScheduleState hK δ n code ω (r + 1)).2.1 :=
    ⟨s, Nat.lt_of_lt_of_le (Nat.lt_succ_self s)
      (le_pseScheduleState_counted hK δ n code ω (s + 1))⟩
  have hex_s1 : ∃ r : ℕ, s + 1 < (pseScheduleState hK δ n code ω (r + 1)).2.1 :=
    ⟨s + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self (s + 1))
      (le_pseScheduleState_counted hK δ n code ω (s + 2))⟩
  set r₀ := Nat.find hex_s
  set r₁ := Nat.find hex_s1
  have hr₀_spec : s < (pseScheduleState hK δ n code ω (r₀ + 1)).2.1 := Nat.find_spec hex_s
  have hr₁_spec : s + 1 < (pseScheduleState hK δ n code ω (r₁ + 1)).2.1 := Nat.find_spec hex_s1
  have hr₀_le_r₁ : r₀ ≤ r₁ := Nat.find_le (by omega)
  have hr₀_lower : (pseScheduleState hK δ n code ω r₀).2.1 ≤ s := by
    by_cases hr0 : r₀ = 0
    · rw [hr0]; exact Nat.zero_le s
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hlt : k < r₀ := by omega
      have hnot : ¬ s < (pseScheduleState hK δ n code ω (k + 1)).2.1 := Nat.find_min hex_s hlt
      have hk1 : k + 1 = r₀ := hk.symm
      rw [hk1] at hnot
      omega
  dsimp only [pseCountedSlot]
  change (pseScheduleState hK δ n code ω r₀).1 + n r₀ +
      (s - (pseScheduleState hK δ n code ω r₀).2.1) <
    (pseScheduleState hK δ n code ω r₁).1 + n r₁ +
      (s + 1 - (pseScheduleState hK δ n code ω r₁).2.1)
  by_cases hsame : r₀ = r₁
  · rw [hsame] at hr₀_lower ⊢
    omega
  · have hlt_r : r₀ + 1 ≤ r₁ := by omega
    have hstart_mono : ∀ a b : ℕ, a ≤ b →
        (pseScheduleState hK δ n code ω a).1 ≤ (pseScheduleState hK δ n code ω b).1 := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih =>
        rename_i m _
        have hne_m := pseScheduleState_nonempty hK δ n code ω m
        rw [pseScheduleState_succ, psePhaseStep_def]
        simp only [hne_m, ↓reduceDIte]
        omega
    have hne_r₀ := pseScheduleState_nonempty hK δ n code ω r₀
    have hstep_r₀ : (pseScheduleState hK δ n code ω (r₀ + 1)).1 =
        (pseScheduleState hK δ n code ω r₀).1 + n r₀ +
          pseExecLen (pseScheduleState hK δ n code ω r₀).2.2.1 r₀ := by
      rw [pseScheduleState_succ, psePhaseStep_def]
      simp only [hne_r₀, ↓reduceDIte]
    have hcnt_r₀ : (pseScheduleState hK δ n code ω (r₀ + 1)).2.1 =
        (pseScheduleState hK δ n code ω r₀).2.1 +
          pseExecLen (pseScheduleState hK δ n code ω r₀).2.2.1 r₀ := by
      rw [pseScheduleState_succ, psePhaseStep_def]
      simp only [hne_r₀, ↓reduceDIte]
    have hstart_le := hstart_mono (r₀ + 1) r₁ hlt_r
    rw [hstep_r₀] at hstart_le
    rw [hcnt_r₀] at hr₀_spec
    omega

/-- Extracted virtual clean reward stream along the counted slots of `pseProtocol`. -/
noncomputable def pseRawCleanOmega {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) : CleanOmega K :=
  fun s ↦ (ω (pseCountedSlot hK δ n code ω s)).2

/-- Definitional unfolding of `pseRawCleanOmega`. -/
lemma pseRawCleanOmega_def {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) :
    pseRawCleanOmega hK δ n code ω = fun s ↦ (ω (pseCountedSlot hK δ n code ω s)).2 := rfl

/-- `pseScheduleState` at phase `r` depends only on the first `m` physical steps of `ω` whenever
`phaseStart_r = m`. -/
lemma pseScheduleState_dependsOnlyOnPrefix {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K)) :
    ∀ (r m : ℕ) (S : Finset (Fin K)) (c : ℕ),
      DependsOnlyOnPrefix m (fun ω : ActuationOmega K ↦
        (pseScheduleState hK δ n code ω r).1 = m ∧
        (pseScheduleState hK δ n code ω r).2.1 = c ∧
        (pseScheduleState hK δ n code ω r).2.2.1 = S) := by
  classical
  intro r m S c
  let mDisc : MeasurableSpace (ℕ × ℕ × Finset (Fin K)) :=
    MeasurableSpace.generateFrom (Set.range Set.singleton)
  have hsingDisc : ∀ y : ℕ × ℕ × Finset (Fin K),
      @MeasurableSet (ℕ × ℕ × Finset (Fin K)) mDisc {y} :=
    fun y ↦ MeasurableSpace.measurableSet_generateFrom ⟨y, rfl⟩
  have : @MeasurableSingletonClass (ℕ × ℕ × Finset (Fin K)) mDisc :=
    { measurableSet_singleton := hsingDisc }
  let toExt : (Fin m → ActuationStep K) → ActuationOmega K := fun ωPref j ↦
    if hj : j < m then ωPref ⟨j, hj⟩ else (fun _ ↦ ⟨0, hK⟩, fun _ ↦ 0)
  have htoExt_eval : ∀ j : ℕ, Measurable (fun ωPref : Fin m → ActuationStep K ↦
      (toExt ωPref j).2) := by
    intro j
    dsimp only [toExt]
    split_ifs with hj
    · exact measurable_snd.comp (measurable_pi_apply (⟨j, hj⟩ : Fin m))
    · exact measurable_const
  have hcomp_disc : ∀ (f : (Fin m → ActuationStep K) → ℕ × ℕ × Finset (Fin K))
      (g : (ℕ × ℕ × Finset (Fin K)) → (Fin m → ActuationStep K) → ℝ),
      @Measurable _ _ _ mDisc f → (∀ d, Measurable (g d)) →
      Measurable (fun ωPref ↦ g (f ωPref) ωPref) := by
    intro f g hf hg U hU
    have heq_pre : (fun ωPref ↦ g (f ωPref) ωPref) ⁻¹' U =
        ⋃ d : ℕ × ℕ × Finset (Fin K), (f ⁻¹' {d}) ∩ (g d ⁻¹' U) := by
      ext ωPref
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨f ωPref, rfl, h⟩, fun ⟨d, hd, h⟩ ↦ hd ▸ h⟩
    rw [heq_pre]
    exact MeasurableSet.iUnion fun d ↦ (hf (hsingDisc d)).inter (hg d hU)
  have hrec : ∀ k : ℕ,
      @Measurable (Fin m → ActuationStep K) (ℕ × ℕ × Finset (Fin K)) _ mDisc
        (fun ωPref ↦
          ((pseScheduleState hK δ n code (toExt ωPref) k).1,
           (pseScheduleState hK δ n code (toExt ωPref) k).2.1,
           (pseScheduleState hK δ n code (toExt ωPref) k).2.2.1)) ∧
      ∀ a : Fin K, Measurable (fun ωPref : Fin m → ActuationStep K ↦
        (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 a) := by
    intro k
    induction k with
    | zero =>
      simp only [pseScheduleState_zero]
      exact ⟨@measurable_const (ℕ × ℕ × Finset (Fin K)) (Fin m → ActuationStep K) mDisc _
        (0, 0, Finset.univ), fun _ ↦ measurable_const⟩
    | succ k ihk =>
      obtain ⟨ih_disc, ih_sum⟩ := ihk
      refine ⟨?_, fun a ↦ ?_⟩
      · refine @measurable_of_countable_fibers (Fin m → ActuationStep K)
          (ℕ × ℕ × Finset (Fin K)) _ mDisc _ _ fun y ↦ ?_
        rcases y with ⟨y1, y2, y3⟩
        have heq_fib : (fun ωPref : Fin m → ActuationStep K ↦
            ((pseScheduleState hK δ n code (toExt ωPref) (k + 1)).1,
             (pseScheduleState hK δ n code (toExt ωPref) (k + 1)).2.1,
             (pseScheduleState hK δ n code (toExt ωPref) (k + 1)).2.2.1)) ⁻¹' {(y1, y2, y3)} =
            ⋃ (d : ℕ × ℕ × Finset (Fin K)),
              (((fun ωPref : Fin m → ActuationStep K ↦
                ((pseScheduleState hK δ n code (toExt ωPref) k).1,
                 (pseScheduleState hK δ n code (toExt ωPref) k).2.1,
                 (pseScheduleState hK δ n code (toExt ωPref) k).2.2.1)) ⁻¹' {d}) ∩
               {ωPref : Fin m → ActuationStep K |
                 let execStart := d.1 + n k
                 let L := pseExecLen d.2.2 k
                 let newCumSum : Fin K → ℝ := fun b ↦
                   (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 b +
                     ∑ j ∈ Finset.range L,
                       if psePlanArm hK d.2.2 j = b then
                         (toExt ωPref (execStart + j)).2 b else 0
                 let tEnd := pseCumSamples k
                 let newMean : Fin K → ℝ := fun b ↦
                   if tEnd = 0 then 0 else newCumSum b / (tEnd : ℝ)
                 (execStart + L, d.2.1 + L,
                   if hne : d.2.2.Nonempty then pseEliminate K δ k d.2.2 hne newMean
                   else Finset.univ) = (y1, y2, y3)}) := by
          ext ωPref
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
            Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hy
            refine ⟨((pseScheduleState hK δ n code (toExt ωPref) k).1,
              (pseScheduleState hK δ n code (toExt ωPref) k).2.1,
              (pseScheduleState hK δ n code (toExt ωPref) k).2.2.1), rfl, ?_⟩
            have hne := pseScheduleState_nonempty hK δ n code (toExt ωPref) k
            rw [pseScheduleState_succ, psePhaseStep_def] at hy
            simpa only [hne, ↓reduceDIte] using hy
          · rintro ⟨d, rfl, hy⟩
            have hne := pseScheduleState_nonempty hK δ n code (toExt ωPref) k
            rw [pseScheduleState_succ, psePhaseStep_def]
            simpa only [hne, ↓reduceDIte] using hy
        rw [heq_fib]
        refine MeasurableSet.iUnion fun d ↦ ?_
        refine (ih_disc (hsingDisc d)).inter ?_
        have hmean_meas : Measurable (fun ωPref : Fin m → ActuationStep K ↦
            fun b : Fin K ↦
              let execStart := d.1 + n k
              let L := pseExecLen d.2.2 k
              let newCumSum_b :=
                (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 b +
                  ∑ j ∈ Finset.range L,
                    if psePlanArm hK d.2.2 j = b then
                      (toExt ωPref (execStart + j)).2 b else 0
              let tEnd := pseCumSamples k
              if tEnd = 0 then 0 else newCumSum_b / (tEnd : ℝ)) := by
          refine Measurable.of_eval fun b ↦ ?_
          dsimp only
          split_ifs
          · exact measurable_const
          · refine Measurable.div_const ?_ _
            refine (ih_sum b).add (Finset.measurable_sum _ fun j _ ↦ ?_)
            split_ifs
            · exact (measurable_pi_apply b).comp (htoExt_eval _)
            · exact measurable_const
        by_cases hne : d.2.2.Nonempty
        · by_cases hy12 : d.1 + n k + pseExecLen d.2.2 k = y1 ∧
              d.2.1 + pseExecLen d.2.2 k = y2
          · have heq_set : {ωPref : Fin m → ActuationStep K |
                let execStart := d.1 + n k
                let L := pseExecLen d.2.2 k
                let newCumSum : Fin K → ℝ := fun b ↦
                  (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 b +
                    ∑ j ∈ Finset.range L,
                      if psePlanArm hK d.2.2 j = b then
                        (toExt ωPref (execStart + j)).2 b else 0
                let tEnd := pseCumSamples k
                let newMean : Fin K → ℝ := fun b ↦
                  if tEnd = 0 then 0 else newCumSum b / (tEnd : ℝ)
                (execStart + L, d.2.1 + L,
                  if hne' : d.2.2.Nonempty then pseEliminate K δ k d.2.2 hne' newMean
                  else Finset.univ) = (y1, y2, y3)} =
                (pseEliminate K δ k d.2.2 hne ∘ fun ωPref ↦
                  fun b ↦
                    let execStart := d.1 + n k
                    let L := pseExecLen d.2.2 k
                    let newCumSum_b :=
                      (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 b +
                        ∑ j ∈ Finset.range L,
                          if psePlanArm hK d.2.2 j = b then
                            (toExt ωPref (execStart + j)).2 b else 0
                    let tEnd := pseCumSamples k
                    if tEnd = 0 then 0 else newCumSum_b / (tEnd : ℝ)) ⁻¹' {y3} := by
              ext ωPref
              simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
                Set.mem_singleton_iff, hne, ↓reduceDIte, Prod.mk.injEq, hy12, true_and]
            rw [heq_set]
            have hsing_y3 : @MeasurableSet (Finset (Fin K))
                (MeasurableSpace.generateFrom (Set.range Set.singleton)) {y3} :=
              MeasurableSpace.measurableSet_generateFrom ⟨y3, rfl⟩
            exact hmean_meas ((measurable_pseEliminate K δ k d.2.2 hne) hsing_y3)
          · have hempty : {ωPref : Fin m → ActuationStep K |
                let execStart := d.1 + n k
                let L := pseExecLen d.2.2 k
                let newCumSum : Fin K → ℝ := fun b ↦
                  (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 b +
                    ∑ j ∈ Finset.range L,
                      if psePlanArm hK d.2.2 j = b then
                        (toExt ωPref (execStart + j)).2 b else 0
                let tEnd := pseCumSamples k
                let newMean : Fin K → ℝ := fun b ↦
                  if tEnd = 0 then 0 else newCumSum b / (tEnd : ℝ)
                (execStart + L, d.2.1 + L,
                  if hne' : d.2.2.Nonempty then pseEliminate K δ k d.2.2 hne' newMean
                  else Finset.univ) = (y1, y2, y3)} = ∅ := by
              ext ωPref
              simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
              tauto
            rw [hempty]
            exact MeasurableSet.empty
        · have heq_const : {ωPref : Fin m → ActuationStep K |
                let execStart := d.1 + n k
                let L := pseExecLen d.2.2 k
                let newCumSum : Fin K → ℝ := fun b ↦
                  (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 b +
                    ∑ j ∈ Finset.range L,
                      if psePlanArm hK d.2.2 j = b then
                        (toExt ωPref (execStart + j)).2 b else 0
                let tEnd := pseCumSamples k
                let newMean : Fin K → ℝ := fun b ↦
                  if tEnd = 0 then 0 else newCumSum b / (tEnd : ℝ)
                (execStart + L, d.2.1 + L,
                  if hne' : d.2.2.Nonempty then pseEliminate K δ k d.2.2 hne' newMean
                  else Finset.univ) = (y1, y2, y3)} =
              (fun _ : Fin m → ActuationStep K ↦
                (d.1 + n k + pseExecLen d.2.2 k, d.2.1 + pseExecLen d.2.2 k, Finset.univ)) ⁻¹'
                {(y1, y2, y3)} := by
            ext ωPref
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hne, ↓reduceDIte]
          rw [heq_const]
          exact measurableSet_preimage measurable_const (hsingDisc (y1, y2, y3))
      · have heq_fn : (fun ωPref : Fin m → ActuationStep K ↦
            (pseScheduleState hK δ n code (toExt ωPref) (k + 1)).2.2.2 a) =
            fun ωPref ↦
              (pseScheduleState hK δ n code (toExt ωPref) k).2.2.2 a +
                ∑ j ∈ Finset.range (pseExecLen
                    (pseScheduleState hK δ n code (toExt ωPref) k).2.2.1 k),
                  if psePlanArm hK (pseScheduleState hK δ n code (toExt ωPref) k).2.2.1 j = a then
                    (toExt ωPref ((pseScheduleState hK δ n code (toExt ωPref) k).1 + n k + j)).2 a
                  else 0 := by
          funext ωPref
          have hne := pseScheduleState_nonempty hK δ n code (toExt ωPref) k
          rw [pseScheduleState_succ, psePhaseStep_def]
          simp only [hne, ↓reduceDIte]
        rw [heq_fn]
        refine (ih_sum a).add (hcomp_disc
          (fun ωPref ↦
            ((pseScheduleState hK δ n code (toExt ωPref) k).1,
             (pseScheduleState hK δ n code (toExt ωPref) k).2.1,
             (pseScheduleState hK δ n code (toExt ωPref) k).2.2.1))
          (fun d ωPref ↦
            ∑ j ∈ Finset.range (pseExecLen d.2.2 k),
              if psePlanArm hK d.2.2 j = a then
                (toExt ωPref (d.1 + n k + j)).2 a else 0)
          ih_disc fun d ↦ ?_)
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        split_ifs
        · exact (measurable_pi_apply a).comp (htoExt_eval _)
        · exact measurable_const
  have hagree : ∀ (k : ℕ) (ω : ActuationOmega K),
      (pseScheduleState hK δ n code ω k).1 ≤ m →
      pseScheduleState hK δ n code (toExt (prefixProj m ω)) k =
        pseScheduleState hK δ n code ω k := by
    intro k ω
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ihk =>
      intro hle
      have hne_k := pseScheduleState_nonempty hK δ n code ω k
      have hle_k : (pseScheduleState hK δ n code ω k).1 ≤ m := by
        rw [pseScheduleState_succ, psePhaseStep_def] at hle
        simp only [hne_k, ↓reduceDIte] at hle
        omega
      have ih_eq := ihk hle_k
      rw [pseScheduleState_succ, psePhaseStep_def] at hle
      dsimp only at hle
      simp only [hne_k, ↓reduceDIte] at hle
      rw [pseScheduleState_succ, pseScheduleState_succ, ih_eq,
        psePhaseStep_def, psePhaseStep_def]
      simp only [hne_k, ↓reduceDIte]
      have hsum_eq : ∀ b : Fin K,
          (∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
            if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = b then
              (toExt (prefixProj m ω) ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 b
            else 0) =
          (∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
            if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = b then
              (ω ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 b
            else 0) := by
        intro b
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt := Finset.mem_range.mp hj
        have hslot_lt : (pseScheduleState hK δ n code ω k).1 + n k + j < m := by omega
        dsimp only [toExt, prefixProj]
        simp only [hslot_lt, ↓reduceDIte]
      have hcum_fun :
          (fun b ↦ (pseScheduleState hK δ n code ω k).2.2.2 b +
            ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
              if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = b then
                (toExt (prefixProj m ω) ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 b
              else 0) =
          (fun b ↦ (pseScheduleState hK δ n code ω k).2.2.2 b +
            ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
              if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = b then
                (ω ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 b
              else 0) := by
        funext b; rw [hsum_eq b]
      have hmean_fun :
          (fun a ↦ if pseCumSamples k = 0 then 0 else
            ((pseScheduleState hK δ n code ω k).2.2.2 a +
              ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
                if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
                  (toExt (prefixProj m ω) ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 a
                else 0) / (pseCumSamples k : ℝ)) =
          (fun a ↦ if pseCumSamples k = 0 then 0 else
            ((pseScheduleState hK δ n code ω k).2.2.2 a +
              ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
                if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
                  (ω ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 a
                else 0) / (pseCumSamples k : ℝ)) := by
        funext a; rw [hsum_eq a]
      simp only [hcum_fun, hmean_fun]
  have hle_back : ∀ (k : ℕ) (ω : ActuationOmega K),
      (pseScheduleState hK δ n code (toExt (prefixProj m ω)) k).1 ≤ m →
      (pseScheduleState hK δ n code ω k).1 ≤ m := by
    intro k ω
    induction k with
    | zero =>
      intro h
      exact h
    | succ k ihk =>
      intro hle
      have hne_ext := pseScheduleState_nonempty hK δ n code (toExt (prefixProj m ω)) k
      have hle_k : (pseScheduleState hK δ n code (toExt (prefixProj m ω)) k).1 ≤ m := by
        rw [pseScheduleState_succ, psePhaseStep_def] at hle
        simp only [hne_ext, ↓reduceDIte] at hle
        omega
      have ih_ω := ihk hle_k
      have hag_k := hagree k ω ih_ω
      have hne_k := pseScheduleState_nonempty hK δ n code ω k
      rw [pseScheduleState_succ, psePhaseStep_def] at hle ⊢
      simp only [hne_ext, hne_k, ↓reduceDIte] at hle ⊢
      rw [← hag_k]
      exact hle
  let fDisc : (Fin m → ActuationStep K) → ℕ × ℕ × Finset (Fin K) := fun ωPref ↦
    ((pseScheduleState hK δ n code (toExt ωPref) r).1,
     (pseScheduleState hK δ n code (toExt ωPref) r).2.1,
     (pseScheduleState hK δ n code (toExt ωPref) r).2.2.1)
  refine ⟨fDisc ⁻¹' {(m, c, S)}, (hrec r).1 (hsingDisc (m, c, S)), ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, fDisc, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hag := hagree r ω (by omega)
    rw [hag]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hag := hagree r ω (hle_back r ω (by omega))
    rw [← hag]
    exact ⟨h1, h2, h3⟩

private lemma pseScheduleState_counted_mono {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) {a b : ℕ} (hab : a ≤ b) :
    (pseScheduleState hK δ n code ω a).2.1 ≤ (pseScheduleState hK δ n code ω b).2.1 := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m' _
    have hne_m' := pseScheduleState_nonempty hK δ n code ω m'
    rw [pseScheduleState_succ, psePhaseStep_def]
    simp only [hne_m', ↓reduceDIte]
    omega

private lemma pseScheduleState_phaseStart_mono {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) {a b : ℕ} (hab : a ≤ b) :
    (pseScheduleState hK δ n code ω a).1 ≤ (pseScheduleState hK δ n code ω b).1 := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m' _
    have hne_m' := pseScheduleState_nonempty hK δ n code ω m'
    rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_m']
    dsimp only
    omega

/-- `pseCountedSlot hK δ n code ω s = m` depends only on the first `m` physical steps of `ω`. -/
lemma pseCountedSlot_dependsOnlyOnPrefix {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (s m : ℕ) :
    DependsOnlyOnPrefix m (fun ω : ActuationOmega K ↦ pseCountedSlot hK δ n code ω s = m) := by
  classical
  let candSet : Finset (ℕ × ℕ × Finset (Fin K)) :=
    ((Finset.range (s + 1)) ×ˢ (Finset.range (s + 1)) ×ˢ Finset.univ).filter
      (fun x ↦
        let p₀ := m - n x.1 - (s - x.2.1)
        p₀ + n x.1 + (s - x.2.1) = m ∧ x.2.1 ≤ s ∧ s < x.2.1 + pseExecLen x.2.2 x.1)
  have hdecomp : (fun ω : ActuationOmega K ↦ pseCountedSlot hK δ n code ω s = m) =
      fun ω ↦ ∃ x ∈ candSet,
        let p₀ := m - n x.1 - (s - x.2.1)
        (pseScheduleState hK δ n code ω x.1).1 = p₀ ∧
        (pseScheduleState hK δ n code ω x.1).2.1 = x.2.1 ∧
        (pseScheduleState hK δ n code ω x.1).2.2.1 = x.2.2 := by
    ext ω
    simp only [candSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    have hex_s : ∃ r : ℕ, s < (pseScheduleState hK δ n code ω (r + 1)).2.1 :=
      ⟨s, Nat.lt_of_lt_of_le (Nat.lt_succ_self s)
        (le_pseScheduleState_counted hK δ n code ω (s + 1))⟩
    constructor
    · intro hm
      set r := Nat.find hex_s
      have hr_lt : r < s + 1 := Nat.lt_succ_of_le (Nat.find_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self s)
          (le_pseScheduleState_counted hK δ n code ω (s + 1))))
      have hr_spec : s < (pseScheduleState hK δ n code ω (r + 1)).2.1 := Nat.find_spec hex_s
      have hr_lower : (pseScheduleState hK δ n code ω r).2.1 ≤ s := by
        by_cases hr0 : r = 0
        · rw [hr0]; exact Nat.zero_le s
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have hlt : k < r := by omega
          have hnot : ¬ s < (pseScheduleState hK δ n code ω (k + 1)).2.1 := Nat.find_min hex_s hlt
          have hk1 : k + 1 = r := hk.symm
          rw [hk1] at hnot
          omega
      dsimp only [pseCountedSlot] at hm
      change (pseScheduleState hK δ n code ω r).1 + n r +
        (s - (pseScheduleState hK δ n code ω r).2.1) = m at hm
      have hne_r := pseScheduleState_nonempty hK δ n code ω r
      have hcnt_r : (pseScheduleState hK δ n code ω (r + 1)).2.1 =
          (pseScheduleState hK δ n code ω r).2.1 +
            pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r := by
        rw [pseScheduleState_succ, psePhaseStep_def]
        simp only [hne_r, ↓reduceDIte]
      rw [hcnt_r] at hr_spec
      set st := pseScheduleState hK δ n code ω r
      have hp₀ : m - n r - (s - st.2.1) = st.1 := by omega
      refine ⟨(r, st.2.1, st.2.2.1), ?_, hp₀.symm, rfl, rfl⟩
      dsimp only
      exact ⟨⟨hr_lt, Nat.lt_succ_of_le hr_lower⟩, by omega, hr_lower, hr_spec⟩
    · rintro ⟨⟨r, c, S⟩, ⟨⟨hr_lt, hc_lt⟩, hp_eq, hc_le, hs_lt⟩, h1, h2, h3⟩
      dsimp only at h1 h2 h3 hp_eq hc_le hs_lt
      have hne_r := pseScheduleState_nonempty hK δ n code ω r
      have hfind_eq : Nat.find hex_s = r := by
        apply le_antisymm
        · refine Nat.find_le ?_
          rw [pseScheduleState_succ, psePhaseStep_def]
          simp only [hne_r, ↓reduceDIte]
          rw [h2, h3]
          exact hs_lt
        · by_contra hlt_r
          push Not at hlt_r
          have hspec : s < (pseScheduleState hK δ n code ω (Nat.find hex_s + 1)).2.1 :=
            Nat.find_spec hex_s
          have hle_c : (pseScheduleState hK δ n code ω (Nat.find hex_s + 1)).2.1 ≤
              (pseScheduleState hK δ n code ω r).2.1 :=
            pseScheduleState_counted_mono hK δ n code ω (Nat.succ_le_of_lt hlt_r)
          omega
      dsimp only [pseCountedSlot]
      change (pseScheduleState hK δ n code ω (Nat.find hex_s)).1 + n (Nat.find hex_s) +
        (s - (pseScheduleState hK δ n code ω (Nat.find hex_s)).2.1) = m
      rw [hfind_eq, h1, h2]
      exact hp_eq
  rw [hdecomp]
  refine dependsOnlyOnPrefix_finset_exists candSet fun x hx ↦ ?_
  obtain ⟨_, hp_eq, _, _⟩ := Finset.mem_filter.mp hx
  have hp_le : m - n x.1 - (s - x.2.1) ≤ m := by omega
  exact (pseScheduleState_dependsOnlyOnPrefix hK δ n code x.1
    (m - n x.1 - (s - x.2.1)) x.2.2 x.2.1).mono hp_le

/-- Under `actuationMeasure W B`, the counted reward sequence `pseRawCleanOmega` has the exact
law `cleanMeasure B` (`Lemma \ref{lem:counted-coupling}`). -/
theorem map_pseRawCleanOmega {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K} (hB : IsProbBandit B) :
    (actuationMeasure W B).map (pseRawCleanOmega hK δ n code) = cleanMeasure B := by
  have : ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  have hmp := measurePreserving_subseq_infinitePi (stepMeasure W B)
    (fun s ω ↦ pseCountedSlot hK δ n code ω s)
    (fun ω ↦ pseCountedSlot_strictMono hK δ n code ω)
    (fun s m ↦ pseCountedSlot_dependsOnlyOnPrefix hK δ n code s m)
  have hmap_mp : (actuationMeasure W B).map (fun ω s ↦ ω (pseCountedSlot hK δ n code ω s)) =
      actuationMeasure W B := hmp.map_eq
  have hcomp : pseRawCleanOmega hK δ n code =
      (fun ω' : ActuationOmega K ↦ fun s ↦ (ω' s).2) ∘
        (fun ω : ActuationOmega K ↦ fun s ↦ ω (pseCountedSlot hK δ n code ω s)) := rfl
  have hmeas_snd : Measurable (fun ω' : ActuationOmega K ↦ fun s ↦ (ω' s).2) :=
    Measurable.of_eval fun s ↦ measurable_snd.comp (measurable_pi_apply s)
  have hstep_snd : (stepMeasure W B).map Prod.snd = Measure.pi B.rewardMeasure := by
    rw [stepMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hcomp, ← Measure.map_map hmeas_snd hmp.measurable, hmap_mp,
    actuationMeasure_def, cleanMeasure_def,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ stepMeasure W B) (fun _ ↦ measurable_snd)]
  simp only [hstep_snd]

end CountedCouplingLaw

/-! ### 2. Clean Phased Schedule & Pathwise Replay Coupling (`Appendix C`, Steps 1–3) -/

section PathwiseReplayCoupling

/-- Single-phase transition of the clean phased-SE schedule `(countedSoFar_r, S_r, cumSum_r)`
operating directly on a clean reward stream `ωCln : CleanOmega K`. -/
noncomputable def pseCleanPhaseStep {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (r : ℕ)
    (st : ℕ × Finset (Fin K) × (Fin K → ℝ)) :
    ℕ × Finset (Fin K) × (Fin K → ℝ) :=
  let countedSoFar := st.1
  let S := st.2.1
  let cumSum := st.2.2
  if hS : S.Nonempty then
    let L := pseExecLen S r
    let phaseArmSum : Fin K → ℝ := fun a ↦
      ∑ j ∈ Finset.range L,
        if psePlanArm hK S j = a then ωCln (countedSoFar + j) a else 0
    let newCumSum : Fin K → ℝ := fun a ↦ cumSum a + phaseArmSum a
    let tEnd := pseCumSamples r
    let newMean : Fin K → ℝ := fun a ↦ if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
    (countedSoFar + L, pseEliminate K δ r S hS newMean, newCumSum)
  else
    st

/-- Definitional unfolding of `pseCleanPhaseStep`. -/
lemma pseCleanPhaseStep_def {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (r : ℕ)
    (st : ℕ × Finset (Fin K) × (Fin K → ℝ)) :
    pseCleanPhaseStep hK δ ωCln r st =
      let countedSoFar := st.1
      let S := st.2.1
      let cumSum := st.2.2
      if hS : S.Nonempty then
        let L := pseExecLen S r
        let phaseArmSum : Fin K → ℝ := fun a ↦
          ∑ j ∈ Finset.range L,
            if psePlanArm hK S j = a then ωCln (countedSoFar + j) a else 0
        let newCumSum : Fin K → ℝ := fun a ↦ cumSum a + phaseArmSum a
        let tEnd := pseCumSamples r
        let newMean : Fin K → ℝ := fun a ↦ if tEnd = 0 then 0 else newCumSum a / (tEnd : ℝ)
        (countedSoFar + L, pseEliminate K δ r S hS newMean, newCumSum)
      else
        st := rfl

/-- Unbounded clean phased-SE schedule state `(countedSoFar_r, S_r, cumSum_r)` on
`ωCln : CleanOmega K`. -/
noncomputable def pseCleanScheduleState {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) : ℕ → ℕ × Finset (Fin K) × (Fin K → ℝ)
  | 0 => (0, Finset.univ, fun _ ↦ 0)
  | r + 1 => pseCleanPhaseStep hK δ ωCln r (pseCleanScheduleState hK δ ωCln r)

/-- `pseCleanScheduleState` at phase `0`. -/
lemma pseCleanScheduleState_zero {K : ℕ} (hK : 0 < K) (δ : ℝ) (ωCln : CleanOmega K) :
    pseCleanScheduleState hK δ ωCln 0 = (0, Finset.univ, fun _ ↦ 0) := rfl

/-- `pseCleanScheduleState` at phase `r + 1`. -/
lemma pseCleanScheduleState_succ {K : ℕ} (hK : 0 < K) (δ : ℝ) (ωCln : CleanOmega K) (r : ℕ) :
    pseCleanScheduleState hK δ ωCln (r + 1) =
      pseCleanPhaseStep hK δ ωCln r (pseCleanScheduleState hK δ ωCln r) := rfl

/-- Active set `S_r` in `pseCleanScheduleState` is always nonempty. -/
lemma pseCleanScheduleState_nonempty {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (r : ℕ) :
    (pseCleanScheduleState hK δ ωCln r).2.1.Nonempty := by
  induction r with
  | zero => exact ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  | succ r ih =>
    dsimp only [pseCleanScheduleState, pseCleanPhaseStep]
    simp only [ih, ↓reduceDIte]
    exact pseEliminate_nonempty K δ r _ _ _

/-- Active sets in `pseCleanScheduleState` shrink monotonically (`S_{r+1} ⊆ S_r`). -/
lemma pseCleanScheduleState_subset_succ {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (r : ℕ) :
    (pseCleanScheduleState hK δ ωCln (r + 1)).2.1 ⊆
      (pseCleanScheduleState hK δ ωCln r).2.1 := by
  have hne := pseCleanScheduleState_nonempty hK δ ωCln r
  dsimp only [pseCleanScheduleState, pseCleanPhaseStep]
  simp only [hne, ↓reduceDIte]
  exact pseEliminate_subset K δ r _ _ _

/-- Active sets in `pseCleanScheduleState` are nested (`r₁ ≤ r₂ → S_{r₂} ⊆ S_{r₁}`). -/
lemma pseCleanScheduleState_subset {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (pseCleanScheduleState hK δ ωCln r₂).2.1 ⊆
      (pseCleanScheduleState hK δ ωCln r₁).2.1 := by
  induction hr with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (pseCleanScheduleState_subset_succ hK δ ωCln _).trans ih

/-- `countedSoFar_r` grows by at least `1` per phase (`r ≤ countedSoFar_r`). -/
lemma le_pseCleanScheduleState_counted {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (r : ℕ) :
    r ≤ (pseCleanScheduleState hK δ ωCln r).1 := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hne := pseCleanScheduleState_nonempty hK δ ωCln r
    have hL : 1 ≤ pseExecLen (pseCleanScheduleState hK δ ωCln r).2.1 r :=
      one_le_pseExecLen hne r
    dsimp only [pseCleanScheduleState, pseCleanPhaseStep]
    simp only [hne, ↓reduceDIte]
    omega

/-- At most `K * pseCumSamples r` counted samples are taken through the end of phase `r`. -/
lemma pseCleanScheduleState_counted_succ_le {K : ℕ} (hK : 0 < K) (δ : ℝ)
    (ωCln : CleanOmega K) (r : ℕ) :
    (pseCleanScheduleState hK δ ωCln (r + 1)).1 ≤ K * pseCumSamples r := by
  induction r with
  | zero =>
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := pseCleanScheduleState_nonempty hK δ ωCln 0
    dsimp only [pseCleanScheduleState, pseCleanPhaseStep]
    rw [pseExecLen_def, psePhaseBudget_def, pseCumSamples_def]
    simp only [hne, ↓reduceDIte, Finset.card_univ, Fintype.card_fin]
    omega
  | succ r ih =>
    have hne := pseCleanScheduleState_nonempty hK δ ωCln (r + 1)
    have hcard : (pseCleanScheduleState hK δ ωCln (r + 1)).2.1.card ≤ K := by
      calc (pseCleanScheduleState hK δ ωCln (r + 1)).2.1.card
          ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ _
        _ = K := Fintype.card_fin K
    have hL : pseExecLen (pseCleanScheduleState hK δ ωCln (r + 1)).2.1 (r + 1) ≤
        K * psePhaseBudget (r + 1) :=
      Nat.mul_le_mul_right _ hcard
    have hstep : (pseCleanScheduleState hK δ ωCln (r + 2)).1 =
        (pseCleanScheduleState hK δ ωCln (r + 1)).1 +
          pseExecLen (pseCleanScheduleState hK δ ωCln (r + 1)).2.1 (r + 1) := by
      change (pseCleanPhaseStep hK δ ωCln (r + 1)
        (pseCleanScheduleState hK δ ωCln (r + 1))).1 = _
      dsimp only [pseCleanPhaseStep]
      rw [dite_eq_left hne]
    rw [hstep, pseCumSamples_succ, Nat.mul_add]
    exact Nat.add_le_add ih hL

/-- Exact slot formula for `pseCountedSlot` inside phase `r`: for `j < pseExecLen S_r r`,
the `(countedSoFar_r + j)`-th counted sample sits at physical slot `phaseStart_r + n r + j`. -/
lemma pseCountedSlot_phase_offset {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (r j : ℕ)
    (hj : j < pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r) :
    pseCountedSlot hK δ n code ω ((pseScheduleState hK δ n code ω r).2.1 + j) =
      (pseScheduleState hK δ n code ω r).1 + n r + j := by
  classical
  set st := pseScheduleState hK δ n code ω r
  set s := st.2.1 + j
  have hne_r := pseScheduleState_nonempty hK δ n code ω r
  have hcnt_r : (pseScheduleState hK δ n code ω (r + 1)).2.1 =
      st.2.1 + pseExecLen st.2.2.1 r := by
    rw [pseScheduleState_succ, psePhaseStep_def]
    simp only [hne_r, ↓reduceDIte]
    rfl
  have hs_lt : s < (pseScheduleState hK δ n code ω (r + 1)).2.1 := by
    rw [hcnt_r]; dsimp only [s]; omega
  have hex : ∃ r' : ℕ, s < (pseScheduleState hK δ n code ω (r' + 1)).2.1 := ⟨r, hs_lt⟩
  have hfind_eq : Nat.find hex = r := by
    apply le_antisymm
    · exact Nat.find_le hs_lt
    · by_contra hlt
      push Not at hlt
      have hspec : s < (pseScheduleState hK δ n code ω (Nat.find hex + 1)).2.1 :=
        Nat.find_spec hex
      have hle : (pseScheduleState hK δ n code ω (Nat.find hex + 1)).2.1 ≤
          (pseScheduleState hK δ n code ω r).2.1 :=
        pseScheduleState_counted_mono hK δ n code ω (Nat.succ_le_of_lt hlt)
      dsimp only [s, st] at hspec
      omega
  dsimp only [pseCountedSlot]
  change (pseScheduleState hK δ n code ω (Nat.find hex)).1 + n (Nat.find hex) +
    (s - (pseScheduleState hK δ n code ω (Nat.find hex)).2.1) = st.1 + n r + j
  rw [hfind_eq]
  change st.1 + n r + (st.2.1 + j - st.2.1) = st.1 + n r + j
  omega

private lemma pseEliminate_congr {K : ℕ} (δ : ℝ) (r : ℕ)
    {S₁ S₂ : Finset (Fin K)} (hS : S₁ = S₂)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    {f₁ f₂ : Fin K → ℝ} (hf : f₁ = f₂) :
    pseEliminate K δ r S₁ h₁ f₁ = pseEliminate K δ r S₂ h₂ f₂ := by
  subst hS hf; rfl

/-- The counted components `(countedSoFar_r, S_r, cumSum_r)` of `pseScheduleState` on `ω`
match `pseCleanScheduleState` on `pseRawCleanOmega hK δ n code ω` at every phase `r`, and
`phaseStart_r = countedSoFar_r + ∑ k ∈ Finset.range r, n k`. -/
theorem pseScheduleState_eq_pseCleanScheduleState {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (r : ℕ) :
    (pseScheduleState hK δ n code ω r).2 =
      pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r ∧
    (pseScheduleState hK δ n code ω r).1 =
      (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).1 +
        ∑ k ∈ Finset.range r, n k := by
  induction r with
  | zero =>
    simp [pseScheduleState_zero, pseCleanScheduleState]
  | succ r ih =>
    obtain ⟨ih_snd, ih_fst⟩ := ih
    have hne_ω := pseScheduleState_nonempty hK δ n code ω r
    have hne_cln := pseCleanScheduleState_nonempty hK δ (pseRawCleanOmega hK δ n code ω) r
    have hS_eq : (pseScheduleState hK δ n code ω r).2.2.1 =
        (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1 := by
      have := congrArg Prod.snd ih_snd
      exact congrArg Prod.fst this
    have hcnt_eq : (pseScheduleState hK δ n code ω r).2.1 =
        (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).1 :=
      congrArg Prod.fst ih_snd
    have hsum_eq : (pseScheduleState hK δ n code ω r).2.2.2 =
        (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.2 := by
      have := congrArg Prod.snd ih_snd
      exact congrArg Prod.snd this
    have hrew_sum : ∀ a : Fin K,
        (∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r),
          if psePlanArm hK (pseScheduleState hK δ n code ω r).2.2.1 j = a then
            (ω ((pseScheduleState hK δ n code ω r).1 + n r + j)).2 a
          else 0) =
        (∑ j ∈ Finset.range (pseExecLen
            (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1 r),
          if psePlanArm hK
              (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1 j = a then
            pseRawCleanOmega hK δ n code ω
              ((pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).1 + j) a
          else 0) := by
      intro a
      simp only [hS_eq, ← hcnt_eq]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r := by
        rw [hS_eq]; exact Finset.mem_range.mp hj
      dsimp only [pseRawCleanOmega]
      rw [pseCountedSlot_phase_offset hK δ n code ω r j hj_lt]
    have hrew_fun :
        (fun a : Fin K ↦ (pseScheduleState hK δ n code ω r).2.2.2 a +
          ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r),
            if psePlanArm hK (pseScheduleState hK δ n code ω r).2.2.1 j = a then
              (ω ((pseScheduleState hK δ n code ω r).1 + n r + j)).2 a
            else 0) =
        (fun a : Fin K ↦
          (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.2 a +
            ∑ j ∈ Finset.range (pseExecLen
                (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1 r),
              if psePlanArm hK
                  (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1 j = a then
                pseRawCleanOmega hK δ n code ω
                  ((pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).1 + j) a
              else 0) := by
      funext a; rw [hsum_eq, hrew_sum a]
    have hmean_fun :
        (fun a : Fin K ↦ if pseCumSamples r = 0 then 0 else
          ((pseScheduleState hK δ n code ω r).2.2.2 a +
            ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r),
              if psePlanArm hK (pseScheduleState hK δ n code ω r).2.2.1 j = a then
                (ω ((pseScheduleState hK δ n code ω r).1 + n r + j)).2 a
              else 0) / (pseCumSamples r : ℝ)) =
        (fun a : Fin K ↦ if pseCumSamples r = 0 then 0 else
          ((pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.2 a +
            ∑ j ∈ Finset.range (pseExecLen
                (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1 r),
              if psePlanArm hK
                  (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1 j = a then
                pseRawCleanOmega hK δ n code ω
                  ((pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).1 + j) a
              else 0) / (pseCumSamples r : ℝ)) := by
      funext a
      rw [congrFun hrew_fun a]
    rw [pseScheduleState_succ, psePhaseStep_def]
    dsimp only [pseCleanScheduleState, pseCleanPhaseStep]
    simp only [hne_ω, hne_cln, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ hrew_fun)
      · dsimp only; rw [hcnt_eq, hS_eq]
      · dsimp only; exact pseEliminate_congr δ r hS_eq _ _ hmean_fun
    · rw [Finset.sum_range_succ, ih_fst, hS_eq]
      ring

private lemma pseLearnerStateReplay_step_phase {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (k fuel t : ℕ) (ht : Fin t → Fin K × ℝ)
    (hcard : 1 < (pseScheduleState hK δ n code ω k).2.2.1.card)
    (ht_ge : (pseScheduleState hK δ n code ω (k + 1)).1 ≤ t)
    (hrew : ∀ j (hj : j < pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
      (ht ⟨(pseScheduleState hK δ n code ω k).1 + n k + j, by
        have hne := pseScheduleState_nonempty hK δ n code ω k
        have hp : (pseScheduleState hK δ n code ω (k + 1)).1 =
            (pseScheduleState hK δ n code ω k).1 + n k +
              pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k := by
          rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne]
        omega⟩).2 =
      (ω ((pseScheduleState hK δ n code ω k).1 + n k + j)).2
        (psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j)) :
    pseLearnerStateReplay hK δ n code (fuel + 1) k
        (pseScheduleState hK δ n code ω k).1
        (pseScheduleState hK δ n code ω k).2.2.1
        (pseScheduleState hK δ n code ω k).2.2.2 t ht =
      pseLearnerStateReplay hK δ n code fuel (k + 1)
        (pseScheduleState hK δ n code ω (k + 1)).1
        (pseScheduleState hK δ n code ω (k + 1)).2.2.1
        (pseScheduleState hK δ n code ω (k + 1)).2.2.2 t ht := by
  have hne := pseScheduleState_nonempty hK δ n code ω k
  have hp_succ : (pseScheduleState hK δ n code ω (k + 1)).1 =
      (pseScheduleState hK δ n code ω k).1 + n k +
        pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k := by
    rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne]
  have hge : (pseScheduleState hK δ n code ω k).1 ≤ t := by omega
  have hnot_off : ¬ t < (pseScheduleState hK δ n code ω k).1 + n k := by omega
  have hnot_exec : ¬ t < (pseScheduleState hK δ n code ω k).1 + n k +
      pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k := by omega
  rw [pseLearnerStateReplay_succ, dite_eq_left hne, dite_eq_left hcard, dite_eq_left hge,
    dite_eq_right hnot_off, dite_eq_right hnot_exec]
  dsimp only
  have hsum_eq : ∀ a : Fin K,
      (∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
        if hs : (pseScheduleState hK δ n code ω k).1 + n k + j < t then
          if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
            (ht ⟨(pseScheduleState hK δ n code ω k).1 + n k + j, hs⟩).2
          else 0
        else 0) =
      (∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
        if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
          (ω ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 a
        else 0) := by
    intro a
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    have hs : (pseScheduleState hK δ n code ω k).1 + n k + j < t := by omega
    rw [dite_eq_left hs, hrew j hj_lt]
    split_ifs with harm
    · rw [harm]
    · rfl
  have hcum : (fun a : Fin K ↦ (pseScheduleState hK δ n code ω k).2.2.2 a +
      ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
        if hs : (pseScheduleState hK δ n code ω k).1 + n k + j < t then
          if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
            (ht ⟨(pseScheduleState hK δ n code ω k).1 + n k + j, hs⟩).2
          else 0
        else 0) =
      (pseScheduleState hK δ n code ω (k + 1)).2.2.2 := by
    funext a
    rw [hsum_eq a, pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne]
  have hS : pseEliminate K δ k (pseScheduleState hK δ n code ω k).2.2.1 hne
      (fun a ↦ if pseCumSamples k = 0 then 0 else
        ((pseScheduleState hK δ n code ω k).2.2.2 a +
          ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
            if hs : (pseScheduleState hK δ n code ω k).1 + n k + j < t then
              if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
                (ht ⟨(pseScheduleState hK δ n code ω k).1 + n k + j, hs⟩).2
              else 0
            else 0) / (pseCumSamples k : ℝ)) =
      (pseScheduleState hK δ n code ω (k + 1)).2.2.1 := by
    have hmean : (fun a : Fin K ↦ if pseCumSamples k = 0 then 0 else
        ((pseScheduleState hK δ n code ω k).2.2.2 a +
          ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
            if hs : (pseScheduleState hK δ n code ω k).1 + n k + j < t then
              if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
                (ht ⟨(pseScheduleState hK δ n code ω k).1 + n k + j, hs⟩).2
              else 0
            else 0) / (pseCumSamples k : ℝ)) =
        (fun a : Fin K ↦ if pseCumSamples k = 0 then 0 else
          ((pseScheduleState hK δ n code ω k).2.2.2 a +
            ∑ j ∈ Finset.range (pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k),
              if psePlanArm hK (pseScheduleState hK δ n code ω k).2.2.1 j = a then
                (ω ((pseScheduleState hK δ n code ω k).1 + n k + j)).2 a
              else 0) / (pseCumSamples k : ℝ)) := by
      funext a; rw [hsum_eq a]
    rw [hmean, pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne]
  rw [← hp_succ, hS, hcum]

private lemma pseLearnerStateReplay_advance {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (ω : ActuationOmega K) (k fuel t : ℕ) (ht : Fin t → Fin K × ℝ)
    (hcard : ∀ r < k, 1 < (pseScheduleState hK δ n code ω r).2.2.1.card)
    (ht_ge : (pseScheduleState hK δ n code ω k).1 ≤ t)
    (hrew : ∀ (r : ℕ) (_hr : r < k) (j : ℕ)
        (_hj : j < pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r)
        (hlt : (pseScheduleState hK δ n code ω r).1 + n r + j < t),
      (ht ⟨(pseScheduleState hK δ n code ω r).1 + n r + j, hlt⟩).2 =
      (ω ((pseScheduleState hK δ n code ω r).1 + n r + j)).2
        (psePlanArm hK (pseScheduleState hK δ n code ω r).2.2.1 j)) :
    pseLearnerStateReplay hK δ n code (fuel + k) 0 0 Finset.univ (fun _ ↦ 0) t ht =
      pseLearnerStateReplay hK δ n code fuel k
        (pseScheduleState hK δ n code ω k).1
        (pseScheduleState hK δ n code ω k).2.2.1
        (pseScheduleState hK δ n code ω k).2.2.2 t ht := by
  induction k generalizing fuel with
  | zero => rfl
  | succ m ihm =>
    have hstep := pseLearnerStateReplay_step_phase hK δ n code ω m fuel t ht
      (hcard m (Nat.lt_succ_self m)) ht_ge (fun j hj ↦ hrew m (Nat.lt_succ_self m) j hj _)
    have hm_le : (pseScheduleState hK δ n code ω m).1 ≤ t := by
      have hne_m := pseScheduleState_nonempty hK δ n code ω m
      have hp : (pseScheduleState hK δ n code ω (m + 1)).1 =
          (pseScheduleState hK δ n code ω m).1 + n m +
            pseExecLen (pseScheduleState hK δ n code ω m).2.2.1 m := by
        rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_m]
      omega
    have hf_assoc : fuel + (m + 1) = (fuel + 1) + m := by omega
    rw [hf_assoc, ihm (fuel + 1) (fun r hr ↦ hcard r (by omega)) hm_le
      (fun r hr j hj hlt ↦ hrew r (by omega) j hj hlt), hstep]

private lemma pseAgentReplay_step_phase {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (W : DiscreteChannel (Fin K) (Fin K)) (k : ℕ) (hcode : IsZeroErrorCode W (code k))
    (ω : ActuationOmega K) (hsupp : InOutputSupportOmega W ω)
    (fuel t : ℕ) (holdArm : Fin K) (yt : Fin (t + 1) → Fin K)
    (ht_ge : (pseScheduleState hK δ n code ω (k + 1)).1 ≤ t)
    (hy : ∀ (i : ℕ) (hi : i < n k),
      yt ⟨(pseScheduleState hK δ n code ω k).1 + i, by
        have hne := pseScheduleState_nonempty hK δ n code ω k
        have hp : (pseScheduleState hK δ n code ω (k + 1)).1 =
            (pseScheduleState hK δ n code ω k).1 + n k +
              pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k := by
          rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne]
        omega⟩ =
      (ω ((pseScheduleState hK δ n code ω k).1 + i)).1
        ((code k).enc ⟨(pseScheduleState hK δ n code ω k).2.2.1,
          pseScheduleState_nonempty hK δ n code ω k⟩ ⟨i, hi⟩)) :
    ∃ hold' : Fin K,
      pseAgentReplay hK n code (fuel + 1) k
          (pseScheduleState hK δ n code ω k).1 holdArm t yt =
        pseAgentReplay hK n code fuel (k + 1)
          (pseScheduleState hK δ n code ω (k + 1)).1 hold' t yt := by
  have hne := pseScheduleState_nonempty hK δ n code ω k
  have hp_succ : (pseScheduleState hK δ n code ω (k + 1)).1 =
      (pseScheduleState hK δ n code ω k).1 + n k +
        pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k := by
    rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne]
  have hnot_off : ¬ t < (pseScheduleState hK δ n code ω k).1 + n k := by omega
  have hnot_exec : ¬ t < (pseScheduleState hK δ n code ω k).1 + n k +
      pseExecLen (pseScheduleState hK δ n code ω k).2.2.1 k := by omega
  rw [pseAgentReplay_succ, dite_eq_right hnot_off]
  dsimp only
  let yPacket : Fin (n k) → Fin K := fun idx ↦
    yt ⟨(pseScheduleState hK δ n code ω k).1 + idx.val, by omega⟩
  have hdec : (code k).dec yPacket = ⟨(pseScheduleState hK δ n code ω k).2.2.1, hne⟩ := by
    refine hcode ⟨(pseScheduleState hK δ n code ω k).2.2.1, hne⟩ yPacket fun idx ↦ ?_
    dsimp only [yPacket]
    rw [hy idx.val idx.isLt]
    exact hsupp _ _
  have hS_eq : ((code k).dec yPacket).1 = (pseScheduleState hK δ n code ω k).2.2.1 :=
    congrArg Subtype.val hdec
  rw [hS_eq, dite_eq_right hnot_exec, ← hp_succ]
  exact ⟨_, rfl⟩

private lemma pseAgentReplay_advance {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (W : DiscreteChannel (Fin K) (Fin K)) (hcode : ∀ r : ℕ, IsZeroErrorCode W (code r))
    (ω : ActuationOmega K) (hsupp : InOutputSupportOmega W ω)
    (k fuel t : ℕ) (yt : Fin (t + 1) → Fin K)
    (ht_ge : (pseScheduleState hK δ n code ω k).1 ≤ t)
    (hy : ∀ r < k, ∀ (i : ℕ) (hi : i < n r)
        (hlt : (pseScheduleState hK δ n code ω r).1 + i < t + 1),
      yt ⟨(pseScheduleState hK δ n code ω r).1 + i, hlt⟩ =
        (ω ((pseScheduleState hK δ n code ω r).1 + i)).1
          ((code r).enc ⟨(pseScheduleState hK δ n code ω r).2.2.1,
            pseScheduleState_nonempty hK δ n code ω r⟩ ⟨i, hi⟩)) :
    ∃ hold' : Fin K,
      pseAgentReplay hK n code (fuel + k) 0 0 ⟨0, hK⟩ t yt =
        pseAgentReplay hK n code fuel k (pseScheduleState hK δ n code ω k).1 hold' t yt := by
  induction k generalizing fuel with
  | zero => exact ⟨⟨0, hK⟩, rfl⟩
  | succ m ihm =>
    have hm_le : (pseScheduleState hK δ n code ω m).1 ≤ t := by
      have hne_m := pseScheduleState_nonempty hK δ n code ω m
      have hp : (pseScheduleState hK δ n code ω (m + 1)).1 =
          (pseScheduleState hK δ n code ω m).1 + n m +
            pseExecLen (pseScheduleState hK δ n code ω m).2.2.1 m := by
        rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_m]
      omega
    obtain ⟨hold0, hprev⟩ := ihm (fuel + 1) hm_le (fun r hr ↦ hy r (by omega))
    obtain ⟨hold1, hstep⟩ := pseAgentReplay_step_phase hK δ n code W m (hcode m) ω hsupp
      fuel t hold0 yt ht_ge fun i hi ↦ hy m (Nat.lt_succ_self m) i hi _
    have hf_assoc : fuel + (m + 1) = (fuel + 1) + m := by omega
    exact ⟨hold1, by rw [hf_assoc, hprev, hstep]⟩

private lemma actuationTrace_cast {K : ℕ} (P : ActuationProtocol K Unit) (ω : ActuationOmega K)
    {a b : ℕ} (hab : a = b) {ha : Fin a → Fin K × ℝ} {ya : Fin a → Fin K}
    (htr : actuationTrace P () ω a = some (ha, ya)) :
    actuationTrace P () ω b =
      some (fun s : Fin b ↦ ha ⟨s.val, hab ▸ s.isLt⟩,
        fun s : Fin b ↦ ya ⟨s.val, hab ▸ s.isLt⟩) := by
  subst hab
  exact htr

/-- Pathwise replay coupling (`Appendix C`, Steps 1–3):
when `∀ r, IsZeroErrorCode W (code r)`, on `InOutputSupportOmega W ω`, if `R` is the first phase
at which `|(pseCleanScheduleState hK δ ωCln R).2.1| ≤ 1`
(for `ωCln := pseRawCleanOmega hK δ n code ω`), then `pseProtocol` stops at physical round
`(pseCleanScheduleState hK δ ωCln R).1 + ∑ r ∈ Finset.range R, n r` and outputs
`some ((pseCleanScheduleState hK δ ωCln R).2.1.min' hS_R)`. -/
theorem pse_pathwise_coupling {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (W : DiscreteChannel (Fin K) (Fin K))
    (hcode : ∀ r : ℕ, IsZeroErrorCode W (code r))
    {ω : ActuationOmega K} (hsupp : InOutputSupportOmega W ω)
    {R : ℕ}
    (hR_le : (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) R).2.1.card ≤ 1)
    (hR_min : ∀ r < R,
      1 < (pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) r).2.1.card) :
    actuationStopTime (pseProtocol K hK δ n code) () ω =
      (((pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) R).1 +
        ∑ r ∈ Finset.range R, n r : ℕ) : ℕ∞) ∧
    actuationEstimate (pseProtocol K hK δ n code) () ω =
      some ((pseCleanScheduleState hK δ (pseRawCleanOmega hK δ n code ω) R).2.1.min'
        (pseCleanScheduleState_nonempty hK δ (pseRawCleanOmega hK δ n code ω) R)) := by
  let proto := pseProtocol K hK δ n code
  let ωCln := pseRawCleanOmega hK δ n code ω
  have hcard_lt_R : ∀ r < R, 1 < (pseScheduleState hK δ n code ω r).2.2.1.card := by
    intro r hr
    have hS_eq : (pseScheduleState hK δ n code ω r).2.2.1 =
        (pseCleanScheduleState hK δ ωCln r).2.1 :=
      congrArg (fun x ↦ x.2.1) (pseScheduleState_eq_pseCleanScheduleState hK δ n code ω r).1
    rw [hS_eq]
    exact hR_min r hr
  have hreplay : ∀ (k : ℕ), k ≤ R →
      ∃ (h : Fin (pseScheduleState hK δ n code ω k).1 → Fin K × ℝ)
        (y : Fin (pseScheduleState hK δ n code ω k).1 → Fin K),
        actuationTrace proto () ω (pseScheduleState hK δ n code ω k).1 = some (h, y) ∧
        (∀ s : Fin (pseScheduleState hK δ n code ω k).1, y s = (ω s.val).1 (h s).1) ∧
        (∀ (r : ℕ) (hr : r < k) (i : ℕ) (hi : i < n r)
            (hlt : (pseScheduleState hK δ n code ω r).1 + i <
              (pseScheduleState hK δ n code ω k).1),
          (h ⟨(pseScheduleState hK δ n code ω r).1 + i, hlt⟩).1 =
            (code r).enc ⟨(pseScheduleState hK δ n code ω r).2.2.1,
              pseScheduleState_nonempty hK δ n code ω r⟩ ⟨i, hi⟩) ∧
        (∀ (r : ℕ) (hr : r < k) (j : ℕ)
            (hj : j < pseExecLen (pseScheduleState hK δ n code ω r).2.2.1 r)
            (hlt : (pseScheduleState hK δ n code ω r).1 + n r + j <
              (pseScheduleState hK δ n code ω k).1),
          (h ⟨(pseScheduleState hK δ n code ω r).1 + n r + j, hlt⟩).2 =
            (ω ((pseScheduleState hK δ n code ω r).1 + n r + j)).2
              (psePlanArm hK (pseScheduleState hK δ n code ω r).2.2.1 j)) := by
    intro k hkR
    induction k with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, rfl, fun s ↦ Fin.elim0 s,
        fun _ hr ↦ by omega, fun _ hr ↦ by omega⟩
    | succ k ihk =>
      obtain ⟨hk_h, hk_y, hk_tr, hk_yeq, hk_inst, hk_exec⟩ := ihk (by omega)
      have hk_lt_R : k < R := by omega
      have hne_k := pseScheduleState_nonempty hK δ n code ω k
      let p_k := (pseScheduleState hK δ n code ω k).1
      let S_k := (pseScheduleState hK δ n code ω k).2.2.1
      let L_k := pseExecLen S_k k
      have hcard_k : 1 < S_k.card := hcard_lt_R k hk_lt_R
      have hk_le_pk : k ≤ p_k := by
        have h1 := (pseScheduleState_eq_pseCleanScheduleState hK δ n code ω k).2
        have h2 := le_pseCleanScheduleState_counted hK δ ωCln k
        dsimp only [p_k, ωCln] at h2 ⊢
        omega
      have hp_succ : (pseScheduleState hK δ n code ω (k + 1)).1 = p_k + n k + L_k := by
        rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_k]
      -- Advance trace through the `n k` installation rounds `p_k + i` (`i ≤ n k`).
      have hinst_loop : ∀ (i : ℕ) (hi_le : i ≤ n k),
          ∃ (hi_h : Fin (p_k + i) → Fin K × ℝ) (hi_y : Fin (p_k + i) → Fin K),
            actuationTrace proto () ω (p_k + i) = some (hi_h, hi_y) ∧
            (∀ s : Fin (p_k + i), hi_y s = (ω s.val).1 (hi_h s).1) ∧
            (∀ s (hs : s < p_k), hi_h ⟨s, by omega⟩ = hk_h ⟨s, hs⟩) ∧
            (∀ (m : ℕ) (hm : m < i),
              (hi_h ⟨p_k + m, by omega⟩).1 =
                (code k).enc ⟨S_k, hne_k⟩ ⟨m, Nat.lt_of_lt_of_le hm hi_le⟩) := by
        intro i hi_le
        induction i with
        | zero =>
          refine ⟨hk_h, hk_y, hk_tr, hk_yeq, fun s hs ↦ rfl, fun _ hm ↦ by omega⟩
        | succ i ihi =>
          obtain ⟨h0, y0, tr0, yeq0, hprev0, hinst0⟩ := ihi (by omega)
          have hdec0 : proto.learner (p_k + i) () h0 =
              Sum.inl ((code k).enc ⟨S_k, hne_k⟩ ⟨i, hi_le⟩) := by
            have h1 := pseLearnerStateReplay_advance hK δ n code ω k ((p_k + i) + 1 - k)
              (p_k + i) h0 (fun r hr ↦ hcard_lt_R r (by omega))
              (by change p_k ≤ p_k + i; omega)
              fun r hr j hj hlt ↦ by
                have hlt_pk : (pseScheduleState hK δ n code ω r).1 + n r + j < p_k := by
                  have hle_r1 := pseScheduleState_phaseStart_mono hK δ n code ω
                    (Nat.succ_le_of_lt hr)
                  have hne_r := pseScheduleState_nonempty hK δ n code ω r
                  rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_r] at hle_r1
                  dsimp only at hle_r1
                  omega
                exact (congrArg Prod.snd (hprev0 _ hlt_pk)).trans (hk_exec r hr j hj hlt_pk)
            have hf_eq : (p_k + i) + 1 - k + k = (p_k + i) + 1 := by omega
            rw [hf_eq] at h1
            dsimp only [proto]
            rw [pseProtocol_def]
            dsimp only
            rw [h1]
            obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero
              (by omega : (p_k + i) + 1 - k ≠ 0)
            rw [hf', pseLearnerStateReplay_succ, dite_eq_left hne_k, dite_eq_left hcard_k,
              dite_eq_left (by omega : p_k ≤ p_k + i),
              dite_eq_left (by omega : p_k + i < p_k + n k)]
            congr 2
            exact Fin.ext (by dsimp only; omega)
          let h_raw : Fin ((p_k + i) + 1) → Fin K × ℝ :=
            Fin.snoc h0 ((code k).enc ⟨S_k, hne_k⟩ ⟨i, hi_le⟩,
              (ω (p_k + i)).2 (proto.agent (p_k + i)
                (Fin.snoc y0 ((ω (p_k + i)).1 ((code k).enc ⟨S_k, hne_k⟩ ⟨i, hi_le⟩)))))
          let y_raw : Fin ((p_k + i) + 1) → Fin K :=
            Fin.snoc y0 ((ω (p_k + i)).1 ((code k).enc ⟨S_k, hne_k⟩ ⟨i, hi_le⟩))
          have htr0_add : actuationTrace proto () ω ((p_k + i) + 1) = some (h_raw, y_raw) := by
            rw [actuationTrace_succ, tr0]
            dsimp only
            rw [hdec0]
          have hadd : (p_k + i) + 1 = p_k + (i + 1) := by omega
          refine ⟨_, _, actuationTrace_cast proto ω hadd htr0_add, ?_, ?_, ?_⟩
          · intro s
            dsimp only [h_raw, y_raw]
            let s' : Fin ((p_k + i) + 1) := ⟨s.val, by omega⟩
            change Fin.snoc (α := fun _ ↦ Fin K) y0
                ((ω (p_k + i)).1 ((code k).enc ⟨S_k, hne_k⟩ ⟨i, hi_le⟩)) s' =
              (ω s'.val).1
                (Fin.snoc (α := fun _ ↦ Fin K × ℝ) h0 ((code k).enc ⟨S_k, hne_k⟩ ⟨i, hi_le⟩,
                  (ω (p_k + i)).2 (proto.agent (p_k + i)
                    (Fin.snoc y0 ((ω (p_k + i)).1 ((code k).enc ⟨S_k, hne_k⟩ ⟨i, hi_le⟩))))) s').1
            refine Fin.lastCases ?_ ?_ s'
            · simp only [Fin.snoc_last, Fin.val_last]
            · intro s''
              simp only [Fin.snoc_castSucc, Fin.val_castSucc]
              exact yeq0 s''
          · intro s hs
            dsimp only [h_raw]
            have hcast : (⟨s, by omega⟩ : Fin ((p_k + i) + 1)) =
                Fin.castSucc (⟨s, by omega⟩ : Fin (p_k + i)) := rfl
            rw [hcast, Fin.snoc_castSucc]
            exact hprev0 s hs
          · intro m hm
            dsimp only [h_raw]
            by_cases hmi : m < i
            · have hcast : (⟨p_k + m, by omega⟩ : Fin ((p_k + i) + 1)) =
                  Fin.castSucc (⟨p_k + m, by omega⟩ : Fin (p_k + i)) := rfl
              rw [hcast, Fin.snoc_castSucc]
              exact hinst0 m hmi
            · have hmeq : m = i := by omega
              subst hmeq
              have hlast : (⟨p_k + m, by omega⟩ : Fin ((p_k + m) + 1)) =
                  Fin.last (p_k + m) := Fin.ext rfl
              rw [hlast, Fin.snoc_last]
      obtain ⟨h_inst, y_inst, tr_inst, yeq_inst, hprev_inst, hinst_all⟩ := hinst_loop (n k) le_rfl
      -- Advance trace through the `L_k` execution rounds `p_k + n k + j` (`j ≤ L_k`).
      have hexec_loop : ∀ j : ℕ, j ≤ L_k →
          ∃ (hj_h : Fin (p_k + n k + j) → Fin K × ℝ) (hj_y : Fin (p_k + n k + j) → Fin K),
            actuationTrace proto () ω (p_k + n k + j) = some (hj_h, hj_y) ∧
            (∀ s : Fin (p_k + n k + j), hj_y s = (ω s.val).1 (hj_h s).1) ∧
            (∀ s (hs : s < p_k + n k), hj_h ⟨s, by omega⟩ = h_inst ⟨s, hs⟩) ∧
            (∀ (m : ℕ) (hm : m < j),
              (hj_h ⟨p_k + n k + m, by omega⟩).2 =
                (ω (p_k + n k + m)).2 (psePlanArm hK S_k m)) := by
        intro j hj_le
        induction j with
        | zero =>
          refine ⟨h_inst, y_inst, tr_inst, yeq_inst, fun s hs ↦ rfl, fun _ hm ↦ by omega⟩
        | succ j ihj =>
          obtain ⟨h0, y0, tr0, yeq0, hprev0, hexec0⟩ := ihj (by omega)
          have hdec0 : proto.learner (p_k + n k + j) () h0 = Sum.inl ⟨0, hK⟩ := by
            have h1 := pseLearnerStateReplay_advance hK δ n code ω k
              ((p_k + n k + j) + 1 - k) (p_k + n k + j) h0
              (fun r hr ↦ hcard_lt_R r (by omega))
              (by change p_k ≤ p_k + n k + j; omega)
              fun r hr m hm hlt ↦ by
                have hlt_pk : (pseScheduleState hK δ n code ω r).1 + n r + m < p_k := by
                  have hle_r1 := pseScheduleState_phaseStart_mono hK δ n code ω
                    (Nat.succ_le_of_lt hr)
                  have hne_r := pseScheduleState_nonempty hK δ n code ω r
                  rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_r] at hle_r1
                  dsimp only at hle_r1
                  omega
                exact ((congrArg Prod.snd (hprev0 _ (by omega))).trans
                  (congrArg Prod.snd (hprev_inst _ hlt_pk))).trans (hk_exec r hr m hm hlt_pk)
            have hf_eq : (p_k + n k + j) + 1 - k + k = (p_k + n k + j) + 1 := by omega
            rw [hf_eq] at h1
            dsimp only [proto]
            rw [pseProtocol_def]
            dsimp only
            rw [h1]
            obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero
              (by omega : (p_k + n k + j) + 1 - k ≠ 0)
            rw [hf', pseLearnerStateReplay_succ, dite_eq_left hne_k, dite_eq_left hcard_k,
              dite_eq_left (by omega : p_k ≤ p_k + n k + j),
              dite_eq_right (by omega : ¬ p_k + n k + j < p_k + n k),
              dite_eq_left (by omega : p_k + n k + j < p_k + n k + L_k)]
          let y' : Fin ((p_k + n k + j) + 1) → Fin K :=
            Fin.snoc y0 ((ω (p_k + n k + j)).1 ⟨0, hK⟩)
          let h' : Fin ((p_k + n k + j) + 1) → Fin K × ℝ :=
            Fin.snoc h0 (⟨0, hK⟩, (ω (p_k + n k + j)).2 (proto.agent (p_k + n k + j) y'))
          have hy'_eq : ∀ s : Fin ((p_k + n k + j) + 1), y' s = (ω s.val).1 (h' s).1 := by
            intro s
            dsimp only [y', h']
            refine Fin.lastCases ?_ ?_ s
            · simp only [Fin.snoc_last, Fin.val_last]
            · intro s'
              simp only [Fin.snoc_castSucc, Fin.val_castSucc]
              exact yeq0 s'
          have hagent0 : proto.agent (p_k + n k + j) y' = psePlanArm hK S_k j := by
            obtain ⟨hold', h1⟩ := pseAgentReplay_advance hK δ n code W hcode ω hsupp k
              ((p_k + n k + j) + 1 - k) (p_k + n k + j) y'
              (by change p_k ≤ p_k + n k + j; omega)
              fun r hr i hi hlt ↦ by
                have hlt_pk : (pseScheduleState hK δ n code ω r).1 + i < p_k := by
                  have hle_r1 := pseScheduleState_phaseStart_mono hK δ n code ω
                    (Nat.succ_le_of_lt hr)
                  have hne_r := pseScheduleState_nonempty hK δ n code ω r
                  rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_r] at hle_r1
                  dsimp only at hle_r1
                  omega
                have hcast : (⟨(pseScheduleState hK δ n code ω r).1 + i, hlt⟩ :
                    Fin ((p_k + n k + j) + 1)) =
                    Fin.castSucc ⟨(pseScheduleState hK δ n code ω r).1 + i, by omega⟩ := rfl
                dsimp only [y']
                rw [hcast, Fin.snoc_castSucc, yeq0]
                have hh0 : h0 ⟨(pseScheduleState hK δ n code ω r).1 + i, by omega⟩ =
                    hk_h ⟨(pseScheduleState hK δ n code ω r).1 + i, hlt_pk⟩ :=
                  (hprev0 _ (by omega)).trans (hprev_inst _ hlt_pk)
                rw [hh0, hk_inst r hr i hi hlt_pk]
            have hf_eq : (p_k + n k + j) + 1 - k + k = (p_k + n k + j) + 1 := by omega
            rw [hf_eq] at h1
            dsimp only [proto]
            rw [pseProtocol_def]
            dsimp only
            rw [h1]
            obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero
              (by omega : (p_k + n k + j) + 1 - k ≠ 0)
            rw [hf', pseAgentReplay_succ, dite_eq_right (by omega : ¬ p_k + n k + j < p_k + n k)]
            dsimp only
            let yPacket : Fin (n k) → Fin K := fun idx ↦ y' ⟨p_k + idx.val, by omega⟩
            have hdec_pkt : (code k).dec yPacket = ⟨S_k, hne_k⟩ := by
              refine hcode k ⟨S_k, hne_k⟩ yPacket fun idx ↦ ?_
              dsimp only [yPacket, y']
              have hcast : (⟨p_k + idx.val, by omega⟩ : Fin ((p_k + n k + j) + 1)) =
                  Fin.castSucc ⟨p_k + idx.val, by omega⟩ := rfl
              rw [hcast, Fin.snoc_castSucc, yeq0]
              have hh0 : (h0 ⟨p_k + idx.val, by omega⟩).1 =
                  (h_inst ⟨p_k + idx.val, by omega⟩).1 :=
                congrArg Prod.fst (hprev0 _ (by omega))
              rw [hh0, hinst_all idx.val idx.isLt]
              exact hsupp _ _
            have hS_eq : ((code k).dec yPacket).1 = S_k := congrArg Subtype.val hdec_pkt
            rw [hS_eq, dite_eq_left (by omega : p_k + n k + j < p_k + n k + L_k)]
            congr 1; omega
          have htr0_add : actuationTrace proto () ω ((p_k + n k + j) + 1) = some (h', y') := by
            rw [actuationTrace_succ, tr0]
            dsimp only
            rw [hdec0]
          have hadd : (p_k + n k + j) + 1 = p_k + n k + (j + 1) := by omega
          refine ⟨_, _, actuationTrace_cast proto ω hadd htr0_add,
            fun s ↦ hy'_eq ⟨s.val, by omega⟩, ?_, ?_⟩
          · intro s hs
            dsimp only [h']
            have hcast : (⟨s, by omega⟩ : Fin ((p_k + n k + j) + 1)) =
                Fin.castSucc (⟨s, by omega⟩ : Fin (p_k + n k + j)) := rfl
            rw [hcast, Fin.snoc_castSucc]
            exact hprev0 s hs
          · intro m hm
            dsimp only [h']
            by_cases hmj : m < j
            · have hcast : (⟨p_k + n k + m, by omega⟩ : Fin ((p_k + n k + j) + 1)) =
                  Fin.castSucc (⟨p_k + n k + m, by omega⟩ : Fin (p_k + n k + j)) := rfl
              rw [hcast, Fin.snoc_castSucc]
              exact hexec0 m hmj
            · have hmeq : m = j := by omega
              subst hmeq
              have hlast : (⟨p_k + n k + m, by omega⟩ : Fin ((p_k + n k + m) + 1)) =
                  Fin.last (p_k + n k + m) := Fin.ext rfl
              rw [hlast, Fin.snoc_last, hagent0]
      obtain ⟨h_succ, y_succ, tr_succ, yeq_succ, hprev_succ, hexec_all⟩ := hexec_loop L_k le_rfl
      refine ⟨_, _, actuationTrace_cast proto ω hp_succ.symm tr_succ, ?_, ?_, ?_⟩
      · intro s
        exact yeq_succ ⟨s.val, hp_succ ▸ s.isLt⟩
      · intro r hr i hi hlt
        by_cases hrk : r < k
        · have hlt_pk : (pseScheduleState hK δ n code ω r).1 + i < p_k := by
            have hle_r1 := pseScheduleState_phaseStart_mono hK δ n code ω (Nat.succ_le_of_lt hrk)
            have hne_r := pseScheduleState_nonempty hK δ n code ω r
            rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_r] at hle_r1
            dsimp only at hle_r1
            omega
          exact (congrArg Prod.fst (hprev_succ _ (by dsimp only; omega))).trans
            ((congrArg Prod.fst (hprev_inst _ hlt_pk)).trans (hk_inst r hrk i hi hlt_pk))
        · have hreq : r = k := by omega
          subst hreq
          exact (congrArg Prod.fst (hprev_succ _ (by dsimp only; omega))).trans (hinst_all i hi)
      · intro r hr j hj hlt
        by_cases hrk : r < k
        · have hlt_pk : (pseScheduleState hK δ n code ω r).1 + n r + j < p_k := by
            have hle_r1 := pseScheduleState_phaseStart_mono hK δ n code ω (Nat.succ_le_of_lt hrk)
            have hne_r := pseScheduleState_nonempty hK δ n code ω r
            rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_r] at hle_r1
            dsimp only at hle_r1
            omega
          exact (congrArg Prod.snd (hprev_succ _ (by dsimp only; omega))).trans
            ((congrArg Prod.snd (hprev_inst _ hlt_pk)).trans (hk_exec r hrk j hj hlt_pk))
        · have hreq : r = k := by omega
          subst hreq
          exact hexec_all j hj
  -- Evaluate at phase `R` where `|S_R| ≤ 1`.
  obtain ⟨h_R, y_R, tr_R, _, hk_inst_R, hk_exec_R⟩ := hreplay R le_rfl
  have hst_R := pseScheduleState_eq_pseCleanScheduleState hK δ n code ω R
  let p_R := (pseScheduleState hK δ n code ω R).1
  let S_R := (pseScheduleState hK δ n code ω R).2.2.1
  have hne_R := pseScheduleState_nonempty hK δ n code ω R
  have hS_R_eq : S_R = (pseCleanScheduleState hK δ ωCln R).2.1 :=
    congrArg (fun x ↦ x.2.1) hst_R.1
  have hcard_R : ¬ 1 < S_R.card := by
    have : S_R.card ≤ 1 := by rw [hS_R_eq]; exact hR_le
    omega
  have hlearn_R : ∀ (m : ℕ) (hm : m ≤ R),
      pseLearnerStateReplay hK δ n code (p_R + 1 - m + m) 0 0 Finset.univ (fun _ ↦ 0) p_R h_R =
        pseLearnerStateReplay hK δ n code (p_R + 1 - m) m
          (pseScheduleState hK δ n code ω m).1
          (pseScheduleState hK δ n code ω m).2.2.1
          (pseScheduleState hK δ n code ω m).2.2.2 p_R h_R := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      have hne_m := pseScheduleState_nonempty hK δ n code ω m
      have hcard_m : 1 < (pseScheduleState hK δ n code ω m).2.2.1.card := by
        have hS_m_eq : (pseScheduleState hK δ n code ω m).2.2.1 =
            (pseCleanScheduleState hK δ ωCln m).2.1 :=
          congrArg (fun x ↦ x.2.1) (pseScheduleState_eq_pseCleanScheduleState hK δ n code ω m).1
        rw [hS_m_eq]
        exact hR_min m (by omega)
      have hm1_le : (pseScheduleState hK δ n code ω (m + 1)).1 ≤ p_R :=
        pseScheduleState_phaseStart_mono hK δ n code ω hm
      have hstep := pseLearnerStateReplay_step_phase hK δ n code ω m (p_R + 1 - (m + 1)) p_R h_R
        hcard_m hm1_le fun j hj ↦ by
          have hlt_R : (pseScheduleState hK δ n code ω m).1 + n m + j < p_R := by
            have hlt_m1 : (pseScheduleState hK δ n code ω m).1 + n m + j <
                (pseScheduleState hK δ n code ω (m + 1)).1 := by
              rw [pseScheduleState_succ, psePhaseStep_def, dite_eq_left hne_m]
              dsimp only
              omega
            exact Nat.lt_of_lt_of_le hlt_m1 hm1_le
          exact hk_exec_R m (by omega) j hj hlt_R
      have hf_eq : p_R + 1 - (m + 1) + (m + 1) = p_R + 1 - m + m := by
        have hR_le_pR : R ≤ p_R := by
          have h1 := le_pseCleanScheduleState_counted hK δ ωCln R
          have h2 := hst_R.2
          dsimp only [p_R, ωCln] at *; omega
        omega
      rw [hf_eq, ihm (by omega), ← hstep]
      have hf1 : p_R + 1 - m = p_R + 1 - (m + 1) + 1 := by
        have hR_le_pR : R ≤ p_R := by
          have h1 := le_pseCleanScheduleState_counted hK δ ωCln R
          have h2 := hst_R.2
          dsimp only [p_R, ωCln] at *; omega
        omega
      rw [hf1]
  have hlearn_at_R : proto.learner p_R () h_R = Sum.inr (S_R.min' hne_R) := by
    have hR_le_pR : R ≤ p_R := by
      have h1 := le_pseCleanScheduleState_counted hK δ ωCln R
      have h2 := hst_R.2
      dsimp only [p_R, ωCln] at *; omega
    have h1 := hlearn_R R le_rfl
    have hfuel_eq : p_R + 1 - R + R = p_R + 1 := by omega
    rw [hfuel_eq] at h1
    dsimp only [proto]
    rw [pseProtocol_def]
    dsimp only
    rw [h1]
    obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p_R + 1 - R ≠ 0)
    rw [hf', pseLearnerStateReplay_succ, dite_eq_left hne_R, dite_eq_right hcard_R]
  have hstop_at_R : actuationStoppedAt proto () ω p_R :=
    ⟨h_R, y_R, tr_R, S_R.min' hne_R, hlearn_at_R⟩
  have hstop_eq := actuationStopTime_eq_of_stoppedAt proto () ω hstop_at_R
  have hest_eq := actuationEstimate_eq_of_stoppedAt proto () ω tr_R hlearn_at_R
  have hmin_eq : S_R.min' hne_R =
      (pseCleanScheduleState hK δ ωCln R).2.1.min'
        (pseCleanScheduleState_nonempty hK δ ωCln R) := by
    congr 1
  refine ⟨?_, ?_⟩
  · rw [hstop_eq]
    exact congrArg Nat.cast hst_R.2
  · rw [hest_eq, hmin_eq]

end PathwiseReplayCoupling

end Papers.arxiv_2604_02255
