module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.PivotWithoutGood
public import Papers.arxiv_2603_12052.PivotWithGood
public import Papers.arxiv_2603_12052.LocateAnalysis
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1.2: Main Algorithm (`alg:atom-pivot`) and Theorem 1 (`thm:alg-approx-ratio`)

This file formalizes Algorithm 1 (`alg:atom-pivot`) and proves the main result
**Theorem 1 (`thm:alg-approx-ratio`)** of Lolck, Thorup, and Yan (`arXiv:2603.12052`):
- Parameter choice `ε = 0.0287`, `δ = γ = ε / 100` (`mainEps`, `mainDelta`, `mainGamma`);
- Counterexample `counterexample_paper_balancing_29991` showing that substituting `ε = 0.0287`
  into the coarse Theorem 2 ratio `3 - ε^2 / ((5/6) ε^2 + 1)` yields `2.999176... > 2.9991`,
  together with the exact rational proof that pairing Algorithm 1 with the sharper
  `pivot_without_good_clusters_tight_on` (`3 - (9/8) ε^2 / (ε^2 + 1) = 2.999074...`) achieves the
  exact literal constant `2.9991` for **every** finite graph `G` (combining `n ≤ 3` via
  `pivot_step_le_one_opt_of_card_le_three` and `n ≥ 4` via `locate_good_cluster_very_good`);
- **Theorem 1 (`alg_approx_ratio`, `alg_approx_ratio_mlogn`)**: exact `2.9991` expected
  approximation ratio and `O(m log n)` expected total running time;
- Non-degenerate joint-hypothesis non-vacuity witnesses for Theorems 1–4.
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section MainParameters

/-- Paper parameter `ε = 0.0287` from the proof of Theorem 1 (L216). -/
@[expose] noncomputable def mainEps : ℝ := 287 / 10000

/-- Paper parameter `δ = ε / 100` from the proof of Theorem 1 (L216). -/
@[expose] noncomputable def mainDelta : ℝ := mainEps / 100

/-- Paper parameter `γ = ε / 100` from the proof of Theorem 1 (L216). -/
@[expose] noncomputable def mainGamma : ℝ := mainEps / 100

/-- Sharper single-step pivot ratio `3 - (9/8) ε^2 / (ε^2 + 1)` at `ε = mainEps` (`≈ 2.999074`). -/
@[expose] noncomputable def mainTightRatio : ℝ :=
  3 - (9 / 8 : ℝ) * mainEps ^ 2 / (mainEps ^ 2 + 1)

/-- **Discrepancy in the parameter-balancing step of Theorem 1 (L216–217)**:
At `ε = 0.0287`, the coarse Theorem 2 ratio evaluates to
`3 - 0.0287^2 / ((5/6) * 0.0287^2 + 1) ≈ 2.9991769 > 2.9991`. Using the sharper
`pivot_without_good_clusters_tight_on` ratio `mainTightRatio ≈ 2.9990741` recovers the exact
literal `2.9991` constant of Theorem 1. -/
theorem counterexample_paper_balancing_29991 :
    (29991 / 10000 : ℝ) < 3 - mainEps ^ 2 / ((5 / 6 : ℝ) * mainEps ^ 2 + 1) := by
  unfold mainEps; norm_num

private theorem main_atomGoodness_nonneg : 0 ≤ atomGoodness mainEps mainDelta mainGamma := by
  rw [atomGoodness_eq]; unfold mainDelta mainGamma mainEps; norm_num

private theorem main_atomGoodness_lt : atomGoodness mainEps mainDelta mainGamma < 1 / 6 := by
  rw [atomGoodness_eq]; unfold mainDelta mainGamma mainEps; norm_num

private theorem main_atomAlpha_lt_one : atomAlpha mainEps mainDelta mainGamma < 1 := by
  rw [atomAlpha_eq]; unfold mainDelta mainGamma mainEps; norm_num

private theorem main_atomBeta_lt_one : atomBeta mainEps mainDelta mainGamma < 1 := by
  rw [atomBeta_eq]; unfold mainDelta mainGamma mainEps; norm_num

private theorem main_den_pos :
    0 < 1 - 3 * mainEps - 2 * mainGamma * (1 - mainEps) * (1 + mainDelta) := by
  unfold mainDelta mainGamma mainEps; norm_num

private theorem main_atom_ratio_le_tight :
    let ε' := atomGoodness mainEps mainDelta mainGamma
    2 + 7 * ε' * (1 + 2 * ε') / (2 * (1 - 2 * ε') ^ 2) ≤ mainTightRatio := by
  dsimp only
  rw [atomGoodness_eq]
  unfold mainTightRatio mainDelta mainGamma mainEps
  norm_num

private theorem main_tight_plus_miss_le :
    mainTightRatio + (3 - mainTightRatio) / 64 ≤ 29991 / 10000 := by
  unfold mainTightRatio mainEps; norm_num

private theorem main_tight_bounds : 1 ≤ mainTightRatio ∧ mainTightRatio ≤ 3 := by
  unfold mainTightRatio mainEps; constructor <;> norm_num

private theorem main_tight_le_29991 : mainTightRatio ≤ 29991 / 10000 := by
  unfold mainTightRatio mainEps; norm_num

end MainParameters

section Algorithm1AndTheorem1

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pmf_sum_toReal_eq_one_main {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum := p.tsum_coe
  rw [tsum_fintype] at htsum
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), htsum, ENNReal.toReal_one]

private theorem pmf_bool_sum_one_main (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := pmf_sum_toReal_eq_one_main p
  rwa [Fintype.sum_bool] at h

/-- **Algorithm 1 (`alg:atom-pivot`, L146)** instantiated as a `LocateAdversary`:
- whenever Algorithm 4 reports a good cluster `K`, removes a cluster `C` sampled via Section 5
  randomized atom rounding (`atomRoundPMFOn`);
- whenever `Q` is empty, removes a cluster `C` sampled via a uniform pivot step
  (`pivotStepPMFOn`);
- on idle steps (no cluster reported), removes nothing (`PMF.pure ∅`). -/
noncomputable def atomPivotAdversary (G : SimpleGraph V) [DecidableRel G.Adj] :
    LocateAdversary V where
  onReport S _ K _ _ :=
    @ite (PMF (Finset V)) (IsGoodClusterOn G S (atomGoodness mainEps mainDelta mainGamma) K)
      (Classical.propDecidable _)
      (atomRoundPMFOn G S (atomGoodness mainEps mainDelta mainGamma) K)
      (PMF.pure K)
  onReport_valid S _ K hKne hKS C hC := by
    classical
    by_cases hg : IsGoodClusterOn G S (atomGoodness mainEps mainDelta mainGamma) K
    · simp only [hg, ↓reduceIte] at hC
      exact atomRoundPMFOn_subset G hKS hKne main_atomGoodness_nonneg main_atomGoodness_lt hg hC
    · simp only [hg, ↓reduceIte, PMF.mem_support_pure_iff] at hC
      exact ⟨hC ▸ Subset.rfl, hC ▸ hKS⟩
  onEmptyQueue S hS := pivotStepPMFOn G S hS
  onEmptyQueue_valid S hS C hC := pivotStepPMFOn_valid G S hS C hC
  onIdle _ _ := PMF.pure ∅
  onIdle_valid _ _ C hC := by
    rw [PMF.mem_support_pure_iff] at hC
    exact hC ▸ Finset.empty_subset _

/-- Clustering distribution output by **Algorithm 1 (`alg:atom-pivot`)** on `G`. -/
noncomputable def atomPivotPMF (G : SimpleGraph V) [DecidableRel G.Adj] :
    PMF (Finpartition (Finset.univ : Finset V)) :=
  locateClusteringPMF G (atomPivotAdversary G) mainEps mainDelta mainGamma
    Finset.univ (initQueue G mainDelta)

/-- Per-cluster construction work `∑_{v ∈ C} d_S(v)` for both pivot steps (Theorem 2) and
atom-rounding steps (Theorem 4). -/
def atomPivotStepWork (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) : ℕ :=
  ∑ u ∈ C, closedDegreeOn G S u

/-- Expected total work of **Algorithm 1 (`alg:atom-pivot`)**, summing all queue pops, `Check`
queries, `Clean` calls, empty-queue checks, and per-step cluster construction work
`∑_{v ∈ C} d_S(v)`. -/
noncomputable def atomPivotExpectedWork (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  locateTotalExpectedWorkOn G (atomPivotAdversary G) (atomPivotStepWork G)
    mainEps mainDelta mainGamma Finset.univ (initQueue G mainDelta)

private theorem atomPivot_onReport_step_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {Q₁ : Multiset V} {v : V}
    (hKne : (cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
      (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v)).Nonempty) :
    let K := cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
      (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v)
    let hKS : K ⊆ S := (cleanOn_subset G S _ _ _).trans closedNeighborOn_subset
    (∑ C : Finset V, (((atomPivotAdversary G).onReport S Q₁ K hKne hKS) C).toReal *
      (stepAlgCostOn G S C : ℝ)) ≤
    mainTightRatio *
      (∑ C : Finset V, (((atomPivotAdversary G).onReport S Q₁ K hKne hKS) C).toReal *
        (stepOptDecrOn G S C : ℝ)) := by
  intro K hKS
  have hε1 : mainEps < 1 := by unfold mainEps; norm_num
  have hδ0 : 0 < mainDelta := by unfold mainDelta mainEps; norm_num
  have hγ2 : mainGamma < 1 / 2 := by unfold mainGamma mainEps; norm_num
  have hgood : IsGoodClusterOn G S (atomGoodness mainEps mainDelta mainGamma) K :=
    reported_cluster_good_enough G hε1 hδ0 hγ2 main_den_pos hKne
  have hrep : (atomPivotAdversary G).onReport S Q₁ K hKne hKS =
      atomRoundPMFOn G S (atomGoodness mainEps mainDelta mainGamma) K := by
    unfold atomPivotAdversary; dsimp only; simp only [hgood, ↓reduceIte]
  rw [hrep]
  have hthm4 := (pivot_with_good_cluster_on G hKS hKne main_atomGoodness_nonneg
    main_atomGoodness_lt hgood).1
  have hopt_nn : 0 ≤ expectedAtomOptDecrOn G S (atomGoodness mainEps mainDelta mainGamma) K :=
    Finset.sum_nonneg fun C _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hle := hthm4.trans (mul_le_mul_of_nonneg_right main_atom_ratio_le_tight hopt_nn)
  exact hle

private theorem sum_atomPivot_onIdle (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (Q₁ : Multiset V) (f : Finset V → ℝ) (c : ℝ) :
    (∑ C : Finset V, (((atomPivotAdversary G).onIdle S Q₁) C).toReal *
      if C.Nonempty then f C else c) = c := by
  have hidle : (atomPivotAdversary G).onIdle S Q₁ = PMF.pure ∅ := rfl
  rw [hidle, Finset.sum_eq_single (∅ : Finset V)]
  · simp
  · intro C _ hC; simp [PMF.pure_apply, hC]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem atomPivot_expected_cost_le_of_step (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : mainTightRatio ≤ ρ) (P_inv : Finset V → Prop)
    (hP_sdiff : ∀ S C, P_inv S → P_inv (S \ C))
    (hstep_empty : ∀ S : Finset V, S.Nonempty → P_inv S →
      expectedPivotAlgCostOn G S ≤ ρ * expectedPivotOptDecrOn G S)
    {S : Finset V} (hPS : P_inv S) (Q : Multiset V) :
    locateExpectedCost G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q ≤
      ρ * (optCostOn G S : ℝ) := by
  suffices ∀ (k m : ℕ) (S : Finset V) (Q : Multiset V), #S = k → P_inv S → Q.card = m →
      locateExpectedCost G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q ≤
        ρ * (optCostOn G S : ℝ) from this #S Q.card S Q rfl hPS rfl
  have hρ_nn : 0 ≤ ρ := by linarith [main_tight_bounds.1]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro S Q hk hP hm
      set Adv := atomPivotAdversary G
      by_cases hS : S.Nonempty
      · by_cases hQ : Q ≠ 0
        · rw [locateExpectedCost_queue_ne_zero G Adv mainEps mainDelta mainGamma hS hQ]
          set v := popVertex Q hQ
          set Q₁ := Q.erase v
          have hQ₁_lt : Q₁.card < m := hm ▸ card_erase_popVertex Q hQ
          have hidle_eq := sum_atomPivot_onIdle G S Q₁
            (fun C ↦ (stepAlgCostOn G S C : ℝ) +
              locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C))
            (locateExpectedCost G Adv mainEps mainDelta mainGamma S Q₁)
          have hidle_le := ih_m Q₁.card hQ₁_lt S Q₁ hk hP rfl
          by_cases hv : v ∈ S
          · rw [dite_eq_left_of_eq_true (eq_true hv)]
            have htrue_le :
                (let K := cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
                  (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v)
                 if hKne : K.Nonempty then
                   have hKS : K ⊆ S := (cleanOn_subset G S _ _ _).trans closedNeighborOn_subset
                   ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
                     ((stepAlgCostOn G S C : ℝ) +
                       locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                         (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C))
                 else locateExpectedCost G Adv mainEps mainDelta mainGamma S Q₁) ≤
                ρ * (optCostOn G S : ℝ) := by
              dsimp only
              by_cases hKne : (cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
                  (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v)).Nonempty
              · rw [dite_eq_left_of_eq_true (eq_true hKne)]
                have hKS : cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
                    (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v) ⊆ S :=
                  (cleanOn_subset G S _ _ _).trans closedNeighborOn_subset
                have hstep_tight := atomPivot_onReport_step_le G (Q₁ := Q₁) hKne
                have hopt_nn : 0 ≤ ∑ C : Finset V,
                    ((Adv.onReport S Q₁ _ hKne hKS) C).toReal * (stepOptDecrOn G S C : ℝ) :=
                  Finset.sum_nonneg fun C _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
                have hstepρ :
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (stepAlgCostOn G S C : ℝ)) ≤
                    ρ * (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (stepOptDecrOn G S C : ℝ)) :=
                  hstep_tight.trans (mul_le_mul_of_nonneg_right hρ hopt_nn)
                have hrec_sum :
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                        (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C)) ≤
                    ρ * (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (optCostOn G (S \ C) : ℝ)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun C _ ↦ ?_
                  by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
                  · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
                    have hCne : C.Nonempty := hKne.mono hC.1
                    have hlt : #(S \ C) < k :=
                      hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hCne)
                    have hrec := ih_k #(S \ C) hlt _ (S \ C)
                      (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C) rfl
                      (hP_sdiff S C hP) rfl
                    have hmul := mul_le_mul_of_nonneg_left hrec
                      (ENNReal.toReal_nonneg (a := Adv.onReport S Q₁ _ hKne hKS C))
                    rwa [mul_left_comm] at hmul
                  · have h0 : (Adv.onReport S Q₁ _ hKne hKS) C = 0 := by
                      simpa [PMF.mem_support_iff] using hsupp
                    simp [h0]
                have hsum_opt :
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (stepOptDecrOn G S C : ℝ)) +
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (optCostOn G (S \ C) : ℝ)) = (optCostOn G S : ℝ) := by
                  rw [← Finset.sum_add_distrib]
                  have heq : ∀ C : Finset V,
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal * (stepOptDecrOn G S C : ℝ) +
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal * (optCostOn G (S \ C) : ℝ) =
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal * (optCostOn G S : ℝ) := by
                    intro C; rw [stepOptDecrOn_cast]; ring
                  simp_rw [heq, ← Finset.sum_mul, pmf_sum_toReal_eq_one_main, one_mul]
                have hmt :
                    ρ * (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (stepOptDecrOn G S C : ℝ)) +
                    ρ * (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (optCostOn G (S \ C) : ℝ)) = ρ * (optCostOn G S : ℝ) := by
                  rw [← mul_add, hsum_opt]
                simp_rw [mul_add, Finset.sum_add_distrib]
                linarith
              · rw [dite_eq_right_of_eq_false (eq_false hKne)]; exact hidle_le
            rw [hidle_eq]
            have hp_add := pmf_bool_sum_one_main (checkPMF G S
              (atomAlpha mainEps mainDelta mainGamma)
              (atomBeta mainEps mainDelta mainGamma) mainGamma v hv)
            have h1 := mul_le_mul_of_nonneg_left htrue_le
              (ENNReal.toReal_nonneg (a := checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
                (atomBeta mainEps mainDelta mainGamma) mainGamma v hv true))
            have h2 := mul_le_mul_of_nonneg_left hidle_le
              (ENNReal.toReal_nonneg (a := checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
                (atomBeta mainEps mainDelta mainGamma) mainGamma v hv false))
            have hcomb :
                (checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
                  (atomBeta mainEps mainDelta mainGamma) mainGamma v hv true).toReal *
                  (ρ * (optCostOn G S : ℝ)) +
                (checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
                  (atomBeta mainEps mainDelta mainGamma) mainGamma v hv false).toReal *
                  (ρ * (optCostOn G S : ℝ)) = ρ * (optCostOn G S : ℝ) := by
              rw [← add_mul, hp_add, one_mul]
            linarith
          · rw [dite_eq_right_of_eq_false (eq_false hv), hidle_eq]; exact hidle_le
        · push Not at hQ
          subst hQ
          rw [locateExpectedCost_queue_empty G Adv mainEps mainDelta mainGamma hS]
          have hstepρ :
              (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal * (stepAlgCostOn G S C : ℝ)) ≤
              ρ * (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                (stepOptDecrOn G S C : ℝ)) := by
            change (∑ C : Finset V, (pivotStepPMFOn G S hS C).toReal * _) ≤
              ρ * (∑ C : Finset V, (pivotStepPMFOn G S hS C).toReal * _)
            rw [sum_pivotStepPMFOn_mul, sum_pivotStepPMFOn_mul,
              ← expectedPivotAlgCostOn_eq, ← expectedPivotOptDecrOn_eq]
            exact hstep_empty S hS hP
          have hrec_sum :
              (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                  (deleteClusterPush G (Fintype.card V) mainDelta S C)) ≤
              ρ * (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                (optCostOn G (S \ C) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun C _ ↦ ?_
            by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
            · have hC := Adv.onEmptyQueue_valid S hS C hsupp
              have hlt : #(S \ C) < k :=
                hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hC.1)
              have hrec := ih_k #(S \ C) hlt _ (S \ C)
                (deleteClusterPush G (Fintype.card V) mainDelta S C) rfl (hP_sdiff S C hP) rfl
              have hmul := mul_le_mul_of_nonneg_left hrec
                (ENNReal.toReal_nonneg (a := Adv.onEmptyQueue S hS C))
              rwa [mul_left_comm] at hmul
            · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by
                simpa [PMF.mem_support_iff] using hsupp
              simp [h0]
          have hsum_opt :
              (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal * (stepOptDecrOn G S C : ℝ)) +
              (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal * (optCostOn G (S \ C) : ℝ)) =
              (optCostOn G S : ℝ) := by
            rw [← Finset.sum_add_distrib]
            have heq : ∀ C : Finset V,
                ((Adv.onEmptyQueue S hS) C).toReal * (stepOptDecrOn G S C : ℝ) +
                ((Adv.onEmptyQueue S hS) C).toReal * (optCostOn G (S \ C) : ℝ) =
                ((Adv.onEmptyQueue S hS) C).toReal * (optCostOn G S : ℝ) := by
              intro C; rw [stepOptDecrOn_cast]; ring
            simp_rw [heq, ← Finset.sum_mul, pmf_sum_toReal_eq_one_main, one_mul]
          have hmt :
              ρ * (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                (stepOptDecrOn G S C : ℝ)) +
              ρ * (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                (optCostOn G (S \ C) : ℝ)) = ρ * (optCostOn G S : ℝ) := by
            rw [← mul_add, hsum_opt]
          simp_rw [mul_add, Finset.sum_add_distrib]
          linarith
      · rw [locateExpectedCost_empty G Adv mainEps mainDelta mainGamma hS]
        positivity

private theorem atomPivot_expected_cost_le_three_opt (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (Q : Multiset V) :
    locateExpectedCost G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q ≤
      3 * (optCostOn G S : ℝ) :=
  atomPivot_expected_cost_le_of_step G main_tight_bounds.2 (fun _ ↦ True) (fun _ _ _ ↦ trivial)
    (fun S _ _ ↦ pivot_step_le_three_opt_on G S) trivial Q

private theorem atomPivot_expected_cost_coupled (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (Q : Multiset V) :
    locateExpectedCost G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q ≤
      mainTightRatio * (optCostOn G S : ℝ) +
      (3 - mainTightRatio) * (optCostOn G S : ℝ) *
        locateMissProb G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q := by
  suffices ∀ (k m : ℕ) (S : Finset V) (Q : Multiset V), #S = k → Q.card = m →
      locateExpectedCost G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q ≤
        mainTightRatio * (optCostOn G S : ℝ) +
        (3 - mainTightRatio) * (optCostOn G S : ℝ) *
          locateMissProb G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q from
    this #S Q.card S Q rfl rfl
  have h3m_nn : 0 ≤ 3 - mainTightRatio := by linarith [main_tight_bounds.2]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro S Q hk hm
      set Adv := atomPivotAdversary G
      by_cases hS : S.Nonempty
      · by_cases hQ : Q ≠ 0
        · rw [locateExpectedCost_queue_ne_zero G Adv mainEps mainDelta mainGamma hS hQ,
            locateMissProb_queue_ne_zero G Adv mainEps mainDelta mainGamma hS hQ]
          set v := popVertex Q hQ
          set Q₁ := Q.erase v
          have hQ₁_lt : Q₁.card < m := hm ▸ card_erase_popVertex Q hQ
          have hidle_cost := sum_atomPivot_onIdle G S Q₁
            (fun C ↦ (stepAlgCostOn G S C : ℝ) +
              locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C))
            (locateExpectedCost G Adv mainEps mainDelta mainGamma S Q₁)
          have hidle_miss := sum_atomPivot_onIdle G S Q₁
            (fun C ↦ locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
              (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C))
            (locateMissProb G Adv mainEps mainDelta mainGamma S Q₁)
          have hidle_ih := ih_m Q₁.card hQ₁_lt S Q₁ hk rfl
          by_cases hv : v ∈ S
          · rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv)]
            have hp_add := pmf_bool_sum_one_main (checkPMF G S
              (atomAlpha mainEps mainDelta mainGamma)
              (atomBeta mainEps mainDelta mainGamma) mainGamma v hv)
            have htrue_le :
                (let K := cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
                  (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v)
                 if hKne : K.Nonempty then
                   have hKS : K ⊆ S := (cleanOn_subset G S _ _ _).trans closedNeighborOn_subset
                   ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
                     ((stepAlgCostOn G S C : ℝ) +
                       locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                         (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C))
                 else locateExpectedCost G Adv mainEps mainDelta mainGamma S Q₁) ≤
                mainTightRatio * (optCostOn G S : ℝ) +
                (3 - mainTightRatio) * (optCostOn G S : ℝ) *
                  (let K := cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
                    (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v)
                   if hKne : K.Nonempty then
                     have hKS : K ⊆ S := (cleanOn_subset G S _ _ _).trans closedNeighborOn_subset
                     ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
                       locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                         (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C)
                   else locateMissProb G Adv mainEps mainDelta mainGamma S Q₁) := by
              dsimp only
              by_cases hKne : (cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
                  (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v)).Nonempty
              · rw [dite_eq_left_of_eq_true (eq_true hKne),
                  dite_eq_left_of_eq_true (eq_true hKne)]
                have hKS : cleanOn G S (atomAlpha mainEps mainDelta mainGamma)
                    (atomBeta mainEps mainDelta mainGamma) (closedNeighborOn G S v) ⊆ S :=
                  (cleanOn_subset G S _ _ _).trans closedNeighborOn_subset
                have hstep_tight := atomPivot_onReport_step_le G (Q₁ := Q₁) hKne
                have hrec_sum :
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                        (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C)) ≤
                    mainTightRatio * (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (optCostOn G (S \ C) : ℝ)) +
                    (3 - mainTightRatio) * (optCostOn G S : ℝ) *
                      (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                        locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                          (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C)) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun C _ ↦ ?_
                  by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
                  · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
                    have hCne : C.Nonempty := hKne.mono hC.1
                    have hlt : #(S \ C) < k :=
                      hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hCne)
                    have hrec := ih_k #(S \ C) hlt _ (S \ C)
                      (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C) rfl rfl
                    have hopt_le : (optCostOn G (S \ C) : ℝ) ≤ (optCostOn G S : ℝ) :=
                      Nat.cast_le.mpr (optCostOn_mono G sdiff_subset)
                    have hmiss_nn := locateMissProb_nonneg G Adv mainEps mainDelta mainGamma
                      (S \ C) (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C)
                    have hstep_opt :
                        (3 - mainTightRatio) * (optCostOn G (S \ C) : ℝ) *
                          locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                            (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C) ≤
                        (3 - mainTightRatio) * (optCostOn G S : ℝ) *
                          locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                            (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hopt_le h3m_nn) hmiss_nn
                    have hrec' :
                        locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                          (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C) ≤
                        mainTightRatio * (optCostOn G (S \ C) : ℝ) +
                        (3 - mainTightRatio) * (optCostOn G S : ℝ) *
                          locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                            (Q₁ + deleteClusterPush G (Fintype.card V) mainDelta S C) := by
                      linarith
                    have hmul := mul_le_mul_of_nonneg_left hrec'
                      (ENNReal.toReal_nonneg (a := Adv.onReport S Q₁ _ hKne hKS C))
                    rw [mul_add, mul_left_comm _ mainTightRatio,
                      mul_left_comm _ ((3 - mainTightRatio) * (optCostOn G S : ℝ))] at hmul
                    exact hmul
                  · have h0 : (Adv.onReport S Q₁ _ hKne hKS) C = 0 := by
                      simpa [PMF.mem_support_iff] using hsupp
                    simp [h0]
                have hsum_opt :
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (stepOptDecrOn G S C : ℝ)) +
                    (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (optCostOn G (S \ C) : ℝ)) = (optCostOn G S : ℝ) := by
                  rw [← Finset.sum_add_distrib]
                  have heq : ∀ C : Finset V,
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal * (stepOptDecrOn G S C : ℝ) +
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal * (optCostOn G (S \ C) : ℝ) =
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal * (optCostOn G S : ℝ) := by
                    intro C; rw [stepOptDecrOn_cast]; ring
                  simp_rw [heq, ← Finset.sum_mul, pmf_sum_toReal_eq_one_main, one_mul]
                have hmt :
                    mainTightRatio * (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (stepOptDecrOn G S C : ℝ)) +
                    mainTightRatio * (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                      (optCostOn G (S \ C) : ℝ)) = mainTightRatio * (optCostOn G S : ℝ) := by
                  rw [← mul_add, hsum_opt]
                simp_rw [mul_add, Finset.sum_add_distrib]
                linarith
              · rw [dite_eq_right_of_eq_false (eq_false hKne),
                  dite_eq_right_of_eq_false (eq_false hKne)]
                exact hidle_ih
            rw [hidle_cost, hidle_miss]
            have h1 := mul_le_mul_of_nonneg_left htrue_le
              (ENNReal.toReal_nonneg (a := checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
                (atomBeta mainEps mainDelta mainGamma) mainGamma v hv true))
            have h2 := mul_le_mul_of_nonneg_left hidle_ih
              (ENNReal.toReal_nonneg (a := checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
                (atomBeta mainEps mainDelta mainGamma) mainGamma v hv false))
            set pt := (checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
              (atomBeta mainEps mainDelta mainGamma) mainGamma v hv true).toReal
            set pf := (checkPMF G S (atomAlpha mainEps mainDelta mainGamma)
              (atomBeta mainEps mainDelta mainGamma) mainGamma v hv false).toReal
            rw [mul_add, mul_left_comm pt ((3 - mainTightRatio) * (optCostOn G S : ℝ))] at h1
            rw [mul_add, mul_left_comm pf ((3 - mainTightRatio) * (optCostOn G S : ℝ))] at h2
            have hrew : pt * (mainTightRatio * (optCostOn G S : ℝ)) +
                pf * (mainTightRatio * (optCostOn G S : ℝ)) =
                mainTightRatio * (optCostOn G S : ℝ) := by
              rw [← add_mul, hp_add, one_mul]
            rw [mul_add]
            linarith
          · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv),
              hidle_cost, hidle_miss]
            exact hidle_ih
        · push Not at hQ
          subst hQ
          by_cases hhas : HasAvgGoodClusterOn G S mainEps
          · rw [locateMissProb_queue_empty_of_hasGood G Adv mainEps mainDelta mainGamma hS hhas]
            have h3 := atomPivot_expected_cost_le_three_opt G S 0
            linarith
          · rw [locateExpectedCost_queue_empty G Adv mainEps mainDelta mainGamma hS,
              locateMissProb_queue_empty_of_not_hasGood G Adv mainEps mainDelta mainGamma hS hhas]
            obtain ⟨P, hPopt, _⟩ := exists_isOptimalClusteringOn G S
            have hnoGood : ∀ C ∈ P.parts, ¬ IsAvgGoodClusterOn G S (mainEps ^ 2) C :=
              fun C hC havg ↦ hhas ⟨C, P.subset hC, P.nonempty_of_mem_parts hC, havg⟩
            have hstep_tight :
                (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal * (stepAlgCostOn G S C : ℝ)) ≤
                mainTightRatio *
                  (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                    (stepOptDecrOn G S C : ℝ)) := by
              change (∑ C : Finset V, (pivotStepPMFOn G S hS C).toReal * _) ≤
                mainTightRatio * (∑ C : Finset V, (pivotStepPMFOn G S hS C).toReal * _)
              rw [sum_pivotStepPMFOn_mul, sum_pivotStepPMFOn_mul,
                ← expectedPivotAlgCostOn_eq, ← expectedPivotOptDecrOn_eq]
              exact pivot_without_good_clusters_tight_on G hPopt hnoGood
            have hrec_sum :
                (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                  locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                    (deleteClusterPush G (Fintype.card V) mainDelta S C)) ≤
                mainTightRatio * (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                  (optCostOn G (S \ C) : ℝ)) +
                (3 - mainTightRatio) * (optCostOn G S : ℝ) *
                  (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                    locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                      (deleteClusterPush G (Fintype.card V) mainDelta S C)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun C _ ↦ ?_
              by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
              · have hC := Adv.onEmptyQueue_valid S hS C hsupp
                have hlt : #(S \ C) < k :=
                  hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hC.1)
                have hrec := ih_k #(S \ C) hlt _ (S \ C)
                  (deleteClusterPush G (Fintype.card V) mainDelta S C) rfl rfl
                have hopt_le : (optCostOn G (S \ C) : ℝ) ≤ (optCostOn G S : ℝ) :=
                  Nat.cast_le.mpr (optCostOn_mono G sdiff_subset)
                have hmiss_nn := locateMissProb_nonneg G Adv mainEps mainDelta mainGamma
                  (S \ C) (deleteClusterPush G (Fintype.card V) mainDelta S C)
                have hstep_opt :
                    (3 - mainTightRatio) * (optCostOn G (S \ C) : ℝ) *
                      locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                        (deleteClusterPush G (Fintype.card V) mainDelta S C) ≤
                    (3 - mainTightRatio) * (optCostOn G S : ℝ) *
                      locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                        (deleteClusterPush G (Fintype.card V) mainDelta S C) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hopt_le h3m_nn) hmiss_nn
                have hrec' :
                    locateExpectedCost G Adv mainEps mainDelta mainGamma (S \ C)
                      (deleteClusterPush G (Fintype.card V) mainDelta S C) ≤
                    mainTightRatio * (optCostOn G (S \ C) : ℝ) +
                    (3 - mainTightRatio) * (optCostOn G S : ℝ) *
                      locateMissProb G Adv mainEps mainDelta mainGamma (S \ C)
                        (deleteClusterPush G (Fintype.card V) mainDelta S C) := by
                  linarith
                have hmul := mul_le_mul_of_nonneg_left hrec'
                  (ENNReal.toReal_nonneg (a := Adv.onEmptyQueue S hS C))
                rw [mul_add, mul_left_comm _ mainTightRatio,
                  mul_left_comm _ ((3 - mainTightRatio) * (optCostOn G S : ℝ))] at hmul
                exact hmul
              · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by
                  simpa [PMF.mem_support_iff] using hsupp
                simp [h0]
            have hsum_opt :
                (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal * (stepOptDecrOn G S C : ℝ)) +
                (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal * (optCostOn G (S \ C) : ℝ)) =
                (optCostOn G S : ℝ) := by
              rw [← Finset.sum_add_distrib]
              have heq : ∀ C : Finset V,
                  ((Adv.onEmptyQueue S hS) C).toReal * (stepOptDecrOn G S C : ℝ) +
                  ((Adv.onEmptyQueue S hS) C).toReal * (optCostOn G (S \ C) : ℝ) =
                  ((Adv.onEmptyQueue S hS) C).toReal * (optCostOn G S : ℝ) := by
                intro C; rw [stepOptDecrOn_cast]; ring
              simp_rw [heq, ← Finset.sum_mul, pmf_sum_toReal_eq_one_main, one_mul]
            have hmt :
                mainTightRatio *
                  (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                    (stepOptDecrOn G S C : ℝ)) +
                mainTightRatio *
                  (∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                    (optCostOn G (S \ C) : ℝ)) = mainTightRatio * (optCostOn G S : ℝ) := by
              rw [← mul_add, hsum_opt]
            simp_rw [mul_add, Finset.sum_add_distrib]
            linarith
      · rw [locateExpectedCost_empty G Adv mainEps mainDelta mainGamma hS,
          locateMissProb_empty G Adv mainEps mainDelta mainGamma hS]
        have h1 : 0 ≤ mainTightRatio := by linarith [main_tight_bounds.1]
        positivity

private theorem atomPivot_expected_cost_card_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hcard : #S ≤ 3) (Q : Multiset V) :
    locateExpectedCost G (atomPivotAdversary G) mainEps mainDelta mainGamma S Q ≤
      mainTightRatio * (optCostOn G S : ℝ) :=
  atomPivot_expected_cost_le_of_step G le_rfl (fun T ↦ #T ≤ 3)
    (fun T C hT ↦ (Finset.card_le_card sdiff_subset).trans hT)
    (fun T _ hT ↦ by
      have h1 := pivot_step_le_one_opt_of_card_le_three G hT
      have hopt_nn : 0 ≤ expectedPivotOptDecrOn G T := by
        rw [expectedPivotOptDecrOn_eq]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      calc
        expectedPivotAlgCostOn G T ≤ 1 * expectedPivotOptDecrOn G T := by simpa using h1
        _ ≤ mainTightRatio * expectedPivotOptDecrOn G T :=
              mul_le_mul_of_nonneg_right main_tight_bounds.1 hopt_nn)
    hcard Q

/-- **Theorem 1 (`thm:alg-approx-ratio`, L139)**: For EVERY finite graph `G`, Algorithm 1
(`alg:atom-pivot`) achieves:
1. Exact expected approximation ratio `2.9991`:
   `E[cost(atomPivotPMF G)] ≤ 2.9991 * OPT(G)`;
2. Expected total running time `O(m log n + n)` (with explicit graph-independent constant
   `locateWorkConst mainEps mainDelta mainGamma 1`). -/
theorem alg_approx_ratio (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ P : Finpartition (Finset.univ : Finset V),
      (atomPivotPMF G P).toReal * (clusteringCost G P : ℝ)) ≤
      (29991 / 10000 : ℝ) * (optCost G : ℝ) ∧
    atomPivotExpectedWork G ≤
      locateWorkConst mainEps mainDelta mainGamma 1 *
        ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ) +
          (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := by
  have hε0 : 0 ≤ mainEps := by unfold mainEps; norm_num
  have hε3 : mainEps ≤ 1 / 3 := by unfold mainEps; norm_num
  have hε1 : mainEps < 1 := by unfold mainEps; norm_num
  have hδ0 : 0 < mainDelta := by unfold mainDelta mainEps; norm_num
  have hδh : mainDelta ≤ 1 / 2 := by unfold mainDelta mainEps; norm_num
  have hδ1 : mainDelta < 1 := by unfold mainDelta mainEps; norm_num
  have hγ0 : 0 < mainGamma := by unfold mainGamma mainEps; norm_num
  have hγ2 : mainGamma < 1 / 2 := by unfold mainGamma mainEps; norm_num
  constructor
  · have hcost_eq :
        (∑ P : Finpartition (Finset.univ : Finset V),
          (atomPivotPMF G P).toReal * (clusteringCost G P : ℝ)) =
        locateExpectedCost G (atomPivotAdversary G) mainEps mainDelta mainGamma
          Finset.univ (initQueue G mainDelta) := by
      unfold atomPivotPMF
      rw [locateExpectedCost_eq_clustering]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [clusteringCost_eq_on]
    rw [hcost_eq, optCost_eq_on G]
    by_cases hcard : Fintype.card V ≤ 3
    · have hcardU : #(Finset.univ : Finset V) ≤ 3 := by rwa [Finset.card_univ]
      have h3 := atomPivot_expected_cost_card_le_three G hcardU (initQueue G mainDelta)
      exact h3.trans (mul_le_mul_of_nonneg_right main_tight_le_29991 (Nat.cast_nonneg _))
    · have hge4 : 4 ≤ Fintype.card V := by omega
      have hmiss := locate_good_cluster_very_good G (atomPivotAdversary G)
        hε0 hε3 hδ0 hδ1 hγ0 hγ2 main_den_pos
      have h164 : 1 / (Fintype.card V : ℝ) ^ 3 ≤ 1 / 64 := by
        have h4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hge4
        have hpow : (4 : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 3 := by gcongr
        have h64 : (4 : ℝ) ^ 3 = 64 := by norm_num
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hcoup := atomPivot_expected_cost_coupled G Finset.univ (initQueue G mainDelta)
      have h3m_nn : 0 ≤ 3 - mainTightRatio := by linarith [main_tight_bounds.2]
      have hopt_nn : (0 : ℝ) ≤ (optCostOn G Finset.univ : ℝ) := Nat.cast_nonneg _
      have hstep1 :
          (3 - mainTightRatio) * (optCostOn G Finset.univ : ℝ) *
            locateMissProb G (atomPivotAdversary G) mainEps mainDelta mainGamma
              Finset.univ (initQueue G mainDelta) ≤
          (3 - mainTightRatio) * (optCostOn G Finset.univ : ℝ) * (1 / 64) :=
        mul_le_mul_of_nonneg_left (hmiss.trans h164) (mul_nonneg h3m_nn hopt_nn)
      have hcomb :
          mainTightRatio * (optCostOn G Finset.univ : ℝ) +
            (3 - mainTightRatio) * (optCostOn G Finset.univ : ℝ) * (1 / 64) =
          (mainTightRatio + (3 - mainTightRatio) / 64) * (optCostOn G Finset.univ : ℝ) := by ring
      have hstep2 := mul_le_mul_of_nonneg_right main_tight_plus_miss_le hopt_nn
      linarith
  · exact locate_total_expected_work_le G (atomPivotAdversary G) (atomPivotStepWork G)
      hε0 hε1 hδ0 hδh hγ0 hγ2 main_atomAlpha_lt_one main_atomBeta_lt_one
      (by norm_num) (fun S C _ ↦ by unfold atomPivotStepWork; simp)

/-- **Theorem 1 (`thm:alg-approx-ratio`, literal `O(m log n)` form)**: Whenever `n ≥ 2` and
`n ≤ 2 m` (e.g., no isolated vertices), Algorithm 1 is a `2.9991`-approximation running in
expected time at most `7 * locateWorkConst mainEps mainDelta mainGamma 1 * (m log n)`. -/
theorem alg_approx_ratio_mlogn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn2 : 2 ≤ Fintype.card V) (hnm : Fintype.card V ≤ 2 * #G.edgeFinset) :
    (∑ P : Finpartition (Finset.univ : Finset V),
      (atomPivotPMF G P).toReal * (clusteringCost G P : ℝ)) ≤
      (29991 / 10000 : ℝ) * (optCost G : ℝ) ∧
    atomPivotExpectedWork G ≤
      7 * locateWorkConst mainEps mainDelta mainGamma 1 *
        ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ)) := by
  obtain ⟨happrox, hwork⟩ := alg_approx_ratio G
  refine ⟨happrox, ?_⟩
  have hβ_pos : 0 < atomBeta mainEps mainDelta mainGamma := by
    rw [atomBeta_eq]; unfold mainDelta mainGamma mainEps; norm_num
  have hδ0 : 0 < mainDelta := by unfold mainDelta mainEps; norm_num
  have hγ0 : 0 < mainGamma := by unfold mainGamma mainEps; norm_num
  have hW_nn : 0 ≤ locateWorkConst mainEps mainDelta mainGamma 1 :=
    locateWorkConst_nonneg hδ0 hγ0 hβ_pos main_atomAlpha_lt_one main_atomBeta_lt_one (by norm_num)
  calc
    atomPivotExpectedWork G
        ≤ locateWorkConst mainEps mainDelta mainGamma 1 *
            ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ) +
              (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := hwork
    _ ≤ locateWorkConst mainEps mainDelta mainGamma 1 *
          (7 * ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left (mlogn_add_m_add_n_le hn2 hnm) hW_nn
    _ = 7 * locateWorkConst mainEps mainDelta mainGamma 1 *
          ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ)) := by ring

end Algorithm1AndTheorem1

section NonVacuityWitnesses

/-- Non-degenerate joint-hypothesis witness for **Theorem 1** (`alg_approx_ratio_mlogn`) and
**Theorem 3** (`locating_good_clusters`) on the 7-vertex graph `k7MinusK3` (`18` edges,
`optCost = 3 > 0`, `n = 7 ≥ 4`, `n ≤ 2 m`). -/
theorem witness_theorems1_and_3_k7MinusK3 :
    2 ≤ Fintype.card (Fin 7) ∧
    Fintype.card (Fin 7) ≤ 2 * #k7MinusK3.edgeFinset ∧
    0 < optCost k7MinusK3 ∧
    (∑ P : Finpartition (Finset.univ : Finset (Fin 7)),
      (atomPivotPMF k7MinusK3 P).toReal * (clusteringCost k7MinusK3 P : ℝ)) ≤
      (29991 / 10000 : ℝ) * (optCost k7MinusK3 : ℝ) ∧
    locateMissProb k7MinusK3 (atomPivotAdversary k7MinusK3)
      mainEps mainDelta mainGamma Finset.univ (initQueue k7MinusK3 mainDelta) ≤
      1 / (Fintype.card (Fin 7) : ℝ) ^ 3 := by
  have hcard : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
  have hedges : #k7MinusK3.edgeFinset = 18 := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := k7MinusK3)
    have hdeg : ∑ v : Fin 7, k7MinusK3.degree v = 36 := by
      have heq : ∀ v : Fin 7, k7MinusK3.degree v =
          #(Finset.univ.filter fun u : Fin 7 ↦ v ≠ u ∧ ¬ (v.val < 3 ∧ u.val < 3)) := by
        intro v
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
        congr 1; ext u; simp [k7MinusK3_adj_iff]
      simp_rw [heq]; decide
    omega
  have hopt_pos : 0 < optCost k7MinusK3 := by
    rw [optCost_eq_on k7MinusK3,
      ← ((isOptimalClustering_iff k7MinusK3).mp top_isOptimal_k7MinusK3).cost_eq]
    have h2 := two_mul_clusteringCostOn_eq_sum_symmDiff k7MinusK3 Finset.univ
      (⊤ : Finpartition (Finset.univ : Finset (Fin 7)))
    have hparts : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts = {Finset.univ} := by
      have hne : ((⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts).Nonempty :=
        Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty
      have hsub : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts ⊆ {Finset.univ} :=
        Finpartition.parts_top_subset _
      exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hne, fun X hX ↦ Finset.mem_singleton.mp (hsub hX)⟩
    rw [hparts, Finset.sum_singleton] at h2
    have h0 : 0 < #(closedNeighborOn k7MinusK3 Finset.univ (0 : Fin 7) ∆ Finset.univ) := by
      refine Finset.card_pos.mpr ⟨(1 : Fin 7), Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_univ _,
        fun h ↦ ?_⟩)⟩
      rw [mem_closedNeighborOn] at h
      rcases h.2 with h1 | h2
      · exact absurd h1 (by decide)
      · exact ((k7MinusK3_adj_iff 0 1).mp h2).2 ⟨by decide, by decide⟩
    have hle : #(closedNeighborOn k7MinusK3 Finset.univ (0 : Fin 7) ∆ Finset.univ) ≤
        ∑ u : Fin 7, #(closedNeighborOn k7MinusK3 Finset.univ u ∆ Finset.univ) :=
      Finset.single_le_sum
        (f := fun u : Fin 7 ↦ #(closedNeighborOn k7MinusK3 Finset.univ u ∆ Finset.univ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 7))
    omega
  have h1 := (alg_approx_ratio_mlogn k7MinusK3 (by omega) (by omega)).1
  have h3 := (locating_good_clusters k7MinusK3 (atomPivotAdversary k7MinusK3)
    (by unfold mainEps; norm_num) (by unfold mainEps; norm_num)
    (by unfold mainDelta mainEps; norm_num) (by unfold mainDelta mainEps; norm_num)
    (by unfold mainGamma mainEps; norm_num) (by unfold mainGamma mainEps; norm_num)
    main_den_pos main_atomAlpha_lt_one).2.1
  exact ⟨by omega, by omega, hopt_pos, h1, h3⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 2** (`pivot_without_good_clusters`):
on `k7MinusK3` with optimal clustering `⊤` and `ε = 1 / 3`, `⊤` has no `(1/3)^2`-good-on-average
cluster (`6 > (1/9) * 49 = 49/9`), so Theorem 2 applies with `E[ALG_t] ≤ (3 - 6 / 59) E[OPT_t]`. -/
theorem witness_theorem2_k7MinusK3 :
    IsOptimalClustering k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) ∧
    (∀ C ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts,
      ¬ IsAvgGoodCluster k7MinusK3 ((1 / 3 : ℝ) ^ 2) C) ∧
    expectedPivotAlgCost k7MinusK3 ≤
      (3 - (1 / 3 : ℝ) ^ 2 / ((5 / 6 : ℝ) * (1 / 3 : ℝ) ^ 2 + 1)) *
        expectedPivotOptDecr k7MinusK3 := by
  have hparts : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts = {Finset.univ} := by
    have hne : ((⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts).Nonempty :=
      Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty
    have hsub : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts ⊆ {Finset.univ} :=
      Finpartition.parts_top_subset _
    exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hne, fun X hX ↦ Finset.mem_singleton.mp (hsub hX)⟩
  have hno : ∀ C ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts,
      ¬ IsAvgGoodCluster k7MinusK3 ((1 / 3 : ℝ) ^ 2) C := by
    intro C hC havg
    rw [hparts, Finset.mem_singleton] at hC
    subst hC
    rw [isAvgGoodCluster_iff, isAvgGoodClusterOn_iff] at havg
    have hsum : ∑ u : Fin 7, (#(closedNeighborOn k7MinusK3 Finset.univ u ∆ Finset.univ) : ℝ) =
        6 := by
      have hnat : ∑ u : Fin 7, #(closedNeighborOn k7MinusK3 Finset.univ u ∆ Finset.univ) = 6 := by
        have heq : ∀ u : Fin 7, closedNeighborOn k7MinusK3 Finset.univ u =
            Finset.univ.filter fun v : Fin 7 ↦ v = u ∨ (u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3)) := by
          intro u; ext v; simp [mem_closedNeighborOn, k7MinusK3_adj_iff]
        simp_rw [heq]; decide
      exact_mod_cast hnat
    have hcard7 : (#(Finset.univ : Finset (Fin 7)) : ℝ) = 7 := by norm_num
    rw [hsum, hcard7] at havg
    norm_num at havg
  exact ⟨top_isOptimal_k7MinusK3, hno,
    (pivot_without_good_clusters k7MinusK3 top_isOptimal_k7MinusK3 hno).1⟩

/-- The 8-vertex complete graph minus the single edge `{0, 1}`: a non-degenerate witness graph for
**Theorem 4** (`pivot_with_good_cluster`) where `K = Finset.univ` (`|K| = 8`) is `(1 / 8)`-good
with `0 ≤ 1 / 8 < 1 / 6`. -/
def k8MinusEdge : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Decidability of adjacency for `k8MinusEdge`. -/
instance instDecidableRelK8MinusEdge : DecidableRel k8MinusEdge.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))))

/-- Non-degenerate joint-hypothesis witness for **Theorem 4** (`pivot_with_good_cluster`) on
`k8MinusEdge` with `K = Finset.univ` (`#K = 8`) and `ε' = 1 / 8 < 1 / 6`. -/
theorem witness_theorem4_k8MinusEdge :
    (Finset.univ : Finset (Fin 8)).Nonempty ∧
    IsGoodCluster k8MinusEdge (1 / 8 : ℝ) Finset.univ ∧
    expectedAtomAlgCostOn k8MinusEdge Finset.univ (1 / 8) Finset.univ ≤
      (2 + 7 * (1 / 8 : ℝ) * (1 + 2 * (1 / 8)) / (2 * (1 - 2 * (1 / 8)) ^ 2)) *
        expectedAtomOptDecrOn k8MinusEdge Finset.univ (1 / 8) Finset.univ := by
  have hgood : IsGoodCluster k8MinusEdge (1 / 8 : ℝ) Finset.univ := by
    rw [isGoodCluster_iff, isGoodClusterOn_iff]
    intro u _
    have hcard : #(closedNeighborOn k8MinusEdge Finset.univ u ∆ Finset.univ) ≤ 1 := by
      have heq : closedNeighborOn k8MinusEdge Finset.univ u =
          Finset.univ.filter fun v : Fin 8 ↦
            v = u ∨ (u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))) := by
        ext v; simp [mem_closedNeighborOn, k8MinusEdge]
      have hdec : ∀ w : Fin 8,
          #((Finset.univ.filter fun v : Fin 8 ↦
            v = w ∨ (w ≠ v ∧ ¬ ((w.val = 0 ∧ v.val = 1) ∨ (w.val = 1 ∧ v.val = 0)))) ∆
            Finset.univ) ≤ 1 := by decide
      rw [heq]; exact hdec u
    have hcardR : (#(closedNeighborOn k8MinusEdge Finset.univ u ∆ Finset.univ) : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    have h8 : (#(Finset.univ : Finset (Fin 8)) : ℝ) = 8 := by norm_num
    rw [h8]; linarith
  exact ⟨Finset.univ_nonempty, hgood,
    (pivot_with_good_cluster k8MinusEdge Finset.univ_nonempty
      (by norm_num) (by norm_num) hgood).1⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_12052

end
