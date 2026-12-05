module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00898.Placement
public import Papers.arxiv_2603_00898.SemisortCore
public import Papers.arxiv_2603_00898.TabulationHashing
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light-Bucket Analysis, Local Semisorting, and Restart Bounds (Section 3.2.3–3.2.4)

This module formalizes Lemmas 3.4, 3.5, and 3.6 of Hutton and Melrod, *High Probability Work
Efficient Parallel Algorithms* (`arXiv:2603.00898`, `main.tex:709-771`):

* **Lemma 3.4 (`lem:light-bucket-size`, `main.tex:714-730`)**: combining the Chernoff light-key
  multiplicity bound (`N_x = O(log^2 n)` whp) with the fixed-bin simple tabulation bound
  (`patrascu_thorup_fixed_bin`, `O(log^2 n)` distinct keys per bucket whp) yields
  `max_b |C_b| = O(log^4 n)` with probability at least `1 - n^(-γ)`.
* **Lemma 3.5 (`lem:light-internal-work`, `main.tex:732-756`)**: 2-universal hashing into `[m_b^K]`
  (`K ≥ 3`) succeeds with probability at least `1/2` per attempt; modeling independent per-bucket
  attempt counts via `shiftedGeometricPMF` and applying Theorem 2.3 (`weighted_subgeom_tail`) gives
  total Phase 3 work `O(|L|)` with super-polynomial probability `1 - n^(-ω(1))` (conditioned on
  Lemma 3.4's `O(log^4 n)` bucket-size bound) and maximum attempt count `O(log n)` whp for depth.
* **Lemma 3.6 (`lem:restart-probs`, `main.tex:763-770`)**: conditioned on `¬E_under`, both heavy
  and light records satisfy the slack condition of `PlacementInstance`, so Corollary 2.1
  (`placement_all_blocks_whp`) bounds both restart probabilities `Pr[E_H]` and `Pr[E_L]` by
  `O(n^(1 - c)) + n^(-c_pl)`.

## Main definitions

* `Papers.arxiv_2603_00898.lightBucketSize`: size `|C_b|` of packed light bucket `b`.
* `Papers.arxiv_2603_00898.sampleTabPMF`: joint distribution of sampling vector `ω` and simple
  tabulation seed `T`.
* `Papers.arxiv_2603_00898.shiftedGeometricPMF`: `PMF ℕ` realization of `Ge(p)` on `{1, 2, ...}`.
* `Papers.arxiv_2603_00898.heavyPlacementInstance` / `lightPlacementInstance`: concrete
  `PlacementInstance`s constructed on `¬E_under`.
* `Papers.arxiv_2603_00898.heavyRestartPMF` / `lightRestartPMF`: exact restart indicator PMFs.

## Main results

* `Papers.arxiv_2603_00898.pmf_toReal_mono`, `pmf_toReal_union_le`, `pmf_toReal_biUnion_le`:
  real-valued monotonicity and union bounds on `PMF.toOuterMeasure`.
* `Papers.arxiv_2603_00898.light_bucket_size_whp` (`lem:light-bucket-size`, `main.tex:728-730`).
* `Papers.arxiv_2603_00898.light_internal_work_tail`,
  `Papers.arxiv_2603_00898.light_internal_work_superpoly`,
  `Papers.arxiv_2603_00898.light_max_attempts_tail` (`lem:light-internal-work`).
* `Papers.arxiv_2603_00898.restart_probs_whp` (`lem:restart-probs`, `main.tex:767-770`).
-/

public section

universe u

namespace Papers.arxiv_2603_00898

open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval

/-! ### Helper PMF Conditioning & Product Lemmas -/

/-- Monotonicity + union bound on `PMF.toOuterMeasure` in `ℝ`. -/
theorem pmf_toReal_mono {α : Type*} (p : PMF α) {E F : Set α} (h : E ⊆ F) :
    (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure F).toReal :=
  ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top p F) (OuterMeasure.mono p.toOuterMeasure h)

/-- Binary union bound on `PMF.toOuterMeasure` in `ℝ`. -/
theorem pmf_toReal_union_le {α : Type*} (p : PMF α) (E F : Set α) :
    (p.toOuterMeasure (E ∪ F)).toReal ≤
      (p.toOuterMeasure E).toReal + (p.toOuterMeasure F).toReal := by
  have hsub := measure_union_le (μ := p.toOuterMeasure) E F
  have h1 := PMF.toOuterMeasure_ne_top p E
  have h2 := PMF.toOuterMeasure_ne_top p F
  simpa only [ENNReal.toReal_add h1 h2] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hsub

/-- Finite indexed union bound on `PMF.toOuterMeasure` in `ℝ`. -/
theorem pmf_toReal_biUnion_le {α ι : Type*} (p : PMF α) (s : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hu : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext x; simp
    rw [hu]
    exact (pmf_toReal_union_le p _ _).trans (add_le_add le_rfl ih)

/-- Conditioning bound for `PMF.bind`: if outside a bad set `Bad` the conditional probability of
`E` is at most `bound ≥ 0`, then `Pr[E] ≤ Pr[Bad] + bound`. -/
theorem pmf_toReal_bind_le_of_bad {α β : Type*} (p : PMF α) (f : α → PMF β)
    (E : Set β) (Bad : Set α) {bound : ℝ} (hbound : 0 ≤ bound)
    (hgood : ∀ a, a ∉ Bad → ((f a).toOuterMeasure E).toReal ≤ bound) :
    ((p.bind f).toOuterMeasure E).toReal ≤ (p.toOuterMeasure Bad).toReal + bound := by
  classical
  have hle_enn : (p.bind f).toOuterMeasure E ≤ p.toOuterMeasure Bad + ENNReal.ofReal bound := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    have hsplit : ∑' a, p a * (f a).toOuterMeasure E ≤
        ∑' a, (Bad.indicator (fun x => p x) a + p a * ENNReal.ofReal bound) := by
      refine tsum_le_tsum fun a => ?_
      by_cases ha : a ∈ Bad
      · rw [Set.indicator_of_mem ha]
        have hf1 : (f a).toOuterMeasure E ≤ 1 := by
          calc (f a).toOuterMeasure E ≤ (f a).toOuterMeasure Set.univ :=
                OuterMeasure.mono _ (Set.subset_univ _)
            _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
        calc p a * (f a).toOuterMeasure E ≤ p a * 1 := by gcongr
          _ = p a := mul_one _
          _ ≤ p a + p a * ENNReal.ofReal bound := le_self_add
      · rw [Set.indicator_of_notMem ha, zero_add]
        have hfa : (f a).toOuterMeasure E ≤ ENNReal.ofReal bound := by
          rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top (f a) E)]
          exact ENNReal.ofReal_le_ofReal (hgood a ha)
        gcongr
    refine hsplit.trans_eq ?_
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h1 := PMF.toOuterMeasure_ne_top p Bad
  have h2 : ENNReal.ofReal bound ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle_enn
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal hbound] at hto

/-- Explicit product formula for `RandParAlg.piFin`. -/
theorem piFin_apply : ∀ {k : ℕ} {α : Fin k → Type*}
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i),
    RandParAlg.piFin p f = ∏ i : Fin k, p i (f i)
  | 0, _, _, f => by
    have hsub : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    subst hsub
    rw [RandParAlg.piFin_zero]
    simp
  | k + 1, α, p, f => by
    classical
    rw [RandParAlg.piFin_succ, Fin.prod_univ_succ]
    simp only [PMF.bind_apply, PMF.pure_apply]
    trans (∑' x₀, p 0 x₀ * (if x₀ = f 0 then ∏ i : Fin k, p i.succ (f i.succ) else 0))
    · refine tsum_congr fun x₀ => congrArg (p 0 x₀ * ·) ?_
      by_cases hx : x₀ = f 0
      · subst hx
        rw [ite_eq_left rfl, tsum_eq_single (fun i : Fin k => f i.succ)]
        · have heq : f = Fin.cons (f 0) (fun i : Fin k => f i.succ) := by
            funext i; refine Fin.cases rfl (fun j => rfl) i
          rw [ite_eq_left heq, mul_one, piFin_apply]
        · intro xs hxs
          have hne : f ≠ Fin.cons (f 0) xs := by
            intro heq
            apply hxs
            funext i
            simpa using (congrFun heq i.succ).symm
          simp [hne]
      · rw [ite_eq_right hx]
        trans (∑' _ : ∀ i : Fin k, α i.succ, (0 : ℝ≥0∞))
        · refine tsum_congr fun xs => ?_
          have hne : f ≠ Fin.cons x₀ xs := by
            intro heq
            exact hx (by simpa using (congrFun heq 0).symm)
          rw [ite_eq_right hne, mul_zero]
        · exact tsum_zero
    · rw [tsum_eq_single (f 0) (fun x₀ hx => by simp [hx]), ite_eq_left rfl]

/-- Measure of `RandParAlg.piFin` on `Fin B → ℕ` equals Mathlib's product measure `Measure.pi`. -/
theorem toMeasure_piFin_nat {B : ℕ} (p : Fin B → PMF ℕ) :
    (RandParAlg.piFin p).toMeasure = Measure.pi (fun b : Fin B => (p b).toMeasure) := by
  refine Measure.ext_of_singleton fun f => ?_
  rw [PMF.toMeasure_apply_singleton _ f (MeasurableSet.singleton f), piFin_apply]
  have hsing : ({f} : Set (Fin B → ℕ)) = Set.univ.pi (fun b : Fin B => ({f b} : Set ℕ)) := by
    ext g
    simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [PMF.toMeasure_apply_singleton _ (f b) (MeasurableSet.singleton (f b))]

/-! ### Lemma 3.4: Light-Bucket Sizes (`lem:light-bucket-size`, `main.tex:714-730`) -/

/-- Packed size `|C_b|` of light bucket `b` under sample `ω` and simple tabulation seed `T`
(`main.tex:592, 619-620`). -/
@[expose]
noncomputable def lightBucketSize {n c w : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin n → Fin c → α) (τ : ℝ) (ω : Fin n → Bool) (T : SimpleTabSeed c α w)
    (b : Fin (2 ^ w)) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    (keySampleCount A (A i) ω : ℝ) < τ ∧ simpleTabHash T (A i) = b).card

/-- Filtered-cardinality characterization of `lightBucketSize`. -/
theorem lightBucketSize_eq_card_filter {n c w : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin n → Fin c → α) (τ : ℝ) (ω : Fin n → Bool) (T : SimpleTabSeed c α w)
    (b : Fin (2 ^ w)) :
    lightBucketSize A τ ω T b =
      (Finset.univ.filter fun i : Fin n =>
        (keySampleCount A (A i) ω : ℝ) < τ ∧ simpleTabHash T (A i) = b).card := rfl

/-- Joint independent distribution of the Phase 1 sampling vector `ω` and the Phase 2 simple
tabulation hash seed `T`. -/
noncomputable def sampleTabPMF (n c : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : ℕ)
    (p_s : I) : PMF ((Fin n → Bool) × SimpleTabSeed c α w) :=
  (samplePMF n p_s).bind fun ω =>
    (PMF.uniformOfFintype (SimpleTabSeed c α w)).map fun T => (ω, T)

/-- First marginal of `sampleTabPMF` is `samplePMF n p_s`. -/
theorem sampleTabPMF_map_fst (n c : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : ℕ) (p_s : I) :
    (sampleTabPMF n c α w p_s).map Prod.fst = samplePMF n p_s := by
  unfold sampleTabPMF
  rw [PMF.map_bind]
  trans ((samplePMF n p_s).bind PMF.pure)
  · congr 1; funext ω; rw [PMF.map_comp]; exact PMF.map_const _ ω
  · exact PMF.bind_pure _

/-- Second marginal of `sampleTabPMF` is the uniform distribution on `SimpleTabSeed c α w`. -/
theorem sampleTabPMF_map_snd (n c : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : ℕ) (p_s : I) :
    (sampleTabPMF n c α w p_s).map Prod.snd = PMF.uniformOfFintype (SimpleTabSeed c α w) := by
  unfold sampleTabPMF
  rw [PMF.map_bind]
  trans ((samplePMF n p_s).bind fun _ => PMF.uniformOfFintype (SimpleTabSeed c α w))
  · congr 1
    funext ω
    rw [PMF.map_comp]
    exact PMF.map_id _
  · exact PMF.bind_const _ _

/-- Symmetry (Fubini) of the product distribution `sampleTabPMF`. -/
theorem sampleTabPMF_comm (n c : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : ℕ) (p_s : I) :
    sampleTabPMF n c α w p_s =
      (PMF.uniformOfFintype (SimpleTabSeed c α w)).bind fun T =>
        (samplePMF n p_s).map fun ω => (ω, T) := by
  ext ⟨ω, T⟩
  unfold sampleTabPMF
  simp only [PMF.bind_apply, PMF.map_apply]
  trans (samplePMF n p_s ω * (PMF.uniformOfFintype (SimpleTabSeed c α w)) T)
  · rw [tsum_eq_single ω]
    · congr 1
      rw [tsum_eq_single T]
      · exact ite_eq_left rfl
      · intro T' hT'
        exact ite_eq_right (fun h => hT' (congrArg Prod.snd h).symm)
    · intro ω' hω'
      refine mul_eq_zero.mpr (Or.inr ?_)
      trans (∑' _ : SimpleTabSeed c α w, (0 : ℝ≥0∞))
      · exact tsum_congr fun T' => ite_eq_right (fun h => hω' (congrArg Prod.fst h).symm)
      · exact tsum_zero
  · rw [mul_comm]
    symm
    rw [tsum_eq_single T]
    · congr 1
      rw [tsum_eq_single ω]
      · exact ite_eq_left rfl
      · intro ω' hω'
        exact ite_eq_right (fun h => hω' (congrArg Prod.fst h).symm)
    · intro T' hT'
      refine mul_eq_zero.mpr (Or.inr ?_)
      trans (∑' _ : Fin n → Bool, (0 : ℝ≥0∞))
      · exact tsum_congr fun ω' => ite_eq_right (fun h => hT' (congrArg Prod.snd h).symm)
      · exact tsum_zero

/-- **Light-key multiplicity bound (`main.tex:718`)**:
any key classified as light (`σ_x < τ`) has true multiplicity `< 2 τ / p_s` except with probability
at most `n * exp(-τ / 4)`. -/
theorem lightKeyMult_whp {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    {p_s : I} (hp : 0 < (p_s : ℝ)) {τ : ℝ} :
    ((samplePMF n p_s).toOuterMeasure
      {ω | ∃ x ∈ Finset.univ.image A,
        (keySampleCount A x ω : ℝ) < τ ∧ 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ)}).toReal ≤
      (n : ℝ) * Real.exp (-τ / 4) := by
  have hcover : {ω : Fin n → Bool | ∃ x ∈ Finset.univ.image A,
        (keySampleCount A x ω : ℝ) < τ ∧ 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ)} ⊆
      ⋃ x ∈ (Finset.univ.image A).filter (fun x => 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ)),
        {ω | (keySampleCount A x ω : ℝ) < τ} := by
    intro ω ⟨x, hx, hlt, hge⟩
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hge⟩, hlt⟩
  refine (pmf_toReal_mono (samplePMF n p_s) hcover).trans
    ((pmf_toReal_biUnion_le (samplePMF n p_s) _ _).trans ?_)
  have heach : ∀ x ∈ (Finset.univ.image A).filter
      (fun x => 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ)),
      ((samplePMF n p_s).toOuterMeasure {ω | (keySampleCount A x ω : ℝ) < τ}).toReal ≤
        Real.exp (-τ / 4) := by
    intro x hx
    have hge : 2 * τ ≤ (keyMult A x : ℝ) * (p_s : ℝ) :=
      (div_le_iff₀ hp).mp (Finset.mem_filter.mp hx).2
    simp_rw [keySampleCount_eq_sampleCount]
    rw [samplePMF_toOuterMeasure_sampleCount_eq p_s (keyIndices A x) (fun k => (k : ℝ) < τ)]
    have hsub : {k : ℕ | (k : ℝ) < τ} ⊆
        {k : ℕ | (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((keyMult A x : ℝ) * (p_s : ℝ))} := by
      intro k hk
      simp only [Set.mem_ofPred_eq] at hk ⊢
      linarith
    have hbin := binomial_lower_tail (keyMult A x) p_s (δ := 1 / 2) (by norm_num)
    refine (measureReal_mono hsub).trans (hbin.trans (Real.exp_le_exp.mpr ?_))
    linarith
  calc ∑ x ∈ (Finset.univ.image A).filter (fun x => 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ)),
          ((samplePMF n p_s).toOuterMeasure {ω | (keySampleCount A x ω : ℝ) < τ}).toReal
      ≤ ∑ _x ∈ (Finset.univ.image A).filter (fun x => 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ)),
          Real.exp (-τ / 4) := Finset.sum_le_sum heach
    _ = (((Finset.univ.image A).filter
          (fun x => 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ))).card : ℝ) * Real.exp (-τ / 4) := by
        simp
    _ ≤ (n : ℝ) * Real.exp (-τ / 4) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hcard : ((Finset.univ.image A).filter
            (fun x => 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ))).card ≤ n := by
          calc _ ≤ (Finset.univ.image A).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
            _ = n := by simp
        exact_mod_cast hcard

/-- Deterministic bucket-size bound: `|C_b| ≤ (# distinct keys hashed to b) * (max light mult)`. -/
theorem lightBucketSize_le_distinct_mul {n c w : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin n → Fin c → α) (τ : ℝ) (ω : Fin n → Bool) (T : SimpleTabSeed c α w)
    (b : Fin (2 ^ w)) {M_mult : ℝ} (hM_nn : 0 ≤ M_mult)
    (hmult : ∀ x ∈ Finset.univ.image A,
      (keySampleCount A x ω : ℝ) < τ → (keyMult A x : ℝ) ≤ M_mult) :
    (lightBucketSize A τ ω T b : ℝ) ≤
      (simpleTabLoad T (Finset.univ.image A) b : ℝ) * M_mult := by
  classical
  let Lkeys := (Finset.univ.image A).filter fun x =>
    (keySampleCount A x ω : ℝ) < τ ∧ simpleTabHash T x = b
  have hpart : (Finset.univ.filter fun i : Fin n =>
        (keySampleCount A (A i) ω : ℝ) < τ ∧ simpleTabHash T (A i) = b) =
      Lkeys.biUnion (keyIndices A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Lkeys,
      Finset.mem_image, mem_keyIndices_iff]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨A i, ⟨⟨i, rfl⟩, h1, h2⟩, rfl⟩
    · rintro ⟨x, ⟨_, h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
  have hdisj : Set.PairwiseDisjoint (Lkeys : Set (Fin c → α)) (keyIndices A) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hne (((mem_keyIndices_iff A x₁ i).mp hi1).symm.trans ((mem_keyIndices_iff A x₂ i).mp hi2))
  have hcard : lightBucketSize A τ ω T b = ∑ x ∈ Lkeys, keyMult A x := by
    simp_rw [lightBucketSize_eq_card_filter, keyMult_eq_card]
    rw [hpart, Finset.card_biUnion hdisj]
  have hsub_load : Lkeys.card ≤ simpleTabLoad T (Finset.univ.image A) b := by
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_filter.mp hx with ⟨hxA, _, hxb⟩
    exact Finset.mem_filter.mpr ⟨hxA, hxb⟩
  calc (lightBucketSize A τ ω T b : ℝ)
      = ∑ x ∈ Lkeys, (keyMult A x : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _x ∈ Lkeys, M_mult := Finset.sum_le_sum fun x hx =>
        hmult x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.1
    _ = (Lkeys.card : ℝ) * M_mult := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (simpleTabLoad T (Finset.univ.image A) b : ℝ) * M_mult :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsub_load) hM_nn

/-- **Distinct keys per bucket via simple tabulation hashing (`main.tex:720-726`)**:
for `c ≥ 1` and `γ > 0`, there is `K > 0` (from `patrascu_thorup_fixed_bin`) such that whenever
`|S_dist|^{1 - 1/(2c)} ≤ 2^w` and `2 * |S_dist| / 2^w ≤ t` (`t > 0`),
`Pr[∃ b, simpleTabLoad T S_dist b > t] ≤ 2^w * (2^(-K * t) + (2^w)^(-γ))`. -/
theorem distinctKeysPerBucket_whp {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (S : Finset (Fin c → α)),
        (S.card : ℝ) ^ (1 - 1 / (2 * (c : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) →
        ∀ {t : ℝ}, 0 < t → 2 * ((S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)) ≤ t →
        tabProb {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w), t < (simpleTabLoad T S b : ℝ)} ≤
          ((2 ^ w : ℕ) : ℝ) * ((2 : ℝ) ^ (-K * t) + ((2 ^ w : ℕ) : ℝ) ^ (-γ)) := by
  obtain ⟨K, hK, hPT⟩ := patrascu_thorup_fixed_bin.{u} hc hγ (δ₀ := 1) zero_lt_one
  refine ⟨K, hK, ?_⟩
  intro w α _ _ S hm_cond t ht ht_ge
  rcases Nat.eq_zero_or_pos S.card with h0 | hSne
  · have hempty : S = ∅ := Finset.card_eq_zero.mp h0
    have hE : {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w), t < (simpleTabLoad T S b : ℝ)} =
        {T : SimpleTabSeed c α w | False} := by
      ext T
      simp only [Set.mem_ofPred_eq, iff_false, not_exists, not_lt,
        hempty, simpleTabLoad, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      exact fun _ => ht.le
    rw [hE, tabProb_eq_card_div (fun _ => False)]
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  set μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
  have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.mpr hSne) hm_pos
  set δ : ℝ := t / μ - 1
  have hδ_ge1 : 1 ≤ δ := by
    have : 2 ≤ t / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
    dsimp only [δ]; linarith
  have h1δ_mu : (1 + δ) * μ = t := by
    dsimp only [δ]
    have : 1 + (t / μ - 1) = t / μ := by ring
    rw [this, div_mul_cancel₀ _ hμ_pos.ne']
  have hcover : {T : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w), t < (simpleTabLoad T S b : ℝ)} ⊆
      ⋃ b ∈ (Finset.univ : Finset (Fin (2 ^ w))),
        {T | (1 + δ) * μ < (simpleTabLoad T S b : ℝ)} := by
    intro T ⟨b, hb⟩
    refine Set.mem_iUnion₂.mpr ⟨b, Finset.mem_univ b, ?_⟩
    simpa [h1δ_mu] using hb
  refine (tabProb_mono hcover).trans ((tabProb_biUnion_le Finset.univ _).trans ?_)
  have heach : ∀ b : Fin (2 ^ w),
      tabProb {T : SimpleTabSeed c α w | (1 + δ) * μ < (simpleTabLoad T S b : ℝ)} ≤
        (2 : ℝ) ^ (-K * t) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
    intro b
    have hpt := (hPT S b hm_cond hδ_ge1).le
    have hpow_le : (1 + δ) ^ (-K * (1 + δ) * μ) ≤ (2 : ℝ) ^ (-K * t) := by
      have hexp : -K * (1 + δ) * μ = -K * t := by
        calc -K * (1 + δ) * μ = -K * ((1 + δ) * μ) := by ring
          _ = -K * t := by rw [h1δ_mu]
      rw [hexp, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + δ),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hlog : Real.log 2 ≤ Real.log (1 + δ) := Real.log_le_log (by norm_num) (by linarith)
      have hneg : -K * t ≤ 0 := by nlinarith
      nlinarith
    linarith
  calc ∑ b : Fin (2 ^ w),
          tabProb {T : SimpleTabSeed c α w | (1 + δ) * μ < (simpleTabLoad T S b : ℝ)}
      ≤ ∑ _b : Fin (2 ^ w), ((2 : ℝ) ^ (-K * t) + ((2 ^ w : ℕ) : ℝ) ^ (-γ)) :=
        Finset.sum_le_sum fun b _ => heach b
    _ = ((2 ^ w : ℕ) : ℝ) * ((2 : ℝ) ^ (-K * t) + ((2 ^ w : ℕ) : ℝ) ^ (-γ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem log_pow_le_rpow_eventually (k : ℕ) {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → (Real.log (n : ℝ)) ^ k ≤ C * (n : ℝ) ^ β := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let N₀ := max 2 (Nat.ceil ((1 / C) ^ (1 / β)) + 1)
    refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 / C) ^ (1 / β) ≤ (n : ℝ) := by
      have : Nat.ceil ((1 / C) ^ (1 / β)) ≤ n :=
        le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have h2 : 1 / C ≤ (n : ℝ) ^ β := by
      calc 1 / C = ((1 / C) ^ (1 / β)) ^ β := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ β := Real.rpow_le_rpow (by positivity) h1 hβ.le
    rw [pow_zero]
    exact (div_le_iff₀ hC).mp h2 |>.trans_eq (mul_comm _ _)
  · let αe : ℝ := β / (2 * (k : ℝ))
    have hαe_pos : 0 < αe := by positivity
    let A : ℝ := (1 / αe) ^ k / C
    have hA_pos : 0 < A := by positivity
    let N₀ : ℕ := max 2 (Nat.ceil (A ^ (2 / β)) + 1)
    refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (n : ℝ) ≤ (1 / αe) * (n : ℝ) ^ αe := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos αe)
      rw [Real.log_rpow hn_pos] at h1
      rw [one_div_mul_eq_div, le_div_iff₀ hαe_pos]
      linarith
    have hpow1 : (Real.log (n : ℝ)) ^ k ≤ (1 / αe) ^ k * (n : ℝ) ^ (β / 2) := by
      calc (Real.log (n : ℝ)) ^ k
          ≤ ((1 / αe) * (n : ℝ) ^ αe) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
        _ = (1 / αe) ^ k * ((n : ℝ) ^ αe) ^ k := mul_pow _ _ _
        _ = (1 / αe) ^ k * (n : ℝ) ^ (β / 2) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ αe) k, ← Real.rpow_mul hn_pos.le]
            congr 2; dsimp only [αe]; field_simp
    have hA_le : A ≤ (n : ℝ) ^ (β / 2) := by
      have h1 : A ^ (2 / β) ≤ (n : ℝ) := by
        have : Nat.ceil (A ^ (2 / β)) ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      calc A = (A ^ (2 / β)) ^ (β / 2) := by
            rw [← Real.rpow_mul hA_pos.le]
            have : (2 / β) * (β / 2) = 1 := by field_simp
            rw [this, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (β / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    calc (Real.log (n : ℝ)) ^ k
        ≤ (1 / αe) ^ k * (n : ℝ) ^ (β / 2) := hpow1
      _ = C * A * (n : ℝ) ^ (β / 2) := by dsimp only [A]; field_simp
      _ ≤ C * (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le hC.le) (by positivity)
      _ = C * (n : ℝ) ^ β := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring

/-- **Lemma 3.4 (`lem:light-bucket-size`, `main.tex:728-730`)**:
For any `c_tab ≥ 1`, target exponent `γ > 0`, and positive parameter constants `c_p, C_B1 > 0`,
there exist constants `C_4 > 0` and `N₀ : ℕ` (independent of `n`, `α`, `A`, `w`) such that for all
`n ≥ N₀`, every finite alphabet `α`, every key array `A : Fin n → Fin c_tab → α`, and every bucket
count `B = 2^w` with `C_B1 * n / (log n)^2 ≤ B ≤ n`, taking `p_s = c_p / log n` and
`τ = 4 * (γ + 2) * log n` ensures that every packed light bucket has size at most `C_4 * (log n)^4`
with probability at least `1 - n^(-γ)`. -/
theorem light_bucket_size_whp {c_tab : ℕ} (hc_tab : 1 ≤ c_tab)
    {γ c_p C_B1 : ℝ} (hγ : 0 < γ) (hcp : 0 < c_p) (hCB1 : 0 < C_B1) :
    ∃ (C_4 : ℝ) (N₀ : ℕ), 0 < C_4 ∧ 3 ≤ N₀ ∧
      ∀ {n w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (A : Fin n → Fin c_tab → α) (p_s : I),
        N₀ ≤ n →
        (p_s : ℝ) = c_p / Real.log (n : ℝ) →
        C_B1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ ((2 ^ w : ℕ) : ℝ) →
        2 ^ w ≤ n →
        let τ : ℝ := 4 * (γ + 2) * Real.log (n : ℝ)
        ((sampleTabPMF n c_tab α w p_s).toOuterMeasure
          {p | ∃ b : Fin (2 ^ w),
            C_4 * (Real.log (n : ℝ)) ^ 4 < (lightBucketSize A τ p.1 p.2 b : ℝ)}).toReal ≤
          (n : ℝ) ^ (-γ) := by
  let γ_tab : ℝ := 2 * γ + 4
  have hγ_tab : 0 < γ_tab := by dsimp only [γ_tab]; linarith
  obtain ⟨K, hK, hDist⟩ := distinctKeysPerBucket_whp.{u} hc_tab hγ_tab
  let C_2 : ℝ := 2 / C_B1
  have hC2_pos : 0 < C_2 := by positivity
  let C_1 : ℝ := 8 * (γ + 2) / c_p
  have hC1_pos : 0 < C_1 := by positivity
  let C_4 : ℝ := C_1 * C_2
  have hC4_pos : 0 < C_4 := mul_pos hC1_pos hC2_pos
  -- Threshold `N₁` so `(log n)^2 ≤ C_B1 * n^(1/(2 c_tab))`
  obtain ⟨N₁, _, hN₁⟩ := log_pow_le_rpow_eventually 2
    (β := 1 / (2 * (c_tab : ℝ))) (by positivity) hCB1
  -- Threshold `N₂` so `(log n)^2 ≤ C_B1 * n^(1/2)` (giving `B ≥ n^(1/2)` and `B^(1 - γ_tab) ≤
  -- n^(-γ)/3`)
  obtain ⟨N₂, _, hN₂⟩ := log_pow_le_rpow_eventually 2 (β := 1 / 2) (by norm_num) hCB1
  -- Threshold `N₃` so `K * C_2 * log 2 * log n ≥ γ + 2` (giving `n * 2^(-K C_2 log^2 n) ≤
  -- n^(-γ)/3`)
  let N₃ : ℕ := max 3 (Nat.ceil (Real.exp ((γ + 2) / (K * C_2 * Real.log 2))) + 1)
  let N₀ : ℕ := max 3 (max N₁ (max N₂ N₃))
  refine ⟨C_4, N₀, hC4_pos, le_max_left _ _, ?_⟩
  intro n w α _ _ A p_s hn hp_eq hB_lo hB_hi τ
  have hn_ge3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hp_pos : 0 < (p_s : ℝ) := by rw [hp_eq]; positivity
  have hB_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hB_le_n : ((2 ^ w : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_hi
  -- Verify `|S_dist|^(1 - 1/(2 c_tab)) ≤ 2^w`
  let S_dist := Finset.univ.image A
  have hS_le_n : (S_dist.card : ℝ) ≤ (n : ℝ) := by
    have : S_dist.card ≤ n := Finset.card_image_le.trans (by simp)
    exact_mod_cast this
  have htab_cond : (S_dist.card : ℝ) ^ (1 - 1 / (2 * (c_tab : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) := by
    have hexp_nn : 0 ≤ 1 - 1 / (2 * (c_tab : ℝ)) := by
      have : (1 : ℝ) ≤ (c_tab : ℝ) := by exact_mod_cast hc_tab
      have : 1 / (2 * (c_tab : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hlog2 := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    calc (S_dist.card : ℝ) ^ (1 - 1 / (2 * (c_tab : ℝ)))
        ≤ (n : ℝ) ^ (1 - 1 / (2 * (c_tab : ℝ))) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hS_le_n hexp_nn
      _ = (n : ℝ) / (n : ℝ) ^ (1 / (2 * (c_tab : ℝ))) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
      _ ≤ C_B1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (sq_pos_of_pos hlog_pos)]
          nlinarith
      _ ≤ ((2 ^ w : ℕ) : ℝ) := hB_lo
  -- Verify `2 * |S_dist| / 2^w ≤ C_2 * (log n)^2`
  let t : ℝ := C_2 * (Real.log (n : ℝ)) ^ 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_ge : 2 * ((S_dist.card : ℝ) / ((2 ^ w : ℕ) : ℝ)) ≤ t := by
    have h1 : (S_dist.card : ℝ) / ((2 ^ w : ℕ) : ℝ) ≤
        (n : ℝ) / (C_B1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
      div_le_div₀ hn_pos.le hS_le_n (by positivity) hB_lo
    have h2 : (n : ℝ) / (C_B1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
        (1 / C_B1) * (Real.log (n : ℝ)) ^ 2 := by field_simp
    rw [h2] at h1
    calc 2 * ((S_dist.card : ℝ) / ((2 ^ w : ℕ) : ℝ))
        ≤ 2 * (1 / C_B1 * (Real.log (n : ℝ)) ^ 2) := by linarith
      _ = t := by dsimp only [t, C_2]; ring
  -- Decompose bad event on `sampleTabPMF` into sample bad event + tabulation bad event
  let BadSamp : Set (Fin n → Bool) :=
    {ω | ∃ x ∈ S_dist, (keySampleCount A x ω : ℝ) < τ ∧ 2 * τ / (p_s : ℝ) ≤ (keyMult A x : ℝ)}
  let BadTab : Set (SimpleTabSeed c_tab α w) :=
    {T | ∃ b : Fin (2 ^ w), t < (simpleTabLoad T S_dist b : ℝ)}
  have hM_eq : 2 * τ / (p_s : ℝ) = C_1 * (Real.log (n : ℝ)) ^ 2 := by
    dsimp only [τ, C_1]; rw [hp_eq]; field_simp; ring
  have hcover : {p : (Fin n → Bool) × SimpleTabSeed c_tab α w |
        ∃ b : Fin (2 ^ w), C_4 * (Real.log (n : ℝ)) ^ 4 < (lightBucketSize A τ p.1 p.2 b : ℝ)} ⊆
      {p | p.1 ∈ BadSamp} ∪ {p | p.2 ∈ BadTab} := by
    intro ⟨ω, T⟩ ⟨b, hb⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    rcases hnot with ⟨hnotS, hnotT⟩
    have hmult : ∀ x ∈ S_dist, (keySampleCount A x ω : ℝ) < τ →
        (keyMult A x : ℝ) ≤ C_1 * (Real.log (n : ℝ)) ^ 2 := by
      intro x hx hlt
      by_contra hbig
      exact hnotS ⟨x, hx, hlt, hM_eq.symm ▸ (not_le.mp hbig).le⟩
    have hload : (simpleTabLoad T S_dist b : ℝ) ≤ t := by
      by_contra hbig
      exact hnotT ⟨b, not_le.mp hbig⟩
    have hsz := lightBucketSize_le_distinct_mul A τ ω T b (by positivity) hmult
    have hprod : (simpleTabLoad T S_dist b : ℝ) * (C_1 * (Real.log (n : ℝ)) ^ 2) ≤
        C_4 * (Real.log (n : ℝ)) ^ 4 := by
      calc (simpleTabLoad T S_dist b : ℝ) * (C_1 * (Real.log (n : ℝ)) ^ 2)
          ≤ t * (C_1 * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hload (by positivity)
        _ = C_4 * (Real.log (n : ℝ)) ^ 4 := by dsimp only [t, C_4]; ring
    linarith
  have hprob_S : ((sampleTabPMF n c_tab α w p_s).toOuterMeasure {p | p.1 ∈ BadSamp}).toReal ≤
      (n : ℝ) * Real.exp (-τ / 4) := by
    have heq : (sampleTabPMF n c_tab α w p_s).toOuterMeasure {p | p.1 ∈ BadSamp} =
        (samplePMF n p_s).toOuterMeasure BadSamp := by
      rw [← sampleTabPMF_map_fst n c_tab α w p_s, PMF.toOuterMeasure_map_apply]
      rfl
    rw [heq]
    exact lightKeyMult_whp A hp_pos
  have hprob_T : ((sampleTabPMF n c_tab α w p_s).toOuterMeasure {p | p.2 ∈ BadTab}).toReal ≤
      ((2 ^ w : ℕ) : ℝ) * ((2 : ℝ) ^ (-K * t) + ((2 ^ w : ℕ) : ℝ) ^ (-γ_tab)) := by
    have heq : (sampleTabPMF n c_tab α w p_s).toOuterMeasure {p | p.2 ∈ BadTab} =
        (PMF.uniformOfFintype (SimpleTabSeed c_tab α w)).toOuterMeasure BadTab := by
      rw [← sampleTabPMF_map_snd n c_tab α w p_s, PMF.toOuterMeasure_map_apply]
      rfl
    rw [heq]
    have htab_eq : ((PMF.uniformOfFintype (SimpleTabSeed c_tab α w)).toOuterMeasure BadTab).toReal =
        tabProb BadTab := by
      classical
      rw [tabProb_eq_card_div (fun T => ∃ b : Fin (2 ^ w), t < (simpleTabLoad T S_dist b : ℝ)),
        PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_indicator_eq_sum_filter]
      simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
      congr 1
    rw [htab_eq]
    exact hDist S_dist htab_cond ht_pos ht_ge
  -- Bound the 3 error terms each by `(1/3) * n^(-γ)`
  have hterm1 : (n : ℝ) * Real.exp (-τ / 4) ≤ (1 / 3 : ℝ) * (n : ℝ) ^ (-γ) := by
    have hdiv : -τ / 4 = -(γ + 2) * Real.log (n : ℝ) := by dsimp only [τ]; ring
    rw [hdiv]
    calc (n : ℝ) * Real.exp (-(γ + 2) * Real.log (n : ℝ))
        = Real.exp (Real.log (n : ℝ) + -(γ + 2) * Real.log (n : ℝ)) := by
          rw [Real.exp_add, Real.exp_log hn_pos]
      _ = (n : ℝ) ^ (-(γ + 1)) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (-γ) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (1 / 3 : ℝ) * (n : ℝ) ^ (-γ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [one_div]; exact inv_anti₀ (by norm_num) hn_ge3_r
  have hterm2 : ((2 ^ w : ℕ) : ℝ) * (2 : ℝ) ^ (-K * t) ≤ (1 / 3 : ℝ) * (n : ℝ) ^ (-γ) := by
    have hN3_le : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hn
    have hlog_ge : (γ + 2) / (K * C_2 * Real.log 2) ≤ Real.log (n : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp_le : Real.exp ((γ + 2) / (K * C_2 * Real.log 2)) ≤ (n : ℝ) := by
        have : Nat.ceil (Real.exp ((γ + 2) / (K * C_2 * Real.log 2))) ≤ n :=
          le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN3_le)
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      calc (γ + 2) / (K * C_2 * Real.log 2)
          = Real.log (Real.exp ((γ + 2) / (K * C_2 * Real.log 2))) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul_ge : (γ + 2) ≤ K * C_2 * Real.log 2 * Real.log (n : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < K * C_2 * Real.log 2)).mp hlog_ge
      linarith
    have hexp_le2 : (2 : ℝ) ^ (-K * t) ≤ Real.exp (-(γ + 2) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have : Real.log 2 * (-K * t) =
        -(K * C_2 * Real.log 2 * Real.log (n : ℝ)) * Real.log (n : ℝ) := by
        dsimp only [t]; ring
      rw [this]
      nlinarith
    calc ((2 ^ w : ℕ) : ℝ) * (2 : ℝ) ^ (-K * t)
        ≤ (n : ℝ) * Real.exp (-(γ + 2) * Real.log (n : ℝ)) :=
          mul_le_mul hB_le_n hexp_le2 (by positivity) hn_pos.le
      _ ≤ (1 / 3 : ℝ) * (n : ℝ) ^ (-γ) := by
          have hdiv : -τ / 4 = -(γ + 2) * Real.log (n : ℝ) := by dsimp only [τ]; ring
          rwa [hdiv] at hterm1
  have hterm3 : ((2 ^ w : ℕ) : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-γ_tab) ≤
    (1 / 3 : ℝ) * (n : ℝ) ^ (-γ) := by
    have hlog2 := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hn)
    have hB_ge_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
      have h1 : (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ C_B1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (sq_pos_of_pos hlog_pos)]
        nlinarith
      have h2 : (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        norm_num
      exact (h2 ▸ h1).trans hB_lo
    have hcomb : ((2 ^ w : ℕ) : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-γ_tab) =
        ((2 ^ w : ℕ) : ℝ) ^ (1 - γ_tab) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((2 ^ w : ℕ) : ℝ)]
      rw [← Real.rpow_add hB_pos, sub_eq_add_neg]
    rw [hcomb]
    have hexp_neg : 1 - γ_tab ≤ 0 := by dsimp only [γ_tab]; linarith
    calc ((2 ^ w : ℕ) : ℝ) ^ (1 - γ_tab)
        ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 - γ_tab) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hB_ge_sqrt hexp_neg
      _ = (n : ℝ) ^ ((1 - γ_tab) / 2) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(γ + 1)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          dsimp only [γ_tab]; linarith
      _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (-γ) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (1 / 3 : ℝ) * (n : ℝ) ^ (-γ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [one_div]; exact inv_anti₀ (by norm_num) hn_ge3_r
  refine (pmf_toReal_mono _ hcover).trans ((pmf_toReal_union_le _ _ _).trans ?_)
  linarith

/-! ### Lemma 3.5: Local Semisorting Work & Depth (`lem:light-internal-work`, `main.tex:732-756`) -/

/-- `PMF ℕ` realization of `shiftedGeometricMeasure p` supported on `{1, 2, ...}`. -/
noncomputable def shiftedGeometricPMF (p : I) : PMF ℕ :=
  ⟨fun k => shiftedGeometricMeasure p {k}, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => ({k} : Set ℕ)) := fun i j hij =>
      Set.disjoint_singleton.mpr hij
    rw [← measure_iUnion hdisj (fun _ => MeasurableSet.singleton _)]
    have huniv : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by ext k; simp
    rw [huniv, measure_univ]⟩

/-- The measure associated to `shiftedGeometricPMF p` is `shiftedGeometricMeasure p`. -/
theorem toMeasure_shiftedGeometricPMF (p : I) :
    (shiftedGeometricPMF p).toMeasure = shiftedGeometricMeasure p := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [PMF.toMeasure_apply_singleton _ k (MeasurableSet.singleton k)]
  rfl

/-- **Single-bucket local semisort correctness (`main.tex:484-485, 622-625`)**:
sorting a bucket `C_b` of size `m_b ≥ 1` by a collision-free hash `g : U → Fin (m_b ^ K)` via
`parRadixSort` produces a semisorted permutation of `C_b` in `K * (8 * m_b + 1)` work and
`K * (2 * m_b + 1)` depth. -/
theorem localSemisort_bucket_correct {Record U : Type*} (key : Record → U) (K : ℕ)
    (C_b : List Record) (hm : 0 < C_b.length) (g : U → Fin (C_b.length ^ K))
    (hinj : Set.InjOn g {u | ∃ r ∈ C_b, key r = u}) :
    let res := parRadixSort C_b.length K hm (fun r => g (key r)) C_b
    res.val.Perm C_b ∧ IsSemisorted key res.val ∧
      res.cost.work = K * (8 * C_b.length + 1) ∧
      res.cost.depth = K * (2 * C_b.length + 1) := by
  intro res
  have hperm : res.val.Perm C_b := parRadixSort_perm C_b.length K hm _ C_b
  have hsorted : res.val.Pairwise (fun x y => g (key x) ≤ g (key y)) :=
    parRadixSort_sorted C_b.length K hm _ C_b
  have hinj' : Set.InjOn g {u | ∃ r ∈ res.val, key r = u} := by
    have heq : {u | ∃ r ∈ res.val, key r = u} = {u | ∃ r ∈ C_b, key r = u} := by
      ext u; exact exists_congr fun r => and_congr_left fun _ => hperm.mem_iff
    rwa [heq]
  refine ⟨hperm, isSemisorted_of_injOn_hash_sorted key g hinj' hsorted, ?_, ?_⟩
  · rw [parRadixSort_work]; ring
  · rw [parRadixSort_depth]; ring

/-- **Lemma 3.5 (`lem:light-internal-work`, core Bernstein tail, `main.tex:747-751`)**:
for independent per-bucket rehash counts `X_b ~ Ge(p_b)` with `p_b ≥ 1/2` (from 2-universal
hashing into `[m_b^K]` with `K ≥ 3`), bucket sizes `m : Fin B → ℕ` summing to `L_size ≥ 1` with
`∀ b, (m b : ℝ) ≤ M_max`,
`Pr[∑_b m_b X_b ≥ 3 L_size] ≤ exp(-L_size / (16 M_max))`. -/
theorem light_internal_work_tail {B : ℕ} (hB : 0 < B) (m : Fin B → ℕ)
    (p_b : Fin B → I) (hp_half : ∀ b, (1 / 2 : ℝ) ≤ (p_b b : ℝ))
    {M_max : ℝ} (hM_pos : 0 < M_max) (hm_le : ∀ b, (m b : ℝ) ≤ M_max)
    (hL_pos : 0 < ∑ b : Fin B, m b) :
    let P := RandParAlg.piFin (fun b : Fin B => shiftedGeometricPMF (p_b b))
    let L_size : ℝ := ((∑ b : Fin B, m b : ℕ) : ℝ)
    (P.toOuterMeasure {X | 3 * L_size ≤ ∑ b : Fin B, (m b : ℝ) * (X b : ℝ)}).toReal ≤
      Real.exp (-L_size / (16 * M_max)) := by
  intro P L_size
  have hL_pos_r : 0 < L_size := Nat.cast_pos.mpr hL_pos
  have hm_pos_ex : ∃ b : Fin B, 0 < (m b : ℝ) := by
    by_contra hall
    push Not at hall
    have h0 : ∑ b : Fin B, m b = 0 :=
      Finset.sum_eq_zero fun b _ => Nat.eq_zero_of_le_zero (by exact_mod_cast hall b)
    omega
  have hmeas_eq : (P.toOuterMeasure {X | 3 * L_size ≤ ∑ b : Fin B, (m b : ℝ) * (X b : ℝ)}).toReal =
      (Measure.pi (fun b : Fin B => shiftedGeometricMeasure (p_b b))).real
        {X | 2 * (∑ b : Fin B, (m b : ℝ)) + L_size ≤ ∑ b : Fin B, (m b : ℝ) * (X b : ℝ)} := by
    have hsum_eq : (∑ b : Fin B, (m b : ℝ)) = L_size := by dsimp only [L_size]; push_cast; rfl
    have hev : {X : Fin B → ℕ | 3 * L_size ≤ ∑ b : Fin B, (m b : ℝ) * (X b : ℝ)} =
        {X | 2 * (∑ b : Fin B, (m b : ℝ)) + L_size ≤ ∑ b : Fin B, (m b : ℝ) * (X b : ℝ)} := by
      ext X; rw [hsum_eq]; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hev, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
      toMeasure_piFin_nat]
    simp_rw [toMeasure_shiftedGeometricPMF]
    rfl
  rw [hmeas_eq]
  let μ_pi := Measure.pi (fun b : Fin B => shiftedGeometricMeasure (p_b b))
  have hdom : ∀ (b : Fin B) (k : ℕ), μ_pi.real {X | k + 1 ≤ X b} ≤ (1 / 2 : ℝ) ^ k := by
    intro b k
    have hproj : μ_pi {X | k + 1 ≤ X b} = shiftedGeometricMeasure (p_b b) {j : ℕ | k + 1 ≤ j} := by
      have heval : {X : Fin B → ℕ | k + 1 ≤ X b} =
          (Function.eval b) ⁻¹' {j : ℕ | k + 1 ≤ j} := rfl
      rw [heval, ← Measure.map_apply (measurable_pi_apply b) MeasurableSet.of_discrete,
        (MeasureTheory.measurePreserving_eval
          (fun b' => shiftedGeometricMeasure (p_b b')) b).map_eq]
    rw [Measure.real, hproj]
    have htail := shiftedGeometricMeasure_tail_eq (p := p_b b) (by linarith [hp_half b]) k
    rw [Measure.real] at htail
    rw [htail]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (p_b b).2.2) (by linarith [hp_half b]) k
  have hsub := weighted_subgeom_tail (P := μ_pi) hB (X := fun b (X : Fin B → ℕ) => X b)
    (fun b => measurable_pi_apply b)
    (ProbabilityTheory.iIndepFun_pi fun _ => aemeasurable_id)
    hdom (w := fun b => (m b : ℝ)) (fun b => Nat.cast_nonneg _) hm_pos_ex hL_pos_r.le
  refine hsub.trans (Real.exp_le_exp.mpr ?_)
  set W₂ := ∑ b : Fin B, (m b : ℝ) ^ 2
  set W_inf := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hB)) (fun b : Fin B => (m b : ℝ))
  have hWinf_le : W_inf ≤ M_max := Finset.sup'_le _ _ fun b _ => hm_le b
  have hWinf_pos : 0 < W_inf := by
    obtain ⟨b₀, hb₀⟩ := hm_pos_ex
    exact lt_of_lt_of_le hb₀ (Finset.le_sup' (fun b : Fin B => (m b : ℝ)) (Finset.mem_univ b₀))
  have hW2_le : W₂ ≤ M_max * L_size := by
    have hsum_eq : ∑ b : Fin B, (m b : ℝ) = L_size := by dsimp only [L_size]; push_cast; rfl
    calc W₂ = ∑ b : Fin B, (m b : ℝ) * (m b : ℝ) := by simp [W₂, sq]
      _ ≤ ∑ b : Fin B, M_max * (m b : ℝ) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hm_le b) (Nat.cast_nonneg _)
      _ = M_max * ∑ b : Fin B, (m b : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = M_max * L_size := by rw [hsum_eq]
  have hW2_pos : 0 < W₂ := by
    obtain ⟨b₀, hb₀⟩ := hm_pos_ex
    exact lt_of_lt_of_le (sq_pos_of_pos hb₀)
      (Finset.single_le_sum (fun b _ => sq_nonneg (m b : ℝ)) (Finset.mem_univ b₀))
  have hmin1 : L_size / (16 * M_max) ≤ L_size ^ 2 / (16 * W₂) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmin2 : L_size / (16 * M_max) ≤ L_size / (8 * W_inf) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hle_min : L_size / (16 * M_max) ≤ min (L_size ^ 2 / (16 * W₂)) (L_size / (8 * W_inf)) :=
    le_min hmin1 hmin2
  rw [neg_div]
  linarith

/-- **Lemma 3.5 (`lem:light-internal-work`, super-polynomial `1 - n^(-ω(1))` decay,
`main.tex:752-756`)**:
when `|L| ≥ n / log n` and `max_b m_b ≤ C_4 (log n)^4`, the failure probability
`exp(-|L| / (16 C_4 (log n)^4))` beats `n^(-d)` for *every* exponent `d > 0` once `n` is
sufficiently large. -/
theorem light_internal_work_superpoly {C_4 d : ℝ} (hC4 : 0 < C_4) (hd : 0 < d) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n B : ℕ}, 0 < B → ∀ (m : Fin B → ℕ) (p_b : Fin B → I),
        N₀ ≤ n →
        (∀ b, (1 / 2 : ℝ) ≤ (p_b b : ℝ)) →
        (∀ b, (m b : ℝ) ≤ C_4 * (Real.log (n : ℝ)) ^ 4) →
        (n : ℝ) / Real.log (n : ℝ) ≤ ((∑ b : Fin B, m b : ℕ) : ℝ) →
        let P := RandParAlg.piFin (fun b : Fin B => shiftedGeometricPMF (p_b b))
        let L_size : ℝ := ((∑ b : Fin B, m b : ℕ) : ℝ)
        (P.toOuterMeasure {X | 3 * L_size ≤ ∑ b : Fin B, (m b : ℝ) * (X b : ℝ)}).toReal ≤
          (n : ℝ) ^ (-d) := by
  obtain ⟨N₀, hN0, hlog6⟩ := log_pow_le_rpow_eventually 6 (β := 1) zero_lt_one
    (C := 1 / (16 * C_4 * d)) (by positivity)
  refine ⟨N₀, hN0, ?_⟩
  intro n B hB m p_b hn hp_half hm_le hL_ge P L_size
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hN0 hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hL_pos_r : 0 < L_size := lt_of_lt_of_le (div_pos hn_pos hlog_pos) hL_ge
  have hL_pos : 0 < ∑ b : Fin B, m b := by
    dsimp only [L_size] at hL_pos_r
    exact_mod_cast hL_pos_r
  have htail := light_internal_work_tail hB m p_b hp_half
    (M_max := C_4 * (Real.log (n : ℝ)) ^ 4) (by positivity) hm_le hL_pos
  refine htail.trans ?_
  rw [Real.rpow_def_of_pos hn_pos]
  refine Real.exp_le_exp.mpr ?_
  have hbound : (Real.log (n : ℝ)) ^ 6 ≤ (1 / (16 * C_4 * d)) * (n : ℝ) := by
    simpa [Real.rpow_one] using hlog6 n hn
  have h1 : d * Real.log (n : ℝ) ≤ (n : ℝ) / (16 * C_4 * (Real.log (n : ℝ)) ^ 5) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : d * Real.log (n : ℝ) * (16 * C_4 * (Real.log (n : ℝ)) ^ 5) =
        (16 * C_4 * d) * (Real.log (n : ℝ)) ^ 6 := by ring
    rw [hmul]
    have := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 16 * C_4 * d)
    have hcancel : (16 * C_4 * d) * ((1 / (16 * C_4 * d)) * (n : ℝ)) = (n : ℝ) := by field_simp
    linarith
  have h2 : (n : ℝ) / (16 * C_4 * (Real.log (n : ℝ)) ^ 5) ≤
      L_size / (16 * (C_4 * (Real.log (n : ℝ)) ^ 4)) := by
    have : (n : ℝ) / (16 * C_4 * (Real.log (n : ℝ)) ^ 5) =
        ((n : ℝ) / Real.log (n : ℝ)) / (16 * (C_4 * (Real.log (n : ℝ)) ^ 4)) := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hL_ge (by positivity)
  rw [neg_div]
  linarith

/-- **Maximum rehash attempts across all `B` buckets (`main.tex:810-816`)**:
`Pr[∃ b, X_b ≥ R + 1] ≤ B * (1/2)^R`. With `R = ⌈(γ + 1) log n / log 2⌉₊ = O(log n)` and `B ≤ n`,
every bucket finishes in `O(log n)` attempts with probability at least `1 - n^(-γ)`. -/
theorem light_max_attempts_tail {B : ℕ} (p_b : Fin B → I)
    (hp_half : ∀ b, (1 / 2 : ℝ) ≤ (p_b b : ℝ)) (R : ℕ) :
    let P := RandParAlg.piFin (fun b : Fin B => shiftedGeometricPMF (p_b b))
    (P.toOuterMeasure {X | ∃ b : Fin B, R + 1 ≤ X b}).toReal ≤
      (B : ℝ) * (1 / 2 : ℝ) ^ R := by
  intro P
  have hcover : {X : Fin B → ℕ | ∃ b : Fin B, R + 1 ≤ X b} ⊆
      ⋃ b ∈ (Finset.univ : Finset (Fin B)), {X | R + 1 ≤ X b} := by
    intro X ⟨b, hb⟩
    exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_univ b, hb⟩
  refine (pmf_toReal_mono P hcover).trans ((pmf_toReal_biUnion_le P Finset.univ _).trans ?_)
  have heach : ∀ b : Fin B, (P.toOuterMeasure {X | R + 1 ≤ X b}).toReal ≤ (1 / 2 : ℝ) ^ R := by
    intro b
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
      toMeasure_piFin_nat]
    simp_rw [toMeasure_shiftedGeometricPMF]
    have hproj : Measure.pi (fun b' : Fin B => shiftedGeometricMeasure (p_b b'))
        {X | R + 1 ≤ X b} = shiftedGeometricMeasure (p_b b) {j : ℕ | R + 1 ≤ j} := by
      have heval : {X : Fin B → ℕ | R + 1 ≤ X b} =
          (Function.eval b) ⁻¹' {j : ℕ | R + 1 ≤ j} := rfl
      rw [heval, ← Measure.map_apply (measurable_pi_apply b) MeasurableSet.of_discrete,
        (MeasureTheory.measurePreserving_eval
          (fun b' => shiftedGeometricMeasure (p_b b')) b).map_eq]
    rw [hproj]
    have htail := shiftedGeometricMeasure_tail_eq (p := p_b b) (by linarith [hp_half b]) R
    rw [Measure.real] at htail
    rw [htail]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (p_b b).2.2) (by linarith [hp_half b]) R
  calc ∑ b : Fin B, (P.toOuterMeasure {X | R + 1 ≤ X b}).toReal
      ≤ ∑ _b : Fin B, (1 / 2 : ℝ) ^ R := Finset.sum_le_sum fun b _ => heach b
    _ = (B : ℝ) * (1 / 2 : ℝ) ^ R := by simp

/-! ### Lemma 3.6: Restart Probabilities (`lem:restart-probs`, `main.tex:763-770`) -/

/-- Set of array indices belonging to heavy records (`σ_{A i} ≥ τ`). -/
@[expose]
noncomputable def heavyIndices {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (τ : ℝ) (ω : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => τ ≤ (keySampleCount A (A i) ω : ℝ)

/-- Filtered-set characterization of `heavyIndices`. -/
theorem heavyIndices_eq_filter {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (τ : ℝ) (ω : Fin n → Bool) :
    heavyIndices A τ ω = Finset.univ.filter fun i : Fin n => τ ≤ (keySampleCount A (A i) ω : ℝ) :=
  rfl

/-- Cardinality bound `(heavyIndices A τ ω).card ≤ n`. -/
theorem card_heavyIndices_le {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (τ : ℝ) (ω : Fin n → Bool) : (heavyIndices A τ ω).card ≤ n := by
  simpa [heavyIndices] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i => τ ≤ (keySampleCount A (A i) ω : ℝ))

/-- Set of array indices belonging to light records (`σ_{A i} < τ`). -/
@[expose]
noncomputable def lightIndices {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (τ : ℝ) (ω : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => (keySampleCount A (A i) ω : ℝ) < τ

/-- Filtered-set characterization of `lightIndices`. -/
theorem lightIndices_eq_filter {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (τ : ℝ) (ω : Fin n → Bool) :
    lightIndices A τ ω = Finset.univ.filter fun i : Fin n => (keySampleCount A (A i) ω : ℝ) < τ :=
  rfl

/-- Cardinality bound `(lightIndices A τ ω).card ≤ n`. -/
theorem card_lightIndices_le {n : ℕ} {U : Type*} [DecidableEq U] (A : Fin n → U)
    (τ : ℝ) (ω : Fin n → Bool) : (lightIndices A τ ω).card ≤ n := by
  simpa [lightIndices] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i => (keySampleCount A (A i) ω : ℝ) < τ)

/-- Concrete `PlacementInstance` for heavy records when `ω ∉ underAllocEvent` and `α ≥ 2`
(`main.tex:597-601, 765`). -/
noncomputable def heavyPlacementInstance {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) {p_s c α τ : ℝ} (hα : 2 ≤ α)
    {ω : Fin n → Bool} (hnot : ω ∉ underAllocEvent A bucket p_s c) :
    PlacementInstance (heavyIndices A τ ω).card (heavyKeys A τ ω).card where
  keys j :=
    let idx := ((heavyIndices A τ ω).equivFin.symm j).1
    have hidx : idx ∈ heavyIndices A τ ω := ((heavyIndices A τ ω).equivFin.symm j).2
    have hkey : A idx ∈ heavyKeys A τ ω := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hidx).2⟩
    (heavyKeys A τ ω).equivFin ⟨A idx, hkey⟩
  cap m :=
    let x := ((heavyKeys A τ ω).equivFin.symm m).1
    Nat.ceil (α * allocFun n p_s c (keySampleCount A x ω : ℝ))
  α := α
  hα := hα
  hcap m := by
    let x := ((heavyKeys A τ ω).equivFin.symm m).1
    have hxA : x ∈ Finset.univ.image A := (Finset.mem_filter.mp
      ((heavyKeys A τ ω).equivFin.symm m).2).1
    have hle_f : (keyMult A x : ℝ) ≤ allocFun n p_s c (keySampleCount A x ω : ℝ) := by
      by_contra hlt
      exact hnot (Or.inl ⟨x, hxA, not_le.mp hlt⟩)
    have hcard_le : (Finset.univ.filter fun j : Fin (heavyIndices A τ ω).card =>
        ((heavyKeys A τ ω).equivFin ⟨A ((heavyIndices A τ ω).equivFin.symm j).1,
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp ((heavyIndices A τ ω).equivFin.symm j).2).2⟩⟩) = m).card ≤
        keyMult A x := by
      let emb : Fin (heavyIndices A τ ω).card → Fin n := fun j =>
        ((heavyIndices A τ ω).equivFin.symm j).1
      have hemb_inj : Function.Injective emb := fun j₁ j₂ h =>
        (heavyIndices A τ ω).equivFin.symm.injective (Subtype.ext h)
      have hsub : (Finset.univ.filter fun j : Fin (heavyIndices A τ ω).card =>
          ((heavyKeys A τ ω).equivFin ⟨A (emb j),
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp ((heavyIndices A τ ω).equivFin.symm j).2).2⟩⟩) =
          m).image emb ⊆ keyIndices A x := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        have hjm := (Finset.mem_filter.mp hj).2
        have heq_sub : (⟨A (emb j), _⟩ : {u // u ∈ heavyKeys A τ ω}) =
            (heavyKeys A τ ω).equivFin.symm m :=
          (heavyKeys A τ ω).equivFin.injective (by simpa using hjm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val heq_sub⟩
      calc _ = ((Finset.univ.filter _).image emb).card :=
            (Finset.card_image_of_injective _ hemb_inj).symm
        _ ≤ (keyIndices A x).card := Finset.card_le_card hsub
    have hcard_r : ((Finset.univ.filter fun j : Fin (heavyIndices A τ ω).card =>
        ((heavyKeys A τ ω).equivFin ⟨A ((heavyIndices A τ ω).equivFin.symm j).1,
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp ((heavyIndices A τ ω).equivFin.symm j).2).2⟩⟩) = m).card : ℝ) ≤
        (keyMult A x : ℝ) := by
      exact_mod_cast hcard_le
    calc α * ((Finset.univ.filter fun j : Fin (heavyIndices A τ ω).card =>
          ((heavyKeys A τ ω).equivFin ⟨A ((heavyIndices A τ ω).equivFin.symm j).1,
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp ((heavyIndices A τ ω).equivFin.symm j).2).2⟩⟩) = m).card : ℝ)
        ≤ α * (keyMult A x : ℝ) := mul_le_mul_of_nonneg_left hcard_r (by linarith)
      _ ≤ α * allocFun n p_s c (keySampleCount A x ω : ℝ) :=
          mul_le_mul_of_nonneg_left hle_f (by linarith)
      _ ≤ (Nat.ceil (α * allocFun n p_s c (keySampleCount A x ω : ℝ)) : ℝ) := Nat.le_ceil _

/-- Concrete `PlacementInstance` for light records when `ω ∉ underAllocEvent` and `α ≥ 2`
(`main.tex:611-615, 765`). -/
noncomputable def lightPlacementInstance {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) {p_s c α τ : ℝ} (hα : 2 ≤ α)
    {ω : Fin n → Bool} (hnot : ω ∉ underAllocEvent A bucket p_s c) :
    PlacementInstance (lightIndices A τ ω).card B where
  keys j := bucket (A ((lightIndices A τ ω).equivFin.symm j).1)
  cap b := Nat.ceil (α * allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ))
  α := α
  hα := hα
  hcap b := by
    have hle_f : (bucketMult A bucket b : ℝ) ≤
        allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) := by
      by_contra hlt
      exact hnot (Or.inr ⟨b, not_le.mp hlt⟩)
    let emb : Fin (lightIndices A τ ω).card → Fin n := fun j =>
      ((lightIndices A τ ω).equivFin.symm j).1
    have hemb_inj : Function.Injective emb := fun j₁ j₂ h =>
      (lightIndices A τ ω).equivFin.symm.injective (Subtype.ext h)
    have hsub : (Finset.univ.filter fun j : Fin (lightIndices A τ ω).card =>
        bucket (A (emb j)) = b).image emb ⊆ bucketIndices A bucket b := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have hcard_le : (Finset.univ.filter fun j : Fin (lightIndices A τ ω).card =>
        bucket (A (emb j)) = b).card ≤ bucketMult A bucket b := by
      calc _ = ((Finset.univ.filter _).image emb).card :=
            (Finset.card_image_of_injective _ hemb_inj).symm
        _ ≤ (bucketIndices A bucket b).card := Finset.card_le_card hsub
    have hcard_r : ((Finset.univ.filter fun j : Fin (lightIndices A τ ω).card =>
        bucket (A (emb j)) = b).card : ℝ) ≤ (bucketMult A bucket b : ℝ) := by
      exact_mod_cast hcard_le
    calc α * ((Finset.univ.filter fun j : Fin (lightIndices A τ ω).card =>
          bucket (A (emb j)) = b).card : ℝ)
        ≤ α * (bucketMult A bucket b : ℝ) := mul_le_mul_of_nonneg_left hcard_r (by linarith)
      _ ≤ α * allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ) :=
          mul_le_mul_of_nonneg_left hle_f (by linarith)
      _ ≤ (Nat.ceil (α * allocFun n p_s c (bucketSampleCount A bucket b ω : ℝ)) : ℝ) :=
          Nat.le_ceil _

/-- Restart indicator PMF for heavy placement (`E_H`, `main.tex:600-601, 765-770`): returns `true`
if under-allocation occurred or heavy placement has an unplaced record after `T` rounds. -/
noncomputable def heavyRestartPMF {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) (p_s : I) (c α τ : ℝ) (hα : 2 ≤ α) (d T : ℕ) :
    PMF Bool :=
  (samplePMF n p_s).bind fun ω =>
    @dite _ (ω ∈ underAllocEvent A bucket p_s c) (Classical.propDecidable _)
      (fun _ => PMF.pure true)
      (fun h =>
        (placementProcess (heavyPlacementInstance (τ := τ) A bucket hα h) d T).map fun tr =>
          decide (∃ j, placementFinalState tr j = none))

/-- Restart indicator PMF for light placement (`E_L`, `main.tex:614-615, 765-770`): returns `true`
if under-allocation occurred or light placement has an unplaced record after `T` rounds. -/
noncomputable def lightRestartPMF {n B : ℕ} {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) (p_s : I) (c α τ : ℝ) (hα : 2 ≤ α) (d T : ℕ) :
    PMF Bool :=
  (samplePMF n p_s).bind fun ω =>
    @dite _ (ω ∈ underAllocEvent A bucket p_s c) (Classical.propDecidable _)
      (fun _ => PMF.pure true)
      (fun h =>
        (placementProcess (lightPlacementInstance (τ := τ) A bucket hα h) d T).map fun tr =>
          decide (∃ j, placementFinalState tr j = none))

/-- **Lemma 3.6 (`lem:restart-probs`, `main.tex:767-770`)**:
with `d = max 1 ⌈(c_pl + 1) log n⌉₊ = Θ(log n)` and `T = 16 * d = O(log n)` placement rounds,
both heavy and light restart probabilities are at most `((n + B) * n^(-c)) + n^(-c_pl)`. -/
theorem restart_probs_whp {n B : ℕ} (hn : 2 ≤ n) {U : Type*} [DecidableEq U]
    (A : Fin n → U) (bucket : U → Fin B) {p_s : I} (hp : 0 < (p_s : ℝ))
    {c α τ : ℝ} (hc : 0 ≤ c) (hα : 2 ≤ α) (c_pl : ℝ) :
    let d := max 1 (Nat.ceil ((c_pl + 1) * Real.log (n : ℝ)))
    let T := 16 * d
    ((heavyRestartPMF A bucket p_s c α τ hα d T).toOuterMeasure {true}).toReal ≤
      ((n : ℝ) + (B : ℝ)) * (n : ℝ) ^ (-c) + (n : ℝ) ^ (-c_pl) ∧
    ((lightRestartPMF A bucket p_s c α τ hα d T).toOuterMeasure {true}).toReal ≤
      ((n : ℝ) + (B : ℝ)) * (n : ℝ) ^ (-c) + (n : ℝ) ^ (-c_pl) := by
  intro d T
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu := no_under_alloc (by omega : 1 ≤ n) A bucket hp hc
  constructor
  · unfold heavyRestartPMF
    have hbind := pmf_toReal_bind_le_of_bad (samplePMF n p_s)
      (fun ω => @dite _ (ω ∈ underAllocEvent A bucket p_s c) (Classical.propDecidable _)
        (fun _ => PMF.pure true)
        (fun h =>
          (placementProcess (heavyPlacementInstance (τ := τ) A bucket hα h) d T).map fun tr =>
            decide (∃ j, placementFinalState tr j = none)))
      {true} (underAllocEvent A bucket p_s c) (Real.rpow_pos_of_pos hn_pos (-c_pl)).le
      fun ω hnot => by
        simp only [dite_eq_right hnot, PMF.toOuterMeasure_map_apply]
        have hcard : (heavyIndices A τ ω).card ≤ n := card_heavyIndices_le A τ ω
        have hpl := (placement_all_blocks_whp hn hcard
          (heavyPlacementInstance (τ := τ) A bucket hα hnot) c_pl).1
        have hpre : (fun tr : Fin T → PlacementState (heavyIndices A τ ω).card =>
            decide (∃ j, placementFinalState tr j = none)) ⁻¹' {true} =
            {tr | ∃ j, placementFinalState tr j = none} := by
          ext tr; simp
        rw [hpre]
        exact hpl
    exact hbind.trans (add_le_add hu le_rfl)
  · unfold lightRestartPMF
    have hbind := pmf_toReal_bind_le_of_bad (samplePMF n p_s)
      (fun ω => @dite _ (ω ∈ underAllocEvent A bucket p_s c) (Classical.propDecidable _)
        (fun _ => PMF.pure true)
        (fun h =>
          (placementProcess (lightPlacementInstance (τ := τ) A bucket hα h) d T).map fun tr =>
            decide (∃ j, placementFinalState tr j = none)))
      {true} (underAllocEvent A bucket p_s c) (Real.rpow_pos_of_pos hn_pos (-c_pl)).le
      fun ω hnot => by
        simp only [dite_eq_right hnot, PMF.toOuterMeasure_map_apply]
        have hcard : (lightIndices A τ ω).card ≤ n := card_lightIndices_le A τ ω
        have hpl := (placement_all_blocks_whp hn hcard
          (lightPlacementInstance (τ := τ) A bucket hα hnot) c_pl).1
        have hpre : (fun tr : Fin T → PlacementState (lightIndices A τ ω).card =>
            decide (∃ j, placementFinalState tr j = none)) ⁻¹' {true} =
            {tr | ∃ j, placementFinalState tr j = none} := by
          ext tr; simp
        rw [hpre]
        exact hpl
    exact hbind.trans (add_le_add hu le_rfl)

end Papers.arxiv_2603_00898
