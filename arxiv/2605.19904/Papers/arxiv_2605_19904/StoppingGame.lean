module
/- Source paper attribution (adapted work):
   Adapted from Jia Huang (https://arxiv.org/abs/2605.19904); copyright (c) 2026 the author(s),
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2605_19904/README.md. -/
public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.GeneratingFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
/-!
# Stopping-Game Probability Space, Stopping Times, and Word-Splitting Bijections
Shared probability-space and word-combinatorial foundation for coin-flip and die-roll stopping
games (`CoinMoment`, `arXiv:2605.19904`). Defines `iidMeasure`, `coinMeasure`, `dieMeasure`, word
weights/probabilities (`wordWeight`, `wordProb`), avoidance (`WordAvoids`, `avoidingOfLength`),
first-occurrence words (`WordFirstEnds`, `firstEndsOfLength`), overlaps (`IsOverlap`,
`wordOverlaps`), and the stopping time `wordWaitTime`, and proves cylinder laws, prefix-shift
splitting, exponential integrability, PGF/moment series, prefix-renewal integral identities, and
word-splitting bijections.
## Main declarations
- **Measures & weights**: `iidMeasure`, `coinMeasure`, `dieMeasure`, `wordWeight`, `wordProb`,
  `wordProb_pos_iff`, `sum_wordsOfLength_wordProb`.
- **Cylinders & splitting**: `measurableSet_infSlice`, `measurableSet_infPrefix`,
  `iidMeasure_infSlice_eq`, `iidMeasure_infPrefix_eq`, `iidMeasure_map_prefix_shift`,
  `iidMeasure_map_shift`.
- **Stopping time & moments**: `WordAvoids`, `WordFirstEnds`, `IsOverlap`, `wordOverlaps`,
  `avoidingOfLength`, `firstEndsOfLength`, `HasWordAt`, `wordWaitTime`, `ae_exists_hasWordAt`,
  `exists_pos_integrable_exp_mul_wordWaitTime`, `zero_mem_interior_integrableExpSet_wordWaitTime`,
  `integrable_pow_wordWaitTime`, `hasSum_pgf_wordWaitTime`, `exists_gt_one_hasSum_pgf_wordWaitTime`,
  `hasSum_moment_wordWaitTime`, `wordWaitTime_eq_add_of_prefix_renewal`,
  `setIntegral_comp_wordWaitTime_of_prefix_renewal`,
  `setIntegral_pow_wordWaitTime_of_prefix_renewal`,
  `setIntegral_pow_wordWaitTime_of_wordFirstEnds`, `setIntegral_pow_wordWaitTime_prefix_self`.
- **Word-splitting bijections**: `firstEndsSumAvoidingEquiv`, `sum_firstEnds_add_sum_avoiding`,
  `card_firstEnds_add_card_avoiding`, `avoidingWordEquivFirstEnds`,
  `sum_avoidingOfLength_eq_sum_firstEndsOfLength`.

## Source correspondence

Supports Sections 3 and 4 of `arXiv:2605.19904` (`CoinMoment.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace CoinMoment

section Measures

/-- The infinite i.i.d. product measure on `ℕ → α` induced by a single-step measure `μ₀`. -/
noncomputable def iidMeasure {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ₀)

/-- Definitional unfolding of `iidMeasure` as `Measure.infinitePi`. -/
theorem iidMeasure_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) :
    iidMeasure μ₀ = Measure.infinitePi (fun _ : ℕ ↦ μ₀) := rfl

instance instIsProbabilityMeasureIidMeasure {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (iidMeasure μ₀) :=
  iidMeasure_def μ₀ ▸ inferInstance

/-- The Bernoulli coin-flip measure on `Bool` assigning probability `p` to `true` (heads) and
`1 - p` to `false` (tails). -/
noncomputable def coinMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

/-- Definitional unfolding of `coinMeasure` as `ProbabilityTheory.bernoulliMeasure`. -/
theorem coinMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    coinMeasure p hp0 hp1 = ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩ := rfl

instance instIsProbabilityMeasureCoinMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (coinMeasure p hp0 hp1) :=
  coinMeasure_def p hp0 hp1 ▸ inferInstance

/-- Under `coinMeasure p`, heads (`true`) has probability `p`. -/
@[simp] theorem coinMeasure_real_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinMeasure p hp0 hp1).real {true} = p := by
  rw [coinMeasure_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p, hp0, hp1⟩
    (measurableSet_singleton true) (Set.mem_singleton true) (by decide)

/-- Under `coinMeasure p`, tails (`false`) has probability `1 - p`. -/
@[simp] theorem coinMeasure_real_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinMeasure p hp0 hp1).real {false} = 1 - p := by
  rw [coinMeasure_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ⟨p, hp0, hp1⟩
    (measurableSet_singleton false) (by decide) (Set.mem_singleton false)

/-- The finite die-roll measure on `Fin m` with face probabilities `p : Fin m → ℝ`. -/
noncomputable def dieMeasure {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : Measure (Fin m) :=
  (PMF.ofFintype (fun i : Fin m ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one])).toMeasure

/-- Characterization of `dieMeasure` as a finite weighted sum of Dirac measures. -/
theorem dieMeasure_def {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    dieMeasure p hp0 hp1 = ∑ i, ENNReal.ofReal (p i) • Measure.dirac i := by
  ext s hs
  rw [dieMeasure, PMF.toMeasure_ofFintype_apply _ s hs, tsum_fintype]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi, Measure.dirac_apply' _ hs]

instance instIsProbabilityMeasureDieMeasure {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : IsProbabilityMeasure (dieMeasure p hp0 hp1) := by
  rw [dieMeasure]; infer_instance

/-- Under `dieMeasure p`, face `i` has probability `p i`. -/
@[simp] theorem dieMeasure_real_singleton {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (i : Fin m) : (dieMeasure p hp0 hp1).real {i} = p i := by
  rw [dieMeasure, measureReal_def, PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i)]
  simp [ENNReal.toReal_ofReal (hp0 i)]

end Measures

section WordWeights

/-- Multiplicative weight of a finite word `u` under letter weights `w : α → ℝ`. -/
noncomputable def wordWeight {α : Type*} (w : α → ℝ) (u : List α) : ℝ := (u.map w).prod

/-- Definitional unfolding of `wordWeight`. -/
theorem wordWeight_def {α : Type*} (w : α → ℝ) (u : List α) :
    wordWeight w u = (u.map w).prod := rfl

@[simp] theorem wordWeight_nil {α : Type*} (w : α → ℝ) : wordWeight w [] = 1 := by
  simp [wordWeight_def]

@[simp] theorem wordWeight_cons {α : Type*} (w : α → ℝ) (a : α) (u : List α) :
    wordWeight w (a :: u) = w a * wordWeight w u := by simp [wordWeight_def]

@[simp] theorem wordWeight_append {α : Type*} (w : α → ℝ) (u v : List α) :
    wordWeight w (u ++ v) = wordWeight w u * wordWeight w v := by
  simp [wordWeight_def, List.map_append, List.prod_append]

@[simp] theorem wordWeight_reverse {α : Type*} (w : α → ℝ) (u : List α) :
    wordWeight w u.reverse = wordWeight w u := by
  simp [wordWeight_def, List.map_reverse, List.prod_reverse]

@[simp] theorem wordWeight_replicate {α : Type*} (w : α → ℝ) (n : ℕ) (a : α) :
    wordWeight w (List.replicate n a) = w a ^ n := by simp [wordWeight_def]

/-- A word whose letters all have nonzero weight has nonzero `wordWeight`. -/
theorem wordWeight_ne_zero_of_forall {α : Type*} {w : α → ℝ} {u : List α}
    (hw : ∀ a ∈ u, w a ≠ 0) : wordWeight w u ≠ 0 :=
  wordWeight_def w u ▸ List.prod_ne_zero (by simpa using fun a ha ↦ hw a ha)

/-- A word whose letters all have nonnegative weight has nonnegative `wordWeight`. -/
theorem wordWeight_nonneg_of_nonneg {α : Type*} {w : α → ℝ} {u : List α}
    (hw : ∀ a ∈ u, 0 ≤ w a) : 0 ≤ wordWeight w u :=
  wordWeight_def w u ▸ List.prod_nonneg (by simpa using fun a ha ↦ hw a ha)

/-- Sum of `wordWeight w u` over all words `u` of length `d` equals `(∑ a, w a) ^ d`. -/
theorem sum_wordsOfLength_wordWeight {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ)
    (d : ℕ) : ∑ u ∈ List.wordsOfLength α d, wordWeight w u = (∑ a : α, w a) ^ d := by
  rw [List.wordsOfLength_def, Finset.sum_image (fun x _ y _ h ↦ List.ofFn_injective h)]
  simp_rw [fun f : Fin d → α ↦ show wordWeight w (List.ofFn f) = ∏ i : Fin d, w (f i) by
    rw [wordWeight_def, List.map_ofFn, List.prod_ofFn]; rfl]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (a : α) ↦ w a)]; simp

/-- Probability of a finite word `u` under i.i.d. draws from `μ₀`. -/
noncomputable def wordProb {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (u : List α) : ℝ :=
  wordWeight (fun a ↦ μ₀.real {a}) u

/-- Definitional unfolding of `wordProb` in terms of `wordWeight`. -/
theorem wordProb_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (u : List α) :
    wordProb μ₀ u = wordWeight (fun a ↦ μ₀.real {a}) u := rfl

@[simp] theorem wordProb_nil {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) :
    wordProb μ₀ [] = 1 := by simp [wordProb_def]

@[simp] theorem wordProb_cons {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (a : α)
    (u : List α) : wordProb μ₀ (a :: u) = μ₀.real {a} * wordProb μ₀ u := by simp [wordProb_def]

@[simp] theorem wordProb_append {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (u v : List α) :
    wordProb μ₀ (u ++ v) = wordProb μ₀ u * wordProb μ₀ v := by simp [wordProb_def]

@[simp] theorem wordProb_reverse {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (u : List α) :
    wordProb μ₀ u.reverse = wordProb μ₀ u := by simp [wordProb_def]

@[simp] theorem wordProb_replicate {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (n : ℕ)
    (a : α) : wordProb μ₀ (List.replicate n a) = μ₀.real {a} ^ n := by simp [wordProb_def]

/-- Word probability is always nonnegative. -/
theorem wordProb_nonneg {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (u : List α) :
    0 ≤ wordProb μ₀ u := wordWeight_nonneg_of_nonneg fun _ _ ↦ measureReal_nonneg

/-- Under a probability measure, every word has probability at most `1`. -/
theorem wordProb_le_one {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] (u : List α) : wordProb μ₀ u ≤ 1 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordProb_cons]
    exact (mul_le_mul ((measureReal_mono (Set.subset_univ {a})).trans_eq (by simp))
      ih (wordProb_nonneg μ₀ u) zero_le_one).trans_eq (one_mul 1)

/-- A word whose letters all have positive singleton probability has positive `wordProb`. -/
theorem wordProb_pos_iff {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (u : List α) :
    0 < wordProb μ₀ u ↔ ∀ a ∈ u, 0 < μ₀.real {a} := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordProb_cons]
    refine ⟨fun h b hb ↦ ?_, fun h ↦ mul_pos (h a List.mem_cons_self)
      (ih.mpr fun b hb ↦ h b (List.mem_cons_of_mem a hb))⟩
    have ha : 0 < μ₀.real {a} := by
      by_contra hle; simp [le_antisymm (not_lt.mp hle) measureReal_nonneg] at h
    have hu : 0 < wordProb μ₀ u := by
      by_contra hle; simp [le_antisymm (not_lt.mp hle) (wordProb_nonneg μ₀ u)] at h
    rcases List.mem_cons.mp hb with rfl | hb' <;> [exact ha; exact ih.mp hu b hb']

/-- Any prefix of a word with positive probability also has positive probability. -/
theorem wordProb_prefix_pos_of_pos {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {u v : List α} (huv : u <+: v) (hv : 0 < wordProb μ₀ v) : 0 < wordProb μ₀ u :=
  (wordProb_pos_iff μ₀ u).mpr fun a ha ↦ (wordProb_pos_iff μ₀ v).mp hv a (huv.subset ha)

/-- Under a probability measure on a finite discrete measurable space, the word probabilities
sum to `1` over all words of any fixed length `d`. -/
theorem sum_wordsOfLength_wordProb {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (d : ℕ) :
    ∑ w ∈ List.wordsOfLength α d, wordProb μ₀ w = 1 := by
  simp_rw [wordProb_def]; rw [sum_wordsOfLength_wordWeight]
  have hsum : ∑ a : α, μ₀.real {a} = 1 := by
    rw [← measureReal_biUnion_finset (s := Finset.univ) (f := fun a : α ↦ ({a} : Set α))
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ measurableSet_singleton a)]
    have hU : (⋃ b ∈ (Finset.univ : Finset α), ({b} : Set α)) = Set.univ := by ext; simp
    rw [hU]; simp
  rw [hsum, one_pow]

end WordWeights

section CylindersAndSplitting

private lemma measurableSet_ofFn_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {L : ℕ} (u : List α) (hu : u.length = L) :
    MeasurableSet {v : Fin L → α | List.ofFn v = u} := by
  rw [show {v : Fin L → α | List.ofFn v = u} =
    ⋂ j : Fin L, (Function.eval j) ⁻¹' {u[j.1]'(hu ▸ j.2)} by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hv j ↦ ?_, fun hv ↦ List.ext_getElem (by simp [hu]) fun j hj _ ↦ by
      rw [List.length_ofFn] at hj; simpa using hv ⟨j, hj⟩⟩
    have hget : (List.ofFn v)[j.1]'(by simp) = u[j.1]'(hu ▸ j.2) := by simp [hv]
    simpa using hget]
  exact MeasurableSet.iInter fun j ↦ measurable_pi_apply j (measurableSet_singleton _)

/-- Cylinder sets determined by a slice `List.infSlice ω i n = w` are measurable. -/
theorem measurableSet_infSlice {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (i n : ℕ) (w : List α) : MeasurableSet {ω : ℕ → α | List.infSlice ω i n = w} := by
  by_cases hw : w.length = n
  · rw [show {ω : ℕ → α | List.infSlice ω i n = w} =
      ⋂ j : Fin n, (fun ω : ℕ → α ↦ ω (i + j.1)) ⁻¹' {w[j.1]'(by omega)} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h j ↦ ?_, fun h ↦ List.ext_getElem (by rw [List.length_infSlice, hw])
        fun j hj _ ↦ ?_⟩
      · have hj : j.1 < (List.infSlice ω i n).length := by rw [List.length_infSlice]; exact j.2
        simpa [hj, hw] using congrArg (fun l : List α ↦ l[j.1]?) h
      · rw [List.length_infSlice] at hj; simpa [List.getElem_infSlice, hj] using h ⟨j, hj⟩]
    exact MeasurableSet.iInter fun j ↦ measurable_pi_apply (i + j.1) (measurableSet_singleton _)
  · rw [show {ω : ℕ → α | List.infSlice ω i n = w} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hw (by simpa [List.length_infSlice] using congrArg List.length h.symm)]
    exact MeasurableSet.empty

/-- Cylinder sets determined by a prefix `List.infPrefix ω n = w` are measurable. -/
theorem measurableSet_infPrefix {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (w : List α) : MeasurableSet {ω : ℕ → α | List.infPrefix ω n = w} := by
  simpa only [List.infSlice_zero_left] using measurableSet_infSlice (α := α) 0 n w

/-- Under `iidMeasure μ₀`, the probability that the slice `List.infSlice ω i n` equals a word `w`
of length `n` is `wordProb μ₀ w`. -/
theorem iidMeasure_infSlice_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {i n : ℕ} {w : List α} (hw : w.length = n) :
    (iidMeasure μ₀).real {ω | List.infSlice ω i n = w} = wordProb μ₀ w := by
  classical
  let s : Finset ℕ := Finset.Ico i (i + n)
  let t : ℕ → Set α := fun k ↦ if hk : k - i < w.length then {w[k - i]} else Set.univ
  have heq : {ω : ℕ → α | List.infSlice ω i n = w} = Set.pi s t := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, s, Finset.mem_Ico, t]
    refine ⟨fun h k hk ↦ ?_, fun h ↦ List.ext_getElem (by rw [List.length_infSlice, hw])
      fun j hj _ ↦ ?_⟩
    · have hki : k - i < w.length := by omega
      simp only [hki, ↓reduceDIte, Set.mem_singleton_iff]
      have hget : (List.infSlice ω i n)[k - i]'(by rw [List.length_infSlice]; omega) =
          w[k - i] := by simp [h]
      rwa [List.getElem_infSlice, Nat.add_sub_cancel' hk.1] at hget
    · rw [List.length_infSlice] at hj
      have hmem := h (i + j) ⟨Nat.le_add_right i j, by omega⟩
      simp only [show i + j - i < w.length by omega, ↓reduceDIte, Set.mem_singleton_iff] at hmem
      rw [List.getElem_infSlice]; simpa [Nat.add_sub_cancel_left] using hmem
  have ht_meas : ∀ k ∈ s, MeasurableSet (t k) := fun k _ ↦ by
    dsimp [t]; split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ]
  rw [heq, measureReal_def, iidMeasure_def, Measure.infinitePi_pi _ ht_meas]
  have hprod : ∏ k ∈ s, μ₀ (t k) = ∏ j : Fin n, μ₀ {w[j.1]'(by omega)} :=
    Finset.prod_bij (fun k hk ↦ (⟨k - i, by simp only [s, Finset.mem_Ico] at hk; omega⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [s, Finset.mem_Ico] at hk₁ hk₂
        have h' := congrArg Fin.val h; dsimp at h'; omega)
      (fun j _ ↦ ⟨i + j.1, Finset.mem_Ico.mpr ⟨Nat.le_add_right i j.1, by omega⟩,
        Fin.ext (Nat.add_sub_cancel_left i j.1)⟩)
      (fun k hk ↦ by simp only [s, Finset.mem_Ico] at hk; simp [t, show k - i < w.length by omega])
  rw [hprod, ENNReal.toReal_prod]
  conv_rhs => rw [show w = List.ofFn (fun j : Fin n ↦ w[j.1]'(by omega)) from
    List.ext_getElem (by simp [hw]) fun _ _ _ ↦ by simp, wordProb_def, wordWeight_def,
    List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, measureReal_def]

/-- Under `iidMeasure μ₀`, the probability that the prefix `List.infPrefix ω n` equals a word `w`
of length `n` is `wordProb μ₀ w`. -/
theorem iidMeasure_infPrefix_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {n : ℕ} {w : List α} (hw : w.length = n) :
    (iidMeasure μ₀).real {ω | List.infPrefix ω n = w} = wordProb μ₀ w := by
  rw [show {ω : ℕ → α | List.infPrefix ω n = w} = {ω : ℕ → α | List.infSlice ω 0 n = w} by
    simp [List.infSlice_zero_left]]; exact iidMeasure_infSlice_eq μ₀ hw

private def prefixShiftEquiv (α : Type*) [MeasurableSpace α] (L : ℕ) :
    (ℕ → α) ≃ᵐ (Fin L → α) × (ℕ → α) where
  toFun ω := (fun j : Fin L ↦ ω j.1, fun j : ℕ ↦ ω (L + j))
  invFun p i := if h : i < L then p.1 ⟨i, h⟩ else p.2 (i - L)
  left_inv ω := by
    ext i; dsimp; split_ifs with hi
    · rfl
    · rw [Nat.add_sub_cancel' (not_lt.mp hi)]
  right_inv p := by ext i <;> simp [show ¬ L + i < L by omega]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (L + j))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    change Measurable fun p : (Fin L → α) × (ℕ → α) ↦
      if h : i < L then p.1 ⟨i, h⟩ else p.2 (i - L)
    by_cases hi : i < L
    · rw [show (fun p : (Fin L → α) × (ℕ → α) ↦
          if h : i < L then p.1 ⟨i, h⟩ else p.2 (i - L)) = fun p ↦ p.1 ⟨i, hi⟩ from
        funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hi)]
      exact (measurable_pi_apply (⟨i, hi⟩ : Fin L)).comp measurable_fst
    · rw [show (fun p : (Fin L → α) × (ℕ → α) ↦
          if h : i < L then p.1 ⟨i, h⟩ else p.2 (i - L)) = fun p ↦ p.2 (i - L) from
        funext fun _ ↦ dite_eq_right_of_eq_false (eq_false hi)]
      exact (measurable_pi_apply (i - L)).comp measurable_snd

/-- Splitting an i.i.d. sequence at index `L` gives independent prefix and shifted tail laws. -/
theorem iidMeasure_map_prefix_shift {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] (L : ℕ) :
    (iidMeasure μ₀).map (fun ω ↦ (fun j : Fin L ↦ ω j, fun j : ℕ ↦ ω (L + j))) =
      (Measure.pi fun _ : Fin L ↦ μ₀).prod (iidMeasure μ₀) := by
  let e := prefixShiftEquiv α L
  change (iidMeasure μ₀).map e = (Measure.pi fun _ : Fin L ↦ μ₀).prod (iidMeasure μ₀)
  rw [e.map_apply_eq_iff_map_symm_apply_eq, iidMeasure_def]
  symm; refine Measure.eq_infinitePi _ fun s t ht ↦ ?_; classical
  let s₁ : Finset (Fin L) := Finset.univ.filter fun j : Fin L ↦ j.1 ∈ s
  let s₂ : Finset ℕ := (s.filter (L ≤ ·)).image (fun i ↦ i - L)
  let A : Set (Fin L → α) := Set.pi s₁ (fun j ↦ t j.1)
  let B : Set (ℕ → α) := Set.pi s₂ (fun k ↦ t (L + k))
  have hpre : e.symm ⁻¹' (Set.pi s t) = A ×ˢ B := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, B, s₁, s₂,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change (∀ i ∈ s, (if h : i < L then u ⟨i, h⟩ else v (i - L)) ∈ t i) ↔ _
    refine ⟨fun h ↦ ⟨fun j hj ↦ by simpa [j.2] using h j.1 hj, fun k ⟨i, ⟨hi, hLi⟩, hik⟩ ↦ ?_⟩,
      fun ⟨hu, hv⟩ i hi ↦ ?_⟩
    · have hhi := h i hi
      rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr hLi))] at hhi
      have hik' : L + k = i := by omega
      rw [hik', ← hik]; exact hhi
    · by_cases hLi : i < L
      · simpa [hLi] using hu ⟨i, hLi⟩ hi
      · have hLi' : L ≤ i := not_lt.mp hLi
        simpa [hLi, Nat.add_sub_cancel' hLi'] using hv (i - L) ⟨i, ⟨hi, hLi'⟩, rfl⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦
      ht i), hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ ↦ ht (L + k)]
  have hpiA : (Measure.pi fun _ : Fin L ↦ μ₀) A = ∏ j ∈ s₁, μ₀ (t j.1) := by
    have hA_eq : A = Set.univ.pi (fun j : Fin L ↦ if j ∈ s₁ then t j.1 else Set.univ) := by
      ext u; simp [A]
    rw [hA_eq, Measure.pi_pi]
    simp only [apply_ite μ₀, measure_univ, Finset.prod_ite_mem, Finset.univ_inter]
  have hp1 : ∏ j ∈ s₁, μ₀ (t j.1) = ∏ i ∈ s.filter (· < L), μ₀ (t i) :=
    Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hp2 : ∏ k ∈ s₂, μ₀ (t (L + k)) = ∏ i ∈ s.filter (L ≤ ·), μ₀ (t i) :=
    Finset.prod_bij (fun k _ ↦ L + k)
      (fun k hk ↦ by
        obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk; rw [Finset.mem_filter] at hi
        rw [← hik, Nat.add_sub_cancel' hi.2, Finset.mem_filter]; exact hi)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - L, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
        Nat.add_sub_cancel' (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ rfl)
  rw [hpiA, hp1, hp2,
    show ∏ i ∈ s.filter (L ≤ ·), μ₀ (t i) = ∏ i ∈ s.filter (fun i ↦ ¬ i < L), μ₀ (t i) from
      Finset.prod_congr (by ext i; simp [not_lt]) fun _ _ ↦ rfl]
  exact Finset.prod_filter_mul_prod_filter_not s (· < L) (fun i ↦ μ₀ (t i))

/-- Shifting an i.i.d. sequence by `L` preserves `iidMeasure μ₀`. -/
theorem iidMeasure_map_shift {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] (L : ℕ) :
    (iidMeasure μ₀).map (fun ω j ↦ ω (L + j)) = iidMeasure μ₀ := by
  rw [show (fun (ω : ℕ → α) (j : ℕ) ↦ ω (L + j)) = Prod.snd ∘ (prefixShiftEquiv α L) from rfl,
    ← Measure.map_map measurable_snd (prefixShiftEquiv α L).measurable]
  change ((iidMeasure μ₀).map (fun ω ↦ (fun j : Fin L ↦ ω j, fun j : ℕ ↦ ω (L + j)))).map
    Prod.snd = iidMeasure μ₀
  rw [iidMeasure_map_prefix_shift μ₀ L, Measure.map_snd_prod, measure_univ, one_smul]

end CylindersAndSplitting

section WordsAndStoppingTime

/-- A finite word `w` avoids `S` if `S` does not occur as a contiguous factor (infix) of `w`. -/
def WordAvoids {α : Type*} (S w : List α) : Prop := ¬ (S <:+: w)

@[simp, grind =] theorem wordAvoids_iff {α : Type*} {S w : List α} :
    WordAvoids S w ↔ ¬ (S <:+: w) := Iff.rfl

instance instDecidableWordAvoids {α : Type*} [DecidableEq α] (S w : List α) :
    Decidable (WordAvoids S w) := decidable_of_iff (¬ (S <:+: w)) wordAvoids_iff.symm

/-- Word avoidance is downward-closed under infixes. -/
theorem WordAvoids.of_infix {α : Type*} {S u w : List α} (huv : u <:+: w)
    (hw : WordAvoids S w) : WordAvoids S u := fun hSu ↦ hw (hSu.trans huv)

/-- Word avoidance is downward-closed under prefixes. -/
theorem WordAvoids.of_prefix {α : Type*} {S u w : List α} (huv : u <+: w)
    (hw : WordAvoids S w) : WordAvoids S u := hw.of_infix huv.isInfix

/-- Word avoidance is downward-closed under suffixes. -/
theorem WordAvoids.of_suffix {α : Type*} {S u w : List α} (huv : u <:+ w)
    (hw : WordAvoids S w) : WordAvoids S u := hw.of_infix huv.isInfix

/-- A word strictly shorter than `S` avoids `S`. -/
theorem WordAvoids.of_length_lt {α : Type*} {S w : List α} (h : w.length < S.length) :
    WordAvoids S w := fun hSw ↦ by have := hSw.length_le; omega

/-- A finite word `w` has `S` occurring for the first time at its end if `S` is a suffix of `w`
and `S` is not a suffix of any strict prefix `w.take k` (`k < w.length`). -/
def WordFirstEnds {α : Type*} (S w : List α) : Prop :=
  S <:+ w ∧ ∀ k < w.length, ¬ (S <:+ w.take k)

@[simp, grind =] theorem wordFirstEnds_iff {α : Type*} {S w : List α} :
    WordFirstEnds S w ↔ S <:+ w ∧ ∀ k < w.length, ¬ (S <:+ w.take k) := Iff.rfl

instance instDecidableWordFirstEnds {α : Type*} [DecidableEq α] (S w : List α) :
    Decidable (WordFirstEnds S w) :=
  decidable_of_iff (S <:+ w ∧ ∀ k < w.length, ¬ (S <:+ w.take k)) wordFirstEnds_iff.symm

/-- `WordFirstEnds S w` implies `w` is at least as long as `S`. -/
theorem WordFirstEnds.length_ge {α : Type*} {S w : List α} (hw : WordFirstEnds S w) :
    S.length ≤ w.length := hw.1.length_le

/-- Empty target `[]` first ends only at the empty word `[]`. -/
theorem wordFirstEnds_nil_iff {α : Type*} {w : List α} :
    WordFirstEnds ([] : List α) w ↔ w = [] :=
  ⟨fun hw ↦ by_contra fun hne ↦ hw.2 0 (List.length_pos_of_ne_nil hne) List.nil_suffix,
    by rintro rfl; simp [wordFirstEnds_iff]⟩

/-- `WordFirstEnds S w` is equivalent to `S <:+ w` together with `WordAvoids S (w.take k)` for
all `k < w.length`. -/
theorem wordFirstEnds_iff_forall_avoids_take {α : Type*} {S w : List α} :
    WordFirstEnds S w ↔ S <:+ w ∧ ∀ k < w.length, WordAvoids S (w.take k) := by
  refine ⟨fun hw ↦ ⟨hw.1, fun k hk ⟨l, r, hlr⟩ ↦ ?_⟩,
    fun hw ↦ ⟨hw.1, fun k hk hSk ↦ hw.2 k hk hSk.isInfix⟩⟩
  have hm : l.length + S.length ≤ (w.take k).length := by
    have := congrArg List.length hlr; simp only [List.length_append] at this; omega
  have hm_lt : l.length + S.length < w.length := by
    rw [List.length_take, Nat.min_eq_left hk.le] at hm; omega
  have hm_le : l.length + S.length ≤ k := by
    rw [List.length_take, Nat.min_eq_left hk.le] at hm; exact hm
  have htake : (w.take k).take (l.length + S.length) = l ++ S := by
    rw [← hlr, List.take_left' (by simp)]
  rw [List.take_take, Nat.min_eq_left hm_le] at htake
  exact hw.2 (l.length + S.length) hm_lt ⟨l, htake.symm⟩

/-- For nonempty `S`, `WordFirstEnds S w` iff `S` is a suffix of `w` and `w.dropLast` avoids `S`. -/
theorem wordFirstEnds_iff_dropLast_avoids {α : Type*} {S w : List α} (hS : S ≠ []) :
    WordFirstEnds S w ↔ S <:+ w ∧ WordAvoids S w.dropLast := by
  rw [wordFirstEnds_iff_forall_avoids_take]
  refine ⟨fun ⟨hSw, hk⟩ ↦ ?_, fun ⟨hSw, hdl⟩ ↦ ⟨hSw, fun k hk ↦ ?_⟩⟩
  · have hw_ne : w ≠ [] := fun h ↦
      hS (List.eq_nil_of_length_eq_zero (by subst h; simpa using hSw.length_le))
    rw [List.dropLast_eq_take]
    exact ⟨hSw, hk (w.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hw_ne) Nat.one_pos)⟩
  · rw [show w.take k = w.dropLast.take k by
      rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]]
    exact hdl.of_prefix (List.take_prefix k w.dropLast)

/-- A nonempty word `R` is an overlap of `S` if `R` is both a prefix and a suffix of `S`. -/
def IsOverlap {α : Type*} (R S : List α) : Prop := R ≠ [] ∧ R <+: S ∧ R <:+ S

@[simp, grind =] theorem isOverlap_iff {α : Type*} {R S : List α} :
    IsOverlap R S ↔ R ≠ [] ∧ R <+: S ∧ R <:+ S := Iff.rfl

instance instDecidableIsOverlap {α : Type*} [DecidableEq α] (R S : List α) :
    Decidable (IsOverlap R S) :=
  decidable_of_iff (R ≠ [] ∧ R <+: S ∧ R <:+ S) isOverlap_iff.symm

/-- The finite set of all overlaps of a word `S`. -/
noncomputable def wordOverlaps {α : Type*} (S : List α) : Finset (List α) := by
  classical
  exact ((Finset.Icc 1 S.length).image (fun k ↦ S.take k)).filter (fun R ↦ R <:+ S)

@[simp] theorem mem_wordOverlaps_iff {α : Type*} {S R : List α} :
    R ∈ wordOverlaps S ↔ IsOverlap R S := by
  classical
  dsimp only [wordOverlaps]; rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hsuff⟩; rw [Finset.mem_Icc] at hk
    refine ⟨fun hnil ↦ ?_, List.take_prefix k S, hsuff⟩
    have hlen := congrArg List.length hnil
    rw [List.length_take, Nat.min_eq_left hk.2, List.length_nil] at hlen; omega
  · rintro ⟨hRne, hpref, hsuff⟩
    exact ⟨⟨R.length, Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hRne, hpref.length_le⟩,
      (List.prefix_iff_eq_take.mp hpref).symm⟩, hsuff⟩

/-- Definitional characterization of `wordOverlaps S` using `DecidableEq`. -/
theorem wordOverlaps_def {α : Type*} [DecidableEq α] (S : List α) :
    wordOverlaps S =
      ((Finset.Icc 1 S.length).image (fun k ↦ S.take k)).filter (fun R ↦ R <:+ S) := by
  ext R; rw [mem_wordOverlaps_iff, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨hRne, hpref, hsuff⟩ ↦ ⟨⟨R.length, Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hRne,
    hpref.length_le⟩, (List.prefix_iff_eq_take.mp hpref).symm⟩, hsuff⟩, fun ⟨⟨k, hk, h⟩, hsuff⟩ ↦
      ⟨fun hnil ↦ by
        rw [Finset.mem_Icc] at hk
        have := congrArg List.length (h.trans hnil)
        rw [List.length_take, Nat.min_eq_left hk.2, List.length_nil] at this; omega,
        h ▸ List.take_prefix k S, hsuff⟩⟩

@[simp] theorem wordOverlaps_nil {α : Type*} : wordOverlaps ([] : List α) = ∅ := by
  ext R; simp [isOverlap_iff]

/-- Every nonempty word is an overlap of itself. -/
theorem self_mem_wordOverlaps {α : Type*} {S : List α} (hS : S ≠ []) : S ∈ wordOverlaps S :=
  mem_wordOverlaps_iff.mpr ⟨hS, List.prefix_rfl, List.suffix_rfl⟩

/-- Reversing `S` reverses its set of overlaps. -/
theorem wordOverlaps_reverse {α : Type*} [DecidableEq α] (S : List α) :
    wordOverlaps S.reverse = (wordOverlaps S).image List.reverse := by
  ext R; simp only [mem_wordOverlaps_iff, Finset.mem_image, isOverlap_iff]
  constructor
  · rintro ⟨hRne, hpref, hsuff⟩
    exact ⟨R.reverse, ⟨by simpa using hRne,
      by simpa using (List.reverse_prefix (l₁ := R) (l₂ := S.reverse)).mpr hsuff,
      by simpa using (List.reverse_suffix (l₁ := R) (l₂ := S.reverse)).mpr hpref⟩,
      List.reverse_reverse R⟩
  · rintro ⟨_, ⟨hRne, hpref, hsuff⟩, rfl⟩
    exact ⟨by simpa using hRne, List.reverse_prefix.mpr hsuff, List.reverse_suffix.mpr hpref⟩

private lemma mem_filter_ofFn_iff {α : Type*} [Fintype α] (P : List α → Prop)
    [DecidablePred P] (d : ℕ) (w : List α) :
    w ∈ ((Finset.univ : Finset (Fin d → α)).map ⟨List.ofFn, List.ofFn_injective⟩).filter P ↔
      w.length = d ∧ P w := by
  rw [Finset.mem_filter, Finset.mem_map]
  simp only [Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  refine ⟨fun ⟨⟨f, hfw⟩, hw⟩ ↦ ?_, fun ⟨rfl, hw⟩ ↦
    ⟨⟨fun i ↦ w[i.1], List.ext_getElem (by simp) (by simp)⟩, hw⟩⟩
  subst hfw; exact ⟨List.length_ofFn, hw⟩

/-- The finite set of all words of length `d` over `α` avoiding `S`. -/
noncomputable def avoidingOfLength (α : Type*) [Fintype α] (S : List α) (d : ℕ) :
    Finset (List α) := by
  classical
  exact ((Finset.univ : Finset (Fin d → α)).map ⟨List.ofFn, List.ofFn_injective⟩).filter
    (WordAvoids S)

@[simp] theorem mem_avoidingOfLength_iff {α : Type*} [Fintype α] {S : List α} {d : ℕ}
    {w : List α} : w ∈ avoidingOfLength α S d ↔ w.length = d ∧ WordAvoids S w := by
  classical
  exact mem_filter_ofFn_iff (WordAvoids S) d w

/-- Definitional formula for `avoidingOfLength`. -/
theorem avoidingOfLength_def (α : Type*) [Fintype α] [DecidableEq α] (S : List α) (d : ℕ) :
    avoidingOfLength α S d =
      ((Finset.univ : Finset (Fin d → α)).map ⟨List.ofFn, List.ofFn_injective⟩).filter
        (WordAvoids S) := by ext w; rw [mem_avoidingOfLength_iff, mem_filter_ofFn_iff]

/-- For nonempty `S`, the only word of length `0` avoiding `S` is `[]`. -/
theorem avoidingOfLength_zero {α : Type*} [Fintype α] {S : List α} (hS : S ≠ []) :
    avoidingOfLength α S 0 = {[]} := by
  ext w; simp only [mem_avoidingOfLength_iff, Finset.mem_singleton, wordAvoids_iff]
  exact ⟨fun ⟨hw, _⟩ ↦ List.eq_nil_of_length_eq_zero hw, by
    rintro rfl
    exact ⟨rfl, fun h ↦ hS (List.eq_nil_of_length_eq_zero (by simpa using h.length_le))⟩⟩

@[simp] theorem avoidingOfLength_nil (α : Type*) [Fintype α] (d : ℕ) :
    avoidingOfLength α [] d = ∅ := by ext w; simp

/-- Any word shorter than `S` avoids `S`. -/
theorem mem_avoidingOfLength_of_lt {α : Type*} [Fintype α] {S w : List α} {d : ℕ}
    (hd : d < S.length) : w ∈ avoidingOfLength α S d ↔ w.length = d := by
  simp only [mem_avoidingOfLength_iff, and_iff_left_iff_imp]
  exact fun hw ↦ WordAvoids.of_length_lt (hw ▸ hd)

/-- When `d < S.length`, `avoidingOfLength α S d` equals `List.wordsOfLength α d`. -/
theorem avoidingOfLength_eq_wordsOfLength_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    {S : List α} {d : ℕ} (hd : d < S.length) :
    avoidingOfLength α S d = List.wordsOfLength α d := by
  ext w; rw [mem_avoidingOfLength_of_lt hd, List.mem_wordsOfLength]

/-- The finite set of all words of length `d` over `α` in which `S` occurs for the first time
at the end. -/
noncomputable def firstEndsOfLength (α : Type*) [Fintype α] (S : List α) (d : ℕ) :
    Finset (List α) := by
  classical
  exact ((Finset.univ : Finset (Fin d → α)).map ⟨List.ofFn, List.ofFn_injective⟩).filter
    (WordFirstEnds S)

@[simp] theorem mem_firstEndsOfLength_iff {α : Type*} [Fintype α] {S : List α} {d : ℕ}
    {w : List α} : w ∈ firstEndsOfLength α S d ↔ w.length = d ∧ WordFirstEnds S w := by
  classical
  exact mem_filter_ofFn_iff (WordFirstEnds S) d w

/-- Definitional formula for `firstEndsOfLength`. -/
theorem firstEndsOfLength_def (α : Type*) [Fintype α] [DecidableEq α] (S : List α) (d : ℕ) :
    firstEndsOfLength α S d =
      ((Finset.univ : Finset (Fin d → α)).map ⟨List.ofFn, List.ofFn_injective⟩).filter
        (WordFirstEnds S) := by ext w; rw [mem_firstEndsOfLength_iff, mem_filter_ofFn_iff]

/-- No word shorter than `S` can end in `S` for the first time. -/
theorem firstEndsOfLength_of_lt {α : Type*} [Fintype α] {S : List α} {d : ℕ}
    (hd : d < S.length) : firstEndsOfLength α S d = ∅ := by
  ext w; simp only [mem_firstEndsOfLength_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hfe; have := hfe.length_ge; omega

/-- For nonempty `S`, `firstEndsOfLength α S 0` is empty. -/
theorem firstEndsOfLength_zero {α : Type*} [Fintype α] {S : List α} (hS : S ≠ []) :
    firstEndsOfLength α S 0 = ∅ := firstEndsOfLength_of_lt (List.length_pos_of_ne_nil hS)

@[simp] theorem firstEndsOfLength_nil_zero (α : Type*) [Fintype α] :
    firstEndsOfLength α [] 0 = {[]} := by
  ext w; simp only [mem_firstEndsOfLength_iff, wordFirstEnds_nil_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h, by rintro rfl; exact ⟨rfl, rfl⟩⟩

/-- For `S = []` and `0 < d`, `firstEndsOfLength α [] d = ∅`. -/
theorem firstEndsOfLength_nil_of_pos (α : Type*) [Fintype α] {d : ℕ} (hd : 0 < d) :
    firstEndsOfLength α [] d = ∅ := by
  ext w; simp only [Finset.notMem_empty, iff_false]; intro hw
  rw [mem_firstEndsOfLength_iff, wordFirstEnds_nil_iff] at hw
  obtain ⟨hlen, rfl⟩ := hw; simp at hlen; omega

/-- For nonempty `S`, `S` is the unique element of `firstEndsOfLength α S S.length`. -/
theorem firstEndsOfLength_self {α : Type*} [Fintype α] {S : List α} (hS : S ≠ []) :
    firstEndsOfLength α S S.length = {S} := by
  ext w; simp only [mem_firstEndsOfLength_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hw_fe⟩ ↦ ?_, by rintro rfl; exact ⟨rfl, (wordFirstEnds_iff_dropLast_avoids hS).mpr
    ⟨List.suffix_rfl, WordAvoids.of_length_lt (by simpa using List.length_pos_of_ne_nil hS)⟩⟩⟩
  obtain ⟨l, hl⟩ := hw_fe.1
  have hl0 : l.length = 0 := by have := congrArg List.length hl; simp at this; omega
  rw [List.eq_nil_of_length_eq_zero hl0, List.nil_append] at hl; exact hl.symm

/-- Predicate asserting that `S` appears as a suffix of the `d`-step prefix of `ω`. -/
def HasWordAt {α : Type*} (S : List α) (ω : ℕ → α) (d : ℕ) : Prop :=
  S <:+ List.infPrefix ω d

@[simp, grind =] theorem hasWordAt_iff {α : Type*} {S : List α} {ω : ℕ → α} {d : ℕ} :
    HasWordAt S ω d ↔ S <:+ List.infPrefix ω d := Iff.rfl

/-- The stopping time `Y(S)` giving the first step `d` at which `S` appears as a suffix of
`List.infPrefix ω d` (defaulting to `0` if `S` never occurs). -/
noncomputable def wordWaitTime {α : Type*} (S : List α) (ω : ℕ → α) : ℕ := by
  classical
  exact if h : ∃ d, HasWordAt S ω d then Nat.find h else 0

/-- Definitional unfolding of `wordWaitTime`. -/
theorem wordWaitTime_def {α : Type*} (S : List α) (ω : ℕ → α) :
    wordWaitTime S ω =
      @dite ℕ (∃ d, HasWordAt S ω d) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun d ↦ HasWordAt S ω d) (Classical.decPred _) h) (fun _ ↦ 0) := by
  classical
  rfl

@[simp] theorem wordWaitTime_nil {α : Type*} (ω : ℕ → α) :
    wordWaitTime ([] : List α) ω = 0 := by
  classical
  have hex : ∃ d, HasWordAt ([] : List α) ω d := ⟨0, by simp⟩
  dsimp only [wordWaitTime]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Nat.le_zero.mp (Nat.find_min' hex (by simp))

/-- Characterization of `wordWaitTime S ω = d` when `S` hits `ω`. -/
theorem wordWaitTime_eq_iff_of_exists {α : Type*} {S : List α} {ω : ℕ → α}
    (hex : ∃ k, HasWordAt S ω k) {d : ℕ} :
    wordWaitTime S ω = d ↔ WordFirstEnds S (List.infPrefix ω d) := by
  classical
  dsimp only [wordWaitTime]; rw [dite_eq_left_of_eq_true (eq_true hex), Nat.find_eq_iff]
  simp only [hasWordAt_iff, wordFirstEnds_iff, List.length_infPrefix, List.infPrefix_take]
  exact ⟨fun ⟨hd, hmin⟩ ↦ ⟨hd, fun k hk ↦ by simpa [Nat.min_eq_left hk.le] using hmin k hk⟩,
    fun ⟨hd, hk⟩ ↦ ⟨hd, fun k hk' ↦ by simpa [Nat.min_eq_left hk'.le] using hk k hk'⟩⟩

/-- For positive `d`, `wordWaitTime S ω = d` iff `S` first ends at `List.infPrefix ω d`. -/
theorem wordWaitTime_eq_iff_of_pos {α : Type*} {S : List α} {ω : ℕ → α} {d : ℕ}
    (hd : 0 < d) : wordWaitTime S ω = d ↔ WordFirstEnds S (List.infPrefix ω d) := by
  classical
  by_cases hex : ∃ k, HasWordAt S ω k
  · exact wordWaitTime_eq_iff_of_exists hex
  · dsimp only [wordWaitTime]; rw [dite_eq_right_of_eq_false (eq_false hex)]
    exact ⟨fun h ↦ absurd h.symm hd.ne', fun hfe ↦ (hex ⟨d, hfe.1⟩).elim⟩

/-- For nonempty `S`, `wordWaitTime S ω = 0` iff `S` never occurs in `ω`. -/
theorem wordWaitTime_eq_zero_iff {α : Type*} {S : List α} (hS : S ≠ []) {ω : ℕ → α} :
    wordWaitTime S ω = 0 ↔ ¬ ∃ k, HasWordAt S ω k := by
  classical
  dsimp only [wordWaitTime]
  by_cases hex : ∃ k, HasWordAt S ω k
  · rw [dite_eq_left_of_eq_true (eq_true hex)]; simp only [hex, not_true_eq_false, iff_false]
    intro h0; have h0' : HasWordAt S ω 0 := h0 ▸ Nat.find_spec hex
    simp only [hasWordAt_iff, List.infPrefix_zero] at h0'
    exact hS (List.eq_nil_of_length_eq_zero (by simpa using h0'.length_le))
  · rw [dite_eq_right_of_eq_false (eq_false hex)]; simpa [hasWordAt_iff] using hex

/-- Characterization of `wordWaitTime S ω = d` for nonempty `S`. -/
theorem wordWaitTime_eq_iff {α : Type*} {S : List α} (hS : S ≠ []) {ω : ℕ → α} {d : ℕ} :
    wordWaitTime S ω = d ↔
      (d = 0 ∧ ¬ ∃ k, HasWordAt S ω k) ∨ (0 < d ∧ WordFirstEnds S (List.infPrefix ω d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [wordWaitTime_eq_zero_iff hS]
  · simp [hd.ne', hd, wordWaitTime_eq_iff_of_pos hd]

/-- If `WordFirstEnds S (List.infPrefix ω d)`, then `wordWaitTime S ω = d`. -/
theorem wordWaitTime_eq_of_wordFirstEnds {α : Type*} {S : List α} {ω : ℕ → α} {d : ℕ}
    (hfe : WordFirstEnds S (List.infPrefix ω d)) : wordWaitTime S ω = d :=
  (wordWaitTime_eq_iff_of_exists ⟨d, hfe.1⟩).mpr hfe

/-- The event `{ω | HasWordAt S ω d}` is measurable. -/
theorem measurableSet_hasWordAt {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : List α) (d : ℕ) : MeasurableSet {ω : ℕ → α | HasWordAt S ω d} := by
  by_cases hd : d < S.length
  · rw [show {ω : ℕ → α | HasWordAt S ω d} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, hasWordAt_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ by have := h.length_le; rw [List.length_infPrefix] at this; omega]
    exact MeasurableSet.empty
  · have hle : S.length ≤ d := not_lt.mp hd
    rw [show {ω : ℕ → α | HasWordAt S ω d} =
        {ω : ℕ → α | List.infSlice ω (d - S.length) S.length = S} by
      ext ω; simp only [Set.mem_ofPred_eq, hasWordAt_iff]; constructor
      · rintro ⟨l, hl⟩
        have hl_len : l.length = d - S.length := by
          have := congrArg List.length hl; rw [List.length_append, List.length_infPrefix] at this
          omega
        have hdrop := congrArg (List.drop (d - S.length)) hl
        rw [← hl_len, List.drop_left, hl_len, List.infPrefix_drop,
          show d - (d - S.length) = S.length by omega] at hdrop
        exact hdrop.symm
      · intro hs
        rw [show List.infPrefix ω d =
          List.infPrefix ω (d - S.length) ++ List.infSlice ω (d - S.length) S.length by
          rw [← List.infPrefix_add, Nat.sub_add_cancel hle], hs]
        exact List.suffix_append _ _]
    exact measurableSet_infSlice (d - S.length) S.length S

/-- The stopping time `wordWaitTime S` is measurable. -/
theorem measurable_wordWaitTime {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : List α) : Measurable (wordWaitTime S) := by
  refine measurable_to_countable' fun d ↦ ?_
  by_cases hS : S = []
  · subst hS; rw [show wordWaitTime ([] : List α) ⁻¹' {d} = if d = 0 then Set.univ else ∅ by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, wordWaitTime_nil]
      split_ifs with hd <;> simp [hd, Ne.symm]]
    split_ifs <;> simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [show wordWaitTime S ⁻¹' {0} = (⋃ k : ℕ, {ω | HasWordAt S ω k})ᶜ by
        ext ω; simp [wordWaitTime_eq_zero_iff hS]]
      exact (MeasurableSet.iUnion fun k ↦ measurableSet_hasWordAt S k).compl
    · rw [show wordWaitTime S ⁻¹' {d} =
        {ω | HasWordAt S ω d} ∩ ⋂ k : Fin d, {ω | HasWordAt S ω k.1}ᶜ by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, wordWaitTime_eq_iff_of_pos hd,
          wordFirstEnds_iff, List.length_infPrefix, List.infPrefix_take, Set.mem_inter_iff,
          Set.mem_ofPred_eq, hasWordAt_iff, Set.mem_iInter, Set.mem_compl_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ by simpa [Nat.min_eq_left k.2.le] using h2 k.1 k.2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk ↦ by simpa [Nat.min_eq_left hk.le] using h2 ⟨k, hk⟩⟩⟩]
      exact (measurableSet_hasWordAt S d).inter
        (MeasurableSet.iInter fun k ↦ (measurableSet_hasWordAt S k.1).compl)

/-- Level sets `{ω | wordWaitTime S ω = d}` are measurable. -/
theorem measurableSet_wordWaitTime_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : List α) (d : ℕ) :
    MeasurableSet {ω : ℕ → α | wordWaitTime S ω = d} :=
  (measurable_wordWaitTime S) (measurableSet_singleton d)

/-- Prefix-renewal equality for `wordWaitTime`: if `u` avoids `S`, no nonempty prefix of `S` is a
suffix of `u`, `ω` begins with `u`, and `S` eventually occurs in the shifted sequence, then
`wordWaitTime S ω = u.length + wordWaitTime S (fun j ↦ ω (u.length + j))`. -/
theorem wordWaitTime_eq_add_of_prefix_renewal {α : Type*} {S u : List α}
    (hav : WordAvoids S u) (hnop : ∀ R, R ≠ [] → R <+: S → ¬ R <:+ u)
    {ω : ℕ → α} (hpref : List.infPrefix ω u.length = u)
    (hex : ∃ k, HasWordAt S (fun j ↦ ω (u.length + j)) k) :
    wordWaitTime S ω = u.length + wordWaitTime S (fun j ↦ ω (u.length + j)) := by
  let ω' : ℕ → α := fun j ↦ ω (u.length + j)
  have hS_ne : S ≠ [] := by rintro rfl; exact hav List.nil_infix
  have hshift (k : ℕ) : List.infPrefix ω (u.length + k) = u ++ List.infPrefix ω' k := by
    rw [List.infPrefix_add, hpref]; rfl
  have hiff (d : ℕ) : HasWordAt S ω d ↔ ∃ k, d = u.length + k ∧ HasWordAt S ω' k := by
    constructor
    · intro hd
      have hgt : u.length < d := by
        by_contra hle
        exact hav (hd.isInfix.trans ((hpref ▸ List.infPrefix_prefix_of_le (not_lt.mp hle)).isInfix))
      refine ⟨d - u.length, (Nat.add_sub_cancel' hgt.le).symm, ?_⟩
      have hd' : S <:+ u ++ List.infPrefix ω' (d - u.length) := by
        rw [← hshift, Nat.add_sub_cancel' hgt.le]; exact hd
      rw [hasWordAt_iff]; by_contra hnot; obtain ⟨l, hl⟩ := hd'
      by_cases hlu : u.length ≤ l.length
      · have hdrop := congrArg (List.drop l.length) hl
        rw [List.drop_left, List.drop_append, List.drop_of_length_le hlu, List.nil_append] at hdrop
        exact hnot ⟨(List.infPrefix ω' (d - u.length)).take (l.length - u.length),
          by rw [hdrop, List.take_append_drop]⟩
      · have htake := congrArg (List.take u.length) hl
        rw [List.take_append, List.take_of_length_le (lt_of_not_ge hlu).le,
          List.take_append_of_le_length le_rfl, List.take_length] at htake
        have hR_ne : S.take (u.length - l.length) ≠ [] := fun hR ↦ by
          have hlenR := congrArg List.length hR
          rw [List.length_take, List.length_nil] at hlenR
          have := List.length_pos_of_ne_nil hS_ne; omega
        exact hnop _ hR_ne (List.take_prefix _ S) ⟨l, htake⟩
    · rintro ⟨k, rfl, hk⟩; rw [hasWordAt_iff, hshift]; exact hk.trans (List.suffix_append u _)
  classical
  have hex_ω : ∃ d, HasWordAt S ω d := by
    obtain ⟨k, hk⟩ := hex; exact ⟨u.length + k, (hiff _).mpr ⟨k, rfl, hk⟩⟩
  dsimp only [wordWaitTime]
  rw [dite_eq_left_of_eq_true (eq_true hex_ω), dite_eq_left_of_eq_true (eq_true hex)]
  exact le_antisymm (Nat.find_min' hex_ω ((hiff _).mpr ⟨Nat.find hex, rfl, Nat.find_spec hex⟩))
    (by obtain ⟨k, hfind, hk⟩ := (hiff (Nat.find hex_ω)).mp (Nat.find_spec hex_ω)
        rw [hfind]; exact Nat.add_le_add_left (Nat.find_min' hex hk) u.length)

/-- General prefix-renewal set-integral identity over `{ω | List.infPrefix ω u.length = u}`. -/
theorem setIntegral_comp_wordWaitTime_of_prefix_renewal {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {S u : List α} (g : ℕ → ℝ)
    (hrenew : ∀ᵐ ω ∂(iidMeasure μ₀),
      List.infPrefix ω u.length = u →
        wordWaitTime S ω = u.length + wordWaitTime S (fun j ↦ ω (u.length + j)))
    (hg : Integrable (fun ω ↦ g (u.length + wordWaitTime S ω)) (iidMeasure μ₀)) :
    ∫ ω in {ω | List.infPrefix ω u.length = u}, g (wordWaitTime S ω) ∂(iidMeasure μ₀) =
      wordProb μ₀ u * ∫ ω, g (u.length + wordWaitTime S ω) ∂(iidMeasure μ₀) := by
  let L := u.length; let e := prefixShiftEquiv α L
  let A : Set (ℕ → α) := {ω | List.infPrefix ω L = u}
  let B : Set (Fin L → α) := {v | List.ofFn v = u}
  have hA_eq : A = e ⁻¹' (B ×ˢ Set.univ) := by
    ext ω; dsimp [A, B, e, prefixShiftEquiv]; simp [List.infPrefix_eq_ofFn]
  have hcongr : ∀ᵐ ω ∂(iidMeasure μ₀), ω ∈ A →
      g (wordWaitTime S ω) = g (L + wordWaitTime S (e ω).2) := by
    filter_upwards [hrenew] with ω hω hAω; exact congrArg g (hω hAω)
  change ∫ ω in A, g (wordWaitTime S ω) ∂(iidMeasure μ₀) = _
  rw [setIntegral_congr_ae (measurableSet_infPrefix L u) hcongr,
    show {ω : ℕ → α | List.infPrefix ω L = u} = e ⁻¹' (B ×ˢ Set.univ) from hA_eq]
  change ∫ ω in e ⁻¹' (B ×ˢ Set.univ), (fun p : (Fin L → α) × (ℕ → α) ↦
    g (L + wordWaitTime S p.2)) (e ω) ∂(iidMeasure μ₀) = _
  rw [← setIntegral_map_equiv e (fun p ↦ g (L + wordWaitTime S p.2)) (B ×ˢ Set.univ)]
  have hmap_eq : (iidMeasure μ₀).map e = (Measure.pi fun _ : Fin L ↦ μ₀).prod (iidMeasure μ₀) :=
    iidMeasure_map_prefix_shift μ₀ L
  rw [hmap_eq, setIntegral_prod _ (hg.comp_snd (Measure.pi fun _ : Fin L ↦ μ₀)).integrableOn]
  simp_rw [setIntegral_univ]; rw [setIntegral_const, smul_eq_mul]; congr 1
  have hmeas_eq : (Measure.pi fun _ : Fin L ↦ μ₀) B = (iidMeasure μ₀) A := by
    have h1 : ((Measure.pi fun _ : Fin L ↦ μ₀).prod (iidMeasure μ₀)) (B ×ˢ Set.univ) =
        (Measure.pi fun _ : Fin L ↦ μ₀) B := by rw [Measure.prod_prod, measure_univ, mul_one]
    rw [← h1, ← hmap_eq, Measure.map_apply e.measurable
      ((measurableSet_ofFn_eq u rfl).prod MeasurableSet.univ), ← hA_eq]
  rw [measureReal_def, hmeas_eq, ← measureReal_def, iidMeasure_infPrefix_eq μ₀ rfl]

/-- When `WordFirstEnds S u`, `wordWaitTime S` is identically `u.length` on the cylinder
`{ω | List.infPrefix ω u.length = u}`. -/
theorem setIntegral_pow_wordWaitTime_of_wordFirstEnds {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S u : List α} (hfe : WordFirstEnds S u) (n : ℕ) :
    ∫ ω in {ω | List.infPrefix ω u.length = u}, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀) =
      wordProb μ₀ u * (u.length : ℝ) ^ n := by
  have hcongr : Set.EqOn (fun ω ↦ (wordWaitTime S ω : ℝ) ^ n)
      (fun _ ↦ (u.length : ℝ) ^ n) {ω | List.infPrefix ω u.length = u} := fun ω hω ↦ by
    have hω' : List.infPrefix ω u.length = u := hω
    have hfe' : WordFirstEnds S (List.infPrefix ω u.length) := hω'.symm ▸ hfe
    dsimp only; rw [wordWaitTime_eq_of_wordFirstEnds hfe']
  rw [setIntegral_congr_fun (measurableSet_infPrefix u.length u) hcongr, setIntegral_const,
    smul_eq_mul, iidMeasure_infPrefix_eq μ₀ rfl]

/-- Set integral of `(wordWaitTime S ω : ℝ) ^ n` over `{ω | List.infPrefix ω S.length = S}`. -/
theorem setIntegral_pow_wordWaitTime_prefix_self {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (S : List α) (n : ℕ) :
    ∫ ω in {ω | List.infPrefix ω S.length = S}, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀) =
      wordProb μ₀ S * (S.length : ℝ) ^ n := by
  by_cases hS : S = []
  · subst hS
    exact setIntegral_pow_wordWaitTime_of_wordFirstEnds μ₀ (wordFirstEnds_nil_iff.mpr rfl) n
  · exact setIntegral_pow_wordWaitTime_of_wordFirstEnds μ₀
      ((wordFirstEnds_iff_dropLast_avoids hS).mpr
        ⟨List.suffix_rfl, WordAvoids.of_length_lt (by simpa using List.length_pos_of_ne_nil hS)⟩)
      n

end WordsAndStoppingTime

section ExponentialMomentsAndSeries

private lemma measurable_exp_mul_wordWaitTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : List α) (t : ℝ) :
    Measurable (fun ω : ℕ → α ↦ Real.exp (t * (wordWaitTime S ω : ℝ))) :=
  (measurable_const.mul ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
    (measurable_wordWaitTime S))).exp

private def noOccurBlocks {α : Type*} (S : List α) (m : ℕ) : Set (ℕ → α) :=
  {ω | ∀ j < m, List.infSlice ω (j * S.length) S.length ≠ S}

private lemma iidMeasure_noOccurBlocks {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (S : List α) (m : ℕ) :
    (iidMeasure μ₀) (noOccurBlocks S m) = ENNReal.ofReal ((1 - wordProb μ₀ S) ^ m) := by
  induction m with
  | zero => simp [noOccurBlocks]
  | succ m ih =>
    let L := S.length
    let φ : (ℕ → α) → (Fin L → α) × (ℕ → α) := fun ω ↦ (fun j ↦ ω j.1, fun j ↦ ω (L + j))
    let A : Set (Fin L → α) := {v | List.ofFn v ≠ S}
    have hAc : Aᶜ = {v : Fin L → α | List.ofFn v = S} := by ext v; simp [A]
    have hA_meas : MeasurableSet A := by
      rw [← MeasurableSet.compl_iff, hAc]; exact measurableSet_ofFn_eq S rfl
    have hm_meas : MeasurableSet (noOccurBlocks S m) := by
      rw [show noOccurBlocks S m =
        ⋂ j : Fin m, {ω : ℕ → α | List.infSlice ω (j.1 * S.length) S.length = S}ᶜ by
        ext ω; simp [noOccurBlocks, Fin.forall_iff]]
      exact MeasurableSet.iInter fun j ↦ (measurableSet_infSlice _ _ S).compl
    have hpre : noOccurBlocks S (m + 1) = φ ⁻¹' (A ×ˢ noOccurBlocks S m) := by
      ext ω; simp only [noOccurBlocks, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, A, φ]
      have hslice (j : ℕ) : List.infSlice (fun k ↦ ω (L + k)) (j * L) L =
          List.infSlice ω ((j + 1) * L) L := List.ext_getElem (by simp) fun t ht _ ↦ by
        rw [List.length_infSlice] at ht
        simp [List.getElem_infSlice, Nat.add_mul, Nat.add_assoc, Nat.add_comm L]
      refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨h0, hm⟩ i hi ↦ ?_⟩
      · simpa [List.infSlice_zero_left, List.infPrefix_eq_ofFn] using h 0 (Nat.zero_lt_succ m)
      · rw [hslice j]; exact h (j + 1) (Nat.succ_lt_succ hj)
      · cases i with
        | zero => simpa [List.infSlice_zero_left, List.infPrefix_eq_ofFn] using h0
        | succ j => rw [← hslice j]; exact hm j (Nat.lt_of_succ_lt_succ hi)
    have hφ_meas : Measurable φ :=
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (L + j))
    rw [hpre, ← Measure.map_apply hφ_meas (hA_meas.prod hm_meas),
      iidMeasure_map_prefix_shift μ₀ L, Measure.prod_prod, ih]
    have hpiA : (Measure.pi fun _ : Fin L ↦ μ₀) A = ENNReal.ofReal (1 - wordProb μ₀ S) := by
      have hmap := Measure.map_apply (μ := iidMeasure μ₀) hφ_meas
        (hA_meas.compl.prod MeasurableSet.univ)
      rw [show φ ⁻¹' (Aᶜ ×ˢ Set.univ) = {ω : ℕ → α | List.infPrefix ω L = S} by
        ext ω; simp [hAc, List.infPrefix_eq_ofFn, φ], iidMeasure_map_prefix_shift μ₀ L,
        Measure.prod_prod, measure_univ, mul_one] at hmap
      rw [← compl_compl A, measure_compl hA_meas.compl (measure_ne_top _ Aᶜ), measure_univ, hmap,
        ← ofReal_measureReal (s := {ω : ℕ → α | List.infPrefix ω L = S}),
        iidMeasure_infPrefix_eq μ₀ rfl, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (wordProb_nonneg μ₀ S)]
    rw [hpiA, ← ENNReal.ofReal_mul (sub_nonneg.mpr (wordProb_le_one μ₀ S)), pow_succ']

/-- Upper tail bound on `wordWaitTime S` at multiples of `S.length`. -/
theorem iidMeasure_wordWaitTime_gt_mul_le {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : S ≠ []) (m : ℕ) :
    (iidMeasure μ₀) {ω | m * S.length < wordWaitTime S ω} ≤
      ENNReal.ofReal ((1 - wordProb μ₀ S) ^ m) := by
  rw [← iidMeasure_noOccurBlocks μ₀ S m]
  refine measure_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω
  have hd_pos : 0 < wordWaitTime S ω := Nat.zero_lt_of_lt hω
  obtain ⟨_, hfe⟩ := ((wordWaitTime_eq_iff hS (d := wordWaitTime S ω)).mp rfl).resolve_left
    (fun h0 ↦ by omega)
  intro j hj hslice
  have hlt : (j + 1) * S.length < wordWaitTime S ω :=
    lt_of_le_of_lt (Nat.mul_le_mul_right S.length hj) hω
  have hnot := hfe.2 ((j + 1) * S.length) (by simpa [List.length_infPrefix] using hlt)
  rw [List.infPrefix_take, Nat.min_eq_left hlt.le] at hnot
  apply hnot
  rw [show List.infPrefix ω ((j + 1) * S.length) =
    List.infPrefix ω (j * S.length) ++ List.infSlice ω (j * S.length) S.length by
    rw [← List.infPrefix_add, Nat.add_mul, Nat.one_mul], hslice]
  exact List.suffix_append _ _

/-- If `wordProb μ₀ S > 0`, then `S` occurs almost surely in an i.i.d. sequence from `μ₀`. -/
theorem ae_exists_hasWordAt {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∀ᵐ ω ∂(iidMeasure μ₀), ∃ d, HasWordAt S ω d := by
  by_cases hSne : S = []
  · subst hSne; exact ae_of_all _ fun ω ↦ ⟨0, by simp⟩
  have hnull : (iidMeasure μ₀) {ω | ¬ ∃ d, HasWordAt S ω d} = 0 := by
    have hsub (m : ℕ) : {ω : ℕ → α | ¬ ∃ d, HasWordAt S ω d} ⊆ noOccurBlocks S m := by
      intro ω hω j _ hslice; apply hω; refine ⟨(j + 1) * S.length, ?_⟩
      rw [hasWordAt_iff, Nat.add_mul, Nat.one_mul, List.infPrefix_add, hslice]
      exact List.suffix_append _ _
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - wordProb μ₀ S) ^ m)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
          (sub_nonneg.mpr (wordProb_le_one μ₀ S)) (sub_lt_self 1 hS))
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun m ↦
        (measure_mono (hsub m)).trans (iidMeasure_noOccurBlocks μ₀ S m).le)) bot_le
  exact ae_iff.mpr (by simpa using hnull)

/-- Under `wordProb μ₀ S > 0`, the prefix-renewal identity holds almost surely whenever `u` avoids
`S` and no nonempty prefix of `S` is a suffix of `u`. -/
theorem ae_wordWaitTime_eq_add_of_prefix_renewal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S u : List α} (hS : 0 < wordProb μ₀ S) (hav : WordAvoids S u)
    (hnop : ∀ R, R ≠ [] → R <+: S → ¬ R <:+ u) :
    ∀ᵐ ω ∂(iidMeasure μ₀),
      List.infPrefix ω u.length = u →
        wordWaitTime S ω = u.length + wordWaitTime S (fun j ↦ ω (u.length + j)) := by
  have hshift_ae : ∀ᵐ ω ∂(iidMeasure μ₀), ∃ k, HasWordAt S (fun j ↦ ω (u.length + j)) k := by
    have hmeas : Measurable (fun (ω : ℕ → α) (j : ℕ) ↦ ω (u.length + j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (u.length + j)
    have hset : MeasurableSet {ω : ℕ → α | ∃ k, HasWordAt S ω k} := by
      rw [Set.ofPred_exists]; exact MeasurableSet.iUnion fun k ↦ measurableSet_hasWordAt S k
    have hae := ae_exists_hasWordAt μ₀ hS
    rw [← iidMeasure_map_shift μ₀ u.length, ae_iff] at hae; rw [ae_iff]
    change (iidMeasure μ₀) ((fun ω j ↦ ω (u.length + j)) ⁻¹' {ω | ∃ k, HasWordAt S ω k}ᶜ) = 0
    rw [← Measure.map_apply hmeas hset.compl]; exact hae
  filter_upwards [hshift_ae] with ω hex hpref
  exact wordWaitTime_eq_add_of_prefix_renewal hav hnop hpref hex

/-- Distribution of the stopping time `wordWaitTime S` over finite first-occurrence words. -/
theorem iidMeasure_real_wordWaitTime_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) (d : ℕ) :
    (iidMeasure μ₀).real {ω | wordWaitTime S ω = d} =
      ∑ w ∈ firstEndsOfLength α S d, wordProb μ₀ w := by
  classical
  have hae : (iidMeasure μ₀).real {ω | wordWaitTime S ω = d} =
      (iidMeasure μ₀).real {ω | WordFirstEnds S (List.infPrefix ω d)} :=
    measureReal_congr (by filter_upwards [ae_exists_hasWordAt μ₀ hS] with ω hex
                          simp [wordWaitTime_eq_iff_of_exists hex])
  rw [hae, show {ω : ℕ → α | WordFirstEnds S (List.infPrefix ω d)} =
    ⋃ w ∈ firstEndsOfLength α S d, {ω | List.infPrefix ω d = w} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_firstEndsOfLength_iff, exists_prop]
    exact ⟨fun hfe ↦ ⟨List.infPrefix ω d, ⟨List.length_infPrefix ω d, hfe⟩, rfl⟩,
      fun ⟨w, ⟨_, hfe⟩, hw⟩ ↦ hw ▸ hfe⟩, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun w hw ↦
      iidMeasure_infPrefix_eq μ₀ (mem_firstEndsOfLength_iff.mp hw).1
  · exact fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  · exact fun w _ ↦ measurableSet_infPrefix d w

/-- When `wordProb μ₀ S > 0`, `wordWaitTime S` admits a positive exponential moment. -/
theorem exists_pos_integrable_exp_mul_wordWaitTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      Integrable (fun ω ↦ Real.exp (t₀ * (wordWaitTime S ω : ℝ))) (iidMeasure μ₀) := by
  by_cases hSne : S = []
  · subst hSne; refine ⟨1, one_pos, by simp⟩
  have hL_pos : 0 < S.length := List.length_pos_of_ne_nil hSne
  have hL_real : (0 : ℝ) < S.length := Nat.cast_pos.mpr hL_pos
  let q := 1 - wordProb μ₀ S
  have hq0 : 0 ≤ q := sub_nonneg.mpr (wordProb_le_one μ₀ S)
  have hq1 : q < 1 := sub_lt_self 1 hS
  rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
  · have hbound : ∀ᵐ ω ∂(iidMeasure μ₀), wordWaitTime S ω ≤ S.length := by
      rw [ae_iff]
      simpa using le_antisymm ((iidMeasure_wordWaitTime_gt_mul_le μ₀ hSne 1).trans
        (by simp [show wordProb μ₀ S = 1 by linarith])) bot_le
    refine ⟨1, one_pos, (integrable_const (Real.exp S.length)).mono'
      (measurable_exp_mul_wordWaitTime S 1).aestronglyMeasurable ?_⟩
    filter_upwards [hbound] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact Real.exp_le_exp.mpr (Nat.cast_le.mpr hω)
  · let t₀ := (-Real.log q) / (2 * S.length)
    have ht₀_pos : 0 < t₀ := by have := neg_pos.mpr (Real.log_neg hq_pos hq1); positivity
    refine ⟨t₀, ht₀_pos, (measurable_exp_mul_wordWaitTime S t₀).aestronglyMeasurable, ?_⟩
    let L := S.length; let r := Real.exp (t₀ * L)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_sq : r ^ 2 = q⁻¹ := by
      have h2t : (2 : ℝ) * (t₀ * L) = -Real.log q := by dsimp [t₀, L]; field_simp [hL_real.ne']
      calc r ^ 2 = Real.exp ((2 : ℕ) * (t₀ * L)) := by simpa [r] using (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (-Real.log q) := by norm_cast at *; rw [h2t]
        _ = q⁻¹ := by rw [Real.exp_neg, Real.exp_log hq_pos]
    have hr1 : 1 < r := by
      have : 1 < r ^ 2 := by rw [hr_sq]; exact (one_lt_inv₀ hq_pos).mpr hq1
      nlinarith
    have hrq_lt : r * q < 1 := by
      rw [show q = (r ^ 2)⁻¹ by rw [hr_sq, inv_inv], mul_inv_lt_iff₀ (pow_pos hr_pos 2)]; nlinarith
    let A : ℕ → Set (ℕ → α) := fun m ↦ wordWaitTime S ⁻¹' Set.Ico (m * L) ((m + 1) * L)
    have hA_meas (m : ℕ) : MeasurableSet (A m) := (measurable_wordWaitTime S) measurableSet_Ico
    have hA_disj : Pairwise (Function.onFun Disjoint A) := fun m n hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro ω hm hn
      simp only [A, Set.mem_preimage, Set.mem_Ico] at hm hn
      rcases lt_or_gt_of_ne hne with hmn | hnm
      · exact absurd ((Nat.mul_le_mul_right L hmn).trans hn.1) (not_le.mpr hm.2)
      · exact absurd ((Nat.mul_le_mul_right L hnm).trans hm.1) (not_le.mpr hn.2)
    have hA_union : (⋃ m : ℕ, A m) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, A, Set.mem_preimage, Set.mem_Ico, Set.mem_univ, iff_true]
      exact ⟨wordWaitTime S ω / L, Nat.div_mul_le_self _ L,
        by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hL_pos⟩
    let f : ℕ → ℝ≥0∞ := fun m ↦
      ∫⁻ ω in A m, ENNReal.ofReal (Real.exp (t₀ * (wordWaitTime S ω : ℝ))) ∂(iidMeasure μ₀)
    have hlint : ∫⁻ ω, ‖Real.exp (t₀ * (wordWaitTime S ω : ℝ))‖ₑ ∂(iidMeasure μ₀) = ∑' m, f m := by
      rw [show (fun ω ↦ ‖Real.exp (t₀ * (wordWaitTime S ω : ℝ))‖ₑ) = fun ω ↦
        ENNReal.ofReal (Real.exp (t₀ * (wordWaitTime S ω : ℝ))) by
        ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)],
        ← setLIntegral_univ, ← hA_union, lintegral_iUnion hA_meas hA_disj]
    have hterm (m : ℕ) : f m ≤ ENNReal.ofReal (r ^ (m + 1)) * (iidMeasure μ₀) (A m) := by
      refine (setLIntegral_mono' (hA_meas m) fun ω hω ↦ ?_).trans_eq (setLIntegral_const _ _)
      simp only [A, Set.mem_preimage, Set.mem_Ico] at hω
      exact ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hω.2.le) ht₀_pos.le)).trans_eq (by
        rw [Nat.cast_mul, mul_left_comm, Real.exp_nat_mul]))
    have hsucc (k : ℕ) :
        ENNReal.ofReal (r ^ (k + 2)) * (iidMeasure μ₀) (A (k + 1)) ≤
          ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (r * q)) ^ k := by
      have hsub : A (k + 1) ⊆ {ω | k * L < wordWaitTime S ω} := fun ω hω ↦ by
        simp only [A, Set.mem_preimage, Set.mem_Ico] at hω
        have hlt : k * L < (k + 1) * L := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_add_of_pos_right hL_pos
        exact lt_of_lt_of_le hlt hω.1
      calc ENNReal.ofReal (r ^ (k + 2)) * (iidMeasure μ₀) (A (k + 1))
          ≤ ENNReal.ofReal (r ^ (k + 2)) * ENNReal.ofReal (q ^ k) := by
            have := (measure_mono hsub).trans (iidMeasure_wordWaitTime_gt_mul_le μ₀ hSne k); gcongr
        _ = ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (r * q)) ^ k := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
              show r ^ (k + 2) * q ^ k = r ^ 2 * (r * q) ^ k from by rw [pow_add, mul_pow]; ring,
              ENNReal.ofReal_mul (pow_nonneg hr_pos.le 2),
              ENNReal.ofReal_pow (mul_nonneg hr_pos.le hq0)]
    rw [HasFiniteIntegral, hlint, tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : f 0 ≤ ENNReal.ofReal r := le_trans (by simpa using hterm 0) (by
      simpa [measure_univ] using mul_le_mul_right
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) (ENNReal.ofReal r))
    have htail : (∑' k : ℕ, f (k + 1)) ≤
        ENNReal.ofReal (r ^ 2) * ∑' k : ℕ, (ENNReal.ofReal (r * q)) ^ k := by
      rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum fun k ↦ (hterm (k + 1)).trans (hsucc k)
    exact lt_of_le_of_lt (add_le_add h0 htail) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hrq_lt))⟩)

/-- `0` lies in the interior of `integrableExpSet` of `(wordWaitTime S · : ℝ)` when
`0 < wordProb μ₀ S`. -/
theorem zero_mem_interior_integrableExpSet_wordWaitTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ (wordWaitTime S ω : ℝ)) (iidMeasure μ₀)) := by
  obtain ⟨t₀, ht₀, hint⟩ := exists_pos_integrable_exp_mul_wordWaitTime μ₀ hS
  refine mem_interior.mpr ⟨Set.Ioo (-t₀) t₀, fun t ht ↦ ?_, isOpen_Ioo,
    ⟨neg_lt_zero.mpr ht₀, ht₀⟩⟩
  change Integrable (fun ω ↦ Real.exp (t * (wordWaitTime S ω : ℝ))) (iidMeasure μ₀)
  by_cases ht_le : t ≤ 0
  · refine (integrable_const (1 : ℝ)).mono'
      (measurable_exp_mul_wordWaitTime S t).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht_le (Nat.cast_nonneg _))
  · refine hint.mono' (measurable_exp_mul_wordWaitTime S t).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2.le (Nat.cast_nonneg _))

/-- All polynomial moments `(wordWaitTime S ω : ℝ) ^ n` are integrable when `0 < wordProb μ₀ S`. -/
theorem integrable_pow_wordWaitTime {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {S : List α} (hS : 0 < wordProb μ₀ S) (n : ℕ) :
    Integrable (fun ω ↦ (wordWaitTime S ω : ℝ) ^ n) (iidMeasure μ₀) :=
  ProbabilityTheory.integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_wordWaitTime μ₀ hS) n

/-- Under `wordProb μ₀ S > 0`, the prefix-renewal integral identity holds for
`(wordWaitTime S · : ℝ) ^ n`. -/
theorem setIntegral_pow_wordWaitTime_of_prefix_renewal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S u : List α} (hS : 0 < wordProb μ₀ S) (hav : WordAvoids S u)
    (hnop : ∀ R, R ≠ [] → R <+: S → ¬ R <:+ u) (n : ℕ) :
    ∫ ω in {ω | List.infPrefix ω u.length = u}, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀) =
      wordProb μ₀ u * ∫ ω, ((u.length : ℝ) + (wordWaitTime S ω : ℝ)) ^ n ∂(iidMeasure μ₀) := by
  have hint : Integrable (fun ω ↦ ((u.length + wordWaitTime S ω : ℕ) : ℝ) ^ n)
      (iidMeasure μ₀) := by
    rw [show (fun ω ↦ ((u.length + wordWaitTime S ω : ℕ) : ℝ) ^ n) = fun ω ↦
      ∑ j ∈ Finset.range (n + 1),
        (u.length : ℝ) ^ j * (wordWaitTime S ω : ℝ) ^ (n - j) * (n.choose j : ℝ) by
      ext ω; rw [Nat.cast_add, add_pow]]
    exact integrable_finsetSum _ fun j _ ↦
      ((integrable_pow_wordWaitTime μ₀ hS (n - j)).const_mul _).mul_const _
  simpa [Nat.cast_add] using setIntegral_comp_wordWaitTime_of_prefix_renewal μ₀
    (fun k ↦ (k : ℝ) ^ n) (ae_wordWaitTime_eq_add_of_prefix_renewal μ₀ hS hav hnop) hint

private lemma map_wordWaitTime_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) (d : ℕ) :
    ((iidMeasure μ₀).map (wordWaitTime S)).real {d} =
      ∑ w ∈ firstEndsOfLength α S d, wordProb μ₀ w := by
  rw [map_measureReal_apply (measurable_wordWaitTime S) (measurableSet_singleton d)]
  exact iidMeasure_real_wordWaitTime_eq μ₀ hS d

/-- Power-series expansion of `TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x`
for `|x| ≤ 1`. -/
theorem hasSum_pgf_wordWaitTime {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun d : ℕ ↦ (∑ w ∈ firstEndsOfLength α S d, wordProb μ₀ w) * x ^ d)
      (TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x) := by
  have hsum := TauCeti.Probability.hasSum_pgf ((iidMeasure μ₀).map (wordWaitTime S)) hx
  rw [TauCeti.Probability.pgf_map (measurable_wordWaitTime S).aemeasurable] at hsum
  simpa only [map_wordWaitTime_real_singleton μ₀ hS] using hsum

/-- There exists `R > 1` such that the PGF series of `wordWaitTime S` converges to
`TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x` on `|x| < R`. -/
theorem exists_gt_one_hasSum_pgf_wordWaitTime {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∃ R : ℝ, 1 < R ∧ ∀ x : ℝ, |x| < R →
      HasSum (fun d : ℕ ↦ (∑ w ∈ firstEndsOfLength α S d, wordProb μ₀ w) * x ^ d)
        (TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) x) := by
  obtain ⟨t₀, ht₀, hint⟩ := exists_pos_integrable_exp_mul_wordWaitTime μ₀ hS
  have hY : Measurable (wordWaitTime S) := measurable_wordWaitTime S
  have hExp_ν : Integrable (fun k : ℕ ↦ Real.exp (t₀ * (k : ℝ)))
      ((iidMeasure μ₀).map (wordWaitTime S)) :=
    (integrable_map_measure (Measurable.exp (measurable_const.mul
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)))).aestronglyMeasurable
      hY.aemeasurable).mpr hint
  refine ⟨Real.exp t₀, Real.one_lt_exp_iff.mpr ht₀, fun x hx ↦ ?_⟩
  have hsum := (TauCeti.Probability.hasFPowerSeriesOnBall_pgf_of_integrable_exp_mul_natCast
    hExp_ν).hasSum (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff
        (Real.exp_pos t₀)]
      simpa [Real.norm_eq_abs] using hx)
  rw [zero_add, TauCeti.Probability.pgf_map hY.aemeasurable] at hsum
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero,
    map_wordWaitTime_real_singleton μ₀ hS] using hsum

/-- Infinite-series representation of the `n`-th moment of `wordWaitTime S`. -/
theorem hasSum_moment_wordWaitTime {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) (n : ℕ) :
    HasSum (fun d : ℕ ↦ (d : ℝ) ^ n * ∑ w ∈ firstEndsOfLength α S d, wordProb μ₀ w)
      (ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) n (iidMeasure μ₀)) := by
  have hY : Measurable (wordWaitTime S) := measurable_wordWaitTime S
  let ν : Measure ℕ := (iidMeasure μ₀).map (wordWaitTime S)
  have hint_ν : Integrable (fun d : ℕ ↦ (d : ℝ) ^ n) ν :=
    (integrable_map_measure ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).pow_const
      n).aestronglyMeasurable hY.aemeasurable).mpr (integrable_pow_wordWaitTime μ₀ hS n)
  rw [← Measure.sum_smul_dirac ν] at hint_ν
  have hsum := hasSum_integral_measure hint_ν
  rw [Measure.sum_smul_dirac ν, show ∫ d : ℕ, (d : ℝ) ^ n ∂ν =
    ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) n (iidMeasure μ₀) by
    rw [ProbabilityTheory.moment_def, integral_map hY.aemeasurable
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).pow_const n).aestronglyMeasurable]
    rfl] at hsum
  refine hsum.congr_fun fun d ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ← measureReal_def,
    map_wordWaitTime_real_singleton μ₀ hS d, mul_comm]

end ExponentialMomentsAndSeries

section WordSplittingBijections

/-- For nonempty `S`, appending a single letter `a` to a word `u` of length `d` avoiding `S`
produces either a word in `firstEndsOfLength α S (d + 1)` (if `S <:+ u ++ [a]`) or a word in
`avoidingOfLength α S (d + 1)` (otherwise). -/
def firstEndsSumAvoidingEquiv {α : Type*} [Fintype α] [DecidableEq α] {S : List α}
    (hS : S ≠ []) (d : ℕ) :
    {w // w ∈ firstEndsOfLength α S (d + 1)} ⊕ {w // w ∈ avoidingOfLength α S (d + 1)} ≃
      {w // w ∈ avoidingOfLength α S d} × α where
  toFun
  | Sum.inl ⟨w, hw⟩ =>
    let hw' := mem_firstEndsOfLength_iff.mp hw
    ⟨⟨w.dropLast, mem_avoidingOfLength_iff.mpr ⟨by simp [hw'.1],
      ((wordFirstEnds_iff_dropLast_avoids hS).mp hw'.2).2⟩⟩,
      w.getLast (List.ne_nil_of_length_eq_add_one hw'.1)⟩
  | Sum.inr ⟨w, hw⟩ =>
    let hw' := mem_avoidingOfLength_iff.mp hw
    ⟨⟨w.dropLast, mem_avoidingOfLength_iff.mpr ⟨by simp [hw'.1],
      hw'.2.of_prefix (List.dropLast_prefix w)⟩⟩,
      w.getLast (List.ne_nil_of_length_eq_add_one hw'.1)⟩
  invFun
  | (⟨u, hu⟩, a) =>
    let hu' := mem_avoidingOfLength_iff.mp hu
    if h : S <:+ u ++ [a] then
      Sum.inl ⟨u ++ [a], mem_firstEndsOfLength_iff.mpr ⟨by simp [hu'.1],
        (wordFirstEnds_iff_dropLast_avoids hS).mpr ⟨h, by simpa using hu'.2⟩⟩⟩
    else
      Sum.inr ⟨u ++ [a], mem_avoidingOfLength_iff.mpr ⟨by simp [hu'.1], fun hinf ↦ by
        rw [List.infix_append_iff_ne_nil] at hinf
        rcases hinf with h_u | h_a | ⟨l₁, l₂, _, hl₂_ne, rfl, hl₁_suff, hl₂_pref⟩
        · exact hu'.2 h_u
        · rw [List.infix_singleton_iff] at h_a
          rcases h_a with rfl | rfl <;> [exact hS rfl; exact h (List.suffix_append u [a])]
        · have hl₂_eq : l₂ = [a] := by
            rcases hl₂_pref with ⟨t, ht⟩
            rcases l₂ with _ | ⟨b, _ | ⟨c, l₂''⟩⟩
            · exact (hl₂_ne rfl).elim
            · simp only [List.cons_append, List.nil_append] at ht; cases ht; rfl
            · simp at ht
          subst hl₂_eq; exact h (List.suffix_append_self_iff.mpr hl₁_suff)⟩⟩
  left_inv
  | Sum.inl ⟨w, hw⟩ => by
    have happ := List.dropLast_append_getLast
      (List.ne_nil_of_length_eq_add_one (mem_firstEndsOfLength_iff.mp hw).1)
    dsimp; rw [dite_eq_left_of_eq_true (eq_true (by
      rw [happ]; exact (mem_firstEndsOfLength_iff.mp hw).2.1))]
    congr 1; exact Subtype.ext happ
  | Sum.inr ⟨w, hw⟩ => by
    have hne : w ≠ [] := List.ne_nil_of_length_eq_add_one (mem_avoidingOfLength_iff.mp hw).1
    have happ := List.dropLast_append_getLast hne
    have hnot : ¬ S <:+ w.dropLast ++ [w.getLast hne] := fun hs ↦ by
      rw [happ] at hs; exact (mem_avoidingOfLength_iff.mp hw).2 hs.isInfix
    dsimp; rw [dite_eq_right_of_eq_false (eq_false hnot)]; congr 1; exact Subtype.ext happ
  right_inv | (⟨u, hu⟩, a) => by dsimp; split_ifs <;> · ext <;> simp

@[simp] theorem val_firstEndsSumAvoidingEquiv_symm {α : Type*} [Fintype α] [DecidableEq α]
    {S : List α} (hS : S ≠ []) (d : ℕ) (p : {w // w ∈ avoidingOfLength α S d} × α) :
    Sum.elim Subtype.val Subtype.val ((firstEndsSumAvoidingEquiv hS d).symm p) =
      p.1.1 ++ [p.2] := by
  rcases p with ⟨⟨u, hu⟩, a⟩; dsimp [firstEndsSumAvoidingEquiv]; split_ifs <;> rfl

/-- Weight conservation under one-step word extension: summing `wordWeight w` over
`firstEndsOfLength α S (d + 1)` and `avoidingOfLength α S (d + 1)` equals
`(∑ a, w a) * ∑ u ∈ avoidingOfLength α S d, wordWeight w u`. -/
theorem sum_firstEnds_add_sum_avoiding {α : Type*} [Fintype α] {S : List α} (hS : S ≠ [])
    (w : α → ℝ) (d : ℕ) :
    ∑ z ∈ firstEndsOfLength α S (d + 1), wordWeight w z +
        ∑ u ∈ avoidingOfLength α S (d + 1), wordWeight w u =
      (∑ a : α, w a) * ∑ u ∈ avoidingOfLength α S d, wordWeight w u := by
  classical
  let e := firstEndsSumAvoidingEquiv hS d
  rw [show (∑ z ∈ firstEndsOfLength α S (d + 1), wordWeight w z) +
    (∑ u ∈ avoidingOfLength α S (d + 1), wordWeight w u) =
    ∑ x : ↥(firstEndsOfLength α S (d + 1)) ⊕ ↥(avoidingOfLength α S (d + 1)),
      Sum.elim (fun z ↦ wordWeight w z.1) (fun u ↦ wordWeight w u.1) x by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_coe_sort],
    Fintype.sum_equiv e _ (fun p : ↥(avoidingOfLength α S d) × α ↦ wordWeight w p.1.1 * w p.2)
    (fun x ↦ by
      have hval := val_firstEndsSumAvoidingEquiv_symm hS d (e x)
      dsimp only [e] at hval ⊢; rw [Equiv.symm_apply_apply] at hval
      rcases x with z | u <;> simp only [Sum.elim_inl, Sum.elim_inr] at hval ⊢ <;>
        · rw [hval, wordWeight_append, wordWeight_cons, wordWeight_nil, mul_one])]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_coe_sort, mul_comm]

/-- Cardinality conservation under one-step word extension. -/
theorem card_firstEnds_add_card_avoiding {α : Type*} [Fintype α] {S : List α} (hS : S ≠ [])
    (d : ℕ) :
    (firstEndsOfLength α S (d + 1)).card + (avoidingOfLength α S (d + 1)).card =
      Fintype.card α * (avoidingOfLength α S d).card := by
  classical
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, mul_comm] using
    Fintype.card_congr (firstEndsSumAvoidingEquiv hS d)

private lemma sigma_subtype_ext {α : Type*} {P : List α → Prop} {Q : List α → List α → Prop}
    {R₁ R₂ : {R // P R}} {z₁ : {z // Q R₁.1 z}} {z₂' : {z // Q R₂.1 z}}
    (hR : R₁.1 = R₂.1) (hz : z₁.1 = z₂'.1) :
    (⟨R₁, z₁⟩ : Σ R : {R // P R}, {z // Q R.1 z}) = ⟨R₂, z₂'⟩ := by
  rcases R₁ with ⟨r₁, hr₁⟩; rcases R₂ with ⟨r₂, hr₂⟩
  rcases z₁ with ⟨w₁, hw₁⟩; rcases z₂' with ⟨w₂, hw₂⟩
  dsimp at hR hz; subst hR; subst hz; rfl

/-- First index `k` at which `S` appears as a suffix of `(u ++ S).take k`. -/
noncomputable def appendFirstEndIndex {α : Type*} (S u : List α) : ℕ := by
  classical
  exact Nat.find (⟨(u ++ S).length, by rw [List.take_length]; exact List.suffix_append _ _⟩ :
    ∃ k, S <:+ (u ++ S).take k)

/-- `S` is a suffix of `(u ++ S).take (appendFirstEndIndex S u)`. -/
theorem appendFirstEndIndex_spec {α : Type*} (S u : List α) :
    S <:+ (u ++ S).take (appendFirstEndIndex S u) := by
  classical
  exact Nat.find_spec (p := fun k ↦ S <:+ (u ++ S).take k) _

/-- `S` does not appear as a suffix of `(u ++ S).take m` for `m < appendFirstEndIndex S u`. -/
theorem appendFirstEndIndex_min {α : Type*} {S u : List α} {m : ℕ}
    (hm : m < appendFirstEndIndex S u) : ¬ S <:+ (u ++ S).take m := by
  classical
  exact Nat.find_min (p := fun k ↦ S <:+ (u ++ S).take k) _ hm

/-- Upper bound `appendFirstEndIndex S u ≤ u.length + S.length`. -/
theorem appendFirstEndIndex_le {α : Type*} (S u : List α) :
    appendFirstEndIndex S u ≤ u.length + S.length := by
  classical
  simpa [appendFirstEndIndex, List.length_append] using Nat.find_min'
    (⟨(u ++ S).length, by rw [List.take_length]; exact List.suffix_append _ _⟩ :
      ∃ k, S <:+ (u ++ S).take k) (m := (u ++ S).length)
    (by rw [List.take_length]; exact List.suffix_append _ _)

/-- Characterization of `appendFirstEndIndex S u = k`. -/
theorem appendFirstEndIndex_eq_iff {α : Type*} {S u : List α} {k : ℕ} :
    appendFirstEndIndex S u = k ↔ S <:+ (u ++ S).take k ∧ ∀ m < k, ¬ S <:+ (u ++ S).take m := by
  classical
  dsimp only [appendFirstEndIndex]; exact Nat.find_eq_iff _

/-- When `u` avoids `S`, `u.length < appendFirstEndIndex S u`. -/
theorem lt_appendFirstEndIndex_of_avoids {α : Type*} {S u : List α} (hav : WordAvoids S u) :
    u.length < appendFirstEndIndex S u := by
  by_contra hle; have hspec := appendFirstEndIndex_spec S u
  rw [List.take_append_of_le_length (not_lt.mp hle)] at hspec
  exact hav (hspec.isInfix.trans (List.take_prefix _ u).isInfix)

/-- Appending `S` to a word `u` of length `d` avoiding `S` and truncating at the first occurrence
of `S` gives a bijection between `avoidingOfLength α S d` and pairs `(R, z)` where
`R ∈ wordOverlaps S` and `z ∈ firstEndsOfLength α S (d + R.length)`. -/
noncomputable def avoidingWordEquivFirstEnds {α : Type*} [Fintype α]
    (S : List α) (d : ℕ) :
    {u // u ∈ avoidingOfLength α S d} ≃
      Σ R : {R // R ∈ wordOverlaps S}, {z // z ∈ firstEndsOfLength α S (d + R.1.length)} where
  toFun u :=
    let hu := mem_avoidingOfLength_iff.mp u.2; let k₀ := appendFirstEndIndex S u.1
    have hk₀_le : k₀ ≤ d + S.length := hu.1 ▸ appendFirstEndIndex_le S u.1
    have hS_suff : S <:+ (u.1 ++ S).take k₀ := appendFirstEndIndex_spec S u.1
    have hd_lt_k₀ : d < k₀ := hu.1 ▸ lt_appendFirstEndIndex_of_avoids hu.2
    let R := S.take (k₀ - d); let z := (u.1 ++ S).take k₀
    have hR_len : R.length = k₀ - d := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have hz_eq : z = u.1 ++ R := by
      rw [show z = (u.1 ++ S).take k₀ from rfl, List.take_append, hu.1,
        List.take_of_length_le (by omega)]
    have hR_suff : R <:+ S := by
      obtain ⟨l, hl⟩ := hS_suff
      have hlen : l.length + S.length = z.length :=
        List.length_append.symm.trans (congrArg List.length hl)
      have hz_len : z.length = d + R.length := by rw [hz_eq, List.length_append, hu.1]
      have hd_R : z.drop d = R := by rw [hz_eq]; simp [hu.1]
      have hle_l : l.length ≤ d := by omega
      rw [← hd_R, show z = l ++ S from hl.symm, List.drop_append,
        List.drop_eq_nil_of_le hle_l, List.nil_append]
      exact List.drop_suffix _ _
    have hz_fe : WordFirstEnds S z := by
      refine ⟨hS_suff, fun m hm ↦ ?_⟩
      have hz_len : z.length = k₀ :=
        List.length_take_of_le (by rw [List.length_append, hu.1]; exact hk₀_le)
      rw [show z.take m = (u.1 ++ S).take m by
        rw [List.take_take, Nat.min_eq_left (hz_len ▸ hm).le]]
      exact appendFirstEndIndex_min (by omega : m < appendFirstEndIndex S u.1)
    ⟨⟨R, mem_wordOverlaps_iff.mpr ⟨List.ne_nil_of_length_pos (by omega),
      List.take_prefix _ S, hR_suff⟩⟩,
      ⟨z, mem_firstEndsOfLength_iff.mpr ⟨by rw [hz_eq, List.length_append, hu.1], hz_fe⟩⟩⟩
  invFun p :=
    let hR := mem_wordOverlaps_iff.mp p.1.2; let hz := mem_firstEndsOfLength_iff.mp p.2.2
    have hd_lt : d < p.2.1.length := by
      rw [hz.1]; exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hR.1)
    ⟨p.2.1.take d, mem_avoidingOfLength_iff.mpr ⟨by rw [List.length_take, Nat.min_eq_left hd_lt.le],
      (wordFirstEnds_iff_forall_avoids_take.mp hz.2).2 d hd_lt⟩⟩
  left_inv u := by
    apply Subtype.ext; dsimp; have hu := mem_avoidingOfLength_iff.mp u.2
    have hle : d ≤ appendFirstEndIndex S u.1 := by
      have := lt_appendFirstEndIndex_of_avoids hu.2; omega
    rw [List.take_take, Nat.min_eq_left hle, List.take_append_of_le_length (le_of_eq hu.1.symm)]
    exact List.take_of_length_le hu.1.le
  right_inv p := by
    rcases p with ⟨⟨R, hR⟩, ⟨z, hz⟩⟩; dsimp only
    have hR' := mem_wordOverlaps_iff.mp hR; have hz' := mem_firstEndsOfLength_iff.mp hz
    let u := z.take d
    have hdrop_R : z.drop d = R := by
      have hd_eq : z.length - R.length = d := by rw [hz'.1, Nat.add_sub_cancel]
      nth_rw 1 [← hd_eq]; exact (List.suffix_iff_eq_drop.mp (hR'.2.2.trans hz'.2.1)).symm
    have hS_split : R ++ S.drop R.length = S := by
      obtain ⟨t, ht⟩ := hR'.2.1; rw [← ht, List.drop_left]
    have huS_eq : u ++ S = z ++ S.drop R.length := by
      rw [← show u ++ R = z by rw [← hdrop_R]; exact List.take_append_drop d z,
        List.append_assoc, hS_split]
    have hk_eq : appendFirstEndIndex S u = z.length :=
      appendFirstEndIndex_eq_iff.mpr ⟨by rw [huS_eq, List.take_left]; exact hz'.2.1,
        fun m hm ↦ by rw [huS_eq, List.take_append_of_le_length hm.le]; exact hz'.2.2 m hm⟩
    exact sigma_subtype_ext (Q := fun R z ↦ z ∈ firstEndsOfLength α S (d + R.length))
      (by change S.take (appendFirstEndIndex S u - d) = R
          rw [hk_eq, hz'.1, Nat.add_sub_cancel_left]
          exact (List.prefix_iff_eq_take.mp hR'.2.1).symm)
      (by change (u ++ S).take (appendFirstEndIndex S u) = z; rw [hk_eq, huS_eq, List.take_left])

/-- Under `avoidingWordEquivFirstEnds`, the word `z` equals `u ++ R`. -/
theorem avoidingWordEquivFirstEnds_snd_val {α : Type*} [Fintype α]
    (S : List α) (d : ℕ) (u : {u // u ∈ avoidingOfLength α S d}) :
    (avoidingWordEquivFirstEnds S d u).2.1 = u.1 ++ (avoidingWordEquivFirstEnds S d u).1.1 := by
  let p := avoidingWordEquivFirstEnds S d u
  have hz := mem_firstEndsOfLength_iff.mp p.2.2; have hR := mem_wordOverlaps_iff.mp p.1.2
  have htake : p.2.1.take d = u.1 := by
    simpa [p, avoidingWordEquivFirstEnds] using
      congrArg Subtype.val ((avoidingWordEquivFirstEnds S d).left_inv u)
  have hdrop : p.2.1.drop d = p.1.1 := by
    have hd_eq : p.2.1.length - p.1.1.length = d := by rw [hz.1]; omega
    nth_rw 1 [← hd_eq]; exact (List.suffix_iff_eq_drop.mp (hR.2.2.trans hz.2.1)).symm
  conv_lhs => rw [← List.take_append_drop d p.2.1]
  rw [htake, hdrop]

/-- Goulden–Jackson overlap identity relating the total weight of `S`-avoiding words of length `d`
to the weights of first-occurrence words of length `d + R.length` over `R ∈ wordOverlaps S`. -/
theorem sum_avoidingOfLength_eq_sum_firstEndsOfLength {α : Type*} [Fintype α]
    {S : List α} (w : α → ℝ) (hw : ∀ R ∈ wordOverlaps S, wordWeight w R ≠ 0) (d : ℕ) :
    ∑ u ∈ avoidingOfLength α S d, wordWeight w u =
      ∑ R ∈ wordOverlaps S,
        (∑ z ∈ firstEndsOfLength α S (d + R.length), wordWeight w z) / wordWeight w R := by
  classical
  let e := avoidingWordEquivFirstEnds S d
  rw [← Finset.sum_coe_sort (avoidingOfLength α S d)]
  simp_rw [fun u : {u // u ∈ avoidingOfLength α S d} ↦ show wordWeight w u.1 =
    wordWeight w (e u).2.1 / wordWeight w (e u).1.1 by
    rw [avoidingWordEquivFirstEnds_snd_val S d u, wordWeight_append,
      mul_div_cancel_right₀ _ (hw (e u).1.1 (e u).1.2)]]
  rw [Fintype.sum_equiv e _ (fun p : Σ R : {R // R ∈ wordOverlaps S},
      {z // z ∈ firstEndsOfLength α S (d + R.1.length)} ↦ wordWeight w p.2.1 / wordWeight w p.1.1)
    (fun _ ↦ rfl), Fintype.sum_sigma]
  simp_rw [← Finset.sum_div, Finset.sum_coe_sort]
  exact Finset.sum_coe_sort (wordOverlaps S) fun R ↦
    (∑ z ∈ firstEndsOfLength α S (d + R.length), wordWeight w z) / wordWeight w R

end WordSplittingBijections

end CoinMoment
