module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tejas Iyer, "A counter-example to
   persistence in generalised preferential attachment trees", arXiv:2604.15007 (v1),
   https://arxiv.org/abs/2604.15007v1, DOI: https://doi.org/10.1214/26-ecp809. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.RecursiveTree
public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.PureBirth

import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Chronological
import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Poissonization
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Persistent Hubs and the Explosive Divergent-Reciprocal Criterion (`arXiv:2604.15007`)

Defines persistent hubs (`IsPersistentHub`, `HasPersistentHub`) for generalised preferential
attachment recursive trees (`RecursiveParentSeq`), establishes positive and negative deterministic
benchmarks (`isPersistentHub_const_zero`, `not_hasPersistentHub_staircase`), proves the
asymptotic degree-bound lemma (`exists_le_recursiveOutDegreeInf_of_hasPersistentHub`), the
pure-birth Crump–Mode–Jagers bounded-word finiteness lemma
(`ae_finite_words_bounded_pureBirthLaw`), and the main non-persistence criterion
(`ae_not_hasPersistentHub_of_not_summable_inv_of_isExplosiveCMJ`): whenever `f > 0`,
`∑ k, (f k)⁻¹ = ∞`, and `pureBirthLaw f` is CMJ-explosive, `preferentialAttachmentLaw f`-almost
every recursive tree has no persistent hub.

## Main declarations

- `Papers.arxiv_2604_15007.IsPersistentHub`, `Papers.arxiv_2604_15007.HasPersistentHub`
- `Papers.arxiv_2604_15007.isPersistentHub_const_zero`,
  `Papers.arxiv_2604_15007.hasPersistentHub_const_zero`,
  `Papers.arxiv_2604_15007.staircaseParentSeq`,
  `Papers.arxiv_2604_15007.not_hasPersistentHub_staircase`
- `Papers.arxiv_2604_15007.exists_le_recursiveOutDegreeInf_of_hasPersistentHub`
- `Papers.arxiv_2604_15007.ae_finite_words_bounded_pureBirthLaw`
- `Papers.arxiv_2604_15007.ae_not_hasPersistentHub_of_not_summable_inv_of_isExplosiveCMJ`

## Source correspondence

- `main.tex`, Section 1 (definition of persistent hub) and
  Section 2, Proof of Theorem `\label{thm:counter-example}`, first paragraph (absence of
  persistent hubs when `∑_{j=0}^∞ 1/f(j) = ∞` and `τ_∞ < ∞` a.s., including a self-contained
  proof of the bounded-children finiteness property).
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_15007

/-! ### 1. Persistent Hub Definitions and Measurability -/

/-- Vertex `u : ℕ` is a persistent hub of the recursive parent trajectory `ρ` if for all
sufficiently large steps `n`, `u ≤ n` and `u` attains the maximum step-`n` out-degree among all
vertices `{0, ..., n}`. -/
def IsPersistentHub (ρ : RecursiveParentSeq) (u : ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, u ≤ n ∧
    recursiveOutDegree ρ n u = (Finset.range (n + 1)).sup (recursiveOutDegree ρ n)

/-- Definitional unfolding of `IsPersistentHub`. -/
theorem isPersistentHub_def (ρ : RecursiveParentSeq) (u : ℕ) :
    IsPersistentHub ρ u =
      (∀ᶠ n in Filter.atTop, u ≤ n ∧
        recursiveOutDegree ρ n u = (Finset.range (n + 1)).sup (recursiveOutDegree ρ n)) := by
  rfl

/-- Eventual-threshold characterization of `IsPersistentHub`. -/
@[simp] theorem isPersistentHub_iff (ρ : RecursiveParentSeq) (u : ℕ) :
    IsPersistentHub ρ u ↔
      ∃ N : ℕ, ∀ n, N ≤ n → u ≤ n ∧
        recursiveOutDegree ρ n u = (Finset.range (n + 1)).sup (recursiveOutDegree ρ n) :=
  Filter.eventually_atTop

private theorem recursiveOutDegree_eq_zero_of_lt (ρ : RecursiveParentSeq) {n v : ℕ}
    (h : n < v) : recursiveOutDegree ρ n v = 0 := by
  rw [recursiveOutDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hp_lt : (ρ k : ℕ) < k + 1 := (ρ k).isLt
  omega

/-- Universal step-`n` degree domination characterization of `IsPersistentHub`. -/
theorem isPersistentHub_iff_forall_le (ρ : RecursiveParentSeq) (u : ℕ) :
    IsPersistentHub ρ u ↔
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℕ, recursiveOutDegree ρ n v ≤ recursiveOutDegree ρ n u := by
  rw [isPersistentHub_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn v ↦ ?_⟩
    obtain ⟨_, hmax⟩ := hN n hn
    by_cases hvn : v ≤ n
    · rw [hmax]
      exact Finset.le_sup (f := recursiveOutDegree ρ n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hvn))
    · rw [recursiveOutDegree_eq_zero_of_lt ρ (not_le.mp hvn)]
      exact Nat.zero_le _
  · rintro ⟨N, hN⟩
    refine ⟨max N u, fun n hn ↦ ⟨(le_max_right N u).trans hn, le_antisymm ?_ ?_⟩⟩
    · exact Finset.le_sup (f := recursiveOutDegree ρ n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right N u).trans hn)))
    · exact Finset.sup_le fun v _ ↦ hN n ((le_max_left N u).trans hn) v

private lemma measurable_recursiveOutDegree (n m : ℕ) :
    Measurable fun ρ : RecursiveParentSeq ↦ recursiveOutDegree ρ n m := by
  induction n with
  | zero =>
    simp [recursiveOutDegree_zero]
  | succ n ih =>
    have hstep : (fun ρ : RecursiveParentSeq ↦ recursiveOutDegree ρ (n + 1) m) =
        fun ρ ↦ recursiveOutDegree ρ n m + if (ρ n : ℕ) = m then 1 else 0 := by
      ext ρ; exact recursiveOutDegree_succ ρ n m
    rw [hstep]
    refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_eq_fun (Measurable.of_discrete.comp (measurable_pi_apply n))
      measurable_const

/-- The event `{ρ : RecursiveParentSeq | IsPersistentHub ρ u}` is measurable for every `u : ℕ`. -/
theorem measurableSet_isPersistentHub (u : ℕ) :
    MeasurableSet {ρ : RecursiveParentSeq | IsPersistentHub ρ u} := by
  have heq : {ρ : RecursiveParentSeq | IsPersistentHub ρ u} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), ⋂ v : ℕ,
        {ρ : RecursiveParentSeq | recursiveOutDegree ρ n v ≤ recursiveOutDegree ρ n u} := by
    ext ρ
    simp only [mem_ofPred_eq, isPersistentHub_iff_forall_le, ge_iff_le, mem_iUnion, mem_iInter]
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun v ↦
      measurableSet_le (measurable_recursiveOutDegree n v) (measurable_recursiveOutDegree n u)

/-- A recursive parent trajectory `ρ` has a persistent hub if some vertex `u : ℕ` is a persistent
hub of `ρ`. -/
def HasPersistentHub (ρ : RecursiveParentSeq) : Prop :=
  ∃ u : ℕ, IsPersistentHub ρ u

/-- Definitional unfolding of `HasPersistentHub`. -/
theorem hasPersistentHub_def (ρ : RecursiveParentSeq) :
    HasPersistentHub ρ = (∃ u : ℕ, IsPersistentHub ρ u) := by
  rfl

/-- Characterization of `HasPersistentHub`. -/
theorem hasPersistentHub_iff (ρ : RecursiveParentSeq) :
    HasPersistentHub ρ ↔ ∃ u : ℕ, IsPersistentHub ρ u := by
  rfl

/-- The event `{ρ : RecursiveParentSeq | HasPersistentHub ρ}` is measurable. -/
theorem measurableSet_hasPersistentHub :
    MeasurableSet {ρ : RecursiveParentSeq | HasPersistentHub ρ} := by
  have heq : {ρ : RecursiveParentSeq | HasPersistentHub ρ} =
      ⋃ u : ℕ, {ρ : RecursiveParentSeq | IsPersistentHub ρ u} := by
    ext ρ; simp [hasPersistentHub_iff]
  rw [heq]
  exact MeasurableSet.iUnion measurableSet_isPersistentHub

/-! ### 2. Positive and Negative Deterministic Benchmarks -/

/-- In the star trajectory `fun _ ↦ 0` where every vertex attaches to `0`, vertex `0` is a
persistent hub. -/
theorem isPersistentHub_const_zero : IsPersistentHub (fun _ ↦ 0) 0 := by
  rw [isPersistentHub_iff_forall_le]
  refine ⟨0, fun n _ v ↦ (recursiveOutDegree_le _ n v).trans_eq ?_⟩
  rw [recursiveOutDegree_def]
  have hfilt : (Finset.range n).filter (fun k ↦ ((0 : Fin (k + 1)) : ℕ) = 0) =
      Finset.range n := by
    ext k; simp
  rw [hfilt, Finset.card_range]

/-- The star trajectory `fun _ ↦ 0` has a persistent hub. -/
theorem hasPersistentHub_const_zero : HasPersistentHub (fun _ ↦ 0) :=
  ⟨0, isPersistentHub_const_zero⟩

/-- Starting step `staircaseStart k = k * (k + 1) / 2` of the `k`-th block in the staircase
parent sequence. -/
def staircaseStart (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Definitional unfolding of `staircaseStart`. -/
theorem staircaseStart_def (k : ℕ) :
    staircaseStart k = k * (k + 1) / 2 := by
  rfl

/-- Base case `staircaseStart 0 = 0`. -/
@[simp] theorem staircaseStart_zero : staircaseStart 0 = 0 := by
  rfl

/-- Step recurrence `staircaseStart (k + 1) = staircaseStart k + (k + 1)`. -/
theorem staircaseStart_succ (k : ℕ) :
    staircaseStart (k + 1) = staircaseStart k + (k + 1) := by
  simp only [staircaseStart_def]
  rw [show (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) by ring,
    Nat.mul_add_div two_pos, Nat.add_comm]

/-- Strict monotonicity of `staircaseStart`. -/
theorem staircaseStart_strictMono : StrictMono staircaseStart := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [staircaseStart_succ]
  omega

/-- Monotone order equivalence for `staircaseStart`. -/
theorem staircaseStart_le_iff {k m : ℕ} : staircaseStart k ≤ staircaseStart m ↔ k ≤ m :=
  staircaseStart_strictMono.le_iff_le

/-- Each index `k` is at most `staircaseStart k`. -/
theorem self_le_staircaseStart (k : ℕ) : k ≤ staircaseStart k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [staircaseStart_succ]
    omega

/-- Block index `k` containing step `n` in the staircase construction. -/
def staircaseIdx (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ staircaseStart k ≤ n) n

/-- Definitional unfolding of `staircaseIdx`. -/
theorem staircaseIdx_def (n : ℕ) :
    staircaseIdx n = Nat.findGreatest (fun k ↦ staircaseStart k ≤ n) n := by
  rfl

/-- Lower bound `staircaseStart (staircaseIdx n) ≤ n`. -/
theorem staircaseStart_staircaseIdx_le (n : ℕ) :
    staircaseStart (staircaseIdx n) ≤ n := by
  rw [staircaseIdx_def]
  exact Nat.findGreatest_spec (P := fun k ↦ staircaseStart k ≤ n) (Nat.zero_le n) (by simp)

/-- Upper bound `n < staircaseStart (staircaseIdx n + 1)`. -/
theorem lt_staircaseStart_staircaseIdx_succ (n : ℕ) :
    n < staircaseStart (staircaseIdx n + 1) := by
  by_contra hnot
  have hle : staircaseStart (staircaseIdx n + 1) ≤ n := not_lt.mp hnot
  have hbound : staircaseIdx n + 1 ≤ n :=
    (self_le_staircaseStart (staircaseIdx n + 1)).trans hle
  have hnot_p : ¬ staircaseStart (staircaseIdx n + 1) ≤ n := by
    rw [staircaseIdx_def]
    exact Nat.findGreatest_is_greatest
      (P := fun k ↦ staircaseStart k ≤ n) (Nat.lt_succ_self _) hbound
  exact hnot_p hle

/-- Characterization `staircaseIdx n = k ↔ staircaseStart k ≤ n ∧ n < staircaseStart (k + 1)`. -/
theorem staircaseIdx_eq_iff (n k : ℕ) :
    staircaseIdx n = k ↔ staircaseStart k ≤ n ∧ n < staircaseStart (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨staircaseStart_staircaseIdx_le n, lt_staircaseStart_staircaseIdx_succ n⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : staircaseIdx n + 1 ≤ k := hlt
      have := (lt_staircaseStart_staircaseIdx_succ n).trans_le (staircaseStart_le_iff.mpr hlt')
      omega
    · have hgt' : k + 1 ≤ staircaseIdx n := hgt
      have := h2.trans_le
        ((staircaseStart_le_iff.mpr hgt').trans (staircaseStart_staircaseIdx_le n))
      omega

/-- Concrete staircase recursive parent sequence where vertex `staircaseStart k = k * (k + 1) / 2`
gets `k + 1` children at steps `n ∈ [staircaseStart k, staircaseStart (k + 1))` and none
thereafter. -/
def staircaseParentSeq : RecursiveParentSeq := fun n ↦
  ⟨staircaseStart (staircaseIdx n), Nat.lt_succ_of_le (staircaseStart_staircaseIdx_le n)⟩

/-- Definitional unfolding of `staircaseParentSeq`. -/
theorem staircaseParentSeq_def (n : ℕ) :
    staircaseParentSeq n =
      ⟨staircaseStart (staircaseIdx n),
        Nat.lt_succ_of_le (staircaseStart_staircaseIdx_le n)⟩ := by
  rfl

/-- Coerced parent index `(staircaseParentSeq n : ℕ)` at step `n`. -/
@[simp] theorem staircaseParentSeq_val (n : ℕ) :
    (staircaseParentSeq n : ℕ) = staircaseStart (staircaseIdx n) := by
  rfl

/-- Every vertex `u` has uniformly bounded out-degree at most `staircaseStart (u + 1)` in
`staircaseParentSeq`. -/
theorem recursiveOutDegree_staircaseParentSeq_le (n u : ℕ) :
    recursiveOutDegree staircaseParentSeq n u ≤ staircaseStart (u + 1) := by
  have hsub : (Finset.range n).filter (fun m ↦ (staircaseParentSeq m : ℕ) = u) ⊆
      Finset.range (staircaseStart (u + 1)) := by
    intro m hm
    have hmu : staircaseStart (staircaseIdx m) = u := by
      simpa using (Finset.mem_filter.mp hm).2
    have hle : staircaseIdx m + 1 ≤ u + 1 :=
      Nat.add_le_add_right (hmu ▸ self_le_staircaseStart (staircaseIdx m)) 1
    exact Finset.mem_range.mpr
      ((lt_staircaseStart_staircaseIdx_succ m).trans_le (staircaseStart_le_iff.mpr hle))
  rw [recursiveOutDegree_def]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

/-- Every vertex in `staircaseParentSeq` has finite asymptotic out-degree (`< ⊤`). -/
theorem recursiveOutDegreeInf_staircaseParentSeq_lt_top (u : ℕ) :
    recursiveOutDegreeInf staircaseParentSeq u < ⊤ := by
  rw [recursiveOutDegreeInf_eq_iSup]
  refine (iSup_le fun n ↦ ?_).trans_lt (ENat.natCast_lt_top (staircaseStart (u + 1)))
  exact Nat.cast_le.mpr (recursiveOutDegree_staircaseParentSeq_le n u)

/-- Once step `n ≥ staircaseStart (k + 1)` is reached, vertex `staircaseStart k` has exact
out-degree `k + 1` in `staircaseParentSeq`. -/
theorem recursiveOutDegree_staircaseParentSeq_of_ge {k n : ℕ}
    (hn : staircaseStart (k + 1) ≤ n) :
    recursiveOutDegree staircaseParentSeq n (staircaseStart k) = k + 1 := by
  rw [recursiveOutDegree_def]
  have hfilt : (Finset.range n).filter (fun m ↦ (staircaseParentSeq m : ℕ) = staircaseStart k) =
      Finset.Ico (staircaseStart k) (staircaseStart (k + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, staircaseParentSeq_val,
      staircaseStart_strictMono.injective.eq_iff, staircaseIdx_eq_iff, Finset.mem_Ico]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.trans_le hn, h1, h2⟩⟩
  rw [hfilt, Nat.card_Ico, staircaseStart_succ, Nat.add_sub_cancel_left]

/-- The maximum out-degree in `staircaseParentSeq` diverges to infinity. -/
theorem tendsto_sup_recursiveOutDegree_staircaseParentSeq :
    Tendsto (fun n ↦ (Finset.range (n + 1)).sup (recursiveOutDegree staircaseParentSeq n))
      atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  refine Filter.eventually_atTop.mpr ⟨staircaseStart (M + 1), fun n hn ↦ ?_⟩
  have hlt : staircaseStart M < n + 1 :=
    (staircaseStart_strictMono (Nat.lt_succ_self M)).trans_le (hn.trans (Nat.le_succ n))
  have hle_sup : recursiveOutDegree staircaseParentSeq n (staircaseStart M) ≤
      (Finset.range (n + 1)).sup (recursiveOutDegree staircaseParentSeq n) :=
    Finset.le_sup (f := recursiveOutDegree staircaseParentSeq n) (Finset.mem_range.mpr hlt)
  rw [recursiveOutDegree_staircaseParentSeq_of_ge hn] at hle_sup
  exact (Nat.le_succ M).trans hle_sup

/-- The staircase parent sequence has no persistent hub, even though every vertex has finite
asymptotic out-degree. -/
theorem not_hasPersistentHub_staircase : ¬ HasPersistentHub staircaseParentSeq := by
  rintro ⟨u, hu⟩
  obtain ⟨N, hN⟩ := (isPersistentHub_iff_forall_le staircaseParentSeq u).mp hu
  let B := staircaseStart (u + 1)
  let n := max N (staircaseStart (B + 1))
  have h1 : B + 1 ≤ recursiveOutDegree staircaseParentSeq n (staircaseStart B) := by
    rw [recursiveOutDegree_staircaseParentSeq_of_ge (le_max_right N (staircaseStart (B + 1)))]
  have h2 : recursiveOutDegree staircaseParentSeq n (staircaseStart B) ≤
      recursiveOutDegree staircaseParentSeq n u :=
    hN n (le_max_left N _) (staircaseStart B)
  have h3 : recursiveOutDegree staircaseParentSeq n u ≤ B :=
    recursiveOutDegree_staircaseParentSeq_le n u
  omega

/-! ### 3. Asymptotic Degree Bound from Persistence -/

/-- If `recursiveTreeGraph ρ` is locally finite and `ρ` has a persistent hub, then the asymptotic
out-degrees `recursiveOutDegreeInf ρ v` are uniformly bounded above across all `v : ℕ`. -/
theorem exists_le_recursiveOutDegreeInf_of_hasPersistentHub
    {ρ : RecursiveParentSeq} (hlf : Nonempty (recursiveTreeGraph ρ).LocallyFinite)
    (hph : HasPersistentHub ρ) :
    ∃ L : ℕ, ∀ v : ℕ, recursiveOutDegreeInf ρ v ≤ (L : ℕ∞) := by
  have hfin : ∀ m : ℕ, recursiveOutDegreeInf ρ m < ⊤ :=
    (nonempty_locallyFinite_recursiveTreeGraph_iff ρ).mp hlf
  obtain ⟨u, hu⟩ := hph
  obtain ⟨N, hN⟩ := (isPersistentHub_iff_forall_le ρ u).mp hu
  refine ⟨(recursiveOutDegreeInf ρ u).toNat, fun v ↦ ?_⟩
  rw [ENat.natCast_toNat (hfin u).ne, recursiveOutDegreeInf_eq_iSup ρ v,
    recursiveOutDegreeInf_eq_iSup ρ u]
  refine iSup_le fun n ↦ ?_
  have hle : recursiveOutDegree ρ n v ≤ recursiveOutDegree ρ (max n N) u :=
    (recursiveOutDegree_mono ρ v (le_max_left n N)).trans (hN (max n N) (le_max_right n N) v)
  exact (Nat.cast_le.mpr hle).trans
    (le_iSup (fun k : ℕ ↦ (recursiveOutDegree ρ k u : ℕ∞)) (max n N))

/-! ### 4. Pure-Birth CMJ Bounded-Word Finiteness Lemma -/

private def negExp (θ : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ∞ then 0 else ENNReal.ofReal (Real.exp (-θ * x.toReal))

private lemma negExp_coe (θ : ℝ) (r : ℝ≥0) :
    negExp θ (r : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-θ * (r : ℝ))) := by
  simp [negExp]

private lemma negExp_zero (θ : ℝ) : negExp θ 0 = 1 := by
  rw [← ENNReal.coe_zero, negExp_coe]
  simp

@[fun_prop] private lemma measurable_negExp (θ : ℝ) : Measurable (negExp θ) :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (by fun_prop)

private lemma negExp_anti {θ : ℝ} (hθ : 0 ≤ θ) : Antitone (negExp θ) := by
  intro x y hxy
  by_cases hy : y = ∞
  · subst hy; simp [negExp]
  · have hx : x ≠ ∞ := ne_top_of_le_ne_top hy hxy
    simp only [negExp, hx, hy, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (ENNReal.toReal_mono hy hxy) (neg_nonpos.mpr hθ)))

private lemma negExp_add (θ : ℝ) (x y : ℝ≥0∞) :
    negExp θ (x + y) = negExp θ x * negExp θ y := by
  by_cases hx : x = ∞
  · subst hx; simp [negExp]
  · by_cases hy : y = ∞
    · subst hy; simp [negExp]
    · have hxy : x + y ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hx, hy⟩
      simp only [negExp, hx, hy, hxy, ↓reduceIte]
      rw [ENNReal.toReal_add hx hy, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private lemma lintegral_negExp_occurrenceTime_le {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    {θ : ℝ} (hθ : 0 ≤ θ) (i : ℕ) :
    ∫⁻ ν, negExp θ (ν.occurrenceTime i) ∂pureBirthLaw f ≤
      ENNReal.ofReal (f 0 / (f 0 + θ)) := by
  have _ : IsProbabilityMeasure (pureBirthLaw f) := isProbabilityMeasure_pureBirthLaw hf
  have _ : IsProbabilityMeasure (expMeasure (f 0)) := isProbabilityMeasure_expMeasure (hf 0)
  have hae : ∀ᵐ ν ∂pureBirthLaw f,
      negExp θ (ν.occurrenceTime i) ≤
        ENNReal.ofReal (Real.exp (-θ * (pureBirthInterarrival ν 0 : ℝ))) := by
    filter_upwards [ae_occurrenceTime_pureBirthLaw_eq_sum hf] with ν hν
    have hle0 : pureBirthInterarrival ν 0 ≤
        ∑ j ∈ Finset.range (i + 1), pureBirthInterarrival ν j :=
      Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.zero_lt_succ i))
    have hle_occ : ((pureBirthInterarrival ν 0 : ℝ≥0) : ℝ≥0∞) ≤ ν.occurrenceTime i := by
      rw [hν i]; exact ENNReal.coe_le_coe.mpr hle0
    exact (negExp_anti hθ hle_occ).trans_eq (negExp_coe θ _)
  have hlaw := hasLaw_coe_interarrival_pureBirthLaw hf 0
  have hmeas_coe : Measurable fun ν : Measure ℝ≥0 ↦ (pureBirthInterarrival ν 0 : ℝ) :=
    NNReal.continuous_coe.measurable.comp (measurable_pureBirthInterarrival 0)
  have hmap_int :
      ∫⁻ ν, ENNReal.ofReal (Real.exp (-θ * (pureBirthInterarrival ν 0 : ℝ))) ∂pureBirthLaw f =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-θ * x)) ∂expMeasure (f 0) := by
    rw [← hlaw.map_eq, lintegral_map (by fun_prop) hmeas_coe]
  have hlt : -θ < f 0 := by linarith [hf 0]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) (expMeasure (f 0)) :=
    (integrable_exp_mul_expMeasure_iff (hf 0)).mpr hlt
  have hmgf : ∫ x : ℝ, Real.exp (-θ * x) ∂expMeasure (f 0) = f 0 / (f 0 + θ) := by
    change mgf id (expMeasure (f 0)) (-θ) = _
    rw [mgf_id_expMeasure (hf 0) hlt, sub_neg_eq_add]
  refine (lintegral_mono_ae hae).trans_eq (hmap_int.trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hmgf]

private lemma lintegral_negExp_clusterBirthTime_le {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    {θ : ℝ} (hθ : 0 ≤ θ) (w : List ℕ) :
    ∫⁻ ω, negExp θ (clusterBirthTime ω w) ∂cmjLaw (pureBirthLaw f) ≤
      (ENNReal.ofReal (f 0 / (f 0 + θ))) ^ w.length := by
  have _ : IsProbabilityMeasure (pureBirthLaw f) := isProbabilityMeasure_pureBirthLaw hf
  induction w using List.reverseRecOn with
  | nil =>
    simp [negExp_zero]
  | append_singleton u i ih =>
    have hsplit : (fun ω : List ℕ → Measure ℝ≥0 ↦ negExp θ (clusterBirthTime ω (u ++ [i]))) =
        (fun ω ↦ negExp θ ((ω []).occurrenceTime i)) *
          (fun ω ↦ negExp θ (clusterBirthTime (clusterSubtree i ω) u)) := by
      ext ω
      simp only [Pi.mul_apply, clusterBirthTime_append_singleton, negExp_add]
    have hm1 : Measurable fun ω : List ℕ → Measure ℝ≥0 ↦ negExp θ ((ω []).occurrenceTime i) :=
      (measurable_negExp θ).comp
        ((Measure.measurable_occurrenceTime i).comp (measurable_pi_apply []))
    have hm2 : Measurable fun ω : List ℕ → Measure ℝ≥0 ↦
        negExp θ (clusterBirthTime (clusterSubtree i ω) u) :=
      (measurable_negExp θ).comp
        ((measurable_clusterBirthTime u).comp (measurable_clusterSubtree i))
    have hind : IndepFun
        (fun ω : List ℕ → Measure ℝ≥0 ↦ negExp θ ((ω []).occurrenceTime i))
        (fun ω : List ℕ → Measure ℝ≥0 ↦ negExp θ (clusterBirthTime (clusterSubtree i ω) u))
        (cmjLaw (pureBirthLaw f)) :=
      (indepFun_root_single_clusterSubtree_cmjLaw (pureBirthLaw f) i).comp
        ((measurable_negExp θ).comp (Measure.measurable_occurrenceTime i))
        ((measurable_negExp θ).comp (measurable_clusterBirthTime u))
    have hfac1 : ∫⁻ ω, negExp θ ((ω []).occurrenceTime i) ∂cmjLaw (pureBirthLaw f) ≤
        ENNReal.ofReal (f 0 / (f 0 + θ)) := by
      have hmap : (cmjLaw (pureBirthLaw f)).map (fun ω : List ℕ → Measure ℝ≥0 ↦ ω []) =
          pureBirthLaw f := by
        rw [cmjLaw_def, Measure.infinitePi_map_eval]
      have heq : ∫⁻ ω, negExp θ ((ω []).occurrenceTime i) ∂cmjLaw (pureBirthLaw f) =
          ∫⁻ ν, negExp θ (ν.occurrenceTime i)
            ∂(cmjLaw (pureBirthLaw f)).map (fun ω : List ℕ → Measure ℝ≥0 ↦ ω []) :=
        (lintegral_map (f := fun ν : Measure ℝ≥0 ↦ negExp θ (ν.occurrenceTime i))
          (g := fun ω : List ℕ → Measure ℝ≥0 ↦ ω [])
          ((measurable_negExp θ).comp (Measure.measurable_occurrenceTime i))
          (measurable_pi_apply [])).symm
      rw [hmap] at heq
      exact heq.trans_le (lintegral_negExp_occurrenceTime_le hf hθ i)
    have hfac2 :
        ∫⁻ ω, negExp θ (clusterBirthTime (clusterSubtree i ω) u) ∂cmjLaw (pureBirthLaw f) ≤
          (ENNReal.ofReal (f 0 / (f 0 + θ))) ^ u.length := by
      have hmp := measurePreserving_clusterSubtree_cmjLaw (pureBirthLaw f) i
      have heq :
          ∫⁻ ω, negExp θ (clusterBirthTime (clusterSubtree i ω) u) ∂cmjLaw (pureBirthLaw f) =
            ∫⁻ ω', negExp θ (clusterBirthTime ω' u)
              ∂(cmjLaw (pureBirthLaw f)).map (clusterSubtree i) :=
        (lintegral_map (f := fun ω' : List ℕ → Measure ℝ≥0 ↦ negExp θ (clusterBirthTime ω' u))
          (g := clusterSubtree i)
          ((measurable_negExp θ).comp (measurable_clusterBirthTime u))
          (measurable_clusterSubtree i)).symm
      rw [hmp.map_eq] at heq
      exact heq.trans_le ih
    rw [hsplit, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind,
      List.length_append, List.length_singleton, pow_succ']
    exact mul_le_mul' hfac1 hfac2

private def boundedWordLenEquiv (L d : ℕ) :
    (Fin d → Fin L) ≃ {w : List ℕ // w.length = d ∧ ∀ a ∈ w, a < L} where
  toFun g := ⟨List.ofFn (fun i : Fin d ↦ (g i).1), List.length_ofFn, fun a ha ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (g i).2⟩
  invFun w := fun i : Fin d ↦
    ⟨w.1[i.1]'(Nat.lt_of_lt_of_eq i.2 w.2.1.symm), w.2.2 _ (List.getElem_mem _)⟩
  left_inv g := by
    ext i
    simp
  right_inv w := by
    rcases w with ⟨w, hlen, hw⟩
    ext : 1
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
    simp

private def boundedWordSigmaEquiv (L : ℕ) :
    (Σ d : ℕ, Fin d → Fin L) ≃ {w : List ℕ // ∀ a ∈ w, a < L} :=
  (Equiv.sigmaCongrRight (boundedWordLenEquiv L)).trans
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩
      invFun := fun w ↦ ⟨w.1.length, w.1, rfl, w.2⟩
      left_inv := fun ⟨_, _, rfl, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma ae_tsum_negExp_boundedWord_lt_top {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) {L : ℕ}
    (hL : 1 ≤ L) :
    ∀ᵐ ω ∂cmjLaw (pureBirthLaw f),
      (∑' w : {w : List ℕ // ∀ a ∈ w, a < L},
        negExp (2 * (L : ℝ) * f 0) (clusterBirthTime ω w.1)) < ∞ := by
  let θ : ℝ := 2 * (L : ℝ) * f 0
  have hθ : 0 < θ := mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hL)) (hf 0)
  let W := {w : List ℕ // ∀ a ∈ w, a < L}
  have _ : Countable W := Subtype.countable
  have hmeas_sum : Measurable fun ω : List ℕ → Measure ℝ≥0 ↦
      ∑' w : W, negExp θ (clusterBirthTime ω w.1) :=
    Measurable.tsum fun w ↦ (measurable_negExp θ).comp (measurable_clusterBirthTime w.1)
  refine ae_lt_top hmeas_sum (ne_of_lt ?_)
  change (∫⁻ ω : List ℕ → Measure ℝ≥0,
    ∑' w : W, negExp θ (clusterBirthTime ω w.1) ∂cmjLaw (pureBirthLaw f)) < ∞
  rw [lintegral_tsum
    (f := fun (w : W) (ω : List ℕ → Measure ℝ≥0) ↦ negExp θ (clusterBirthTime ω w.1))
    fun w ↦ ((measurable_negExp θ).comp (measurable_clusterBirthTime w.1)).aemeasurable]
  rw [← (boundedWordSigmaEquiv L).tsum_eq, tsum_sigma']
  have hratio_le : (L : ℝ) * (f 0 / (f 0 + θ)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (add_pos (hf 0) hθ) two_pos]
    dsimp only [θ]
    linarith [hf 0]
  have hd_le : ∀ d : ℕ,
      (∑' g : Fin d → Fin L,
        ∫⁻ ω, negExp θ (clusterBirthTime ω ((boundedWordSigmaEquiv L) ⟨d, g⟩).1)
          ∂cmjLaw (pureBirthLaw f)) ≤
        (2⁻¹ : ℝ≥0∞) ^ d := by
    intro d
    have hlen : ∀ g : Fin d → Fin L, ((boundedWordSigmaEquiv L) ⟨d, g⟩).1.length = d :=
      fun _ ↦ List.length_ofFn
    calc (∑' g : Fin d → Fin L,
            ∫⁻ ω, negExp θ (clusterBirthTime ω ((boundedWordSigmaEquiv L) ⟨d, g⟩).1)
              ∂cmjLaw (pureBirthLaw f))
        ≤ ∑' _g : Fin d → Fin L, (ENNReal.ofReal (f 0 / (f 0 + θ))) ^ d :=
          tsum_le_tsum fun g ↦
            (lintegral_negExp_clusterBirthTime_le hf hθ.le _).trans_eq (by rw [hlen g])
      _ = ((L : ℝ≥0∞) * ENNReal.ofReal (f 0 / (f 0 + θ))) ^ d := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ d := by
          gcongr
          rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
          refine (ENNReal.ofReal_le_ofReal hratio_le).trans_eq ?_
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
            one_div]
  refine (tsum_le_tsum hd_le).trans_lt ?_
  rw [ENNReal.tsum_geometric]
  norm_num

/-- **Pure-birth CMJ bounded-word finiteness**: under `cmjLaw (pureBirthLaw f)` with `f > 0`,
almost surely for all `L, T : ℕ`, only finitely many Ulam–Harris words with child indices `< L`
have birth time at most `T`. -/
theorem ae_finite_words_bounded_pureBirthLaw {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    ∀ᵐ ω ∂cmjLaw (pureBirthLaw f),
      ∀ L T : ℕ, {w : List ℕ | (∀ a ∈ w, a < L) ∧ clusterBirthTime ω w ≤ (T : ℝ≥0∞)}.Finite := by
  have hae_pos : ∀ L : ℕ, 1 ≤ L →
      ∀ᵐ ω ∂cmjLaw (pureBirthLaw f),
        (∑' w : {w : List ℕ // ∀ a ∈ w, a < L},
          negExp (2 * (L : ℝ) * f 0) (clusterBirthTime ω w.1)) < ∞ :=
    fun _ hL ↦ ae_tsum_negExp_boundedWord_lt_top hf hL
  have hall : ∀ᵐ ω ∂cmjLaw (pureBirthLaw f),
      ∀ L : ℕ, 1 ≤ L →
        (∑' w : {w : List ℕ // ∀ a ∈ w, a < L},
          negExp (2 * (L : ℝ) * f 0) (clusterBirthTime ω w.1)) < ∞ := by
    rw [ae_all_iff]
    intro L
    by_cases hL : 1 ≤ L
    · exact (hae_pos L hL).mono fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ hL' ↦ absurd hL' hL
  filter_upwards [hall] with ω hω L T
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine (Set.finite_singleton ([] : List ℕ)).subset fun w hw ↦ ?_
    cases w with
    | nil => rfl
    | cons a _ => exact absurd (hw.1 a (by simp)) (Nat.not_lt_zero a)
  · let θ : ℝ := 2 * (L : ℝ) * f 0
    have hθ : 0 < θ := mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hL)) (hf 0)
    let W := {w : List ℕ // ∀ a ∈ w, a < L}
    let S : Set W := {w : W | clusterBirthTime ω w.1 ≤ (T : ℝ≥0∞)}
    have himg : {w : List ℕ | (∀ a ∈ w, a < L) ∧ clusterBirthTime ω w ≤ (T : ℝ≥0∞)} =
        Subtype.val '' S := by
      ext w
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨w, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ ↦ ⟨h1, h2⟩⟩
    rw [himg]
    refine Set.Finite.image Subtype.val ?_
    by_contra hinf
    have hinf' : S.Infinite := hinf
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-θ * (T : ℝ)))
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hc_top : c ≠ ∞ := ENNReal.ofReal_ne_top
    let M : ℝ≥0∞ := ∑' w : W, negExp θ (clusterBirthTime ω w.1)
    have hM_lt : M < ∞ := hω L hL
    have hdiv_lt : M / c < ∞ := ENNReal.div_lt_top hM_lt.ne hc_pos.ne'
    let N : ℕ := ⌊(M / c).toNNReal⌋₊ + 1
    have hM_bound : M < (N : ℝ≥0∞) * c := by
      rw [← ENNReal.div_lt_iff (Or.inl hc_pos.ne') (Or.inl hc_top),
        ← ENNReal.coe_toNNReal hdiv_lt.ne]
      exact_mod_cast Nat.lt_floor_add_one (M / c).toNNReal
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq N
    have hsum_ge : (N : ℝ≥0∞) * c ≤ M := by
      calc (N : ℝ≥0∞) * c
          = ∑ _w ∈ F, c := by simp [hFcard]
        _ ≤ ∑ w ∈ F, negExp θ (clusterBirthTime ω w.1) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hwT : clusterBirthTime ω w.1 ≤ (T : ℝ≥0∞) := hFS hw
            have hw_ne : clusterBirthTime ω w.1 ≠ ∞ := (hwT.trans_lt ENNReal.coe_lt_top).ne
            have htoReal : (clusterBirthTime ω w.1).toReal ≤ (T : ℝ) :=
              ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg T)
                (hwT.trans_eq (ENNReal.ofReal_natCast T).symm)
            simp only [negExp, hw_ne, ↓reduceIte, c]
            exact ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htoReal (neg_nonpos.mpr hθ.le)))
        _ ≤ ∑' w : W, negExp θ (clusterBirthTime ω w.1) := sum_le_tsum F
    exact not_lt_of_ge hsum_ge hM_bound

/-! ### 5. Main Non-Persistence Criterion -/

private lemma measurableSet_nonempty_locallyFinite_recursiveTreeGraph :
    MeasurableSet {ρ : RecursiveParentSeq | Nonempty (recursiveTreeGraph ρ).LocallyFinite} := by
  have heq : {ρ : RecursiveParentSeq | Nonempty (recursiveTreeGraph ρ).LocallyFinite} =
      ⋂ m : ℕ, ⋃ B : ℕ, ⋂ n : ℕ, {ρ : RecursiveParentSeq | recursiveOutDegree ρ n m ≤ B} := by
    ext ρ
    simp only [mem_ofPred_eq, nonempty_locallyFinite_recursiveTreeGraph_iff,
      mem_iInter, mem_iUnion]
    refine forall_congr' fun m ↦ ⟨fun hlt ↦ ⟨(recursiveOutDegreeInf ρ m).toNat, fun n ↦ ?_⟩,
      fun ⟨B, hB⟩ ↦ ?_⟩
    · have hle : (recursiveOutDegree ρ n m : ℕ∞) ≤ recursiveOutDegreeInf ρ m := by
        rw [recursiveOutDegreeInf_eq_iSup]
        exact le_iSup (fun k : ℕ ↦ (recursiveOutDegree ρ k m : ℕ∞)) n
      rw [← ENat.natCast_toNat hlt.ne] at hle
      exact Nat.cast_le.mp hle
    · rw [recursiveOutDegreeInf_eq_iSup]
      exact (iSup_le fun n ↦ Nat.cast_le.mpr (hB n)).trans_lt (ENat.natCast_lt_top B)
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun B ↦ MeasurableSet.iInter fun n ↦
    measurableSet_le (measurable_recursiveOutDegree n m) measurable_const

/-- **Absence of persistent hubs in explosive divergent-reciprocal preferential attachment trees**
(`arXiv:2604.15007`, Section 2): if `f : ℕ → ℝ` satisfies `f k > 0` for all `k`,
`∑' k, (f k)⁻¹ = ∞` (`¬ Summable fun k ↦ (f k)⁻¹`), and `IsExplosiveCMJ (pureBirthLaw f)`, then
for `preferentialAttachmentLaw f`-almost every parent trajectory `ρ`, the generalised preferential
attachment tree has no persistent hub (`¬ HasPersistentHub ρ`). -/
theorem ae_not_hasPersistentHub_of_not_summable_inv_of_isExplosiveCMJ
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (hdiv : ¬ Summable fun k ↦ (f k)⁻¹)
    (hexp : IsExplosiveCMJ (pureBirthLaw f)) :
    ∀ᵐ ρ ∂preferentialAttachmentLaw f, ¬ HasPersistentHub ρ := by
  have _ : IsProbabilityMeasure (pureBirthLaw f) := isProbabilityMeasure_pureBirthLaw hf
  have hmeas_not : MeasurableSet {ρ : RecursiveParentSeq | ¬ HasPersistentHub ρ} :=
    measurableSet_hasPersistentHub.compl
  rw [← map_cmjChronParent_pureBirthLaw hf,
    ae_map_iff measurable_cmjChronParent.aemeasurable hmeas_not]
  have hae_exp : ∀ᵐ ω ∂cmjLaw (pureBirthLaw f), cmjExplosionTime ω < ∞ :=
    (isExplosiveCMJ_iff_ae (pureBirthLaw f)).mp hexp
  have hae_lf : ∀ᵐ ω ∂cmjLaw (pureBirthLaw f),
      Nonempty (recursiveTreeGraph (cmjChronParent ω)).LocallyFinite := by
    rw [← ae_map_iff measurable_cmjChronParent.aemeasurable
        measurableSet_nonempty_locallyFinite_recursiveTreeGraph,
      map_cmjChronParent_pureBirthLaw hf]
    exact (iyer_preferential_attachment_no_infinite_stars_unique_ray hf hdiv hexp).mono
      fun _ h ↦ h.1
  filter_upwards [ae_isRegularCMJConfig_pureBirthLaw hf, hae_exp, hae_lf,
    ae_finite_words_bounded_pureBirthLaw hf] with ω hreg hexp_ω hlf_ω hfin_words hph
  obtain ⟨L, hL⟩ := exists_le_recursiveOutDegreeInf_of_hasPersistentHub hlf_ω hph
  let T : ℕ := ⌊(cmjExplosionTime ω).toNNReal⌋₊ + 1
  have hexp_lt_T : cmjExplosionTime ω < (T : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hexp_ω.ne]
    exact_mod_cast Nat.lt_floor_add_one (cmjExplosionTime ω).toNNReal
  have hchron_bound : ∀ n : ℕ, ∀ a ∈ cmjChronVertex ω n, a < L + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [cmjChronVertex_zero]
        simp
      | succ k =>
        rw [cmjChronVertex_succ hreg k]
        let v := (cmjChronParent ω k).1
        have hv_lt : v < k + 1 := (cmjChronParent ω k).isLt
        rw [List.forall_mem_cons]
        refine ⟨?_, ih v hv_lt⟩
        have hdeg_le : (recursiveOutDegree (cmjChronParent ω) k v : ℕ∞) ≤ (L : ℕ∞) := by
          refine le_trans ?_ (hL v)
          rw [recursiveOutDegreeInf_eq_iSup]
          exact le_iSup (fun m : ℕ ↦ (recursiveOutDegree (cmjChronParent ω) m v : ℕ∞)) k
        exact Nat.lt_succ_of_le (Nat.cast_le.mp hdeg_le)
  have hsub : {w : List ℕ | clusterBirthTime ω w < cmjExplosionTime ω} ⊆
      {w : List ℕ | (∀ a ∈ w, a < L + 1) ∧ clusterBirthTime ω w ≤ (T : ℝ≥0∞)} := by
    intro w hw
    obtain ⟨n, _, rfl⟩ := (bijOn_cmjChronVertex hreg).surjOn hw
    exact ⟨hchron_bound n, (hw.trans hexp_lt_T).le⟩
  have hfin_pre : {w : List ℕ | clusterBirthTime ω w < cmjExplosionTime ω}.Finite :=
    (hfin_words (L + 1) T).subset hsub
  have hinf_pre : {w : List ℕ | clusterBirthTime ω w < cmjExplosionTime ω}.Infinite :=
    (Set.infinite_univ.image (cmjChronVertex_injective hreg).injOn).mono
      (Set.image_subset_iff.mpr fun n _ ↦ (bijOn_cmjChronVertex hreg).mapsTo (Set.mem_univ n))
  exact hinf_pre hfin_pre

end Papers.arxiv_2604_15007
