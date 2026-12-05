module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Khan, Arthur Paul Pedersen, Maxwell
   B. Stinchcombe, "Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by
   Countable Additivity on Conditional Hitting Times", arXiv:2609.20683,
   https://arxiv.org/abs/2609.20683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import Papers.arxiv_2609_20683.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counterexample Construction: Shells, Components, and Companion Measures

Formalizes the geometric and measure-theoretic construction on Cantor space `ℕ → Bool` under
standard Lean axioms: limit path, shells, distinguished paths, zero-cylinders, diffuse shell
measures, countably additive component, atom posterior bound, free-ultrafilter charge, mixed
probability charge, shell estimate, and companion posterior reduction.

## Source correspondence

Subsections 5.2 and 5.4–5.7 of
`arXiv:2609.20683` (`main.tex`), with 0-based `k : ℕ` for the paper's `k + 1 ≥ 1`:
, , ,
, , and .

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory (BoundedCharge)
open scoped ENNReal Function symmDiff

namespace Papers.arxiv_2609_20683

/-! ### 1. Paths, shells, and shell measures -/

/-- The all-zero limit path `0^∞` in Cantor space `ℕ → Bool`. -/
def limitPath : ℕ → Bool := fun _ ↦ false

/-- Evaluation of `limitPath`. -/
@[simp] theorem limitPath_apply (i : ℕ) : limitPath i = false := rfl

/-- The `k`-th clopen shell `[0^k 1]` of paths whose first `true` coordinate is at index `k`. -/
def shell (k : ℕ) : Set (ℕ → Bool) :=
  PiNat.wordCylinder (List.replicate k false ++ [true])

/-- Membership characterization of `shell k`. -/
theorem mem_shell_iff {k : ℕ} {ω : ℕ → Bool} :
    ω ∈ shell k ↔ (∀ i < k, ω i = false) ∧ ω k = true := by
  rw [shell, PiNat.mem_wordCylinder_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨h0, h1⟩ i hi ↦ ?_⟩
  · have h' := h i (by simp; omega)
    rwa [List.getElem_append_left (by simpa), List.getElem_replicate] at h'
  · have h' := h k (by simp)
    simpa [List.getElem_append_right] using h'
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi : i < k + 1) with hlt | rfl
    · rw [List.getElem_append_left (by simpa), List.getElem_replicate]; exact h0 i hlt
    · simpa [List.getElem_append_right] using h1

/-- The `k`-th distinguished path `0^k 1 0^∞` in `shell k`. -/
def distinguishedPath (k : ℕ) : ℕ → Bool := fun i ↦ decide (i = k)

/-- Evaluation of `distinguishedPath`. -/
@[simp] theorem distinguishedPath_apply (k i : ℕ) : distinguishedPath k i = decide (i = k) := rfl

/-- The clopen cylinder `[0^n]` of paths starting with `n` zeros. -/
def zeroCylinder (n : ℕ) : Set (ℕ → Bool) := PiNat.wordCylinder (List.replicate n false)

/-- Membership characterization of `zeroCylinder n`. -/
theorem mem_zeroCylinder_iff {n : ℕ} {ω : ℕ → Bool} :
    ω ∈ zeroCylinder n ↔ ∀ i < n, ω i = false := by simp [zeroCylinder, PiNat.mem_wordCylinder_iff]

/-- The countable set of all distinguished paths. -/
def distinguishedSet : Set (ℕ → Bool) := Set.range distinguishedPath

/-- Membership characterization of `distinguishedSet`. -/
theorem mem_distinguishedSet_iff {ω : ℕ → Bool} :
    ω ∈ distinguishedSet ↔ ∃ k : ℕ, distinguishedPath k = ω := Iff.rfl

/-- Concatenation shift mapping `ℕ → Bool` onto `shell k` by prepending `0^k 1`. -/
def shellShift (k : ℕ) (x : ℕ → Bool) : ℕ → Bool :=
  PiNat.prependWord (List.replicate k false ++ [true]) x

/-- Diffuse fair-coin shell measure on `shell k`, pushforward of `fairCoinMeasure`. -/
noncomputable def shellMeasure (k : ℕ) : Measure (ℕ → Bool) :=
  MeasureTheory.fairCoinMeasure.map (shellShift k)

/-- Every shell `shell k` is clopen. -/
theorem isClopen_shell (k : ℕ) : IsClopen (shell k) := PiNat.isClopen_wordCylinder _

/-- Every shell `shell k` is Borel measurable. -/
theorem measurableSet_shell (k : ℕ) : MeasurableSet (shell k) :=
  (isClopen_shell k).isOpen.measurableSet

/-- Every zero-cylinder `zeroCylinder n` is clopen. -/
theorem isClopen_zeroCylinder (n : ℕ) : IsClopen (zeroCylinder n) := PiNat.isClopen_wordCylinder _

/-- Every zero-cylinder `zeroCylinder n` is Borel measurable. -/
theorem measurableSet_zeroCylinder (n : ℕ) : MeasurableSet (zeroCylinder n) :=
  (isClopen_zeroCylinder n).isOpen.measurableSet

/-- `zeroCylinder n` coincides with the length-`n` cylinder around `limitPath`. -/
theorem zeroCylinder_eq_cylinder_limitPath (n : ℕ) :
    zeroCylinder n = PiNat.cylinder limitPath n := by
  ext ω; simp [mem_zeroCylinder_iff, PiNat.mem_cylinder_iff]

/-- `limitPath` belongs to every `zeroCylinder n`. -/
theorem limitPath_mem_zeroCylinder (n : ℕ) : limitPath ∈ zeroCylinder n :=
  mem_zeroCylinder_iff.2 fun _ _ ↦ rfl

/-- The distinguished paths are pairwise distinct. -/
theorem distinguishedPath_injective : Function.Injective distinguishedPath :=
  fun j _ h ↦ by simpa using congrFun h j

/-- No distinguished path equals `limitPath`. -/
theorem distinguishedPath_ne_limitPath (k : ℕ) : distinguishedPath k ≠ limitPath :=
  fun h ↦ by simpa using congrFun h k

/-- `limitPath` does not belong to any shell. -/
theorem limitPath_notMem_shell (k : ℕ) : limitPath ∉ shell k := by simp [mem_shell_iff]

/-- `distinguishedPath j` belongs to `shell k` if and only if `j = k`. -/
theorem distinguishedPath_mem_shell_iff {j k : ℕ} : distinguishedPath j ∈ shell k ↔ j = k := by
  rw [mem_shell_iff]
  exact ⟨fun h ↦ by simpa [eq_comm] using h.2,
    by rintro rfl; exact ⟨fun i hi ↦ by simp [Nat.ne_of_lt hi], by simp⟩⟩

/-- `distinguishedPath k` belongs to `zeroCylinder n` if and only if `n ≤ k`. -/
theorem distinguishedPath_mem_zeroCylinder_iff {k n : ℕ} :
    distinguishedPath k ∈ zeroCylinder n ↔ n ≤ k := by
  rw [mem_zeroCylinder_iff]
  refine ⟨fun h ↦ ?_, fun h i hi ↦ by simp [Nat.ne_of_lt (lt_of_lt_of_le hi h)]⟩
  by_contra hlt; push Not at hlt; simpa using h k hlt

/-- The shells `shell k` are pairwise disjoint. -/
theorem pairwise_disjoint_shell : Pairwise (Disjoint on shell) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro ω hωj hωk
  rw [mem_shell_iff] at hωj hωk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact Bool.false_ne_true ((hωk.1 j h).symm.trans hωj.2)
  · exact Bool.false_ne_true ((hωj.1 k h).symm.trans hωk.2)

/-- `{limitPath}` and the shells `shell k` cover all of Cantor space. -/
theorem iUnion_shell_union_limitPath :
    ({limitPath} : Set (ℕ → Bool)) ∪ (⋃ k : ℕ, shell k) = Set.univ := by
  ext ω; simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_univ, iff_true]; classical
  by_cases h : ∃ i, ω i = true
  · exact Or.inr ⟨Nat.find h, mem_shell_iff.2
      ⟨fun i hi ↦ Bool.eq_false_iff.2 (Nat.find_min h hi), Nat.find_spec h⟩⟩
  · push Not at h; exact Or.inl (funext fun i ↦ Bool.eq_false_iff.2 (h i))

/-- For `n ≤ k`, the length-`n` cylinder around `distinguishedPath k` equals `zeroCylinder n`. -/
theorem cylinder_distinguishedPath_of_le {k n : ℕ} (hn : n ≤ k) :
    PiNat.cylinder (distinguishedPath k) n = zeroCylinder n := by
  ext ω; rw [PiNat.mem_cylinder_iff, mem_zeroCylinder_iff]
  exact forall₂_congr fun i hi ↦ by simp [Nat.ne_of_lt (lt_of_lt_of_le hi hn)]

/-- The length-`(k + 1)` cylinder around `distinguishedPath k` is `shell k`. -/
theorem cylinder_distinguishedPath_succ (k : ℕ) :
    PiNat.cylinder (distinguishedPath k) (k + 1) = shell k := by
  ext ω; rw [PiNat.mem_cylinder_iff, mem_shell_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa [Nat.ne_of_lt hi] using h i (by omega),
    by simpa using h k (Nat.lt_succ_self k)⟩, fun ⟨h0, h1⟩ i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · simpa [Nat.ne_of_lt hlt] using h0 i hlt
  · simpa using h1

/-- For `n ≥ k + 1`, the length-`n` cylinder around `distinguishedPath k` lies in `shell k`. -/
theorem cylinder_distinguishedPath_subset_shell {k n : ℕ} (hn : k + 1 ≤ n) :
    PiNat.cylinder (distinguishedPath k) n ⊆ shell k := by
  rw [← cylinder_distinguishedPath_succ k]; intro ω hω
  rw [PiNat.mem_cylinder_iff] at hω ⊢; exact fun i hi ↦ hω i (lt_of_lt_of_le hi hn)

/-- The sequence of distinguished paths converges to `limitPath`. -/
theorem tendsto_distinguishedPath : Tendsto distinguishedPath atTop (𝓝 limitPath) := by
  rw [tendsto_pi_nhds]; intro i; refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop i] with k hk; simp [Nat.ne_of_lt hk]

/-- The set of distinguished paths is Borel measurable. -/
theorem measurableSet_distinguishedSet : MeasurableSet distinguishedSet :=
  (Set.countable_range distinguishedPath).measurableSet

/-- Every word cylinder not containing `limitPath` is contained in a unique shell. -/
theorem wordCylinder_subset_shell_of_limitPath_notMem {w : List Bool}
    (hz : limitPath ∉ PiNat.wordCylinder w) : ∃! k : ℕ, PiNat.wordCylinder w ⊆ shell k := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < w.length, w[i] = true := by
    rw [PiNat.mem_wordCylinder_iff] at hz; push Not at hz
    rcases hz with ⟨i, hi, hne⟩; exact ⟨i, hi, by cases hb : w[i] <;> simp_all⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hsub : PiNat.wordCylinder w ⊆ shell k := fun ω hω ↦ by
    rw [PiNat.mem_wordCylinder_iff] at hω
    refine mem_shell_iff.2 ⟨fun i hi ↦ ?_, by rw [hω k hk.1, hk.2]⟩
    rw [hω i (lt_trans hi hk.1)]
    exact Bool.eq_false_iff.2 fun ht ↦ Nat.find_min hex hi ⟨lt_trans hi hk.1, ht⟩
  refine ⟨k, hsub, fun j hj ↦ by_contra fun hjk ↦ ?_⟩
  rcases PiNat.wordCylinder_nonempty w with ⟨ω, hω⟩
  exact Set.disjoint_left.1 (pairwise_disjoint_shell hjk) (hj hω) (hsub hω)

/-- The fair-coin measure of a word cylinder `[w]` is `2^(-w.length)`. -/
theorem fairCoinMeasure_wordCylinder (w : List Bool) :
    MeasureTheory.fairCoinMeasure (PiNat.wordCylinder w) = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  have hEq : PiNat.wordCylinder w = ((Finset.range w.length : Set ℕ).pi fun i ↦
      if h : i < w.length then ({w[i]} : Set Bool) else Set.univ) := by
    ext ω; simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [hi, h i hi], fun h i hi ↦ by simpa [hi] using h i hi⟩
  rw [hEq, MeasureTheory.fairCoinMeasure_pi]
  trans ∏ _i ∈ Finset.range w.length, (2 : ℝ≥0∞)⁻¹
  · exact Finset.prod_congr rfl fun i hi ↦ by
      simp [Finset.mem_range.1 hi, MeasureTheory.fairCoinBit_singleton]
  · simp

/-- `shellShift k` is continuous. -/
theorem continuous_shellShift (k : ℕ) : Continuous (shellShift k) := PiNat.continuous_prependWord _

/-- `shellShift k` is Borel measurable. -/
theorem measurable_shellShift (k : ℕ) : Measurable (shellShift k) :=
  (continuous_shellShift k).measurable

/-- `shellShift k` is injective. -/
theorem injective_shellShift (k : ℕ) : Function.Injective (shellShift k) :=
  PiNat.prependWord_injective _

/-- The range of `shellShift k` is `shell k`. -/
theorem range_shellShift (k : ℕ) : Set.range (shellShift k) = shell k := PiNat.range_prependWord _

/-- Each `shellMeasure k` is a probability measure. -/
instance instIsProbabilityMeasureShellMeasure (k : ℕ) : IsProbabilityMeasure (shellMeasure k) :=
  ⟨by rw [shellMeasure, Measure.map_apply (measurable_shellShift k) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- `shellMeasure k` concentrates full mass `1` on `shell k`. -/
theorem shellMeasure_shell (k : ℕ) : shellMeasure k (shell k) = 1 := by
  rw [shellMeasure, Measure.map_apply (measurable_shellShift k) (measurableSet_shell k),
    ← range_shellShift k, Set.preimage_range, measure_univ]

/-- `shellMeasure j` assigns mass `0` to `shell k` whenever `j ≠ k`. -/
theorem shellMeasure_shell_of_ne {j k : ℕ} (hjk : j ≠ k) : shellMeasure j (shell k) = 0 := by
  refine measure_mono_null (pairwise_disjoint_shell hjk.symm).subset_compl_right ?_
  rw [measure_compl (measurableSet_shell j) (measure_ne_top _ _), measure_univ,
    shellMeasure_shell j, tsub_self]

/-- Each `shellMeasure k` is diffuse (assigns mass `0` to every singleton). -/
theorem shellMeasure_singleton (k : ℕ) (ω : ℕ → Bool) : shellMeasure k {ω} = 0 := by
  rw [shellMeasure, Measure.map_apply (measurable_shellShift k) (measurableSet_singleton ω)]
  have hsub : (shellShift k ⁻¹' {ω}).Subsingleton :=
    fun _ hx _ hy ↦ injective_shellShift k (hx.trans hy.symm)
  rcases hsub.eq_empty_or_singleton with h | ⟨x, h⟩ <;> simp [h]

/-- Each `shellMeasure k` vanishes on every countable set. -/
theorem shellMeasure_countable (k : ℕ) {S : Set (ℕ → Bool)} (hS : S.Countable) :
    shellMeasure k S = 0 := by
  rw [← Set.biUnion_of_singleton S]
  exact (measure_biUnion_null_iff hS).2 fun ω _ ↦ shellMeasure_singleton k ω

/-- Each `shellMeasure k` vanishes on `distinguishedSet ∪ {limitPath}`. -/
theorem shellMeasure_distinguishedSet_union_limitPath (k : ℕ) :
    shellMeasure k (distinguishedSet ∪ {limitPath}) = 0 :=
  shellMeasure_countable k
    ((Set.countable_range distinguishedPath).union (Set.countable_singleton limitPath))

/-- Every nonempty word cylinder contained in `shell k` has positive `shellMeasure k` mass. -/
theorem shellMeasure_wordCylinder_pos_of_subset_shell {k : ℕ} {w : List Bool}
    (hw : PiNat.wordCylinder w ⊆ shell k) : 0 < shellMeasure k (PiNat.wordCylinder w) := by
  let p : List Bool := List.replicate k false ++ [true]
  rcases PiNat.wordCylinder_subset_wordCylinder_iff.1 hw with ⟨s, rfl⟩
  rw [shellMeasure,
    Measure.map_apply (measurable_shellShift k) (PiNat.measurableSet_wordCylinder _)]
  have hpre : shellShift k ⁻¹' PiNat.wordCylinder (p ++ s) = PiNat.wordCylinder s := by
    ext x; simp only [mem_preimage, shellShift, PiNat.mem_wordCylinder_iff]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
    · have hx := h (p.length + i) (by simp [hi])
      rw [PiNat.prependWord_apply_length_add,
        List.getElem_append_right (Nat.le_add_right _ _)] at hx
      simpa using hx
    · have hmem := PiNat.prependWord_mem_wordCylinder (p ++ s) (fun n ↦ x (s.length + n))
      rw [PiNat.prependWord_append, PiNat.prependWord_eq_self h] at hmem
      exact PiNat.mem_wordCylinder_iff.1 hmem
  rw [hpre, fairCoinMeasure_wordCylinder]; exact ENNReal.pow_pos (by simp) _

/-! ### 2. Countably additive component and atom bound -/

private theorem measureReal_le_one {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    (A : Set (ℕ → Bool)) : μ.real A ≤ 1 := by
  simpa [measureReal_def] using measureReal_mono (μ := μ) (Set.subset_univ A)

private theorem dirac_eq_ofReal_indicator (x : ℕ → Bool) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet A) :
    Measure.dirac x A = ENNReal.ofReal (A.indicator (1 : (ℕ → Bool) → ℝ) x) := by
  rw [Measure.dirac_apply' _ hA]; by_cases h : x ∈ A <;> simp [h]

/-- Dyadic shell weight `2^(-(k + 1))`. -/
noncomputable def shellWeight (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)

/-- Definitional expansion of `shellWeight`. -/
theorem shellWeight_def (k : ℕ) : shellWeight k = (2 : ℝ)⁻¹ ^ (k + 1) := rfl

/-- Every shell weight is strictly positive. -/
theorem shellWeight_pos (k : ℕ) : 0 < shellWeight k := by unfold shellWeight; positivity

/-- The shell weights sum to `1`. -/
theorem hasSum_shellWeight : HasSum shellWeight 1 := by
  have hmul := (by simpa [one_div] using hasSum_geometric_two :
    HasSum (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) 2).mul_left (2 : ℝ)⁻¹
  rw [show (2 : ℝ)⁻¹ * 2 = 1 by norm_num] at hmul
  exact hmul.congr_fun fun k ↦ by rw [shellWeight, pow_succ']

/-- Shifted shell weights `k ↦ shellWeight (n + k)` sum to `2^(-n)`. -/
theorem hasSum_shellWeight_add (n : ℕ) :
    HasSum (fun k : ℕ ↦ shellWeight (n + k)) ((2 : ℝ)⁻¹ ^ n) := by
  simpa [mul_one] using (hasSum_shellWeight.mul_left ((2 : ℝ)⁻¹ ^ n)).congr_fun fun k ↦ by
    simp only [shellWeight, ← pow_add, Nat.add_assoc]

/-- The countably additive component `R_0^λ = ∑_k t_k ((1 - λ_k) δ_{d_k} + λ_k ν_k)`. -/
noncomputable def caComponent (lam : ℕ → ℝ) : Measure (ℕ → Bool) :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (shellWeight k * (1 - lam k)) • Measure.dirac (distinguishedPath k) +
      ENNReal.ofReal (shellWeight k * lam k) • shellMeasure k

/-- For diffuse fractions `lam k ∈ (0, 1)`, `caComponent lam` is a Borel probability measure. -/
theorem isProbabilityMeasure_caComponent {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (caComponent lam) := by
  refine ⟨?_⟩
  rw [caComponent, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (shellWeight k * (1 - lam k)) • Measure.dirac (distinguishedPath k) +
        ENNReal.ofReal (shellWeight k * lam k) • shellMeasure k) Set.univ =
        ENNReal.ofReal (shellWeight k) := fun k ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (mul_nonneg (shellWeight_pos k).le (sub_nonneg.2 (hlam k).2.le))
        (mul_nonneg (shellWeight_pos k).le (hlam k).1.le)]
    congr 1; ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (shellWeight_pos k).le)
    hasSum_shellWeight.summable, hasSum_shellWeight.tsum_eq, ENNReal.ofReal_one]

/-- Real-valued series formula for `(caComponent lam).real A` on measurable sets `A`. -/
theorem caComponent_apply_real {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    (caComponent lam).real A =
      ∑' k : ℕ, (shellWeight k * (1 - lam k) * A.indicator (1 : (ℕ → Bool) → ℝ)
          (distinguishedPath k) +
        shellWeight k * lam k * (shellMeasure k).real A) := by
  let f : ℕ → ℝ := fun k ↦
    shellWeight k * (1 - lam k) * A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k) +
      shellWeight k * lam k * (shellMeasure k).real A
  have ha : ∀ k, 0 ≤ shellWeight k * (1 - lam k) := fun k ↦
    mul_nonneg (shellWeight_pos k).le (sub_nonneg.2 (hlam k).2.le)
  have hb : ∀ k, 0 ≤ shellWeight k * lam k := fun k ↦
    mul_nonneg (shellWeight_pos k).le (hlam k).1.le
  have hi0 : ∀ k, 0 ≤ A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k) := fun k ↦ by
    by_cases h : distinguishedPath k ∈ A <;> simp [h]
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦
    add_nonneg (mul_nonneg (ha k) (hi0 k)) (mul_nonneg (hb k) measureReal_nonneg)
  have hsum : Summable f := hasSum_shellWeight.summable.of_nonneg_of_le hf0 fun k ↦ by
    have h1 := mul_le_mul_of_nonneg_left
      (show A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k) ≤ 1 by
        by_cases h : distinguishedPath k ∈ A <;> simp [h]) (ha k)
    have h2 := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := shellMeasure k) A) (hb k)
    dsimp only [f]; linarith
  rw [measureReal_def, caComponent, Measure.sum_apply _ hA]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (shellWeight k * (1 - lam k)) • Measure.dirac (distinguishedPath k) +
        ENNReal.ofReal (shellWeight k * lam k) • shellMeasure k) A = ENNReal.ofReal (f k) :=
    fun k ↦ by
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        dirac_eq_ofReal_indicator _ hA,
        show shellMeasure k A = ENNReal.ofReal ((shellMeasure k).real A) by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
        ← ENNReal.ofReal_mul (ha k), ← ENNReal.ofReal_mul (hb k),
        ← ENNReal.ofReal_add (mul_nonneg (ha k) (hi0 k)) (mul_nonneg (hb k) measureReal_nonneg)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hsum, ENNReal.toReal_ofReal (tsum_nonneg hf0)]

/-- `caComponent lam` assigns total mass `shellWeight k` to `shell k`. -/
theorem caComponent_shell {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (caComponent lam).real (shell k) = shellWeight k := by
  rw [caComponent_apply_real hlam (measurableSet_shell k), tsum_eq_single k]
  · simp [distinguishedPath_mem_shell_iff.2 rfl, measureReal_def, shellMeasure_shell k]; ring
  · intro j hjk
    have hnot : distinguishedPath j ∉ shell k := by rw [distinguishedPath_mem_shell_iff]; exact hjk
    simp [hnot, measureReal_def, shellMeasure_shell_of_ne hjk]

/-- `caComponent lam` places an atom of mass `shellWeight k * (1 - lam k)` at
`distinguishedPath k`. -/
theorem caComponent_singleton_distinguishedPath {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (caComponent lam).real {distinguishedPath k} = shellWeight k * (1 - lam k) := by
  rw [caComponent_apply_real hlam (measurableSet_singleton _), tsum_eq_single k]
  · simp [measureReal_def, shellMeasure_singleton]
  · intro j hjk
    have hne : distinguishedPath j ≠ distinguishedPath k :=
      fun h ↦ hjk (distinguishedPath_injective h)
    simp [hne, measureReal_def, shellMeasure_singleton]

/-- `caComponent lam` assigns measure `0` to `{limitPath}`. -/
theorem caComponent_singleton_limitPath {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) :
    caComponent lam {limitPath} = 0 := by
  have : IsProbabilityMeasure (caComponent lam) := isProbabilityMeasure_caComponent hlam
  have hreal : (caComponent lam).real {limitPath} = 0 := by
    rw [caComponent_apply_real hlam (measurableSet_singleton _)]
    simp [distinguishedPath_ne_limitPath, measureReal_def, shellMeasure_singleton]
  exact ((ENNReal.toReal_eq_zero_iff _).1 hreal).resolve_right (measure_ne_top _ _)

/-- `caComponent lam` assigns measure `2^(-n)` to `zeroCylinder n`. -/
theorem caComponent_zeroCylinder {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (caComponent lam).real (zeroCylinder n) = (2 : ℝ)⁻¹ ^ n := by
  rw [caComponent_apply_real hlam (measurableSet_zeroCylinder n)]
  have hterm : ∀ k : ℕ,
      shellWeight k * (1 - lam k) * (zeroCylinder n).indicator (1 : (ℕ → Bool) → ℝ)
          (distinguishedPath k) +
        shellWeight k * lam k * (shellMeasure k).real (zeroCylinder n) =
      if n ≤ k then shellWeight k else 0 := fun k ↦ by
    by_cases hnk : n ≤ k
    · have hnu1 : shellMeasure k (zeroCylinder n) = 1 := le_antisymm prob_le_one
        (shellMeasure_shell k ▸ measure_mono fun ω hω ↦
          mem_zeroCylinder_iff.2 fun i hi ↦ (mem_shell_iff.1 hω).1 i (lt_of_lt_of_le hi hnk))
      simp only [distinguishedPath_mem_zeroCylinder_iff.2 hnk, indicator_of_mem, Pi.one_apply,
        measureReal_def, hnu1, ENNReal.toReal_one, hnk, ↓reduceIte]; ring
    · have hnu0 : shellMeasure k (zeroCylinder n) = 0 :=
        measure_mono_null (Set.disjoint_left.2 fun ω hωz hωs ↦
          Bool.false_ne_true (((mem_zeroCylinder_iff.1 hωz) k (Nat.lt_of_not_ge hnk)).symm.trans
            (mem_shell_iff.1 hωs).2)).subset_compl_right (by
          rw [measure_compl (measurableSet_shell k) (measure_ne_top _ _), measure_univ,
            shellMeasure_shell k, tsub_self])
      simp [distinguishedPath_mem_zeroCylinder_iff, hnk, measureReal_def, hnu0]
  simp_rw [hterm]
  have hsum : Summable fun k : ℕ ↦ if n ≤ k then shellWeight k else 0 :=
    hasSum_shellWeight.summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact (shellWeight_pos k).le; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact (shellWeight_pos k).le])
  rw [← hsum.sum_add_tsum_nat_add n,
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.not_le.2 (Finset.mem_range.1 hi)], zero_add,
    show (fun k : ℕ ↦ if n ≤ k + n then shellWeight (k + n) else 0) =
      fun k : ℕ ↦ shellWeight (n + k) from funext fun k ↦ by simp [Nat.add_comm],
    (hasSum_shellWeight_add n).tsum_eq]

/-- `caComponent lam` assigns mass `∑' k, shellWeight k * (1 - lam k)` to `distinguishedSet`. -/
theorem caComponent_distinguishedSet {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) :
    (caComponent lam).real distinguishedSet = ∑' k : ℕ, shellWeight k * (1 - lam k) := by
  rw [caComponent_apply_real hlam measurableSet_distinguishedSet]
  have hD : distinguishedSet.Countable := Set.countable_range distinguishedPath
  exact tsum_congr fun k ↦ by
    simp [show distinguishedPath k ∈ distinguishedSet from ⟨k, rfl⟩,
      measureReal_def, shellMeasure_countable k hD]

/-- An atom at `d` under `μ` bounds all later posteriors of events omitting `d` once the finitely
additive part `v` vanishes on `[d ↾ n]`. -/
theorem posterior_le_of_atom (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {v : BoundedCharge (ℕ → Bool)} (hv : IsProbabilityCharge v)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {d : ℕ → Bool} {n₀ : ℕ}
    (hd : 0 < μ.real {d}) (hv0 : ∀ n ≥ n₀, v (PiNat.cylinder d n) = 0)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) (hdA : d ∉ A) {n : ℕ} (hn : n₀ ≤ n) :
    posterior (β • v + (1 - β) • BoundedCharge.ofMeasure μ) A n d ≤
      μ.real (PiNat.cylinder d n \ {d}) / (μ.real {d} + μ.real (PiNat.cylinder d n \ {d})) := by
  let C := PiNat.cylinder d n
  have hC : MeasurableSet C := measurableSet_cylinder d n
  have hdC : d ∈ C := PiNat.mem_cylinder_iff.2 fun _ _ ↦ rfl
  have hvC : v C = 0 := hv0 n hn
  have hvAC : v (A ∩ C) = 0 := le_antisymm
    (hvC ▸ mono_of_isProbabilityCharge hv (hA.inter hC) hC inter_subset_right)
    (v.nonneg_apply hv.1 _)
  have hμC : μ.real C = μ.real {d} + μ.real (C \ {d}) := by
    have h := measureReal_union (μ := μ) (s₁ := {d}) (s₂ := C \ {d})
      (Set.disjoint_singleton_left.2 fun h ↦ h.2 rfl) (hC.diff (measurableSet_singleton d))
    rwa [show ({d} : Set (ℕ → Bool)) ∪ (C \ {d}) = C by
      ext x; by_cases hx : x = d <;> simp [hx, hdC]] at h
  rw [posterior_def]
  change (β * v (A ∩ C) + (1 - β) * BoundedCharge.ofMeasure μ (A ∩ C)) /
      (β * v C + (1 - β) * BoundedCharge.ofMeasure μ C) ≤
    μ.real (C \ {d}) / (μ.real {d} + μ.real (C \ {d}))
  rw [hvAC, hvC, BoundedCharge.ofMeasure_apply μ (hA.inter hC), BoundedCharge.ofMeasure_apply μ hC,
    hμC, mul_zero, zero_add, zero_add, mul_div_mul_left _ _ (sub_pos.2 hβ.2).ne']
  exact div_le_div_of_nonneg_right
    (measureReal_mono fun x hx ↦ ⟨hx.2, fun hxd ↦ hdA (hxd ▸ hx.1)⟩)
    (add_pos_of_pos_of_nonneg hd measureReal_nonneg).le

/-! ### 3. Ultrafilter component -/

/-- Two-valued finitely additive probability charge induced by an ultrafilter `V` on `ℕ` along the
distinguished paths. -/
noncomputable def ultrafilterCharge (V : Ultrafilter ℕ) : BoundedCharge (ℕ → Bool) where
  toFun A := by
    classical exact if MeasurableSet A ∧ {k : ℕ | distinguishedPath k ∈ A} ∈ V then 1 else 0
  empty' := by classical simp [V.empty_notMem]
  not_measurable' _ hs := by classical simp [hs]
  union' s t hs ht hst := by
    classical
    have hunion : {k : ℕ | distinguishedPath k ∈ s ∪ t} =
        {k : ℕ | distinguishedPath k ∈ s} ∪ {k : ℕ | distinguishedPath k ∈ t} := rfl
    have hdisj : Disjoint {k : ℕ | distinguishedPath k ∈ s} {k : ℕ | distinguishedPath k ∈ t} :=
      Set.disjoint_left.2 fun _ hks hkt ↦ Set.disjoint_left.1 hst hks hkt
    simp only [hs.union ht, hs, ht, true_and, hunion, Ultrafilter.union_mem_iff]
    by_cases h1 : {k : ℕ | distinguishedPath k ∈ s} ∈ V <;>
      by_cases h2 : {k : ℕ | distinguishedPath k ∈ t} ∈ V
    · exact False.elim (V.empty_notMem (hdisj.inter_eq ▸ Filter.inter_mem h1 h2))
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  bounded' := ⟨1, fun _ _ ↦ by classical split_ifs <;> norm_num⟩

/-- Evaluation of `ultrafilterCharge V` when the index set belongs to `V`. -/
theorem ultrafilterCharge_apply_of_mem (V : Ultrafilter ℕ) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet A) (h : {k : ℕ | distinguishedPath k ∈ A} ∈ V) :
    ultrafilterCharge V A = 1 := by
  classical exact show (if MeasurableSet A ∧ _ ∈ V then (1 : ℝ) else 0) = 1 by simp [hA, h]

/-- Evaluation of `ultrafilterCharge V` when the index set does not belong to `V`. -/
theorem ultrafilterCharge_apply_of_notMem (V : Ultrafilter ℕ) {A : Set (ℕ → Bool)}
    (h : {k : ℕ | distinguishedPath k ∈ A} ∉ V) : ultrafilterCharge V A = 0 := by
  classical exact show (if MeasurableSet A ∧ _ ∈ V then (1 : ℝ) else 0) = 0 by simp [h]

/-- `ultrafilterCharge V` is a finitely additive probability charge. -/
theorem isProbabilityCharge_ultrafilterCharge (V : Ultrafilter ℕ) :
    IsProbabilityCharge (ultrafilterCharge V) :=
  ⟨fun s _ ↦ by classical exact show (0 : ℝ) ≤ if _ then 1 else 0 by split_ifs <;> norm_num,
    ultrafilterCharge_apply_of_mem V MeasurableSet.univ V.univ_mem⟩

/-- `ultrafilterCharge V` takes only values `0` and `1`. -/
theorem ultrafilterCharge_eq_zero_or_one (V : Ultrafilter ℕ) (A : Set (ℕ → Bool)) :
    ultrafilterCharge V A = 0 ∨ ultrafilterCharge V A = 1 := by
  by_cases hA : MeasurableSet A
  · by_cases hmem : {k : ℕ | distinguishedPath k ∈ A} ∈ V
    · exact Or.inr (ultrafilterCharge_apply_of_mem V hA hmem)
    · exact Or.inl (ultrafilterCharge_apply_of_notMem V hmem)
  · exact Or.inl ((ultrafilterCharge V).apply_not_measurable hA)

/-- Multiplicativity of `ultrafilterCharge V` on intersections of measurable sets. -/
theorem ultrafilterCharge_inter (V : Ultrafilter ℕ) {A B : Set (ℕ → Bool)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ultrafilterCharge V (A ∩ B) = ultrafilterCharge V A * ultrafilterCharge V B := by
  by_cases h1 : {k : ℕ | distinguishedPath k ∈ A} ∈ V
  · by_cases h2 : {k : ℕ | distinguishedPath k ∈ B} ∈ V
    · rw [ultrafilterCharge_apply_of_mem V (hA.inter hB) (Filter.inter_mem h1 h2),
        ultrafilterCharge_apply_of_mem V hA h1, ultrafilterCharge_apply_of_mem V hB h2, mul_one]
    · rw [ultrafilterCharge_apply_of_notMem V (A := A ∩ B) fun h ↦
          h2 (V.sets_of_superset h fun _ hk ↦ hk.2),
        ultrafilterCharge_apply_of_notMem V h2, mul_zero]
  · rw [ultrafilterCharge_apply_of_notMem V (A := A ∩ B) fun h ↦
        h1 (V.sets_of_superset h fun _ hk ↦ hk.1),
      ultrafilterCharge_apply_of_notMem V h1, zero_mul]

/-- Equal `ultrafilterCharge V` values imply symmetric difference measure `0`. -/
theorem ultrafilterCharge_symmDiff_eq_zero_of_eq (V : Ultrafilter ℕ) {A B : Set (ℕ → Bool)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ultrafilterCharge V A = ultrafilterCharge V B) : ultrafilterCharge V (A ∆ B) = 0 := by
  refine ultrafilterCharge_apply_of_notMem V fun hsd ↦ ?_
  have hdisj : ∀ s t : Set ℕ, s ∈ V → t ∈ V →
      Disjoint (s ∩ t) {k | distinguishedPath k ∈ A ∆ B} → False :=
    fun _ _ hs ht hd ↦ V.empty_notMem (hd.inter_eq ▸ Filter.inter_mem (Filter.inter_mem hs ht) hsd)
  by_cases h1 : {k : ℕ | distinguishedPath k ∈ A} ∈ V
  · have h2 : {k : ℕ | distinguishedPath k ∈ B} ∈ V := by
      by_contra h2; rw [ultrafilterCharge_apply_of_mem V hA h1,
        ultrafilterCharge_apply_of_notMem V h2] at h; norm_num at h
    exact hdisj _ _ h1 h2
      (Set.disjoint_left.2 fun _ ⟨hA, hB⟩ hAB ↦ hAB.elim (fun x ↦ x.2 hB) (fun x ↦ x.2 hA))
  · have h2 : {k : ℕ | distinguishedPath k ∈ B} ∉ V := fun h2 ↦ by
      rw [ultrafilterCharge_apply_of_notMem V h1, ultrafilterCharge_apply_of_mem V hB h2] at h
      norm_num at h
    exact hdisj _ _ (Ultrafilter.compl_mem_iff_notMem.2 h1) (Ultrafilter.compl_mem_iff_notMem.2 h2)
      (Set.disjoint_left.2 fun _ ⟨hA, hB⟩ hAB ↦ hAB.elim (fun x ↦ hA x.1) (fun x ↦ hB x.1))

/-- For a free ultrafilter `V`, `ultrafilterCharge V` agrees with `δ_{limitPath}` on clopen sets. -/
theorem ultrafilterCharge_of_isClopen {V : Ultrafilter ℕ} (hV : V.IsFree)
    {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    ultrafilterCharge V C = C.indicator (1 : (ℕ → Bool) → ℝ) limitPath := by
  by_cases hz : limitPath ∈ C
  · rw [indicator_of_mem hz, Pi.one_apply]
    rcases Filter.eventually_atTop.1
      (tendsto_distinguishedPath.eventually (hC.isOpen.mem_nhds hz)) with ⟨N, hN⟩
    exact ultrafilterCharge_apply_of_mem V hC.isOpen.measurableSet
      (V.sets_of_superset (mem_Ici_of_isFree hV N) fun k hk ↦ hN k hk)
  · rw [indicator_of_notMem hz]
    rcases Filter.eventually_atTop.1
      (tendsto_distinguishedPath.eventually (hC.isClosed.isOpen_compl.mem_nhds hz)) with ⟨N, hN⟩
    refine ultrafilterCharge_apply_of_notMem V
      (((Ultrafilter.isFree_iff_notMem_of_finite V).1 hV) _
        ((Set.finite_lt_nat N).subset fun k hk ↦ ?_))
    by_contra hlt; exact hN k (Nat.le_of_not_lt hlt) hk

/-- `ultrafilterCharge V` assigns mass `1` to `distinguishedSet`. -/
theorem ultrafilterCharge_distinguishedSet (V : Ultrafilter ℕ) :
    ultrafilterCharge V distinguishedSet = 1 :=
  ultrafilterCharge_apply_of_mem V measurableSet_distinguishedSet
    (by rw [show {k | distinguishedPath k ∈ distinguishedSet} = Set.univ by
      ext k; simp [distinguishedSet]]; exact V.univ_mem)

/-- For a free ultrafilter `V`, `ultrafilterCharge V` vanishes on each distinguished singleton. -/
theorem ultrafilterCharge_singleton_distinguishedPath {V : Ultrafilter ℕ}
    (hV : V.IsFree) (k : ℕ) : ultrafilterCharge V {distinguishedPath k} = 0 :=
  ultrafilterCharge_apply_of_notMem V
    (by
      rw [show {j | distinguishedPath j ∈ ({distinguishedPath k} : Set (ℕ → Bool))} = {k} by
        ext j; simp [distinguishedPath_injective.eq_iff]]
      exact isFree_iff_singleton_notMem.1 hV k)

/-- `ultrafilterCharge V` assigns mass `0` to `{limitPath}`. -/
theorem ultrafilterCharge_singleton_limitPath (V : Ultrafilter ℕ) :
    ultrafilterCharge V {limitPath} = 0 :=
  ultrafilterCharge_apply_of_notMem V
    (by rw [show {j | distinguishedPath j ∈ ({limitPath} : Set (ℕ → Bool))} = ∅ by
      ext j; simp [distinguishedPath_ne_limitPath j]]; exact V.empty_notMem)

/-- For a free ultrafilter `V`, `ultrafilterCharge V` assigns mass `1` to `zeroCylinder n`. -/
theorem ultrafilterCharge_zeroCylinder {V : Ultrafilter ℕ} (hV : V.IsFree) (n : ℕ) :
    ultrafilterCharge V (zeroCylinder n) = 1 := by
  rw [ultrafilterCharge_of_isClopen hV (isClopen_zeroCylinder n),
    indicator_of_mem (limitPath_mem_zeroCylinder n), Pi.one_apply]

/-- For a free ultrafilter `V`, `ultrafilterCharge V` assigns mass `0` to `shell k`. -/
theorem ultrafilterCharge_shell {V : Ultrafilter ℕ} (hV : V.IsFree) (k : ℕ) :
    ultrafilterCharge V (shell k) = 0 := by
  rw [ultrafilterCharge_of_isClopen hV (isClopen_shell k),
    indicator_of_notMem (limitPath_notMem_shell k)]

/-! ### 4. Mixed charge, companion measure, shell estimate, and companion posteriors -/

/-- The mixed finitely additive probability function `α • u_V + (1 - α) • μ₀`. -/
noncomputable def mixedCharge (V : Ultrafilter ℕ) (μ₀ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ₀] (α : ℝ) : BoundedCharge (ℕ → Bool) :=
  α • ultrafilterCharge V + (1 - α) • BoundedCharge.ofMeasure μ₀

/-- Evaluation formula for `mixedCharge` on a measurable set. -/
theorem mixedCharge_apply (V : Ultrafilter ℕ) (μ₀ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ₀] (α : ℝ) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    mixedCharge V μ₀ α A = α * ultrafilterCharge V A + (1 - α) * μ₀.real A := by
  change α * ultrafilterCharge V A + (1 - α) * BoundedCharge.ofMeasure μ₀ A = _
  rw [BoundedCharge.ofMeasure_apply μ₀ hA]

/-- The countably additive companion measure `α • δ_z + (1 - α) • μ₀`. -/
noncomputable def companionMeasure (μ₀ : Measure (ℕ → Bool)) (α : ℝ) : Measure (ℕ → Bool) :=
  ENNReal.ofReal α • Measure.dirac limitPath + ENNReal.ofReal (1 - α) • μ₀

/-- `mixedCharge V μ₀ α` is a finitely additive probability charge for `α ∈ (0, 1)`. -/
theorem isProbabilityCharge_mixedCharge (V : Ultrafilter ℕ) (μ₀ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ₀] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityCharge (mixedCharge V μ₀ α) :=
  isProbabilityCharge_convex (isProbabilityCharge_ultrafilterCharge V)
    (isProbabilityCharge_ofMeasure μ₀) hα.1.le hα.2.le

/-- `companionMeasure μ₀ α` is a Borel probability measure for `α ∈ (0, 1)`. -/
theorem isProbabilityMeasure_companionMeasure (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (companionMeasure μ₀ α) := by
  refine ⟨?_⟩
  simp only [companionMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add hα.1.le (sub_nonneg.2 hα.2.le)]
  norm_num

/-- Real-valued evaluation formula for `companionMeasure μ₀ α` on a measurable set. -/
theorem companionMeasure_apply_real (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    (companionMeasure μ₀ α).real A =
      α * A.indicator (1 : (ℕ → Bool) → ℝ) limitPath + (1 - α) * μ₀.real A := by
  have h1 : 0 ≤ α * A.indicator (1 : (ℕ → Bool) → ℝ) limitPath :=
    mul_nonneg hα.1.le (by by_cases h : limitPath ∈ A <;> simp [h])
  have h2 : 0 ≤ (1 - α) * μ₀.real A := mul_nonneg (sub_nonneg.2 hα.2.le) measureReal_nonneg
  rw [measureReal_def, companionMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, dirac_eq_ofReal_indicator _ hA,
    show μ₀ A = ENNReal.ofReal (μ₀.real A) by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
    ← ENNReal.ofReal_mul hα.1.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hα.2.le),
    ← ENNReal.ofReal_add h1 h2, ENNReal.toReal_ofReal (add_nonneg h1 h2)]

/-- `mixedCharge V μ₀ α` fails countable additivity on the distinguished paths. -/
theorem not_isCountablyAdditive_mixedCharge {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (mixedCharge V μ₀ α).IsCountablyAdditive := by
  intro hca
  let f : ℕ → Set (ℕ → Bool) := fun k ↦ {distinguishedPath k}
  have hf : ∀ k, MeasurableSet (f k) := fun _ ↦ measurableSet_singleton _
  have hdisj : Pairwise (Disjoint on f) := fun j k hjk ↦
    Set.disjoint_singleton.2 fun h ↦ hjk (distinguishedPath_injective h)
  have hunion : (⋃ k, f k) = distinguishedSet := by ext ω; simp [f, distinguishedSet]
  have hsumP : HasSum (fun k ↦ mixedCharge V μ₀ α (f k))
      (mixedCharge V μ₀ α distinguishedSet) := by simpa [hunion] using hca.hasSum hf hdisj
  have hsumμ : HasSum (fun k ↦ μ₀.real (f k)) (μ₀.real distinguishedSet) := by
    have h := (BoundedCharge.isCountablyAdditive_ofMeasure μ₀).hasSum hf hdisj
    rw [hunion, BoundedCharge.ofMeasure_apply μ₀ measurableSet_distinguishedSet] at h
    exact h.congr_fun fun k ↦ (BoundedCharge.ofMeasure_apply μ₀ (hf k)).symm
  have hsumP' : HasSum (fun k ↦ mixedCharge V μ₀ α (f k))
      ((1 - α) * μ₀.real distinguishedSet) := (hsumμ.mul_left (1 - α)).congr_fun fun k ↦ by
    rw [mixedCharge_apply V μ₀ α (hf k), ultrafilterCharge_singleton_distinguishedPath hV k,
      mul_zero, zero_add]
  have heq := hsumP.unique hsumP'
  rw [mixedCharge_apply V μ₀ α measurableSet_distinguishedSet,
    ultrafilterCharge_distinguishedSet V, mul_one] at heq
  linarith [hα.1]

/-- `mixedCharge V μ₀ α` agrees with `companionMeasure μ₀ α` on every clopen set `C`. -/
theorem mixedCharge_eq_companion_of_isClopen {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    mixedCharge V μ₀ α C = (companionMeasure μ₀ α).real C := by
  rw [mixedCharge_apply V μ₀ α hC.isOpen.measurableSet, ultrafilterCharge_of_isClopen hV hC,
    companionMeasure_apply_real μ₀ hα hC.isOpen.measurableSet]

/-- Every nonempty cylinder has positive probability under `mixedCharge V (caComponent lam) α`. -/
theorem hasPositiveCylinders_mixedCharge_caComponent {V : Ultrafilter ℕ}
    (hV : V.IsFree) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasPositiveCylinders
      (@mixedCharge V (caComponent lam) (isProbabilityMeasure_caComponent hlam) α) := by
  have : IsProbabilityMeasure (caComponent lam) := isProbabilityMeasure_caComponent hlam
  rw [hasPositiveCylinders_iff_wordCylinder]; intro w
  have hclop := PiNat.isClopen_wordCylinder w
  rw [mixedCharge_eq_companion_of_isClopen hV (caComponent lam) hα hclop,
    companionMeasure_apply_real (caComponent lam) hα hclop.isOpen.measurableSet]
  by_cases hz : limitPath ∈ PiNat.wordCylinder w
  · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
    linarith [hα.1, mul_nonneg (sub_nonneg.2 hα.2.le)
      (measureReal_nonneg (μ := caComponent lam) (s := PiNat.wordCylinder w))]
  · rw [indicator_of_notMem hz, mul_zero, zero_add]
    rcases wordCylinder_subset_shell_of_limitPath_notMem hz with ⟨k, hksub, -⟩
    have hle : ENNReal.ofReal (shellWeight k * lam k) * shellMeasure k (PiNat.wordCylinder w) ≤
        caComponent lam (PiNat.wordCylinder w) := by
      rw [caComponent, Measure.sum_apply _ hclop.isOpen.measurableSet]
      refine le_trans ?_ (le_tsum _ k)
      simp only [add_apply, smul_apply, smul_eq_mul]; exact le_add_self
    have hpos := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos (shellWeight_pos k) (hlam k).1)).ne'
      (shellMeasure_wordCylinder_pos_of_subset_shell hksub).ne'
    exact mul_pos (sub_pos.2 hα.2)
      (ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne' (measure_ne_top _ _))

/-- The shell estimate: for any `A` omitting `distinguishedPath k` and `n ≥ k + 1`, the posterior
at `distinguishedPath k` is at most `lam k`. -/
theorem shell_estimate {V : Ultrafilter ℕ} (hV : V.IsFree)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) (hkA : distinguishedPath k ∉ A)
    {n : ℕ} (hn : k + 1 ≤ n) :
    posterior (@mixedCharge V (caComponent lam) (isProbabilityMeasure_caComponent hlam) α)
      A n (distinguishedPath k) ≤ lam k := by
  have : IsProbabilityMeasure (caComponent lam) := isProbabilityMeasure_caComponent hlam
  have hd : 0 < (caComponent lam).real {distinguishedPath k} := by
    rw [caComponent_singleton_distinguishedPath hlam k]
    exact mul_pos (shellWeight_pos k) (sub_pos.2 (hlam k).2)
  have hv0 : ∀ m ≥ k + 1,
      ultrafilterCharge V (PiNat.cylinder (distinguishedPath k) m) = 0 := fun m hm ↦ by
    have hle := mono_of_isProbabilityCharge (isProbabilityCharge_ultrafilterCharge V)
      (measurableSet_cylinder _ _) (measurableSet_shell k)
      (cylinder_distinguishedPath_subset_shell hm)
    rw [ultrafilterCharge_shell hV k] at hle
    exact le_antisymm hle
      ((ultrafilterCharge V).nonneg_apply (isProbabilityCharge_ultrafilterCharge V).1 _)
  have hatom := posterior_le_of_atom (caComponent lam) (isProbabilityCharge_ultrafilterCharge V)
    hα hd hv0 hA hkA hn
  let B := PiNat.cylinder (distinguishedPath k) n \ {distinguishedPath k}
  have hBsub : B ⊆ shell k := Set.sdiff_subset.trans (cylinder_distinguishedPath_subset_shell hn)
  have hγ : (caComponent lam).real B =
      shellWeight k * lam k * (shellMeasure k).real (PiNat.cylinder (distinguishedPath k) n) := by
    rw [caComponent_apply_real hlam ((measurableSet_cylinder _ _).diff (measurableSet_singleton _)),
      tsum_eq_single k]
    · have hnu : shellMeasure k B = shellMeasure k (PiNat.cylinder (distinguishedPath k) n) := by
        rw [measure_sdiff (Set.singleton_subset_iff.2 (PiNat.mem_cylinder_iff.2 fun _ _ ↦ rfl))
          (measurableSet_singleton _).nullMeasurableSet (measure_ne_top _ _),
          shellMeasure_singleton, tsub_zero]
      rw [indicator_of_notMem (show distinguishedPath k ∉ B from fun h ↦ h.2 rfl),
        mul_zero, zero_add, measureReal_def, measureReal_def, hnu]
    · intro j hjk
      have hjB : distinguishedPath j ∉ B := fun h ↦
        hjk (distinguishedPath_mem_shell_iff.1 (hBsub h))
      rw [indicator_of_notMem hjB, mul_zero, zero_add, measureReal_def,
        measure_mono_null hBsub (shellMeasure_shell_of_ne hjk), ENNReal.toReal_zero, mul_zero]
  refine hatom.trans ?_
  rw [caComponent_singleton_distinguishedPath hlam k, hγ]
  set q := (shellMeasure k).real (PiNat.cylinder (distinguishedPath k) n)
  have hden : 0 < shellWeight k * (1 - lam k) + shellWeight k * lam k * q :=
    add_pos_of_pos_of_nonneg (mul_pos (shellWeight_pos k) (sub_pos.2 (hlam k).2))
      (mul_nonneg (mul_nonneg (shellWeight_pos k).le (hlam k).1.le) measureReal_nonneg)
  rw [div_le_iff₀ hden]
  have hgap : 0 ≤ shellWeight k * lam k * (1 - lam k) * (1 - q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (shellWeight_pos k).le (hlam k).1.le)
      (sub_pos.2 (hlam k).2).le) (sub_nonneg.2 (measureReal_le_one _))
  linarith

/-- Companion event `A^♯` adjusting `limitPath`'s membership to match `ultrafilterCharge V A`. -/
noncomputable def sharpEvent (V : Ultrafilter ℕ) (A : Set (ℕ → Bool)) : Set (ℕ → Bool) := by
  classical exact if ultrafilterCharge V A = 1 then A ∪ {limitPath} else A \ {limitPath}

/-- `limitPath` belongs to `sharpEvent V A` if and only if `ultrafilterCharge V A = 1`. -/
theorem limitPath_mem_sharpEvent_iff (V : Ultrafilter ℕ) (A : Set (ℕ → Bool)) :
    limitPath ∈ sharpEvent V A ↔ ultrafilterCharge V A = 1 := by
  classical unfold sharpEvent; split_ifs with h <;> simp [h]

/-- `sharpEvent V A` is Borel measurable whenever `A` is Borel measurable. -/
theorem measurableSet_sharpEvent (V : Ultrafilter ℕ) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    MeasurableSet (sharpEvent V A) := by
  classical unfold sharpEvent; split_ifs
  · exact hA.union (measurableSet_singleton _)
  · exact hA.diff (measurableSet_singleton _)

/-- `A` and `sharpEvent V A` differ at most at `limitPath`. -/
theorem symmDiff_sharpEvent_subset (V : Ultrafilter ℕ) (A : Set (ℕ → Bool)) :
    A ∆ sharpEvent V A ⊆ {limitPath} := by
  classical unfold sharpEvent; intro ω hω
  split_ifs at hω <;> rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact False.elim (h2 (Or.inl h1))
  · exact h1.resolve_left h2
  · by_contra hne; exact h2 ⟨h1, hne⟩
  · exact False.elim (h2 h1.1)

/-- Companion intersection identity: `P'(A ∩ C) = R'(A^♯ ∩ C)` for measurable `A` and clopen `C`. -/
theorem mixedCharge_inter_isClopen_eq_companion {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    (hμ₀z : μ₀ {limitPath} = 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    mixedCharge V μ₀ α (A ∩ C) = (companionMeasure μ₀ α).real (sharpEvent V A ∩ C) := by
  have hCm := hC.isOpen.measurableSet
  rw [mixedCharge_apply V μ₀ α (hA.inter hCm),
    companionMeasure_apply_real μ₀ hα ((measurableSet_sharpEvent V hA).inter hCm),
    ultrafilterCharge_inter V hA hCm, ultrafilterCharge_of_isClopen hV hC]
  have hind : ultrafilterCharge V A * C.indicator (1 : (ℕ → Bool) → ℝ) limitPath =
      (sharpEvent V A ∩ C).indicator (1 : (ℕ → Bool) → ℝ) limitPath := by
    rcases ultrafilterCharge_eq_zero_or_one V A with h0 | h1
    · have hnot : limitPath ∉ sharpEvent V A ∩ C := fun h ↦ by
        have := (limitPath_mem_sharpEvent_iff V A).1 h.1; linarith
      rw [h0, zero_mul, indicator_of_notMem hnot]
    · have hmem := (limitPath_mem_sharpEvent_iff V A).2 h1
      rw [h1, one_mul]; by_cases hz : limitPath ∈ C <;> simp [hmem, hz]
  have hae : (A ∩ C : Set (ℕ → Bool)) =ᵐ[μ₀] (sharpEvent V A ∩ C : Set (ℕ → Bool)) := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun x hx ↦ symmDiff_sharpEvent_subset V A
        (Or.inl ⟨hx.1.1, fun hs ↦ hx.2 ⟨hs, hx.1.2⟩⟩)) hμ₀z,
      measure_mono_null (fun x hx ↦ symmDiff_sharpEvent_subset V A
        (Or.inr ⟨hx.1.1, fun ha ↦ hx.2 ⟨ha, hx.1.2⟩⟩)) hμ₀z⟩
  rw [hind, measureReal_def, measureReal_def, measure_congr hae]

/-- Companion posterior identity: `P'_n(A)(ω) = R'(A^♯ ∩ [ω ↾ n]) / R'([ω ↾ n])`. -/
theorem posterior_mixedCharge_eq_companion {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    (hμ₀z : μ₀ {limitPath} = 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) (n : ℕ) (ω : ℕ → Bool) :
    posterior (mixedCharge V μ₀ α) A n ω =
      (companionMeasure μ₀ α).real (sharpEvent V A ∩ PiNat.cylinder ω n) /
        (companionMeasure μ₀ α).real (PiNat.cylinder ω n) := by
  rw [posterior_def,
    mixedCharge_inter_isClopen_eq_companion hV μ₀ hμ₀z hα hA (isClopen_cylinder ω n),
    mixedCharge_eq_companion_of_isClopen hV μ₀ hα (isClopen_cylinder ω n)]

end Papers.arxiv_2609_20683
